"""Offline, paired Lean rollouts from freshly generated Bravo mirrors."""

from dataclasses import dataclass

from fab_ai.agents.neural import NeuralAgent
from fab_ai.env.backend import StepResult, SubprocessFabBackend
from fab_ai.train.endgame import Probe

type Line = list[tuple[StepResult, int]]
KINDS = ("arsenal", "retain", "order", "dominate", "lethal", "resources")


@dataclass(frozen=True)
class Alternative:
    kind: str
    action: int
    # The same card must attack on both sides of a Dominate comparison.
    target: int | None = None


def alternatives(agent: NeuralAgent, s: StepResult, played: int) -> list[Alternative]:
    view = s.view
    if not view or s.num_actions < 2:
        return []
    zones = view["zones"]
    cards = {
        c["oid"]: c.get("card_id")
        for z in ("self_hand", "self_arsenal", "self_hero")
        for c in zones[z]["items"]
    }
    hand = {c["oid"] for c in zones["self_hand"]["items"]}
    actions = s.legal_actions
    chosen = actions[played]
    kind = chosen["kind"]

    def moves(name):
        return [a["idx"] for a in actions if a["kind"] == name and a["idx"] != played]

    if kind in ("arsenal_put", "arsenal_skip"):
        others = [
            i
            for i in moves("arsenal_put")
            if cards.get(actions[i]["obj1"]) != cards.get(chosen.get("obj1"))
        ]
        return [Alternative("arsenal", i) for i in others or moves("arsenal_skip")]
    if kind == "pitch_card":
        return [
            Alternative("resources", i)
            for i in moves(kind)
            if cards.get(actions[i]["obj1"]) != cards.get(chosen["obj1"])
        ]
    if kind in ("defend_done", "defend_card"):
        damage = (view.get("combat") or {}).get("damage")
        if not damage:
            return []
        lethal = damage >= view["self_life"]
        if kind == "defend_done":
            options = [i for i in moves("defend_card") if lethal or actions[i]["obj1"] in hand]
        elif lethal or chosen["obj1"] in hand:
            options = moves("defend_done")
        else:
            return []
        return [Alternative("lethal" if lethal else "retain", i) for i in options]
    if s.active_player != s.active_actor or view.get("combat"):
        return []

    def attack(a):
        if a["kind"] == "attack_weapon":
            return True
        spec = agent.encoder.catalog.spec_of(cards.get(a.get("obj1")))
        return a["kind"] == "play_card" and spec and "attack" in spec.subtypes

    def bravo(a):
        return a["kind"] == "activate_ability" and cards.get(a.get("obj1")) == "BDD_001"

    options = []
    if attack(chosen):
        for a in actions:
            if (
                attack(a)
                and a["obj1"] != chosen["obj1"]
                and cards.get(a["obj1"]) != cards.get(chosen["obj1"])
            ):
                options.append(Alternative("order", a["idx"]))
            if bravo(a) and kind == "play_card":
                options.append(Alternative("dominate", a["idx"], chosen["obj1"]))
    elif bravo(chosen):
        for a in actions:
            if attack(a) and a["kind"] == "play_card":
                options.append(Alternative("dominate", a["idx"], a["obj1"]))
    return options


def utility(s: StepResult, actor: int) -> float | None:
    if s.truncated:
        return None
    if s.done:
        return 0.0 if s.winner is None else (100.0 if s.winner == actor else -100.0)
    view = s.view
    zones = view["zones"]

    def stock(side):
        return sum(zones[f"{side}_{key}"]["count"] for key in ("hand", "arsenal"))

    lead = view["self_life"] - view["opp_life"] + 0.75 * (stock("self") - stock("opp"))
    return lead if s.active_actor == actor else -lead


def _attack_result(line: Line, root: StepResult) -> tuple[int, bool] | None:
    """First confirmed attack in the current turn, including automatic payment."""
    oid = None
    for s, idx in line:
        if s.turn != root.turn:
            break
        if s.rolled_back and s is not root:
            return None
        combat = (s.view or {}).get("combat") or {}
        if oid is not None and combat.get("step") == "defend":
            return oid, bool(combat.get("dominate"))
        if s.active_actor == root.active_actor:
            a = s.legal_actions[idx]
            if a["kind"] in ("attack_weapon", "play_card"):
                oid = a["obj1"]
    return None


def _compare(
    env: SubprocessFabBackend,
    agent: NeuralAgent,
    path: Line,
    end: StepResult,
    slot: int,
    alt: Alternative,
) -> Probe | None:
    """Compare the original continuation with a sibling through our next turn."""
    root, played = path[0]
    actor = root.active_actor
    horizon = root.turn + (3 if root.active_player == actor else 2)
    limit = 64
    baseline = []
    for s, a in path:
        if s.turn >= horizon:
            end = s
            break
        baseline.append((s, a))
    if len(baseline) > limit or end.truncated or (not end.done and end.turn < horizon):
        return None
    first = None
    if alt.kind in ("order", "dominate"):
        first = _attack_result(baseline, root)
        expected = alt.target if alt.target is not None else root.legal_actions[played]["obj1"]
        if not first or first[0] != expected:
            return None
    env.clone_slot(slot, 1)
    line = [(root, alt.action)]
    s = env.step(1, alt.action)
    force = alt.target if root.legal_actions[alt.action]["kind"] == "activate_ability" else None
    while not s.done and s.turn < horizon:
        if len(line) >= limit or (s.rolled_back and len(line) == 1):
            return None
        idx = agent.select_action(s)
        if force is not None:
            if s.turn != root.turn or s.active_actor != actor or s.rolled_back:
                return None
            legal = s.legal_actions
            if legal[idx]["kind"] == "pitch_card":
                if legal[idx]["obj1"] == force:
                    idx = next(
                        (
                            a["idx"]
                            for a in legal
                            if a["kind"] == "pitch_card" and a["obj1"] != force
                        ),
                        None,
                    )
            else:
                idx = next(
                    (a["idx"] for a in legal if a["kind"] == "play_card" and a["obj1"] == force),
                    None,
                )
                force = None
            if idx is None:
                return None
        line.append((s, idx))
        s = env.step(1, idx)
    if first:
        second = _attack_result(line, root)
        if not second:
            return None
        if alt.kind == "dominate" and (second[0] != first[0] or first[1] == second[1]):
            return None
        if alt.kind == "order" and second[0] != root.legal_actions[alt.action]["obj1"]:
            return None
    left, right = utility(end, actor), utility(s, actor)
    if left is None or right is None or left == right:
        return None
    preferred, rejected = (played, alt.action) if left > right else (alt.action, played)
    return Probe(alt.kind, agent.encoder.encode(root), preferred, rejected)


def compare_game(
    env: SubprocessFabBackend, agent: NeuralAgent, states: Line, end: StepResult, offset: int
) -> list[Probe]:
    # Bound repeated decisions in long games. Stop at the first informative pair per kind.
    results = []
    attempts = dict.fromkeys(KINDS, 0)
    for i, (state, played) in enumerate(states):
        for alt in alternatives(agent, state, played):
            if attempts[alt.kind] >= 6:
                continue
            attempts[alt.kind] += 1
            sample = _compare(env, agent, states[i:], end, offset + i, alt)
            if sample:
                results.append(sample)
                attempts[alt.kind] = 6
    return results


def collect(env: SubprocessFabBackend, agent: NeuralAgent, seed: int) -> list[Probe]:
    """Save independent positions for alternatives; resume neither player from a branch."""
    state = env.reset(0, 0, seed)
    states = []
    saved = []
    offset = 100
    try:
        while not state.done:
            action = agent.select_action(state)
            if alternatives(agent, state, action):
                slot = offset + len(states)
                env.clone_slot(0, slot)
                saved.append(slot)
            states.append((state, action))
            state = env.step(0, action)
        return compare_game(env, agent, states, state, offset)
    finally:
        for slot in saved:
            env.drop_slot(slot)
