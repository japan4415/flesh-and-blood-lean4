"""Counterfactual Bravo decisions from fresh Lean mirror games only."""

from dataclasses import dataclass

import torch
import torch.nn.functional as F

from fab_ai.agents.neural import NeuralAgent
from fab_ai.encoding.state import ZERO_DEF_EQUIPMENT, EncodedObservation
from fab_ai.env.backend import StepResult, SubprocessFabBackend
from fab_ai.model.network import FabPolicyValueNet
from fab_ai.train.ppo import _stack_obs

KINDS = ("attack", "defense", "payment")


@dataclass
class Probe:
    kind: str
    obs: EncodedObservation
    preferred: int
    rejected: int


def _choices(state: StepResult, kind: str) -> list[int]:
    return [a["idx"] for a in state.legal_actions if a["kind"] == kind]


def _branch(env: SubprocessFabBackend, state: StepResult, action: int) -> StepResult:
    slot = state.slot + 1
    env.clone_slot(state.slot, slot)
    return env.step(slot, action)


def _pay(env: SubprocessFabBackend, agent: NeuralAgent, state: StepResult) -> StepResult:
    while not state.done and not state.rolled_back and _choices(state, "pitch_card"):
        state = env.step(state.slot, agent.select_action(state))
    return state


def _attack(env: SubprocessFabBackend, agent: NeuralAgent, state: StepResult) -> Probe | None:
    view = state.view or {}
    zones = view["zones"]
    if view.get("combat") or zones["self_hand"]["count"] > 2:
        return None
    heroes = {c["oid"] for c in zones["self_hero"]["items"] if c.get("card_id") == "BDD_001"}
    for idx in _choices(state, "activate_ability"):
        if state.legal_actions[idx].get("obj1") not in heroes:
            continue
        after = _pay(env, agent, _branch(env, state, idx))
        if (
            after.done
            or after.rolled_back
            or after.active_actor != state.active_actor
            or after.turn != state.turn
            or not _choices(after, "pass")
            or agent.select_action(after) not in _choices(after, "pass")
        ):
            continue
        for weapon in _choices(state, "attack_weapon"):
            alt = _pay(env, agent, _branch(env, state, weapon))
            if (
                not alt.rolled_back
                and alt.turn == state.turn
                and alt.active_actor == 1 - state.active_actor
                and _choices(alt, "defend_done")
            ):
                return Probe("attack", agent.encoder.encode(state), weapon, idx)
    return None


def _fails_payment(env: SubprocessFabBackend, state: StepResult, action: int, depth: int) -> bool:
    """Reject only if every pitch sequence rolls back."""
    result = _branch(env, state, action)
    if result.rolled_back:
        return True
    pitches = _choices(result, "pitch_card")
    return bool(
        depth
        and pitches
        and result.active_actor == state.active_actor
        and len(pitches) == result.num_actions
        and all(_fails_payment(env, result, idx, depth - 1) for idx in pitches)
    )


def payment_probes(env: SubprocessFabBackend, agent: NeuralAgent, state: StepResult) -> list[Probe]:
    passes = _choices(state, "pass")
    if not passes or state.active_actor != state.active_player or not state.view:
        return []
    if state.view.get("combat") or state.view["zones"]["self_hand"]["count"] > 2:
        return []
    actions = _choices(state, "attack_weapon") + _choices(state, "play_card")
    if not actions or not all(_fails_payment(env, state, idx, 2) for idx in actions):
        return []
    obs = agent.encoder.encode(state)
    return [Probe("payment", obs, passes[0], idx) for idx in actions]


def _lethal(state: StepResult) -> bool:
    view = state.view or {}
    combat = view.get("combat") or {}
    return (
        combat.get("step") == "defend"
        and combat.get("damage") is not None
        and combat["damage"] >= view["self_life"] > 0
    )


def _save(env: SubprocessFabBackend, state: StepResult, depth: int) -> int | None:
    for idx in _choices(state, "defend_card"):
        alt = _branch(env, state, idx)
        if alt.done or alt.rolled_back or alt.active_actor != state.active_actor:
            continue
        if not _choices(alt, "defend_done"):
            continue
        if not _lethal(alt):
            view = alt.view or {}
            combat = view.get("combat") or {}
            if (
                combat.get("step") == "defend"
                and combat.get("damage") is not None
                and combat["damage"] < view["self_life"]
            ):
                return idx
        elif depth > 1 and _save(env, alt, depth - 1) is not None:
            return idx
    return None


def probe(env: SubprocessFabBackend, agent: NeuralAgent, state: StepResult) -> Probe | None:
    """Use scratch slots above the live game. A legal announcement alone proves nothing."""
    done = _choices(state, "defend_done")
    if done and _lethal(state):
        block = _save(env, state, 3)
        if block is not None:
            return Probe("defense", agent.encoder.encode(state), block, done[0])
    if _choices(state, "attack_weapon") and state.active_actor == state.active_player:
        return _attack(env, agent, state)
    return None


def useful(probe: Probe) -> bool:
    # A successful sequence can start with a redundant zero-defense equipment block.
    return (
        probe.kind != "defense" or not probe.obs.action_params[probe.preferred, ZERO_DEF_EQUIPMENT]
    )


def collect(env: SubprocessFabBackend, agent: NeuralAgent, seed: int) -> list[Probe]:
    state = env.reset(0, 0, seed)
    probes = []
    while not state.done:
        probes.extend(payment_probes(env, agent, state))
        if (sample := probe(env, agent, state)) and useful(sample):
            probes.append(sample)
        state = env.step(0, agent.select_action(state))
    return probes


def preference_loss(
    logits: torch.Tensor,
    probes: list[Probe],
    kinds: tuple[str, ...] = KINDS,
    *,
    imitation: float = 0.0,
) -> torch.Tensor:
    """Balance decision families independently of their frequency."""
    losses = []
    for kind in kinds:
        pairs = [
            row[p.preferred] - row[p.rejected]
            for row, p in zip(logits, probes, strict=True)
            if p.kind == kind
        ]
        if not pairs:
            raise ValueError(f"No {kind} examples; generate more games")
        loss = F.softplus(-torch.stack(pairs)).mean()
        if imitation:
            # A small auxiliary target among all legal moves, not just the compared pair.
            targets = [
                -row.log_softmax(-1)[p.preferred]
                for row, p in zip(logits, probes, strict=True)
                if p.kind == kind
            ]
            loss = loss + imitation * torch.stack(targets).mean()
        losses.append(loss)
    return torch.stack(losses).mean()


@torch.no_grad()
def evaluate(model: FabPolicyValueNet, probes: list[Probe], kinds: tuple[str, ...] = KINDS) -> dict:
    if not probes:
        raise ValueError("No probes; generate more games")
    model.eval()
    logits = model(*_stack_obs([p.obs for p in probes], torch.device("cpu")))[0]
    results = {}
    for kind in kinds:
        pairs = [(row, p) for row, p in zip(logits, probes, strict=True) if p.kind == kind]
        if not pairs:
            raise ValueError(f"No {kind} examples; generate more games")
        results[kind] = {
            "total": len(pairs),
            "preferred_above_rejected": sum(int(r[p.preferred] > r[p.rejected]) for r, p in pairs),
            "greedy_rejected": sum(int(r.argmax() == p.rejected) for r, p in pairs),
            "greedy_preferred": sum(int(r.argmax() == p.preferred) for r, p in pairs),
        }
    return results


def fit(
    model: FabPolicyValueNet,
    probes: list[Probe],
    steps: int,
    kinds: tuple[str, ...] = KINDS,
    *,
    imitation: float = 0.0,
) -> None:
    """Adapt the action scorer only. Anchor the full legal distribution to the mirror."""
    if not probes:
        raise ValueError("No probes; generate more games")
    model.eval()
    batch = _stack_obs([p.obs for p in probes], torch.device("cpu"))
    with torch.no_grad():
        reference = model(*batch)[0].softmax(-1)
    optimizer = torch.optim.AdamW(model.action_scorer.parameters(), lr=1e-4)
    for _ in range(steps):
        model.zero_grad(set_to_none=True)
        logits = model(*batch)[0]
        kl = F.kl_div(logits.log_softmax(-1), reference, reduction="batchmean")
        loss = preference_loss(logits, probes, kinds, imitation=imitation) + 0.2 * kl
        loss.backward(inputs=list(model.action_scorer.parameters()))
        torch.nn.utils.clip_grad_norm_(
            model.action_scorer.parameters(), 0.5, error_if_nonfinite=True
        )
        optimizer.step()
