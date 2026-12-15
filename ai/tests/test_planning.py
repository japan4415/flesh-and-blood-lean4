"""Deterministic, synthetic rollout trees with no private game data."""

from dataclasses import replace
from types import SimpleNamespace

import pytest

from fab_ai.env.backend import StepResult
from fab_ai.train.planning import (
    Alternative,
    _compare,
    alternatives,
    collect,
    utility,
)


def state(*moves, turn=5, actor=0, life=10, damage=None, dominate=False):
    def area(*cards):
        return {"count": len(cards), "items": [{"oid": i, "card_id": c} for i, c in cards]}

    zones = {
        "self_hand": area((1, "A"), (2, "B"), (3, "A")),
        "self_arsenal": area(),
        "self_hero": area((5, "BDD_001")),
        "opp_hand": area(),
        "opp_arsenal": area(),
    }
    zones["opp_hand"]["count"] = 3
    view = {"zones": zones, "self_life": life, "opp_life": 10}
    if damage is not None:
        view["combat"] = {"step": "defend", "damage": damage, "dominate": dominate}
    return StepResult(
        slot=0,
        turn=turn,
        phase="action_phase",
        active_actor=actor,
        active_player=0,
        decisions=0,
        done=False,
        truncated=False,
        winner=None,
        result="ongoing",
        view=view,
        num_actions=len(moves),
        legal_actions=[
            {"idx": i, "kind": kind, "obj1": oid} for i, (kind, oid) in enumerate(moves)
        ],
    )


class Tree:
    def __init__(self, *steps):
        self.steps = iter(steps)
        self.saved = []

    def clone_slot(self, src, dst):
        self.saved.append((src, dst))

    def step(self, slot, action):
        expected, result = next(self.steps)
        assert action == expected
        return result


agent = SimpleNamespace(
    encoder=SimpleNamespace(
        encode=lambda s: s,
        catalog=SimpleNamespace(
            spec_of=lambda cid: SimpleNamespace(subtypes=["attack"] if cid in ("A", "B") else [])
        ),
    ),
    select_action=lambda s: 0,
)
pass_move = ("pass", None)
done = ("defend_done", None)


@pytest.mark.parametrize("kind", ["arsenal", "resources"])
def test_distinct_cards_only(kind):
    name = "arsenal_put" if kind == "arsenal" else "pitch_card"
    root = state((name, 1), (name, 2), (name, 3))
    assert alternatives(agent, root, 0) == [Alternative(kind, 1)]


def test_guard_against_lethal_and_reserve_hand_for_next_turn():
    root = state(done, ("defend_card", 1), ("defend_card", 8), actor=1, damage=9)
    assert alternatives(agent, root, 0) == [Alternative("retain", 1)]
    root.view["combat"]["damage"] = 10
    assert alternatives(agent, root, 0) == [Alternative("lethal", 1), Alternative("lethal", 2)]
    root.view["combat"]["damage"] = None
    assert not alternatives(agent, root, 0)


def test_dominate_requires_same_paid_attack_and_actual_keyword_change():
    root = state(("play_card", 1), ("activate_ability", 5), ("play_card", 2))
    alt = Alternative("dominate", 1, 1)
    assert alternatives(agent, root, 0) == [alt, Alternative("order", 2)]
    defend = state(done, actor=1, damage=4)
    path = [(root, 0), (defend, 0)]
    end = state(pass_move, turn=8, actor=1)
    for buff in [True, False]:
        env = Tree(
            (1, state(("pitch_card", 1), ("pitch_card", 2))),
            (1, state(pass_move, ("play_card", 1))),
            (1, state(done, actor=1, damage=4, dominate=buff)),
            (0, state(pass_move, turn=8, actor=1, life=6)),
        )
        result = _compare(env, agent, path, end, 101, alt)
        assert env.saved == [(101, 1)]
        if buff:
            assert result.preferred == 1 and result.rejected == 0
        else:
            assert result is None
    failed = Tree((1, replace(root, rolled_back=True)))
    assert _compare(failed, agent, path, end, 101, alt) is None
    order = Alternative("order", 2)
    env = Tree((2, defend), (0, state(pass_move, turn=8, actor=1, life=11)))
    assert _compare(env, agent, path, end, 101, order).preferred == 0


def test_resource_choice_can_reverse_after_opponent_reply_and_next_attack():
    root = state(("pitch_card", 1), ("pitch_card", 2))
    end = state(pass_move, turn=8)
    env = Tree(
        (1, state(pass_move, turn=6, life=12)),
        (0, state(pass_move, turn=7, life=8)),
        (0, state(pass_move, turn=8, life=6)),
    )
    result = _compare(env, agent, [(root, 0)], end, 102, Alternative("resources", 1))
    assert result.preferred == 0
    assert utility(end, 1) == -utility(end, 0)
    end.view["zones"]["self_arsenal"]["count"] = 1
    assert utility(end, 0) > 0
    assert utility(replace(end, truncated=True), 0) is None


def test_terminal_loss_outweighs_stock_and_unfinished_branches_are_discarded():
    root = state(done, ("defend_card", 1), actor=1, damage=12)
    end = replace(root, done=True, winner=0)
    alt = Alternative("lethal", 1)
    env = Tree((1, state(pass_move, turn=7, actor=1, life=1)))
    assert _compare(env, agent, [(root, 0)], end, 101, alt).preferred == 1
    assert _compare(Tree((1, end)), agent, [(root, 0)], end, 101, alt) is None
    assert (
        _compare(Tree((1, replace(end, truncated=True))), agent, [(root, 0)], end, 101, alt) is None
    )


def test_release_saved_slots_on_failure():
    env = Tree()
    env.reset = lambda *args: state(("arsenal_put", 1), ("arsenal_put", 2))
    dropped = []
    env.drop_slot = dropped.append
    with pytest.raises(StopIteration):
        collect(env, agent, 123)
    assert dropped == [100]


def test_planning_loss_can_rank_the_teacher_above_other_legal_moves():
    import torch

    from fab_ai.train.endgame import Probe, preference_loss

    logits = torch.tensor([[0.0, 0.0, 2.0, -1e9]], requires_grad=True)
    probes = [Probe("order", None, 0, 1)]
    preference_loss(logits, probes, ("order",), imitation=0.25).backward()
    assert logits.grad[0, 0] < 0 < logits.grad[0, 2]
    assert logits.grad[0, 3] == 0
