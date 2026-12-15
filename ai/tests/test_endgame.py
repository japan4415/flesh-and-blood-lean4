"""Synthetic decision trees, unrelated to private games or production decks."""

from dataclasses import replace
from types import SimpleNamespace

import pytest
import torch

from fab_ai.env.backend import StepResult
from fab_ai.train.endgame import Probe, payment_probes, preference_loss, probe


def position(*kinds, damage=None, actor=1, slot=0):
    view = {
        "self_life": 1,
        "zones": {
            "self_hand": {"count": 2},
            "self_hero": {"items": [{"oid": 12, "card_id": "BDD_001"}]},
        },
    }
    if damage is not None:
        view["combat"] = {"step": "defend", "damage": damage}
    return StepResult(
        slot=slot,
        turn=14,
        active_actor=actor,
        active_player=1,
        phase="action_phase",
        decisions=0,
        done=False,
        truncated=False,
        result="ongoing",
        winner=None,
        view=view,
        num_actions=len(kinds),
        legal_actions=[{"idx": i, "kind": k, "obj1": 12} for i, k in enumerate(kinds)],
    )


class Branches:
    def __init__(self, *results):
        self.results = iter(results)
        self.clones = []

    def clone_slot(self, src, dst):
        assert dst > src
        self.clones.append((src, dst))

    def step(self, slot, action):
        assert slot > 0
        expected, result = next(self.results)
        assert action == expected
        return replace(result, slot=slot)


agent = SimpleNamespace(select_action=lambda s: 0, encoder=SimpleNamespace(encode=lambda s: s))


def test_bravo_pitches_then_passes_when_weapon_would_reach_defense():
    state = position("activate_ability", "attack_weapon", "pass")
    env = Branches(
        (0, position("pitch_card")),
        (0, position("pass")),
        (1, position("pitch_card")),
        (0, position("defend_done", actor=0)),
    )
    assert probe(env, agent, state) == Probe("attack", state, 1, 0)
    assert env.clones == [(0, 1), (0, 1)]


def test_keep_productive_activation_and_ignore_unpayable_weapon():
    state = position("activate_ability", "attack_weapon", "pass")
    assert probe(Branches((0, position("play_card", "pass"))), agent, state) is None
    rollback = replace(position("pass"), rolled_back=True)
    assert probe(Branches((0, position("pass")), (1, rollback)), agent, state) is None


def test_avoid_lethal_only_when_blocks_can_change_survival():
    state = position("defend_done", "defend_card", damage=5, actor=0)
    second = position("defend_done", "defend_card", damage=2, actor=0)
    env = Branches((1, second), (1, position("defend_done", damage=0, actor=0)))
    assert probe(env, agent, state) == Probe("defense", state, 1, 0)
    assert env.clones == [(0, 1), (1, 2)]
    assert probe(Branches((1, position("defend_done", damage=1, actor=0))), agent, state) is None
    for damage in (None, 0):
        assert (
            probe(Branches(), agent, position("defend_done", "defend_card", damage=damage, actor=0))
            is None
        )


def test_preference_reward_balances_categories_and_leaves_other_moves_unranked():
    attack = Probe("attack", None, 1, 0)
    defense = Probe("defense", None, 0, 1)
    payment = Probe("payment", None, 0, 1)
    logits = torch.zeros(4, 3, requires_grad=True)
    preference_loss(logits, [attack, attack, defense, payment]).backward()
    grad = logits.grad
    assert grad[0, 1] < 0 < grad[0, 0]
    assert grad[2, 0] < 0 < grad[2, 1]
    assert torch.allclose(grad[0] + grad[1], -grad[2])
    assert torch.equal(grad[2], grad[3])
    assert not grad[:, 2].any()
    with pytest.raises(ValueError, match="defense"):
        preference_loss(logits[:1], [attack])


def test_redundant_equipment_before_a_saving_block_is_not_rewarded():
    from fab_ai.encoding.state import ACTION_PARAM_DIM, ZERO_DEF_EQUIPMENT
    from fab_ai.train.endgame import useful

    obs = SimpleNamespace(action_params=torch.zeros(3, ACTION_PARAM_DIM))
    obs.action_params[1, ZERO_DEF_EQUIPMENT] = 1
    assert not useful(Probe("defense", obs, 1, 0))
    assert useful(Probe("defense", obs, 2, 0))


def test_require_every_payment_path_to_fail_before_preferring_pass():
    state = position("pass", "attack_weapon", "play_card")
    pitch = position("pitch_card", "pitch_card")
    failed = replace(state, rolled_back=True)
    success = position("defend_done", actor=0)
    env = Branches((1, pitch), (0, failed), (1, success))
    assert not payment_probes(env, agent, state)
    env = Branches((1, pitch), (0, failed), (1, failed), (2, failed))
    assert payment_probes(env, agent, state) == [
        Probe("payment", state, 0, 1),
        Probe("payment", state, 0, 2),
    ]
    assert env.clones == [(0, 1), (1, 2), (1, 2), (0, 1)]
