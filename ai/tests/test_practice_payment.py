"""Lean payment filter tests with synthetic action trees."""

from dataclasses import replace
from types import SimpleNamespace

import numpy as np
import pytest
import torch

from fab_ai.agents.neural import NeuralAgent
from fab_ai.env.backend import StepResult
from fab_ai.ui import payment


def position(*kinds, slot=1, actor=1, rollback=False):
    return StepResult(
        slot=slot,
        turn=13,
        phase="action_phase",
        active_actor=actor,
        active_player=0,
        done=False,
        truncated=False,
        result="ongoing",
        winner=None,
        decisions=104,
        num_actions=len(kinds),
        rolled_back=rollback,
        legal_actions=[{"kind": k, "idx": i} for i, k in enumerate(kinds)],
        oracle={"private": True},
        events=[{"hidden": True}],
    )


class Tree:
    def __init__(self, root, *steps):
        self.live = root.slot
        self.slots = {root.slot: root}
        self.steps = list(steps)

    def clone_slot(self, src, dst):
        assert dst >= 4 and dst != self.live
        self.slots[dst] = self.slots[src]

    def step(self, slot, index, *, include_view, include_oracle):
        assert slot != self.live and not include_view and not include_oracle
        expected, action, after = self.steps.pop(0)
        assert self.slots[slot] is expected and action == index
        self.slots[slot] = after
        return replace(after, slot=slot)

    def drop_slot(self, slot):
        assert slot != self.live
        del self.slots[slot]


def choose(state, *steps, greedy=True):
    def encode(visible):
        assert visible.oracle is None and not visible.events
        return SimpleNamespace(action_mask=np.ones(state.num_actions, dtype=bool))

    backend = Tree(state, *steps)
    agent = NeuralAgent(torch.nn.Identity(), SimpleNamespace(encode=encode), greedy=greedy)

    # Make both greedy and sampled inference deterministically prefer the lowest unmasked index.
    def predict(obs):
        scores = -torch.arange(state.num_actions, dtype=torch.float32) * 1000
        return scores.masked_fill(~torch.from_numpy(obs.action_mask), -1e9)[None], torch.zeros(1)

    agent._predict = predict
    result = payment.practice_action(backend, agent, state)
    assert backend.slots == {state.slot: state} and not backend.steps
    assert state.oracle and state.events
    return result


rollback = position("pass", rollback=True)
paid = position("pass")


@pytest.mark.parametrize("greedy", [True, False])
@pytest.mark.parametrize("slot", [1, 2])
def test_decline_unaffordable_surcharge_but_keep_base_payment(greedy, slot):
    state = position("pick_may", "pick_may", slot=slot)
    state.legal_actions[0]["flag_param"] = True
    state.legal_actions[1]["flag_param"] = False
    pitches = position("pitch_card", "pitch_card")
    assert (
        choose(
            state,
            (state, 0, pitches),
            (pitches, 0, rollback),
            (pitches, 1, rollback),
            (state, 1, pitches),
            (pitches, 0, paid),
            greedy=greedy,
        )
        == 1
    )


def test_after_hero_activation_skip_unpayable_attack_and_keep_original_indices():
    state = position("play_card", "attack_weapon", "pass")
    assert choose(state, (state, 0, rollback), (state, 1, rollback)) == 2


def test_announcement_survives_if_one_payment_order_works():
    state = position("play_card", "pass")
    optional = position("pick_may", "pick_may")
    pitches = position("pitch_card", "pitch_card")
    more = position("pitch_card")
    assert (
        choose(
            state,
            (state, 0, optional),
            (optional, 0, rollback),
            (optional, 1, pitches),
            (pitches, 0, more),
            (more, 0, rollback),
            (pitches, 1, paid),
        )
        == 0
    )
    assert choose(pitches, (pitches, 0, more), (more, 0, rollback), (pitches, 1, paid)) == 1


def test_stop_before_other_actors_or_unrelated_decisions():
    state = position("activate_ability", "pass")
    for after in (
        position("pitch_card", actor=0),
        position("defend_done"),
        replace(position("pitch_card"), turn=14),
        replace(paid, done=True),
    ):
        assert choose(state, (state, 0, after)) == 0
    assert choose(position("pass", "play_card")) == 0


def test_budget_exhaustion_is_not_a_proven_failure(monkeypatch):
    monkeypatch.setattr(payment, "_MAX_STEPS", 2)
    state = position("play_card", "pass")
    pitches = position("pitch_card", "pitch_card")
    assert choose(state, (state, 0, pitches), (pitches, 0, rollback)) == 0


def test_forced_rollback_is_left_to_lean():
    state = position("pitch_card", "pitch_card")
    assert choose(state, (state, 0, rollback), (state, 1, rollback)) == 0


def test_base_cost_is_tried_before_expensive_optional_branch():
    state = position("play_card", "pass")
    optional = position("pick_may", "pick_may")
    optional.legal_actions[0]["flag_param"] = True
    optional.legal_actions[1]["flag_param"] = False
    assert choose(state, (state, 0, optional), (optional, 1, paid)) == 0


def test_scratch_slot_is_released_on_bridge_failure():
    state = position("activate_ability", "pass")
    backend = Tree(state)

    def fail(*args, **kwargs):
        raise RuntimeError("bridge failure")

    backend.step = fail
    agent = SimpleNamespace(
        encoder=SimpleNamespace(encode=lambda s: s), act_encoded=lambda obs: (0, 0, 0)
    )
    with pytest.raises(RuntimeError, match="bridge failure"):
        payment.practice_action(backend, agent, state)
    assert backend.slots == {state.slot: state}
