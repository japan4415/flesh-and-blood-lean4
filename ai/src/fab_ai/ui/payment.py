"""Check Kodachi AI payments on private Lean slots under the session lock."""

from dataclasses import replace

from fab_ai.agents.neural import NeuralAgent
from fab_ai.env.backend import StepResult, SubprocessFabBackend

# Live inspector, practice, replay and match slots occupy 0..3.
_SCRATCH = 4
_MAX_STEPS = 24
_ANNOUNCE = {"play_card", "attack_weapon", "activate_ability"}
_CHECK = _ANNOUNCE | {"pitch_card", "pick_may", "pick_variable_resources"}


def practice_action(backend: SubprocessFabBackend, agent: NeuralAgent, state: StepResult) -> int:
    """Retry a masked policy only when every explored payment path rolls back."""
    if state.num_actions <= 1:
        return 0
    obs = agent.encoder.encode(replace(state, oracle=None, events=[]))
    remaining = _MAX_STEPS
    slots: set[int] = set()

    def fails(before: StepResult, index: int, depth: int = 0) -> bool:
        nonlocal remaining
        if not remaining:
            return False  # Unknown, not evidence of failure.
        remaining -= 1
        slot = max(_SCRATCH, state.slot + 1) + depth
        backend.clone_slot(before.slot, slot)
        slots.add(slot)
        after = backend.step(slot, index, include_view=False, include_oracle=False)
        if after.rolled_back:
            return True
        if after.done or after.active_actor != state.active_actor or after.turn != state.turn:
            return False
        kinds = {a["kind"] for a in after.legal_actions}
        # An announcement can ask for an optional surcharge before any pitches.
        choices = after.legal_actions
        if before.legal_actions[index]["kind"] in _ANNOUNCE and kinds == {"pick_may"}:
            # Establish feasibility with the base cost first. The actual choice
            # of surcharge is checked separately when the live game asks for it.
            choices = sorted(choices, key=lambda a: bool(a.get("flag_param")))
        elif kinds != {"pitch_card"}:
            return False
        return all(fails(after, a["idx"], depth + 1) for a in choices)

    try:
        first, _, _ = agent.act_encoded(obs)
        choice = first
        while state.legal_actions[choice]["kind"] in _CHECK and fails(state, choice):
            obs.action_mask[choice] = False
            if not obs.action_mask.any():
                # No alternative in this frame. Let Lean unwind the announcement.
                return first
            choice, _, _ = agent.act_encoded(obs)
        return choice
    finally:
        for slot in slots:
            backend.drop_slot(slot)
