import uuid

import pytest

from fab_ai.env.backend import DEFAULT_SERVER_BIN, SubprocessFabBackend
from fab_ai.train.kifu import KifuRecord
from fab_ai.ui.match import MatchEngine


def test_authoritative_match_restart_and_verification():
    game = str(uuid.uuid4())
    with SubprocessFabBackend() as process:
        engine = MatchEngine(process, DEFAULT_SERVER_BIN)
        state = engine.apply(game)
        assert not state["board"]["zones"]["opp_hand"]["cards"]
        actor = state["actor"]
        record = state["record"]
        for bad in [(1 - actor, 0, 0), (actor, 1, 0), (actor, 0, -1), (actor, 0, True)]:
            with pytest.raises(ValueError):
                engine.apply(game, record, *bad)
        first = engine.apply(game, record, actor, 0, 0)
        with pytest.raises(ValueError):
            engine.apply(game, first["record"], actor, 0, 0)

    with SubprocessFabBackend() as process:
        engine = MatchEngine(process, DEFAULT_SERVER_BIN)
        assert first == engine.apply(game, record, actor, 0, 0)
        # A lost write leaves a speculative slot ahead of the committed record.
        assert first == engine.apply(game, record, actor, 0, 0)
        state = first
        while state["board"]:
            board = state["board"]
            assert not board["zones"]["opp_hand"]["cards"]
            action = next(
                (
                    a["idx"]
                    for a in board["actions"]
                    if a["kind"] in ("attack_weapon", "pitch_card", "defend_done", "arsenal_skip")
                ),
                0,
            )
            state = engine.apply(game, state["record"], state["actor"], state["revision"], action)
        final = KifuRecord.model_validate_json(state["record"])
        assert final.done and state["actor"] is None
        assert engine.verify(final).winner == state["winner"]
        with pytest.raises(ValueError, match="result mismatch"):
            engine.verify(final.model_copy(update={"result": "ongoing"}))
        final.replay.states[-1] = "0" * 64
        with pytest.raises(ValueError, match="state mismatch"):
            engine.verify(final)
