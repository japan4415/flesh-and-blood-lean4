import uuid

import pytest

from fab_ai.env.backend import DEFAULT_SERVER_BIN, SubprocessFabBackend
from fab_ai.train.kifu import KifuRecord
from fab_ai.ui.kodachi import _visible_card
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


def test_http_without_model_and_child_recovery(monkeypatch):
    from threading import Thread

    import httpx

    from fab_ai.ui.match_server import MatchServer

    for name in ("FAB_MODEL_RELEASE", "FAB_MODEL_READER", "FAB_SERVING_DECK"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("FAB_SERVING", "1")
    game = str(uuid.uuid4())
    with MatchServer(("127.0.0.1", 0)) as server:
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with httpx.Client(
                base_url=f"http://127.0.0.1:{server.server_port}",
                headers={"X-Match-Game": game},
                timeout=30,
            ) as client:
                path = "/internal/match"
                assert client.post("/internal/practice", json={}).status_code == 404
                assert client.post("/api/kifu/import", json={}).status_code == 404
                assert client.post(path, json={"game": "other"}).status_code == 409
                state = client.post(path, json={"game": game}).raise_for_status().json()
                move = {
                    "game": game,
                    "seat": state["actor"],
                    "record": state["record"],
                    "revision": 0,
                    "action": 0,
                }
                server.engine.backend.close()
                failure = client.post(path, json=move)
                assert failure.status_code == 503 and failure.json() == {"error": "unavailable"}
                restored = client.post(path, json=move).raise_for_status().json()
                assert restored["revision"] == 1
        finally:
            server.shutdown()
            thread.join()


def test_card_conditions_only_for_visible_cards():
    item = {"oid": 5, "card_id": "example", "tapped": True, "minus_d": 1}
    assert _visible_card({**item, "face_down": True}) == {"id": "5", "card": None}
    hidden = {**item, "face_down": True, "owner": 1}
    assert _visible_card(hidden, arsenal_owner=0) == {"id": "5", "card": None}
    assert _visible_card({**hidden, "card_id": None}, arsenal_owner=1) == {"id": "5", "card": None}
    assert _visible_card({**item, "face_down": False}) == {
        "id": "5",
        "card": "example",
        "tapped": True,
        "minusDefense": 1,
    }
