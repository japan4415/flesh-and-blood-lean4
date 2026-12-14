"""Round trip a synthetic model through the offline publisher and inference service."""

import hashlib
import io
import json
import threading
from unittest.mock import Mock

import httpx
import pytest
import torch

from fab_ai.decks.fabrary import load_deck_file
from fab_ai.env.backend import DEFAULT_SERVER_BIN
from fab_ai.env.replay import deck_digest
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.model.release import (
    Release,
    Storage,
    engine_revision,
    load_release,
    publish,
    verified_checkpoint,
)
from fab_ai.ui.inspector import DEFAULT_CATALOG_PATH, DEFAULT_DECK_PATH, ensure_catalog
from fab_ai.ui.server import create_server


@pytest.fixture
def artifact(monkeypatch):
    catalog = ensure_catalog(DEFAULT_SERVER_BIN, DEFAULT_CATALOG_PATH)
    config = ModelConfig(vocab_size=catalog.vocab_size, d_model=32, n_layers=1)
    model = FabPolicyValueNet(config, catalog.feature_matrix)
    storage = Storage(account="0" * 32, bucket="dummy", access_key="test", secret_key="test")
    client = Mock()
    monkeypatch.setattr(Storage, "client", lambda self: client)
    checkpoint = {
        "model_config": config.to_dict(),
        "model_state_dict": model.state_dict(),
        "optimizer_state_dict": {"private": True},
    }
    release = publish(storage, checkpoint, "test1", engine_revision())
    args = client.put_object.call_args.kwargs
    assert args["Key"] == release.key and args["IfNoneMatch"] == "*"
    client.get_object.return_value = {"Body": io.BytesIO(args["Body"])}
    return storage, release, client


def test_serving(artifact, monkeypatch, tmp_path):
    storage, release, client = artifact
    monkeypatch.setenv("FAB_SERVING", "1")
    monkeypatch.setenv("FAB_MODEL_READER", storage.model_dump_json())
    monkeypatch.setenv("FAB_MODEL_RELEASE", release.model_dump_json())
    deck = json.loads(DEFAULT_DECK_PATH.read_text())
    deck.update(deck_id="runtime", source_url="https://private.invalid")
    monkeypatch.setenv("FAB_SERVING_DECK", json.dumps(deck))
    server = create_server(port=0)
    client.get_object.assert_called_once_with(Bucket=storage.bucket, Key=release.key)
    server.session.kifu_dir = tmp_path
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        with httpx.Client(base_url=f"http://127.0.0.1:{server.server_port}") as api:
            cfg = api.get("/api/config").json()
            assert not cfg["can_train"] and cfg["current"]["advisor"] == "active"
            assert cfg["current"]["deck_path"] == "decks/silver_age/runtime.json"
            assert len(cfg["decks"]) == 1 and "private.invalid" not in json.dumps(cfg)
            assert (
                api.post(
                    "/api/new_game", json={"deck_path": "decks/silver_age/sample.json"}
                ).status_code
                == 400
            )
            state = api.get("/api/state")
            assert state.json()["frame"]["evaluation"]["has_neural"]
            assert ".pt" not in state.text and release.sha256 not in state.text
            assert api.post("/api/step_ai", json={"use_advisor": True}).is_success
            assert api.post("/api/kifu/train", json={}).status_code == 404
            assert api.get("/api/checkpoint/raw/test.pt").status_code == 404
            assert api.post("/api/checkpoint/import", json={}).status_code == 404
            for key in ("seat0", "seat1", "advisor", "deck_path"):
                assert api.post("/api/new_game", json={key: "other.pt"}).status_code == 400
            assert api.post("/api/settings", json={"advisor": "cycle:other.pt"}).status_code == 400
            assert api.get("/api/config").json() == cfg
            with pytest.raises(PermissionError):
                server.session.train_from_saved_kifus()
            saved = api.post("/api/kifu/save", json={}).json()
            assert "path" not in saved["saved"] and "path" not in saved["kifus"][0]
            record_id = saved["saved"]["kifu_id"]
            assert api.post("/api/kifu/load", json={"kifu_id": record_id}).is_success
    finally:
        server.shutdown()
        server.server_close()
        server.session.close()


@pytest.mark.parametrize("deck_id", [None, "../invalid", ""])
def test_missing_or_invalid_serving_deck(artifact, monkeypatch, deck_id):
    storage, release, client = artifact
    monkeypatch.setenv("FAB_SERVING", "1")
    monkeypatch.setenv("FAB_MODEL_READER", storage.model_dump_json())
    monkeypatch.setenv("FAB_MODEL_RELEASE", release.model_dump_json())
    monkeypatch.delenv("FAB_SERVING_DECK", raising=False)
    if deck_id is not None:
        deck = json.loads(DEFAULT_DECK_PATH.read_text())
        deck["deck_id"] = deck_id
        monkeypatch.setenv("FAB_SERVING_DECK", json.dumps(deck))
    with pytest.raises(RuntimeError, match="approved model or deck"):
        create_server(port=0)
    client.get_object.assert_not_called()


def test_invalid_metadata(artifact, monkeypatch):
    storage, release, client = artifact
    with pytest.raises(ValueError):
        Release.model_validate({**release.model_dump(), "schema_version": "untrusted"})
    with pytest.raises(ValueError, match="engine"):
        load_release(storage, release.model_copy(update={"engine": "0" * 40}))
    client.get_object.assert_not_called()
    with pytest.raises(ValueError, match="artifact"):
        load_release(storage, release.model_copy(update={"version": "test2"}))
    client.get_object.return_value = {"Body": io.BytesIO(b"modified")}
    monkeypatch.setattr(torch, "load", lambda *a, **kw: pytest.fail("unverified load"))
    with pytest.raises(ValueError, match="digest"):
        load_release(storage, release)


def test_no_fallback(monkeypatch):
    monkeypatch.setenv("FAB_SERVING", "1")
    monkeypatch.delenv("FAB_MODEL_READER", raising=False)
    with pytest.raises(RuntimeError, match="approved model"):
        create_server(port=0)


def test_verify_training_source_before_load(monkeypatch):
    buffer = io.BytesIO()
    torch.save({"dummy": 1}, buffer)
    data = buffer.getvalue()
    approved = hashlib.sha256(data).hexdigest()
    assert verified_checkpoint(data, approved) == {"dummy": 1}
    monkeypatch.setattr(torch, "load", lambda *a, **kw: pytest.fail("unverified input"))
    with pytest.raises(ValueError, match="checkpoint digest"):
        verified_checkpoint(data + b"changed", approved)


def test_temporary_credentials(monkeypatch):
    boto3 = pytest.importorskip("boto3")
    client = Mock()
    monkeypatch.setattr(boto3, "client", client)
    storage = Storage(
        account="0" * 32,
        bucket="dummy",
        access_key="test",
        secret_key="test",
        session_token="temporary-token",
    )
    storage.client()
    assert client.call_args.kwargs["aws_session_token"] == "temporary-token"
    assert "temporary-token" not in storage.model_dump_json()


def test_engine_revision_tracks_the_executable(tmp_path, monkeypatch):
    binary = tmp_path / "fab-env-server"
    monkeypatch.setattr("fab_ai.model.release.DEFAULT_SERVER_BIN", binary)
    with pytest.raises(FileNotFoundError):
        engine_revision()
    binary.write_bytes(b"first")
    first = engine_revision()
    assert first == hashlib.sha256(b"first").hexdigest()[:40]
    binary.write_bytes(b"second")
    assert engine_revision() != first


@pytest.fixture
def revalidator(monkeypatch):
    from pathlib import Path

    monkeypatch.syspath_prepend(str(Path(__file__).resolve().parents[1] / "scripts"))
    import revalidate_release

    return revalidate_release


def test_compatibility_preserves_source_and_weights(artifact, revalidator, monkeypatch):
    storage, source, client = artifact
    raw = client.put_object.call_args.kwargs["Body"]
    original = verified_checkpoint(raw, source.sha256)
    client.reset_mock()
    target = "a" * 40
    monkeypatch.setattr(revalidator, "engine_revision", lambda: target)
    result, data = revalidator.prepare(storage, source, "new", target)
    client.put_object.assert_not_called()
    assert result.engine == target and result.version == "new"
    restored = verified_checkpoint(data, result.sha256)
    assert restored["source_release"] == source.model_dump()
    assert restored["model_config"] == original["model_config"]
    assert "optimizer_state_dict" not in restored
    for key, value in original["model_state_dict"].items():
        assert torch.equal(value, restored["model_state_dict"][key])
    with pytest.raises(ValueError, match="Incompatible engine"):
        load_release(storage, result)


def test_compatibility_rejects_untrusted_source(artifact, revalidator, monkeypatch):
    storage, source, client = artifact
    target = "b" * 40
    monkeypatch.setattr(revalidator, "engine_revision", lambda: target)
    for version, engine in [(source.version, target), ("new", source.engine), ("new", "0" * 40)]:
        with pytest.raises(ValueError, match="new version"):
            revalidator.prepare(storage, source, version, engine)
    client.get_object.assert_not_called()
    with pytest.raises(ValueError, match="manifest"):
        revalidator.prepare(storage, source.model_copy(update={"version": "other"}), "new", target)
    client.get_object.return_value = {"Body": io.BytesIO(b"tampered")}
    monkeypatch.setattr(torch, "load", lambda *a, **kw: pytest.fail("unverified load"))
    with pytest.raises(ValueError, match="digest"):
        revalidator.prepare(storage, source, "new", target)


def test_compatibility_publication_requires_reviewed_digest(
    artifact, revalidator, monkeypatch, capsys
):
    storage, source, client = artifact
    data = client.put_object.call_args.kwargs["Body"]
    result = source.model_copy(update={"version": "new", "engine": "c" * 40})
    client.reset_mock()
    monkeypatch.setattr(revalidator, "prepare", lambda *args: (result, data))
    monkeypatch.setenv("FAB_MODEL_READER", storage.model_dump_json())
    monkeypatch.setenv("FAB_MODEL_RELEASE", source.model_dump_json())
    monkeypatch.delenv("FAB_MODEL_WRITER", raising=False)
    argv = ["script", "--version", "new", "--target-engine", result.engine]
    monkeypatch.setattr("sys.argv", argv)
    revalidator.main()
    assert capsys.readouterr().out.strip() == result.sha256
    readback = Mock()
    monkeypatch.setattr(revalidator, "load_release", readback)
    argv.extend(["--publish-sha256", "0" * 64])
    with pytest.raises(ValueError, match="digest"):
        revalidator.main()
    argv[-1] = result.sha256
    other = storage.model_copy(update={"bucket": "other"})
    monkeypatch.setenv("FAB_MODEL_WRITER", other.model_dump_json())
    with pytest.raises(ValueError, match="Destination"):
        revalidator.main()
    client.put_object.assert_not_called()
    monkeypatch.setenv("FAB_MODEL_WRITER", storage.model_dump_json())
    revalidator.main()
    client.put_object.assert_called_once_with(
        Bucket=storage.bucket, Key=result.key, Body=data, IfNoneMatch="*"
    )
    readback.assert_called_once_with(Storage.model_validate_json(storage.model_dump_json()), result)
    assert Release.model_validate_json(capsys.readouterr().out) == result


@pytest.mark.parametrize(("sample", "custom"), [(False, False), (True, False), (False, True)])
def test_kodachi_practice_game(artifact, monkeypatch, sample, custom):
    """Run a neural match to completion and verify the stored trace against Lean."""
    import uuid

    from fab_ai.train.kifu import KifuRecord, extract_kifu_samples

    storage, release, _ = artifact
    monkeypatch.setenv("FAB_SERVING", "1")
    monkeypatch.setenv("FAB_MODEL_READER", storage.model_dump_json())
    monkeypatch.setenv("FAB_MODEL_RELEASE", release.model_dump_json())
    bravo = load_deck_file(DEFAULT_DECK_PATH)
    bravo.deck_id = "runtime"
    bravo.pool.reverse()
    monkeypatch.setenv("FAB_SERVING_DECK", bravo.model_dump_json())
    with create_server(port=0) as server:
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            game = str(uuid.uuid4())
            with httpx.Client(base_url=f"http://127.0.0.1:{server.server_port}") as api:

                def send(op, **kwargs):
                    return api.post(
                        "/internal/practice", json={"op": op, "game": game, **kwargs},
                        timeout=45 if op == "branch" else 5,
                    )

                assert send("state").status_code == 410
                assert send("start", model="unknown").status_code == 409
                assert send("start", opponent="invalid").status_code == 409
                options = {"opponent": "sample"} if sample else {}
                if custom:
                    assert send("start", pool="WTR_114" + " WTR_176_R" * 40).status_code == 409
                    options["pool"] = dorinthea_pool()
                state = send("start", **options).json()
                assert server.practice.agent.greedy is not sample
                assert send("start", **({} if sample else {"opponent": "sample"})).status_code == 409
                assert send("state", opponent="sample").status_code == 409
                assert send("state", game=str(uuid.uuid4())).status_code == 409
                first = True
                for _ in range(2001):
                    if state.get("thinking"):
                        state = send("state").json()
                        continue
                    board = state["board"]
                    if board["combat"] and board["combat"]["attack_power"] is not None:
                        attack = next(r for r in board["duelDetails"] if r.startswith("b\tattack\t"))
                        assert int(attack.split("\t")[-1]) == board["combat"]["attack_power"]
                    assert 0 < len(board["duelLog"]) <= 48
                    for row in board["duelLog"]:
                        if row.split("\t")[4] == "draw":
                            assert row.split("\t")[5] == "-"
                    for zone in ("opp_hand", "opp_arsenal", "opp_deck", "self_deck"):
                        assert board["zones"][zone]["cards"] == []
                    if "record" in state:
                        break
                    revision = state["revision"]
                    if first:
                        assert send("move", revision=revision, action=-1).status_code == 409
                        assert send("move", revision=revision, action=True).status_code == 409
                    state = send("move", revision=revision, action=0).json()
                    if first:
                        assert send("move", revision=revision, action=0).status_code == 409
                        assert send("state").json()["revision"] >= state["revision"]
                        first = False
                assert not first
                record = KifuRecord.model_validate_json(state["record"])
                assert record.seat1 == ("active-sampled" if sample else "active")
                assert record.done and record.kifu_id == game and record.replay
                assert send("state").json() == state
                steps = list(
                    record.walk(
                        server.session._backend, 2, 100, record.replay.identity, oracle=False
                    )
                )
                assert record.deck1_path == "decks/silver_age/runtime.json"
                assert record.replay.identity.decks[1] == deck_digest(bravo)
                if not custom:
                    assert record.replay.identity.decks[0] == deck_digest(bravo)
                assert record.usage == "private_review"
                for blocked in (
                    record.model_copy(update={"kifu_id": "renamed"}),
                    record.model_copy(update={"usage": "local"}),
                ):
                    with pytest.raises(ValueError, match="Private practice"):
                        extract_kifu_samples([blocked], server.session.catalog)
                human = [(st, idx) for st, idx in steps if st.active_actor == 0 and not st.done]
                assert human
                for frame, (st, idx) in zip(state["frames"], human, strict=True):
                    assert frame["action"] == idx
                    assert frame["board"]["actions"] == st.legal_actions
                    assert frame["board"]["zones"]["opp_hand"]["cards"] == []
                    assert len(frame["review"]["policy"]) == st.num_actions
                    assert sum(frame["review"]["policy"]) == pytest.approx(1)
                assert state["board"]["result"] == steps[-1][0].result
                assert state["board"]["winner"] == steps[-1][0].winner
                assert steps[-1][0].done and len(steps) == record.decisions + 1
                available = [i for i, (st, _) in enumerate(human) if st.num_actions > 1]
                assert available
                i = available[len(available) // 2]
                st, played = human[i]
                branch = {
                    "record": state["record"], "frame": i, "choices": st.legal_actions,
                    "played": played, "action": (played + 1) % st.num_actions,
                }
                if custom:
                    assert state["pool"] == options["pool"]
                    assert not state["specialized"]
                    assert record.replay.identity.decks[0] != record.replay.identity.decks[1]
                    assert send("branch", **branch).status_code == 409
                    branch["pool"] = state["pool"]
                trial = send("branch", **branch)
                assert trial.status_code == 200
                assert set(trial.json()) == {"board"}
                trial_board = trial.json()["board"]
                for zone in ("opp_hand", "opp_arsenal", "opp_deck", "self_deck"):
                    assert trial_board["zones"][zone]["cards"] == []
                for change in ({"action": played}, {"action": True}, {"frame": len(human)},
                               {"choices": []}, {"game": str(uuid.uuid4())}, {"action": -1}):
                    assert send("branch", **(branch | change)).status_code == 409
                record.replay.states[0] = "0" * 64
                assert send("branch", **(branch | {"record": record.model_dump_json()})).status_code == 409
                assert send("state").json() == state
        finally:
            server.shutdown()
            server.session.close()


def dorinthea_pool():
    cards = [f'WTR_{i}_{"RYB"[(i-176)%3]}' for i in range(176, 196)]
    return " ".join(["WTR_114", "WTR_115", *cards, *cards])


@pytest.mark.parametrize("changed", [False, True])
def test_specialist_loaded_only_after_hero_validation(artifact, monkeypatch, changed):
    import uuid

    storage, mirror, client = artifact
    data = client.put_object.call_args.kwargs["Body"]
    checkpoint = verified_checkpoint(data, mirror.sha256)
    checkpoint["opponent_hero"] = "WTR_114"
    bravo = load_deck_file(DEFAULT_DECK_PATH)
    checkpoint["bravo_digest"] = deck_digest(bravo)
    if changed:
        bravo.default_loadout.deck.reverse()
    specialist = publish(storage, checkpoint, "dor", mirror.engine)
    blobs = {mirror.key: data, specialist.key: client.put_object.call_args.kwargs["Body"]}
    client.get_object.side_effect = lambda Bucket, Key: {"Body": io.BytesIO(blobs[Key])}
    monkeypatch.setenv("FAB_SERVING", "1")
    monkeypatch.setenv("FAB_MODEL_READER", storage.model_dump_json())
    monkeypatch.setenv("FAB_MODEL_RELEASE", json.dumps({
        **mirror.model_dump(), "matchups": {"WTR_114": specialist.model_dump()},
    }))
    monkeypatch.setenv("FAB_SERVING_DECK", bravo.model_dump_json())
    with create_server(port=0) as server:
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with httpx.Client(base_url=f"http://127.0.0.1:{server.server_port}", timeout=30) as api:
                start = {"op": "start", "game": str(uuid.uuid4())}
                path = "/internal/practice"
                assert api.post(path, json=start | {"pool": "WTR_114"}).status_code == 409
                assert client.get_object.call_count == 1
                res = api.post(path, json=start | {"pool": dorinthea_pool()})
                if changed:
                    assert res.status_code == 503
                    assert server.practice is None
                    return
                assert res.json()["specialized"]
                assert client.get_object.call_args.kwargs["Key"] == specialist.key
                assert api.post(path, json=start).status_code == 409
        finally:
            server.shutdown()
            server.session.close()
