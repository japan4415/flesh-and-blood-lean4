"""Round trip a synthetic model through the offline publisher and inference service."""

import hashlib
import io
import json
import threading
from unittest.mock import Mock

import httpx
import pytest
import torch

from fab_ai.env.backend import DEFAULT_SERVER_BIN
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
            assert api.post(
                "/api/new_game", json={"deck_path": "decks/silver_age/sample.json"}
            ).status_code == 400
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
