"""Exercise two synthetic model releases in one offline AI image."""

import io
import os
import subprocess
import sys
import time
import uuid
from unittest.mock import Mock, patch

import httpx

from fab_ai.env.backend import DEFAULT_SERVER_BIN
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.model.release import Storage, engine_revision, publish
from fab_ai.ui.inspector import DEFAULT_CATALOG_PATH, DEFAULT_DECK_PATH, ensure_catalog
from fab_ai.ui.kodachi import PracticeGame
from fab_ai.ui.server import create_server


def check_match():
    """Run the Worker-selected entrypoint without model configuration or external networking."""
    game = str(uuid.uuid4())
    env = {k: v for k, v in os.environ.items() if not k.startswith("FAB_")}
    process = subprocess.Popen([sys.executable, "-m", "fab_ai.ui.match_server"], env=env)
    try:
        with httpx.Client(
            base_url="http://127.0.0.1:8765", headers={"X-Match-Game": game},
            trust_env=False, timeout=30,
        ) as client:
            for _ in range(120):
                if process.poll() is not None:
                    raise RuntimeError("Match server exited")
                try:
                    start = client.post("/internal/match", json={"game": game})
                    break
                except httpx.ConnectError:
                    time.sleep(0.25)
            else:
                raise RuntimeError("Match server startup timed out")
            state = start.raise_for_status().json()
            step = client.post("/internal/match", json={
                "game": game, "record": state["record"], "seat": state["actor"],
                "revision": 0, "action": 0,
            })
            assert step.raise_for_status().json()["revision"] == 1
            print("Offline match step OK")
    finally:
        process.terminate()
        process.wait(timeout=10)


def main():
    check_match()
    catalog = ensure_catalog(DEFAULT_SERVER_BIN, DEFAULT_CATALOG_PATH)
    config = ModelConfig(vocab_size=catalog.vocab_size, d_model=32, n_layers=1)
    storage = Storage(
        account="0" * 32, bucket="dummy", access_key="test", secret_key="test"
    )
    objects = {}
    releases = []
    writer = Mock()
    with patch.object(Storage, "client", return_value=writer):
        for version in ("previous", "candidate"):
            net = FabPolicyValueNet(config, catalog.feature_matrix)
            checkpoint = {
                "model_config": config.to_dict(),
                "model_state_dict": net.state_dict(),
            }
            release = publish(storage, checkpoint, version, engine_revision())
            objects[release.key] = writer.put_object.call_args.kwargs["Body"]
            releases.append(release)

    # Only GetObject is available during startup. No network or persistent cache.
    for release in [*releases, releases[0]]:
        reader = Mock(spec=["get_object"])
        reader.get_object.return_value = {"Body": io.BytesIO(objects[release.key])}
        os.environ.update(
            FAB_MODEL_READER=storage.model_dump_json(),
            FAB_MODEL_RELEASE=release.model_dump_json(),
            FAB_SERVING_DECK=DEFAULT_DECK_PATH.read_text(),
        )
        with (
            patch.object(Storage, "client", return_value=reader),
            create_server(port=0) as server,
        ):
            try:
                reader.get_object.assert_called_once_with(
                    Bucket=storage.bucket, Key=release.key
                )
                state = server.session.step_ai(use_advisor=True)
                assert (
                    state["total_frames"] == 2
                    and state["frame"]["evaluation"]["has_neural"]
                )
                game = PracticeGame(server.session, "image-test")
                practice = game.play({"op": "start", "game": game.game})
                assert practice.get("thinking") or "board" in practice
            finally:
                server.session.close()
        print(f"{release.version}: neural step OK")


if __name__ == "__main__":
    main()
