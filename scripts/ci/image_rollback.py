"""Exercise two synthetic model releases in one offline AI image."""

import io
import os
from unittest.mock import Mock, patch

from fab_ai.env.backend import DEFAULT_SERVER_BIN
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.model.release import Storage, engine_revision, publish
from fab_ai.ui.inspector import DEFAULT_CATALOG_PATH, DEFAULT_DECK_PATH, ensure_catalog
from fab_ai.ui.kodachi import PracticeGame
from fab_ai.ui.server import create_server


def main():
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
