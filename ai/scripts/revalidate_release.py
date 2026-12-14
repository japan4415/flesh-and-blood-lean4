"""Revalidate an approved inference artifact offline, without changing serving policy."""

import argparse
import hashlib
import io
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import torch

from fab_ai.model.release import (
    Release,
    Storage,
    engine_revision,
    load_release,
    verified_checkpoint,
)
from fab_ai.ui.inspector import GameInspectorSession


def smoke_test(candidate: dict) -> None:
    with TemporaryDirectory() as directory:
        session = GameInspectorSession(
            release=candidate, allow_image_network=False, kifu_dir=Path(directory)
        )
        try:
            if not session.get_state()["frame"]["evaluation"]["has_neural"]:
                raise ValueError("Neural inference unavailable")
            for expected in range(2, 5):
                if session.step_ai(use_advisor=True)["total_frames"] != expected:
                    raise ValueError("Game did not advance")
        finally:
            session.close()


def prepare(reader: Storage, source: Release, version: str, target: str) -> tuple[Release, bytes]:
    if version == source.version or target == source.engine or target != engine_revision():
        raise ValueError("Require a new version and a different, locally verified engine")
    response = reader.client().get_object(Bucket=reader.bucket, Key=source.key)
    with response["Body"] as stream:
        old = verified_checkpoint(stream.read(), source.sha256)
    if old["version"] != source.version or old["engine"] != source.engine:
        raise ValueError("Source manifest mismatch")
    artifact = {
        "version": version,
        "engine": target,
        "source_release": source.model_dump(),
        "model_config": old["model_config"],
        "model_state_dict": old["model_state_dict"],
    }
    if "opponent_hero" in old:
        artifact["opponent_hero"] = old["opponent_hero"]
        artifact["bravo_digest"] = old["bravo_digest"]
    buffer = io.BytesIO()
    torch.save(artifact, buffer)
    data = buffer.getvalue()
    result = Release(
        schema_version=source.schema_version,
        version=version,
        engine=target,
        sha256=hashlib.sha256(data).hexdigest(),
    )
    restored = verified_checkpoint(data, result.sha256)
    weights = old["model_state_dict"]
    copied = restored["model_state_dict"]
    if restored["model_config"] != old["model_config"] or weights.keys() != copied.keys():
        raise ValueError("Model structure changed")
    for key, tensor in weights.items():
        torch.testing.assert_close(tensor, copied[key], rtol=0, atol=0)
    smoke_test(restored)
    if target != engine_revision():
        raise ValueError("Engine changed during validation")
    return result, data


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", required=True)
    parser.add_argument("--target-engine", required=True)
    parser.add_argument("--publish-sha256", help="Write only the previously reviewed candidate")
    args = parser.parse_args()
    reader = Storage.model_validate_json(os.environ["FAB_MODEL_READER"])
    source = Release.model_validate_json(os.environ["FAB_MODEL_RELEASE"])
    result, data = prepare(reader, source, args.version, args.target_engine)
    if args.publish_sha256 is None:
        print(result.sha256)
        return
    if result.sha256 != args.publish_sha256:
        raise ValueError("Candidate digest mismatch")
    writer = Storage.model_validate_json(os.environ["FAB_MODEL_WRITER"])
    if (writer.account, writer.bucket) != (reader.account, reader.bucket):
        raise ValueError("Destination must match the approved release store")
    writer.client().put_object(Bucket=writer.bucket, Key=result.key, Body=data, IfNoneMatch="*")
    load_release(reader, result)
    print(result.model_dump_json())


if __name__ == "__main__":
    main()
