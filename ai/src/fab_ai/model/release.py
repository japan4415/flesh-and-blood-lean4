"""Publish and load an immutable inference artifact using separate R2 credentials."""

import argparse
import hashlib
import io
import os
from typing import Literal

import torch
from pydantic import BaseModel, ConfigDict, Field, SecretStr

from fab_ai.env.backend import DEFAULT_SERVER_BIN


class Storage(BaseModel):
    model_config = ConfigDict(extra="forbid", hide_input_in_errors=True)
    account: str = Field(pattern=r"^[a-f0-9]{32}$")
    bucket: str = Field(pattern=r"^[a-z0-9][a-z0-9-]{1,61}[a-z0-9]$")
    access_key: SecretStr = Field(min_length=1)
    secret_key: SecretStr = Field(min_length=1)
    session_token: SecretStr | None = Field(default=None, min_length=1)

    def client(self):
        import boto3
        from botocore.config import Config

        return boto3.client(
            "s3",
            endpoint_url=f"https://{self.account}.r2.cloudflarestorage.com",
            region_name="auto",
            aws_access_key_id=self.access_key.get_secret_value(),
            aws_secret_access_key=self.secret_key.get_secret_value(),
            aws_session_token=self.session_token.get_secret_value() if self.session_token else None,
            config=Config(request_checksum_calculation="when_required"),
        )


class Release(BaseModel):
    model_config = ConfigDict(extra="forbid", hide_input_in_errors=True)
    schema_version: Literal["fab-inference-v1"]
    version: str = Field(pattern=r"^[a-zA-Z0-9_-]{1,64}$")
    engine: str = Field(pattern=r"^[0-9a-f]{40}$")
    sha256: str = Field(pattern=r"^[0-9a-f]{64}$")

    @property
    def key(self) -> str:
        return f"releases/{self.version}/{self.sha256}.pt"


def engine_revision() -> str:
    """Identify the actual native engine, retaining the v1 field width."""
    with DEFAULT_SERVER_BIN.open("rb") as binary:
        return hashlib.file_digest(binary, "sha256").hexdigest()[:40]


def publish(storage: Storage, checkpoint: dict, version: str, engine: str) -> Release:
    if engine != engine_revision():
        raise ValueError("Training engine does not match this build")
    artifact = {
        "version": version,
        "engine": engine,
        "model_config": checkpoint["model_config"],
        "model_state_dict": checkpoint["model_state_dict"],
    }
    if "opponent_hero" in checkpoint:
        if checkpoint.get("engine") != engine:
            raise ValueError("Matchup engine mismatch")
        artifact["opponent_hero"] = checkpoint["opponent_hero"]
        artifact["bravo_digest"] = checkpoint["bravo_digest"]
    buffer = io.BytesIO()
    torch.save(artifact, buffer)
    data = buffer.getvalue()
    release = Release(
        schema_version="fab-inference-v1",
        version=version,
        engine=engine,
        sha256=hashlib.sha256(data).hexdigest(),
    )
    storage.client().put_object(Bucket=storage.bucket, Key=release.key, Body=data, IfNoneMatch="*")
    return release


def load_release(storage: Storage, release: Release) -> dict:
    if release.engine != engine_revision():
        raise ValueError("Incompatible engine")
    response = storage.client().get_object(Bucket=storage.bucket, Key=release.key)
    with response["Body"] as stream:
        data = stream.read()
    if hashlib.sha256(data).hexdigest() != release.sha256:
        raise ValueError("Invalid model digest")
    artifact = torch.load(io.BytesIO(data), map_location="cpu", weights_only=True)
    if artifact["version"] != release.version or artifact["engine"] != release.engine:
        raise ValueError("Incompatible artifact")
    return artifact


def verified_checkpoint(data: bytes, expected_sha256: str) -> dict:
    """Verify the training job's approved digest before deserializing the same bytes."""
    if hashlib.sha256(data).hexdigest() != expected_sha256:
        raise ValueError("Unexpected training checkpoint digest")
    return torch.load(io.BytesIO(data), map_location="cpu", weights_only=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Publish a trusted local training result to R2")
    parser.add_argument("checkpoint")
    parser.add_argument("--source-sha256", required=True)
    parser.add_argument("--version", required=True)
    parser.add_argument("--training-engine", required=True)
    args = parser.parse_args()
    storage = Storage.model_validate_json(os.environ["FAB_MODEL_WRITER"])
    with open(args.checkpoint, "rb") as source:
        checkpoint = verified_checkpoint(source.read(), args.source_sha256)
    release = publish(storage, checkpoint, args.version, args.training_engine)
    print(release.model_dump_json())


if __name__ == "__main__":
    main()
