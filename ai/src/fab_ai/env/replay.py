"""Versioned commitments to bridge inputs and observable decision boundaries."""

import hashlib
import json
import subprocess
from dataclasses import fields
from functools import lru_cache
from pathlib import Path
from typing import Annotated, Literal

from pydantic import BaseModel, ConfigDict, Field

from fab_ai.decks.fabrary import DeckDefinition
from fab_ai.env.backend import SessionConfig, StepResult, SubprocessFabBackend

API_VERSION = "fab-bridge-jsonl-v1"
RNG_VERSION = "fab-lcg64-four-streams-v1"
Digest = Annotated[str, Field(pattern=r"^[0-9a-f]{64}$")]


def digest(value: object) -> str:
    data = json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(data.encode()).hexdigest()


class ReplayIdentity(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)
    api: Literal["fab-bridge-jsonl-v1"]
    rng: Literal["fab-lcg64-four-streams-v1"]
    engine: Digest
    rules: Digest
    cards: Digest
    decks: tuple[Digest, Digest]
    seed: int = Field(ge=0, lt=2**64, strict=True)


@lru_cache(maxsize=8)
def _versions(binary: Path, modified_ns: int, fmt: str) -> tuple[str, str]:
    # Rules and card effects are compiled into this exact executable.
    with binary.open("rb") as stream:
        engine = hashlib.file_digest(stream, "sha256").hexdigest()
    catalog = subprocess.check_output([str(binary), "--export-cards", "--format", fmt])
    return engine, digest(json.loads(catalog))


def deck_digest(deck: DeckDefinition) -> str:
    return digest(SubprocessFabBackend.encode_deck(deck))


def identity(binary: Path, d0: DeckDefinition, d1: DeckDefinition, seed: int) -> ReplayIdentity:
    if d0.format != d1.format:
        raise ValueError("Deck format mismatch")
    engine, cards = _versions(binary.resolve(), binary.stat().st_mtime_ns, d0.format)
    return ReplayIdentity(
        api=API_VERSION,
        rng=RNG_VERSION,
        engine=engine,
        rules=digest([engine, SessionConfig(format=d0.format).to_dict()]),
        cards=cards,
        decks=(deck_digest(d0), deck_digest(d1)),
        seed=seed,
    )


def action_keys(state: StepResult) -> list[str]:
    if len(state.legal_actions) != state.num_actions:
        raise ValueError("Incomplete legal actions")
    keys = []
    for idx, action in enumerate(state.legal_actions):
        if action.get("idx") != idx:
            raise ValueError("Invalid bridge action index")
        keys.append(digest([state.active_actor, {k: v for k, v in action.items() if k != "idx"}]))
    return keys


def state_key(state: StepResult) -> str:
    data = {
        f.name: getattr(state, f.name)
        for f in fields(state)
        if f.name not in {"slot", "oracle", "legal_actions", "duel_log", "duel_details"}
    }
    data["legal_actions"] = sorted(action_keys(state))
    return digest(data)


class ReplayTrace(BaseModel):
    model_config = ConfigDict(extra="forbid")
    identity: ReplayIdentity
    states: list[Digest]
    choices: list[Digest]

    @classmethod
    def start(cls, metadata: ReplayIdentity, initial: StepResult) -> "ReplayTrace":
        return cls(identity=metadata, states=[state_key(initial)], choices=[])

    def append(self, before: StepResult, index: int, after: StepResult) -> None:
        self.choices.append(action_keys(before)[index])
        self.states.append(state_key(after))

    def resolve(self, state: StepResult, step: int) -> int:
        keys = action_keys(state)
        choice = self.choices[step]
        if keys.count(choice) != 1:
            raise ValueError(f"Replay step {step + 1}: missing or ambiguous action")
        return keys.index(choice)
