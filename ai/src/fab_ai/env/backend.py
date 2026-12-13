"""Python backend interface and Stage-A persistent subprocess client for `fab-env-server`."""

from __future__ import annotations

import json
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol, Self

from fab_ai.decks.fabrary import DeckDefinition

REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_SERVER_BIN = REPO_ROOT.parent / ".lake" / "build" / "bin" / "fab-env-server"


@dataclass(slots=True)
class SessionConfig:
    """Configuration forwarded to `FabBridge` (`FabBridge.SessionConfig`)."""

    format: str = "silver_age"
    auto_loadout: bool = True
    first_player_policy: str = "chooser_first"
    auto_single_choice: bool = True
    allow_concede: bool = False
    suppress_cancel_play: bool = True
    step_fuel: int = 2048
    max_turns: int = 100
    max_decisions: int = 2000
    duel_log: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            **({"duel_log": True} if self.duel_log else {}),
            "format": self.format,
            "auto_loadout": self.auto_loadout,
            "first_player_policy": self.first_player_policy,
            "auto_single_choice": self.auto_single_choice,
            "allow_concede": self.allow_concede,
            "suppress_cancel_play": self.suppress_cancel_play,
            "step_fuel": self.step_fuel,
            "max_turns": self.max_turns,
            "max_decisions": self.max_decisions,
        }


@dataclass(slots=True)
class StepResult:
    """Parsed response from one `reset` or `step` call."""

    slot: int
    done: bool
    truncated: bool
    result: str
    winner: int | None
    turn: int
    phase: str
    decisions: int
    active_player: int | None
    active_actor: int | None
    num_actions: int
    rolled_back: bool = False
    legal_actions: list[dict[str, Any]] = field(default_factory=list)
    view: dict[str, Any] | None = None
    oracle: dict[str, Any] | None = None
    events: list[dict[str, Any]] = field(default_factory=list)
    duel_log: list[str] = field(default_factory=list)
    duel_details: list[str] = field(default_factory=list)

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> StepResult:
        if not d.get("ok", False):
            raise RuntimeError(f"fab-env-server error: {d.get('error', d)}")
        return cls(
            slot=int(d["slot"]),
            done=bool(d["done"]),
            truncated=bool(d["truncated"]),
            result=str(d["result"]),
            winner=d.get("winner"),
            turn=int(d["turn"]),
            phase=str(d["phase"]),
            decisions=int(d["decisions"]),
            active_player=d.get("active_player"),
            active_actor=d.get("active_actor"),
            num_actions=int(d["num_actions"]),
            rolled_back=bool(d.get("rolled_back", False)),
            legal_actions=d.get("legal_actions") or [],
            view=d.get("view"),
            oracle=d.get("oracle"),
            events=d.get("events") or [],
            duel_log=d.get("duel_log") or [],
            duel_details=d.get("duel_details") or [],
        )


@dataclass(slots=True)
class MatchupStats:
    """Aggregate statistics returned by `run_random` native benchmark."""

    completed: int
    p0_wins: int
    p1_wins: int
    draws_or_truncated: int
    total_decisions: int


class FabEnvBackend(Protocol):
    """Abstract environment backend shared by Stage-A subprocess and future Stage-B C FFI."""

    def register_matchup(
        self,
        matchup_id: int,
        deck0: DeckDefinition,
        deck1: DeckDefinition,
        config: SessionConfig | None = None,
    ) -> int: ...

    def reset(
        self,
        slot: int,
        matchup_id: int,
        seed: int,
        *,
        include_view: bool = True,
        include_oracle: bool = False,
    ) -> StepResult: ...

    def step(
        self,
        slot: int,
        action_idx: int,
        *,
        include_view: bool = True,
        include_oracle: bool = False,
    ) -> StepResult: ...

    def step_batch(
        self,
        actions: list[tuple[int, int]],
        *,
        include_view: bool = True,
        include_oracle: bool = False,
    ) -> list[StepResult]: ...

    def close(self) -> None: ...


class SubprocessFabBackend:
    """Stage-A backend communicating with a persistent `fab-env-server` via NDJSON stdio."""

    def __init__(self, binary_path: str | Path = DEFAULT_SERVER_BIN) -> None:
        self.binary_path = Path(binary_path)
        if not self.binary_path.exists():
            raise FileNotFoundError(
                f"fab-env-server binary not found at {self.binary_path}. "
                "Run ./scripts/build_bridge.sh first."
            )
        self._proc = subprocess.Popen(
            [str(self.binary_path)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    def _request(self, payload: dict[str, Any]) -> dict[str, Any]:
        if self._proc.stdin is None or self._proc.stdout is None:
            raise RuntimeError("fab-env-server process streams are closed")
        self._proc.stdin.write(json.dumps(payload, separators=(",", ":")) + "\n")
        self._proc.stdin.flush()
        line = self._proc.stdout.readline()
        if not line:
            stderr = self._proc.stderr.read() if self._proc.stderr else ""
            rc = self._proc.poll()
            raise RuntimeError(f"fab-env-server exited unexpectedly (rc={rc}): {stderr.strip()}")
        resp: dict[str, Any] = json.loads(line)
        if not resp.get("ok", False):
            raise RuntimeError(f"fab-env-server error: {resp.get('error', resp)}")
        return resp

    def ping(self) -> bool:
        return bool(self._request({"cmd": "ping"}).get("pong", False))

    @staticmethod
    def encode_deck(deck: DeckDefinition) -> dict[str, Any]:
        return {
            "hero": deck.hero,
            "pool": deck.pool,
            "equip": deck.default_loadout.equip,
            "deck": deck.default_loadout.deck,
        }

    def register_matchup(
        self,
        matchup_id: int,
        deck0: DeckDefinition,
        deck1: DeckDefinition,
        config: SessionConfig | None = None,
    ) -> int:
        cfg = config or SessionConfig(format=deck0.format)
        resp = self._request(
            {
                "cmd": "register_matchup",
                "matchup_id": matchup_id,
                "deck0": self.encode_deck(deck0),
                "deck1": self.encode_deck(deck1),
                "config": cfg.to_dict(),
            }
        )
        return int(resp["pruned_cards"])

    def reset(
        self,
        slot: int,
        matchup_id: int,
        seed: int,
        *,
        include_view: bool = True,
        include_oracle: bool = False,
    ) -> StepResult:
        resp = self._request(
            {
                "cmd": "reset",
                "slot": slot,
                "matchup_id": matchup_id,
                "seed": seed,
                "include_view": include_view,
                "include_oracle": include_oracle,
            }
        )
        return StepResult.from_dict(resp)

    def step(
        self,
        slot: int,
        action_idx: int,
        *,
        include_view: bool = True,
        include_oracle: bool = False,
    ) -> StepResult:
        resp = self._request(
            {
                "cmd": "step",
                "slot": slot,
                "action_idx": action_idx,
                "include_view": include_view,
                "include_oracle": include_oracle,
            }
        )
        return StepResult.from_dict(resp)

    def step_batch(
        self,
        actions: list[tuple[int, int]],
        *,
        include_view: bool = True,
        include_oracle: bool = False,
    ) -> list[StepResult]:
        resp = self._request(
            {
                "cmd": "step_batch",
                "include_view": include_view,
                "include_oracle": include_oracle,
                "steps": [{"slot": s, "action_idx": a} for s, a in actions],
            }
        )
        return [StepResult.from_dict(item) for item in resp["results"]]

    def clone_slot(self, src: int, dst: int) -> None:
        self._request({"cmd": "clone", "src": src, "dst": dst})

    def determinize_slot(
        self,
        src: int,
        dst: int,
        observer: int,
        seed: int,
        *,
        self_keep_bottom: int = 0,
        include_view: bool = False,
    ) -> StepResult:
        resp = self._request(
            {
                "cmd": "determinize",
                "src": src,
                "dst": dst,
                "observer": observer,
                "seed": seed,
                "self_keep_bottom": self_keep_bottom,
                "include_view": include_view,
            }
        )
        return StepResult.from_dict(resp)

    def drop_slot(self, slot: int) -> None:
        self._request({"cmd": "drop", "slot": slot})

    def run_random(self, matchup_id: int, games: int, base_seed: int = 1) -> MatchupStats:
        resp = self._request(
            {
                "cmd": "run_random",
                "matchup_id": matchup_id,
                "games": games,
                "base_seed": base_seed,
            }
        )
        return MatchupStats(
            completed=int(resp["completed"]),
            p0_wins=int(resp["p0_wins"]),
            p1_wins=int(resp["p1_wins"]),
            draws_or_truncated=int(resp["draws_or_truncated"]),
            total_decisions=int(resp["total_decisions"]),
        )

    def close(self) -> None:
        if self._proc.poll() is None:
            try:
                if self._proc.stdin:
                    self._proc.stdin.write('{"cmd":"quit"}\n')
                    self._proc.stdin.flush()
                self._proc.wait(timeout=3.0)
            except (OSError, subprocess.TimeoutExpired):
                self._proc.kill()
                self._proc.wait()
