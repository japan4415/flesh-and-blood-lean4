"""Stateful game inspector managing live Lean 4 simulation, neural evaluation, and replay branching."""

from __future__ import annotations

import datetime as dt
import json
import math
import re
import subprocess
import threading
from itertools import pairwise
from pathlib import Path
from typing import Any

import torch

from fab_ai.agents.base import GreedyHeuristicBot, RandomBot
from fab_ai.agents.cycle_search import CycleLookaheadAgent
from fab_ai.agents.search import DeterminizedMCTSAgent, SearchConfig
from fab_ai.cards.catalog import CardCatalog
from fab_ai.decks.fabrary import DeckDefinition, load_deck_file
from fab_ai.encoding.history import HistoryTracker
from fab_ai.encoding.state import StateEncoder
from fab_ai.env.backend import (
    DEFAULT_SERVER_BIN,
    REPO_ROOT,
    SessionConfig,
    StepResult,
    SubprocessFabBackend,
)
from fab_ai.env.replay import API_VERSION, ReplayTrace, identity
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.train.kifu import (
    DEFAULT_KIFU_DIR,
    DEFAULT_KIFU_OUT_DIR,
    KifuRecord,
    KifuTrainConfig,
    list_kifus,
    load_kifu,
    make_kifu_id,
    save_kifu,
    train_from_kifus,
)
from fab_ai.ui.images import CardImageCache

SERVING_CONTROLLERS = ("human", "cycle:active", "mcts:active", "active", "heuristic", "random")
DEFAULT_DECK_PATH = REPO_ROOT / "decks" / "silver_age" / "sample.json"
DEFAULT_CATALOG_PATH = REPO_ROOT / "artifacts" / "cards_silver_age.json"


def _pretty_token(raw: str) -> str:
    """Turn Lean tag like `Fab.KeywordInst.dominate` or `defenseReaction` into readable label."""
    s = raw.split(".")[-1]
    if "(" in s:
        # e.g. "class_ (Fab.ClassType.guardian)" -> "Guardian"
        inner = s.split("(")[-1].rstrip(")")
        s = inner.split(".")[-1]
    s = s.replace("_", " ").strip()
    out: list[str] = []
    for i, ch in enumerate(s):
        if i > 0 and ch.isupper() and s[i - 1].islower():
            out.append(" ")
        out.append(ch)
    return "".join(out).title()


def _parse_agent_prefix(spec: str) -> tuple[str, str, int, int]:
    """Parse `'cycle:<ckpt>'`, `'mcts:<ckpt>'`, or `'mcts<D>x<S>:<ckpt>'` into `(mode, ckpt, D, S)`."""
    if spec.startswith("cycle:"):
        return ("cycle", spec[6:], 0, 0)
    if spec.startswith("mcts") and ":" in spec:
        prefix, ckpt = spec.split(":", 1)
        d, s = 2, 10
        if len(prefix) > 4 and "x" in prefix[4:]:
            parts = prefix[4:].split("x", 1)
            try:
                d = max(1, int(parts[0]))
                s = max(1, int(parts[1]))
            except ValueError:
                d, s = 2, 10
        return ("mcts", ckpt, d, s)
    return ("neural", spec, 0, 0)


def _parse_mcts_spec(spec: str) -> tuple[bool, str, int, int]:
    mode, ckpt, d, s = _parse_agent_prefix(spec)
    return (mode == "mcts", ckpt, d, s)


def discover_checkpoints(root: Path = REPO_ROOT) -> list[str]:
    """Find saved `.pt` checkpoints under `runs/` sorted with newest `best.pt` first."""
    runs_dir = root / "runs"
    if not runs_dir.exists():
        return []
    paths = list(runs_dir.rglob("*.pt"))
    paths.sort(key=lambda p: (0 if p.name == "best.pt" else 1, -p.stat().st_mtime, str(p)))
    return [str(p.relative_to(root)) for p in paths]


def discover_decks(root: Path = REPO_ROOT) -> list[dict[str, str]]:
    """Find normalized deck JSON files under `decks/`."""
    decks_dir = root / "decks"
    if not decks_dir.exists():
        return []
    out: list[dict[str, str]] = []
    for p in sorted(decks_dir.rglob("*.json")):
        try:
            d = load_deck_file(p)
            out.append(
                {
                    "path": str(p.relative_to(root)),
                    "name": d.name,
                    "hero": d.hero,
                    "format": d.format,
                }
            )
        except (OSError, ValueError):
            continue
    return out


def ensure_catalog(binary: Path, catalog_path: Path) -> CardCatalog:
    """Load cached Silver Age card catalog or export it from `fab-env-server`."""
    if not catalog_path.exists():
        proc = subprocess.run(
            [str(binary), "--export-cards", "--format", "silver_age"],
            capture_output=True,
            text=True,
            check=True,
        )
        catalog_path.parent.mkdir(parents=True, exist_ok=True)
        catalog_path.write_text(proc.stdout, encoding="utf-8")
    return CardCatalog.from_json_file(catalog_path)


class GameInspectorSession:
    """Thread-safe interactive game session with live Neural Advisor & timeline branching."""

    def __init__(
        self,
        *,
        binary: str | Path = DEFAULT_SERVER_BIN,
        catalog_path: str | Path = DEFAULT_CATALOG_PATH,
        default_deck: str | Path = DEFAULT_DECK_PATH,
        default_checkpoint: str | None = None,
        release: dict[str, Any] | None = None,
        serving_deck: DeckDefinition | None = None,
        allow_image_network: bool = True,
        kifu_dir: str | Path = DEFAULT_KIFU_DIR,
        kifu_out_dir: str | Path = DEFAULT_KIFU_OUT_DIR,
    ) -> None:
        self._lock = threading.RLock()
        # Avoid macOS OpenMP thread thrashing on single-sample CPU inference during UI search
        torch.set_num_threads(1)
        self.binary = Path(binary)
        self.catalog_path = Path(catalog_path)
        self.kifu_dir = Path(kifu_dir)
        self.kifu_out_dir = Path(kifu_out_dir)
        self.catalog = ensure_catalog(self.binary, self.catalog_path)
        self._raw_cards = self._load_raw_card_map()
        self.image_cache = CardImageCache(self._raw_cards, allow_network=allow_image_network)

        self._backend = SubprocessFabBackend(self.binary)
        self._matchup_id = 0
        self._model_cache: dict[str, FabPolicyValueNet] = {}
        self._cycle_cache: dict[str, CycleLookaheadAgent] = {}
        self._heuristic = GreedyHeuristicBot(self.catalog)
        self._random = RandomBot(seed=1337)

        self.serving = release is not None
        if release is not None:
            advisor = "active"
            self._model_cache[advisor] = self._build_model(release)
        else:
            ckpts = discover_checkpoints()
            if default_checkpoint and Path(self._resolve_path(default_checkpoint)).exists():
                advisor = default_checkpoint
            else:
                advisor = ckpts[0] if ckpts else "heuristic"

        self._serving_deck = serving_deck
        if serving_deck is not None:
            # Legacy replay identifiers remain logical names, never filesystem inputs.
            self.deck_path = f"decks/silver_age/{serving_deck.deck_id}.json"
            self.deck = serving_deck
        else:
            self.deck_path = str(
                Path(default_deck).relative_to(REPO_ROOT)
                if Path(default_deck).is_absolute() and str(default_deck).startswith(str(REPO_ROOT))
                else default_deck
            )
            self.deck = load_deck_file(self._resolve_path(self.deck_path))
        self.starting_life: float = self._deck_starting_life(self.deck)
        self.encoder = StateEncoder(self.catalog, starting_life=self.starting_life)

        default_ai = f"cycle:{advisor}" if advisor not in ("heuristic", "random", "") else advisor
        self.seat_controllers: list[str] = ["human", default_ai]
        self.advisor_spec: str = advisor
        self.perspective: int = 0
        self.reveal_opponent: bool = False
        self.show_oracle_value: bool = True
        self.seed: int = 123456

        self.history: HistoryTracker = HistoryTracker(self.catalog)
        self.action_history: list[int] = []
        self.action_log: list[dict[str, Any]] = []
        self.frames: list[dict[str, Any]] = []
        self.current_step: StepResult | None = None
        self._last_known_hand: dict[int, list[dict[str, Any]]] = {0: [], 1: []}
        self._last_known_arsenal: dict[int, list[dict[str, Any]]] = {0: [], 1: []}
        self.auto_save_kifu: bool = True
        self._auto_saved_this_game: bool = False
        self._human_seats_played: set[int] = set()
        self.last_saved_kifu: dict[str, Any] | None = None
        self.last_train_summary: dict[str, Any] | None = None

        self._register_current_matchup()
        self.new_game(
            deck_path=self.deck_path,
            seat0=self.seat_controllers[0],
            seat1=self.seat_controllers[1],
            advisor=self.advisor_spec,
            seed=self.seed,
            perspective=self.perspective,
            reveal_opponent=self.reveal_opponent,
        )

    def close(self) -> None:
        with self._lock:
            self._backend.close()

    @staticmethod
    def _resolve_path(p: str | Path) -> Path:
        path = Path(p)
        return path if path.is_absolute() else REPO_ROOT / path

    def _load_raw_card_map(self) -> dict[str, dict[str, Any]]:
        data = json.loads(self.catalog_path.read_text(encoding="utf-8"))
        return {str(c["id"]): c for c in data.get("cards", [])}

    def _deck_starting_life(self, deck: DeckDefinition) -> float:
        spec = self.catalog.spec_of(deck.hero)
        return float(spec.life if (spec and spec.life) else 20)

    def _register_current_matchup(self) -> None:
        self._matchup_id += 1
        self._backend.register_matchup(
            self._matchup_id,
            self.deck,
            self.deck,
            SessionConfig(format=self.deck.format),
        )

    def _build_model(self, ckpt: dict[str, Any]) -> FabPolicyValueNet:
        mcfg = ModelConfig.from_dict(ckpt["model_config"])
        model = FabPolicyValueNet(mcfg, self.catalog.feature_matrix)
        model.load_state_dict(ckpt["model_state_dict"])
        model.eval()
        return model

    def _available_decks(self) -> list[dict[str, str]]:
        if self._serving_deck is None:
            return discover_decks()
        return [
            {
                "path": self.deck_path,
                "name": self.deck.name,
                "hero": self.deck.hero,
                "format": self.deck.format,
            }
        ]

    def _validate_selection(self, deck: str | None, *specs: str | None) -> None:
        if not self.serving:
            return
        if deck is not None and deck not in {d["path"] for d in self._available_decks()}:
            raise ValueError("Unknown deck")
        for spec in specs:
            if spec is not None and spec not in SERVING_CONTROLLERS:
                raise ValueError("Unknown controller")

    def _get_neural_model(self, spec: str) -> FabPolicyValueNet | None:
        _, base_spec, _, _ = _parse_mcts_spec(spec)
        if base_spec in ("human", "heuristic", "random", ""):
            return None
        if self.serving:
            self._validate_selection(None, spec)
            return self._model_cache[base_spec]
        if base_spec not in self._model_cache:
            path = self._resolve_path(base_spec)
            if not path.exists():
                return None
            ckpt = torch.load(path, map_location="cpu", weights_only=False)
            self._model_cache[base_spec] = self._build_model(ckpt)
        return self._model_cache[base_spec]

    def card_info(self, card_id: str | None) -> dict[str, Any] | None:
        if not card_id:
            return None
        raw = self._raw_cards.get(card_id)
        if raw is None:
            return {
                "id": card_id,
                "name": card_id,
                "color": None,
                "image_url": f"/api/card-image/{card_id}",
            }
        cost_obj = raw.get("cost") or {}
        types = [_pretty_token(t) for t in raw.get("types") or []]
        subtypes = [_pretty_token(t) for t in raw.get("subtypes") or []]
        supertypes = [_pretty_token(t) for t in raw.get("supertypes") or []]
        keywords = [_pretty_token(k) for k in raw.get("keywords") or []]
        type_line = " ".join(supertypes + types)
        if subtypes:
            type_line = f"{type_line} — {' '.join(subtypes)}"
        return {
            "id": card_id,
            "name": raw.get("name") or card_id,
            "color": raw.get("color"),
            "pitch": raw.get("pitch"),
            "cost": cost_obj.get("resources") if isinstance(cost_obj, dict) else None,
            "ap_cost": cost_obj.get("action_points") if isinstance(cost_obj, dict) else None,
            "power": raw.get("power"),
            "defense": raw.get("defense"),
            "life": raw.get("life"),
            "intellect": raw.get("intellect"),
            "types": types,
            "subtypes": subtypes,
            "supertypes": supertypes,
            "keywords": keywords,
            "type_line": type_line,
            "is_weapon": bool(raw.get("is_weapon", False)),
            "num_abilities": int(raw.get("num_abilities", 0)),
            "image_url": f"/api/card-image/{card_id}",
        }

    def get_config(self) -> dict[str, Any]:
        with self._lock:
            ckpts = [] if self.serving else discover_checkpoints()
            cycle_entries = [f"cycle:{p}" for p in ckpts if p.endswith("best.pt")]
            mcts_entries = [f"mcts:{p}" for p in ckpts if p.endswith("best.pt")]
            return {
                "engine_api": API_VERSION,
                "kifu_schema": 2,
                "decks": self._available_decks(),
                "can_train": not self.serving,
                "checkpoints": [] if self.serving else [*mcts_entries, *ckpts],
                "controllers": (
                    list(SERVING_CONTROLLERS)
                    if self.serving
                    else ["human", *cycle_entries, *mcts_entries, *ckpts, "heuristic", "random"]
                ),
                "current": {
                    "deck_path": self.deck_path,
                    "deck_name": self.deck.name,
                    "seat0": self.seat_controllers[0],
                    "seat1": self.seat_controllers[1],
                    "advisor": self.advisor_spec,
                    "seed": self.seed,
                    "perspective": self.perspective,
                    "reveal_opponent": self.reveal_opponent,
                    "show_oracle_value": self.show_oracle_value,
                },
            }

    def new_game(
        self,
        *,
        deck_path: str | None = None,
        seat0: str | None = None,
        seat1: str | None = None,
        advisor: str | None = None,
        seed: int | None = None,
        perspective: int | None = None,
        reveal_opponent: bool | None = None,
        show_oracle_value: bool | None = None,
    ) -> dict[str, Any]:
        with self._lock:
            if seed is not None and (type(seed) is not int or not 0 <= seed < 2**64):
                raise ValueError("Expected a UInt64 seed")
            self._validate_selection(deck_path, seat0, seat1, advisor)
            if deck_path is not None and deck_path != self.deck_path:
                self.deck_path = deck_path
                self.deck = load_deck_file(self._resolve_path(deck_path))
                self.starting_life = self._deck_starting_life(self.deck)
                self.encoder = StateEncoder(self.catalog, starting_life=self.starting_life)
                self._register_current_matchup()
            if seat0 is not None:
                self.seat_controllers[0] = seat0
            if seat1 is not None:
                self.seat_controllers[1] = seat1
            if advisor is not None:
                self.advisor_spec = advisor
            if seed is not None:
                self.seed = int(seed)
            if perspective is not None:
                self.perspective = int(perspective) % 2
            if reveal_opponent is not None:
                self.reveal_opponent = bool(reveal_opponent)
            if show_oracle_value is not None:
                self.show_oracle_value = bool(show_oracle_value)

            self.history = HistoryTracker(self.catalog)
            self.action_history = []
            self.action_log = []
            self.frames = []
            self._last_known_hand = {0: [], 1: []}
            self._last_known_arsenal = {0: [], 1: []}
            self._auto_saved_this_game = False
            for cyc in self._cycle_cache.values():
                cyc.on_game_start()
            self._human_seats_played = {
                s for s in (0, 1) if self.seat_controllers[s] == "human"
            }
            self.last_saved_kifu = None

            res = self._backend.reset(
                0, self._matchup_id, self.seed, include_view=True, include_oracle=True
            )
            self.trace = ReplayTrace.start(identity(self.binary, self.deck, self.deck, self.seed), res)
            self._sync_history(res)
            self.current_step = res
            frame = self._build_frame(res)
            self.frames.append(frame)
            self.image_cache.prewarm_cards([self.deck.hero, *self.deck.pool])
            return self._response_payload()

    def update_settings(
        self,
        *,
        seat0: str | None = None,
        seat1: str | None = None,
        advisor: str | None = None,
        perspective: int | None = None,
        reveal_opponent: bool | None = None,
        show_oracle_value: bool | None = None,
    ) -> dict[str, Any]:
        with self._lock:
            self._validate_selection(None, seat0, seat1, advisor)
            if seat0 is not None:
                self.seat_controllers[0] = seat0
            if seat1 is not None:
                self.seat_controllers[1] = seat1
            if advisor is not None:
                self.advisor_spec = advisor
            if perspective is not None:
                self.perspective = int(perspective) % 2
            if reveal_opponent is not None:
                self.reveal_opponent = bool(reveal_opponent)
            if show_oracle_value is not None:
                self.show_oracle_value = bool(show_oracle_value)
            if self.current_step is not None and self.frames:
                self.frames[-1] = self._build_frame(self.current_step)
            return self._response_payload()

    def get_state(self, frame_idx: int | None = None) -> dict[str, Any]:
        with self._lock:
            return self._response_payload(view_frame_idx=frame_idx)

    def apply_action(self, action_idx: int, *, from_ai: bool = False) -> dict[str, Any]:
        with self._lock:
            res = self.current_step
            if res is None or res.done:
                return self._response_payload()
            if action_idx < 0 or action_idx >= res.num_actions:
                raise ValueError(f"Invalid action_idx {action_idx} (num_actions={res.num_actions})")

            prev_frame = self.frames[-1]
            actor = res.active_actor if res.active_actor is not None else 0
            if not from_ai:
                self._human_seats_played.add(actor)
            chosen_info = next(
                (a for a in prev_frame["evaluation"]["actions"] if a["idx"] == action_idx),
                None,
            )
            prev_frame["chosen_action_idx"] = action_idx

            self.action_log.append(
                {
                    "step": len(self.action_history),
                    "turn": res.turn,
                    "phase": res.phase,
                    "actor": actor,
                    "controller": self.seat_controllers[actor],
                    "action_idx": action_idx,
                    "title": chosen_info["title"] if chosen_info else f"Action #{action_idx}",
                    "subtitle": chosen_info["subtitle"] if chosen_info else "",
                    "category": chosen_info["category"] if chosen_info else "other",
                    "prob": chosen_info["prob"] if chosen_info else None,
                    "rank": chosen_info["rank"] if chosen_info else None,
                    "is_top": chosen_info["is_top"] if chosen_info else False,
                    "is_heuristic_pick": chosen_info["is_heuristic_pick"] if chosen_info else False,
                    "bottom_win_prob": prev_frame["evaluation"]["bottom_win_prob"],
                }
            )

            self.action_history.append(action_idx)
            nxt = self._backend.step(0, action_idx, include_view=True, include_oracle=True)
            self.trace.append(res, action_idx, nxt)
            self._sync_history(nxt)
            self.current_step = nxt
            self.frames.append(self._build_frame(nxt))
            if nxt.done and self.auto_save_kifu and not self._auto_saved_this_game:
                self._save_kifu_unlocked(note="auto-saved on game end")
                self._auto_saved_this_game = True
            return self._response_payload()

    def step_ai(self, *, use_advisor: bool = False) -> dict[str, Any]:
        with self._lock:
            res = self.current_step
            if res is None or res.done:
                return self._response_payload()
            actor = res.active_actor if res.active_actor is not None else 0
            spec = self.advisor_spec if use_advisor else self.seat_controllers[actor]
            if spec == "human":
                spec = self.advisor_spec
            act_idx = self._select_action_for_spec(spec, res)
            return self.apply_action(act_idx, from_ai=True)

    def _save_kifu_unlocked(self, note: str = "") -> dict[str, Any]:
        res = self.current_step
        if res is None:
            raise ValueError("No active game to save.")
        latest_frame = self.frames[-1]
        seat0_life = (
            latest_frame["bottom"]["life"]
            if latest_frame["bottom"]["seat"] == 0
            else latest_frame["top"]["life"]
        )
        seat1_life = (
            latest_frame["bottom"]["life"]
            if latest_frame["bottom"]["seat"] == 1
            else latest_frame["top"]["life"]
        )
        result_tag = (
            f"p{res.winner}win"
            if (res.done and res.winner is not None)
            else ("trunc" if res.truncated else res.result)
        )
        kifu_id = make_kifu_id(self.seed, result_tag)
        human_seats = sorted(
            self._human_seats_played
            | {s for s in (0, 1) if self.seat_controllers[s] == "human"}
        )
        record = KifuRecord(
            schema_version=2,
            replay=self.trace,
            kifu_id=kifu_id,
            created_at=dt.datetime.now(dt.UTC).astimezone().isoformat(timespec="seconds"),
            format=self.deck.format,
            deck0_path=self.deck_path,
            deck1_path=self.deck_path,
            deck_name=self.deck.name,
            seed=self.seed,
            seat0=self.seat_controllers[0],
            seat1=self.seat_controllers[1],
            advisor=self.advisor_spec,
            human_seats=human_seats,
            done=res.done,
            truncated=res.truncated,
            result=res.result,
            winner=res.winner,
            turns=res.turn,
            decisions=len(self.action_history),
            final_life=[int(seat0_life), int(seat1_life)],
            actions=list(self.action_history),
            moves=list(self.action_log),
            note=note,
        )
        out_path = save_kifu(record, kifu_dir=self.kifu_dir)
        saved_meta = {
            "kifu_id": record.kifu_id,
            "path": (
                str(out_path.relative_to(REPO_ROOT))
                if str(out_path).startswith(str(REPO_ROOT))
                else str(out_path)
            ),
            "decisions": len(record.actions),
            "turns": record.turns,
            "result": record.result,
            "winner": record.winner,
        }
        if self.serving:
            saved_meta.pop("path")
        self.last_saved_kifu = saved_meta
        return saved_meta

    def save_current_kifu(self, note: str = "") -> dict[str, Any]:
        with self._lock:
            saved = self._save_kifu_unlocked(note=note)
            return {
                "saved": saved,
                "kifus": self.list_saved_kifus(),
                "state": self._response_payload(),
            }

    def list_saved_kifus(self) -> list[dict[str, Any]]:
        with self._lock:
            summaries = list_kifus(self.kifu_dir)
            if self.serving:
                for item in summaries:
                    item.pop("path", None)
                    for field in ("seat0", "seat1"):
                        if item[field] not in SERVING_CONTROLLERS:
                            item[field] = "active"
            return summaries

    def load_saved_kifu(self, kifu_id: str) -> dict[str, Any]:
        with self._lock:
            if self.serving:
                if not re.fullmatch(r"[a-zA-Z0-9_-]{1,120}", kifu_id):
                    raise ValueError("Invalid record")
                rec = load_kifu(self.kifu_dir / f"{kifu_id}.json", kifu_dir=self.kifu_dir)
                self._validate_selection(rec.deck0_path)
                # Legacy records can contain checkpoint paths. Never resolve them.
                for field in ("seat0", "seat1"):
                    if getattr(rec, field) not in SERVING_CONTROLLERS:
                        setattr(rec, field, "active")
            else:
                rec = load_kifu(kifu_id, kifu_dir=self.kifu_dir)
            if rec.deck0_path != rec.deck1_path:
                raise ValueError("Inspector requires the same deck for both seats")
            deck = self._serving_deck or load_deck_file(self._resolve_path(rec.deck0_path))
            if rec.format != deck.format:
                raise ValueError("Replay format mismatch")
            metadata = identity(self.binary, deck, deck, rec.seed)
            # Validate on a scratch slot. A corrupt suffix must not replace the live game.
            mid = 2 if self._matchup_id == 1 else 1
            self._backend.register_matchup(mid, deck, deck, SessionConfig(format=rec.format))
            try:
                timeline = list(rec.walk(self._backend, 1, mid, metadata, oracle=True))
                self._backend.clone_slot(1, 0)
            finally:
                self._backend.drop_slot(1)
            self._matchup_id = mid
            self.deck_path = rec.deck0_path
            self.deck = deck
            self.starting_life = self._deck_starting_life(deck)
            self.encoder = StateEncoder(self.catalog, starting_life=self.starting_life)
            self.seat_controllers = [rec.seat0, rec.seat1]
            self.seed = rec.seed
            self._human_seats_played = set(rec.human_seats)
            self._auto_saved_this_game = True
            self.last_saved_kifu = {"kifu_id": rec.kifu_id, "decisions": len(rec.actions)}

            self.history = HistoryTracker(self.catalog)
            self.action_history = []
            self.action_log = []
            self.frames = []
            self._last_known_hand = {0: [], 1: []}
            self._last_known_arsenal = {0: [], 1: []}

            res = timeline[0][0]
            res.slot = 0
            self.trace = ReplayTrace.start(metadata, res)
            self._sync_history(res)
            self.current_step = res
            self.frames.append(self._build_frame(res, allow_search=False))
            for (_, act_idx), (nxt, _) in pairwise(timeline):
                assert act_idx is not None
                prev_frame = self.frames[-1]
                actor = res.active_actor if res.active_actor is not None else 0
                chosen_info = next(
                    (a for a in prev_frame["evaluation"]["actions"] if a["idx"] == act_idx),
                    None,
                )
                prev_frame["chosen_action_idx"] = act_idx
                self.action_log.append(
                    {
                        "step": len(self.action_history),
                        "turn": res.turn,
                        "phase": res.phase,
                        "actor": actor,
                        "controller": self.seat_controllers[actor],
                        "action_idx": act_idx,
                        "title": chosen_info["title"] if chosen_info else f"Action #{act_idx}",
                        "subtitle": chosen_info["subtitle"] if chosen_info else "",
                        "category": chosen_info["category"] if chosen_info else "other",
                        "prob": chosen_info["prob"] if chosen_info else None,
                        "rank": chosen_info["rank"] if chosen_info else None,
                        "is_top": chosen_info["is_top"] if chosen_info else False,
                        "is_heuristic_pick": chosen_info["is_heuristic_pick"] if chosen_info else False,
                        "bottom_win_prob": prev_frame["evaluation"]["bottom_win_prob"],
                    }
                )
                self.action_history.append(act_idx)
                nxt.slot = 0
                self.trace.append(res, act_idx, nxt)
                res = nxt
                self._sync_history(res)
                self.current_step = res
                self.frames.append(self._build_frame(res, allow_search=False))
            self.image_cache.prewarm_cards([self.deck.hero, *self.deck.pool])
            return self._response_payload(view_frame_idx=0)

    def train_from_saved_kifus(
        self,
        *,
        base_checkpoint: str | None = None,
        kifu_ids: list[str] | None = None,
        mode: str = "human_and_winner",
        epochs: int = 8,
        lr: float = 1e-4,
        kl_coef: float = 0.15,
        switch_to_new: bool = True,
    ) -> dict[str, Any]:
        with self._lock:
            if self.serving:
                raise PermissionError("Training disabled during inference")
            if kifu_ids:
                records = [load_kifu(kid, kifu_dir=self.kifu_dir) for kid in kifu_ids]
            else:
                items = list_kifus(self.kifu_dir, strict=True)
                records = [load_kifu(it["kifu_id"], kifu_dir=self.kifu_dir) for it in items]
            if not records:
                raise ValueError("保存済みの棋譜がありません。対戦して棋譜を保存してから学習してください。")

            _, base, _, _ = _parse_mcts_spec(base_checkpoint or self.advisor_spec)
            if base in ("human", "heuristic", "random", ""):
                ckpts = discover_checkpoints()
                if not ckpts:
                    raise ValueError("ベースとなる学習済みモデル (.pt) が見つかりません。")
                base = ckpts[0]

            cfg = KifuTrainConfig(
                mode=mode,
                epochs=max(1, min(int(epochs), 40)),
                lr=float(lr),
                kl_coef=max(0.0, float(kl_coef)),
            )
            summary = train_from_kifus(
                base,
                records,
                self.catalog,
                out_dir=self.kifu_out_dir,
                binary=self.binary,
                config=cfg,
            )
            self.last_train_summary = summary

            # Clear cached weights for overwritten `best.pt` so hot-reload picks up new weights
            self._model_cache.pop(summary["latest_checkpoint"], None)
            self._model_cache.pop(summary["saved_checkpoint"], None)
            self._cycle_cache.clear()

            if switch_to_new:
                new_ckpt = summary["saved_checkpoint"]
                m_adv, _, _, _ = _parse_agent_prefix(self.advisor_spec)
                self.advisor_spec = f"{m_adv}:{new_ckpt}" if m_adv in ("mcts", "cycle") else new_ckpt
                if self.seat_controllers[1] != "human":
                    m1, _, _, _ = _parse_agent_prefix(self.seat_controllers[1])
                    self.seat_controllers[1] = f"{m1}:{new_ckpt}" if m1 in ("mcts", "cycle") else new_ckpt
                elif self.seat_controllers[0] != "human":
                    m0, _, _, _ = _parse_agent_prefix(self.seat_controllers[0])
                    self.seat_controllers[0] = f"{m0}:{new_ckpt}" if m0 in ("mcts", "cycle") else new_ckpt
                if self.current_step is not None and self.frames:
                    self.frames[-1] = self._build_frame(self.current_step)

            return {
                "summary": summary,
                "config": self.get_config(),
                "state": self._response_payload(),
            }

    def undo(self, steps: int = 1, *, to_human: bool = False) -> dict[str, Any]:
        with self._lock:
            cur_len = len(self.action_history)
            if cur_len == 0:
                return self._response_payload()
            if to_human and any(c == "human" for c in self.seat_controllers):
                target = max(0, cur_len - 1)
                for idx in range(cur_len - 1, -1, -1):
                    actor = self.frames[idx]["active_actor"]
                    if actor is not None and self.seat_controllers[actor] == "human":
                        target = idx
                        break
                return self.branch_to(target)
            target = max(0, cur_len - max(1, steps))
            return self.branch_to(target)

    def branch_to(self, target_step: int) -> dict[str, Any]:
        with self._lock:
            clamped = max(0, min(int(target_step), len(self.action_history)))
            replay_actions = self.action_history[:clamped]
            del self.trace.choices[clamped:]
            del self.trace.states[clamped + 1:]

            self.history = HistoryTracker(self.catalog)
            self.action_history = []
            self.action_log = self.action_log[:clamped]
            self.frames = self.frames[: clamped + 1] if len(self.frames) > clamped else []
            self._last_known_hand = {0: [], 1: []}
            self._last_known_arsenal = {0: [], 1: []}

            res = self._backend.reset(
                0, self._matchup_id, self.seed, include_view=True, include_oracle=True
            )
            self._sync_history(res)
            for a in replay_actions:
                self.action_history.append(a)
                res = self._backend.step(0, a, include_view=True, include_oracle=True)
                self._sync_history(res)
            self.current_step = res
            if self.frames:
                self.frames[-1] = self._build_frame(res)
            else:
                self.frames.append(self._build_frame(res))
            return self._response_payload()

    def _sync_history(self, res: StepResult) -> None:
        view = res.view or {}
        zones = view.get("zones") or {}
        actor = res.active_actor if res.active_actor is not None else 0
        dc_self = int((zones.get("self_deck") or {}).get("count", 0))
        dc_opp = int((zones.get("opp_deck") or {}).get("count", 0))
        deck_counts = (dc_self, dc_opp) if actor == 0 else (dc_opp, dc_self)
        self.history.update(res.events, deck_counts=deck_counts)

    def _select_action_for_spec(self, spec: str, res: StepResult) -> int:
        if spec == "heuristic":
            return self._heuristic.select_action(res, self.history)
        if spec == "random":
            return self._random.select_action(res, self.history)
        mode, base_spec, dets, sims = _parse_agent_prefix(spec)
        model = self._get_neural_model(spec)
        if model is None:
            return self._heuristic.select_action(res, self.history)
        if mode == "cycle":
            agent = self._cycle_cache.get(base_spec)
            if agent is None:
                agent = CycleLookaheadAgent(model, self.encoder, device="cpu")
                self._cycle_cache[base_spec] = agent
            return agent.select_action_with_backend(self._backend, 0, res, self.history)
        if mode == "mcts":
            searcher = DeterminizedMCTSAgent(
                model,
                self.encoder,
                device="cpu",
                config=SearchConfig(num_determinizations=dets, sims_per_det=sims),
            )
            return searcher.search(self._backend, 0, res, self.history).best_action
        obs = self.encoder.encode(res, self.history)
        with torch.inference_mode():
            logits, _, _, _ = model(
                torch.from_numpy(obs.global_vec).unsqueeze(0),
                torch.from_numpy(obs.entity_card_ids).long().unsqueeze(0),
                torch.from_numpy(obs.entity_state_feats).unsqueeze(0),
                torch.from_numpy(obs.entity_mask).unsqueeze(0),
                torch.from_numpy(obs.action_kinds).long().unsqueeze(0),
                torch.from_numpy(obs.action_obj_slots).long().unsqueeze(0),
                torch.from_numpy(obs.action_params).unsqueeze(0),
                torch.from_numpy(obs.action_mask).unsqueeze(0),
            )
            return int(torch.argmax(logits[0]).item())

    def _evaluate_step(
        self, res: StepResult, oid_map: dict[int, dict[str, Any]], *, allow_search: bool = True
    ) -> dict[str, Any]:
        actor = res.active_actor if res.active_actor is not None else 0
        persp = self.perspective
        sign = 1.0 if actor == persp else -1.0

        if res.done or res.num_actions == 0:
            if res.winner is None:
                b_wp = 0.5
            else:
                b_wp = 1.0 if res.winner == persp else 0.0
            return {
                "advisor": self.advisor_spec,
                "has_neural": self._get_neural_model(self.advisor_spec) is not None,
                "actor": actor,
                "pub_value": round((b_wp * 2.0 - 1.0) * sign, 4),
                "oracle_value": round((b_wp * 2.0 - 1.0) * sign, 4),
                "bottom_win_prob": round(b_wp, 4),
                "bottom_oracle_win_prob": round(b_wp, 4),
                "expected_life_diff": 0.0,
                "remaining_turns": 0.0,
                "entropy": 0.0,
                "max_entropy": 0.0,
                "heuristic_pick": None,
                "actions": [],
            }

        heuristic_pick = self._heuristic.select_action(res, self.history)
        is_mcts_adv, _, adv_dets, adv_sims = _parse_mcts_spec(self.advisor_spec)
        model = self._get_neural_model(self.advisor_spec)
        num_act = res.num_actions
        search_stats_by_idx: dict[int, Any] = {}
        search_meta: dict[str, Any] | None = None

        if model is not None:
            obs = self.encoder.encode(res, self.history)
            oracle_vec = (
                self.encoder.encode_oracle(res) if model.config.oracle_dim > 0 else None
            )
            with torch.inference_mode():
                logits, val, pub_v, aux = model(
                    torch.from_numpy(obs.global_vec).unsqueeze(0),
                    torch.from_numpy(obs.entity_card_ids).long().unsqueeze(0),
                    torch.from_numpy(obs.entity_state_feats).unsqueeze(0),
                    torch.from_numpy(obs.entity_mask).unsqueeze(0),
                    torch.from_numpy(obs.action_kinds).long().unsqueeze(0),
                    torch.from_numpy(obs.action_obj_slots).long().unsqueeze(0),
                    torch.from_numpy(obs.action_params).unsqueeze(0),
                    torch.from_numpy(obs.action_mask).unsqueeze(0),
                    oracle_vec=(
                        torch.from_numpy(oracle_vec).unsqueeze(0)
                        if oracle_vec is not None
                        else None
                    ),
                )
                valid_logits = logits[0, :num_act]
                probs = torch.softmax(valid_logits, dim=-1).cpu().numpy()
                raw_logits = valid_logits.cpu().numpy()
                pub_val_f = float(pub_v[0].item())
                oracle_val_f = float(val[0].item())
                aux_life_f = float(aux[0, 0].item()) * self.starting_life
                aux_turns_f = max(0.0, float(aux[0, 1].item()) * 20.0)
                ent = float(-sum(p * math.log(max(float(p), 1e-12)) for p in probs))

            if is_mcts_adv and allow_search and num_act > 1:
                searcher = DeterminizedMCTSAgent(
                    model,
                    self.encoder,
                    device="cpu",
                    config=SearchConfig(num_determinizations=adv_dets, sims_per_det=adv_sims),
                )
                sres = searcher.search(self._backend, 0, res, self.history)
                if not sres.skipped_search:
                    search_stats_by_idx = {a.action_idx: a for a in sres.actions}
                    pub_val_f = sres.root_value
                    search_meta = {
                        "total_sims": sres.total_sims,
                        "determinizations": sres.determinizations,
                    }
        else:
            probs = [1.0 if i == heuristic_pick else 0.0 for i in range(num_act)]
            raw_logits = [1.0 if i == heuristic_pick else 0.0 for i in range(num_act)]
            pub_val_f = 0.0
            oracle_val_f = 0.0
            aux_life_f = 0.0
            aux_turns_f = 0.0
            ent = 0.0

        best_logit = max(float(x) for x in raw_logits) if num_act > 0 else 0.0
        if search_stats_by_idx:
            order = sorted(
                range(num_act),
                key=lambda i: (
                    -search_stats_by_idx[i].visits,
                    -search_stats_by_idx[i].q_value,
                    -float(probs[i]),
                    i,
                ),
            )
        else:
            order = sorted(range(num_act), key=lambda i: (-float(probs[i]), -float(raw_logits[i]), i))
        rank_of = {idx: r + 1 for r, idx in enumerate(order)}

        enriched_actions: list[dict[str, Any]] = []
        for i in order:
            act = res.legal_actions[i]
            formatted = self._format_action(act, oid_map, res)
            prior_f = float(probs[i])
            s_stat = search_stats_by_idx.get(i)
            prob_f = float(s_stat.visit_share) if s_stat is not None else prior_f
            logit_f = float(raw_logits[i])
            entry_dict: dict[str, Any] = {
                "idx": i,
                "kind": act.get("kind", "other"),
                "obj1": act.get("obj1"),
                "obj2": act.get("obj2"),
                "obj3": act.get("obj3"),
                "as_instant": bool(act.get("as_instant", False)),
                "rel_player": act.get("rel_player"),
                "num_param": act.get("num_param"),
                "flag_param": act.get("flag_param"),
                "prob": round(prob_f, 4),
                "prior_prob": round(prior_f, 4),
                "logit": round(logit_f, 3),
                "delta_logit": round(logit_f - best_logit, 3),
                "rank": rank_of[i],
                "is_top": rank_of[i] == 1,
                "is_heuristic_pick": i == heuristic_pick,
                **formatted,
            }
            if s_stat is not None:
                entry_dict["search_visits"] = s_stat.visits
                entry_dict["search_win_prob"] = round(s_stat.win_prob, 4)
            enriched_actions.append(entry_dict)

        b_pub = max(0.0, min(1.0, (pub_val_f * sign + 1.0) / 2.0))
        b_ora = max(0.0, min(1.0, (oracle_val_f * sign + 1.0) / 2.0))
        return {
            "advisor": self.advisor_spec,
            "has_neural": model is not None,
            "search": search_meta,
            "actor": actor,
            "pub_value": round(pub_val_f, 4),
            "oracle_value": round(oracle_val_f, 4),
            "bottom_pub_value": round(pub_val_f * sign, 4),
            "bottom_oracle_value": round(oracle_val_f * sign, 4),
            "bottom_win_prob": round(b_pub, 4),
            "bottom_oracle_win_prob": round(b_ora, 4),
            "expected_life_diff": round(aux_life_f * sign, 1),
            "remaining_turns": round(aux_turns_f, 1),
            "entropy": round(ent, 3),
            "max_entropy": round(math.log(max(num_act, 1)), 3),
            "heuristic_pick": heuristic_pick,
            "actions": enriched_actions,
        }

    def _format_action(
        self,
        act: dict[str, Any],
        oid_map: dict[int, dict[str, Any]],
        res: StepResult,
    ) -> dict[str, Any]:
        kind = str(act.get("kind", "other"))
        o1 = act.get("obj1")
        o2 = act.get("obj2")
        o1_item = oid_map.get(int(o1)) if o1 is not None else None
        o2_item = oid_map.get(int(o2)) if o2 is not None else None
        card = o1_item.get("card") if o1_item else None
        cname = card["name"] if card else (f"Obj #{o1}" if o1 is not None else "")
        color_tag = f" ({card['color'][0].upper()})" if (card and card.get("color")) else ""
        full_card = f"{cname}{color_tag}" if cname else ""

        def stat_str(c: dict[str, Any] | None) -> str:
            if not c:
                return ""
            parts: list[str] = []
            if c.get("cost") is not None:
                parts.append(f"Cost {c['cost']}")
            if c.get("pitch") is not None:
                parts.append(f"Pitch {c['pitch']}")
            if c.get("power") is not None:
                parts.append(f"⚔{c['power']}")
            if c.get("defense") is not None:
                parts.append(f"🛡{c['defense']}")
            return " · ".join(parts)

        if kind == "pass":
            combat = (res.view or {}).get("combat")
            sub = (
                f"Combat ({combat.get('step')}) で優先権をパス"
                if isinstance(combat, dict)
                else "優先権をパス"
            )
            return {"category": "pass", "title": "Pass（パス）", "subtitle": sub, "card": None}
        if kind == "play_card":
            inst = " [Instant]" if act.get("as_instant") else ""
            from_zone = o1_item.get("zone", "") if o1_item else ""
            z_hint = " [Arsenal]" if "arsenal" in from_zone else ""
            is_dreact = bool(card and "Defense Reaction" in (card.get("types") or []))
            cat = "defend" if is_dreact else "play"
            verb = "Defense Reaction" if is_dreact else "Play"
            return {
                "category": cat,
                "title": f"{verb}: {full_card}{z_hint}{inst}",
                "subtitle": stat_str(card),
                "card": card,
            }
        if kind == "attack_weapon":
            return {
                "category": "attack",
                "title": f"Weapon Attack: {cname}",
                "subtitle": stat_str(card),
                "card": card,
            }
        if kind == "activate_ability":
            idx = act.get("num_param")
            t2 = f" → {o2_item['card']['name']}" if (o2_item and o2_item.get("card")) else ""
            return {
                "category": "ability",
                "title": f"Activate: {cname}{t2}",
                "subtitle": f"Ability #{idx}" if idx is not None else "起動効果",
                "card": card,
            }
        if kind == "defend_card":
            from_zone = o1_item.get("zone", "") if o1_item else ""
            z_hint = " [Equip]" if any(s in from_zone for s in ("head", "chest", "arms", "legs")) else ""
            return {
                "category": "defend",
                "title": f"Defend: {full_card}{z_hint}",
                "subtitle": stat_str(card),
                "card": card,
            }
        if kind == "defend_done":
            return {
                "category": "pass",
                "title": "Defend Done（防御確定）",
                "subtitle": "これ以上防御せずリアクションへ進む",
                "card": None,
            }
        if kind == "pitch_card":
            p_val = card.get("pitch") if card else None
            return {
                "category": "pitch",
                "title": f"Pitch: {full_card}",
                "subtitle": f"+{p_val}⚡ リソース生成" if p_val else stat_str(card),
                "card": card,
            }
        if kind == "arsenal_put":
            return {
                "category": "arsenal",
                "title": f"Arsenal: {full_card}",
                "subtitle": f"アーセナルに伏せる ({stat_str(card)})",
                "card": card,
            }
        if kind == "arsenal_skip":
            return {
                "category": "pass",
                "title": "Arsenal Skip（伏せない）",
                "subtitle": "アーセナルに置かずターン終了",
                "card": None,
            }
        if kind == "pitch_return_pick":
            return {
                "category": "pitch",
                "title": f"Bottom of Deck: {full_card}",
                "subtitle": "ピッチしたカードを山札の一番下に戻す順番",
                "card": card,
            }
        if kind == "opt_pick":
            top = bool(act.get("flag_param"))
            dest = "山札トップ (Top)" if top else "山札ボトム (Bottom)"
            return {
                "category": "choice",
                "title": f"Opt → {dest}: {full_card}",
                "subtitle": stat_str(card),
                "card": card,
            }
        if kind == "pick_may":
            yes = bool(act.get("flag_param"))
            return {
                "category": "choice",
                "title": "Yes（実行する）" if yes else "No（実行しない）",
                "subtitle": "任意効果（May）の選択",
                "card": None,
            }
        if kind == "pick_mode":
            return {
                "category": "choice",
                "title": f"Mode #{act.get('num_param')}",
                "subtitle": "モード選択",
                "card": None,
            }
        if kind == "pick_trigger_start":
            who = "自分 (Me)" if act.get("rel_player") == "me" else "相手 (Opp)"
            return {
                "category": "choice",
                "title": f"Trigger Order: {who} 先行",
                "subtitle": "誘発効果の積み上げ順",
                "card": None,
            }
        if kind == "pick_trigger":
            trig_label = full_card or f"#{act.get('num_param')}"
            return {
                "category": "choice",
                "title": f"Stack Trigger: {trig_label}",
                "subtitle": "誘発効果をスタックに積む",
                "card": card,
            }
        if kind in ("pick_discard_card", "pick_hand_cost_card", "hand_to_deck_pick"):
            return {
                "category": "choice",
                "title": f"{_pretty_token(kind)}: {full_card}",
                "subtitle": stat_str(card),
                "card": card,
            }
        if kind == "pick_shuffle_card":
            is_end = res.phase == "end_phase"
            is_combat = isinstance((res.view or {}).get("combat"), dict)
            if full_card:
                kws = [str(k).lower() for k in ((card or {}).get("keywords") or [])]
                if is_end and any("heave" in k for k in kws):
                    return {
                        "category": "arsenal",
                        "title": f"Heave: {full_card}",
                        "subtitle": f"表向きでアーセナル配置＋トークン生成 ({stat_str(card)})",
                        "card": card,
                    }
                if is_combat:
                    return {
                        "category": "choice",
                        "title": f"Reveal: {full_card}",
                        "subtitle": f"手札から公開して誘発効果を解決 ({stat_str(card)})",
                        "card": card,
                    }
                return {"category": "choice", "title": f"Select Card: {full_card}", "subtitle": stat_str(card), "card": card}
            if is_end:
                return {
                    "category": "pass",
                    "title": "Skip Heave（使用しない）",
                    "subtitle": "Heave を使わず次のステップへ進む",
                    "card": None,
                }
            if is_combat:
                return {
                    "category": "pass",
                    "title": "公開しない（Skip Reveal）",
                    "subtitle": "手札を公開せず誘発効果を終了",
                    "card": None,
                }
            return {"category": "pass", "title": "Confirm Selection（選択完了）", "subtitle": "", "card": None}
        if kind == "cancel_play":
            return {
                "category": "pass",
                "title": "Cancel Play（プレイ取り消し）",
                "subtitle": "コスト支払い等をキャンセルして巻き戻す",
                "card": None,
            }
        return {
            "category": "choice",
            "title": f"{_pretty_token(kind)}{': ' + full_card if full_card else ''}",
            "subtitle": stat_str(card),
            "card": card,
        }

    def _enrich_zone_items(
        self,
        zobj: dict[str, Any] | None,
        zone_name: str,
        oid_map: dict[int, dict[str, Any]],
    ) -> tuple[int, list[dict[str, Any]]]:
        if not isinstance(zobj, dict):
            return 0, []
        count = int(zobj.get("count", 0))
        items_raw = zobj.get("items")
        if not isinstance(items_raw, list):
            return count, []
        enriched: list[dict[str, Any]] = []
        for it in items_raw:
            oid = it.get("oid")
            face_down = bool(it.get("face_down", False))
            # Mask opponent face-down cards defensively while preserving owner-visible face-down arsenal.
            is_opp_zone = zone_name.startswith("opp_")
            cid = None if (face_down and is_opp_zone) else it.get("card_id")
            cinfo = self.card_info(cid) if cid else None
            entry = {
                "oid": oid,
                "card_id": cid,
                "owner": it.get("owner"),
                "tapped": bool(it.get("tapped", False)),
                "face_down": face_down,
                "plus_p": int(it.get("plus_p", 0)),
                "minus_d": int(it.get("minus_d", 0)),
                "zone": zone_name,
                "card": cinfo,
            }
            enriched.append(entry)
            if oid is not None:
                oid_map[int(oid)] = entry
        return count, enriched

    def _build_prompt(self, res: StepResult, evaluation: dict[str, Any]) -> dict[str, Any]:
        if res.done:
            if res.truncated:
                txt = "対局終了（上限ターン／決定数到達により打ち切り）"
            elif res.winner is None:
                txt = "対局終了 — 引き分け (Draw)"
            else:
                who = "あなた (Seat " if res.winner == self.perspective else "相手 (Seat "
                txt = f"対局終了 — {who}{res.winner}) の勝利！"
            return {
                "title": txt,
                "detail": f"Turn {res.turn} · {res.decisions} decisions",
                "kind": "done",
                "source_card": None,
                "source_owner": None,
                "source_label": None,
                "pending_triggers": [],
            }

        actor = res.active_actor if res.active_actor is not None else 0
        is_bottom_turn = actor == self.perspective
        who_label = f"Seat {actor} ({'Bottom / あなた' if is_bottom_turn else 'Top / 相手'})"
        kinds = {a["kind"] for a in evaluation["actions"]}
        view = res.view or {}
        combat = view.get("combat")
        pctx = view.get("prompt_context") or {}
        frame_kind = str(pctx.get("frame_kind") or "")

        # Resolve exact Lean-verified source card & pending triggers causing this prompt
        raw_src = pctx.get("source")
        source_card: dict[str, Any] | None = None
        source_owner: int | None = None
        if isinstance(raw_src, dict) and raw_src.get("card_id"):
            source_card = self.card_info(str(raw_src["card_id"]))
            if raw_src.get("owner") is not None:
                source_owner = int(raw_src["owner"])

        pending_triggers: list[dict[str, Any]] = []
        for tr in pctx.get("pending_triggers") or []:
            if isinstance(tr, dict) and tr.get("card_id"):
                cinfo = self.card_info(str(tr["card_id"]))
                if cinfo is not None:
                    ctrl = int(tr["controller"]) if tr.get("controller") is not None else None
                    pending_triggers.append(
                        {
                            "controller": ctrl,
                            "owner_label": (
                                "あなた" if ctrl == self.perspective else "相手"
                            )
                            if ctrl is not None
                            else "",
                            "card": cinfo,
                        }
                    )

        # For trigger ordering prompts, pending_triggers are the true cause (not background combat attack)
        if frame_kind in ("choose_trigger_start", "choose_trigger_order") and pending_triggers:
            source_card = None
            source_owner = None

        # For End-Phase Heave `choose_shuffle_cards`, identify the Heave card from candidates
        if source_card is None and "pick_shuffle_card" in kinds and res.phase == "end_phase":
            for act in evaluation["actions"]:
                c = act.get("card")
                if c and any("heave" in str(kw).lower() for kw in (c.get("keywords") or [])):
                    source_card = c
                    source_owner = actor
                    break

        def _fmt_card_short(c: dict[str, Any] | None) -> str:
            if not c:
                return ""
            col = f" ({c['color'][0].upper()})" if c.get("color") else ""
            return f"{c['name']}{col}"

        source_label: str | None = None
        if source_card is not None:
            own_tag = (
                ("あなた" if source_owner == self.perspective else "相手")
                if source_owner is not None
                else ""
            )
            prefix = f"[{own_tag}] " if own_tag else ""
            source_label = f"{prefix}{_fmt_card_short(source_card)}"

        def _pack(title: str, detail: str, kind: str) -> dict[str, Any]:
            return {
                "title": title,
                "detail": detail,
                "kind": kind,
                "source_card": source_card,
                "source_owner": source_owner,
                "source_label": source_label,
                "pending_triggers": pending_triggers,
            }

        if "defend_card" in kinds or "defend_done" in kinds:
            is_dom = isinstance(combat, dict) and bool(combat.get("dominate", False))
            hand_used = int(combat.get("defending_from_hand") or 0) if isinstance(combat, dict) else 0
            if is_dom:
                detail = (
                    f"DOMINATE 攻撃：手札防御（DR 含む）は合計 1 枚まで（使用済み {hand_used}/1）。"
                    "手札の Defense Reaction を使う場合は手札から防御せず Defend Done を押してください"
                )
            else:
                detail = "手札・装備から防御カードを選択するか、Defend Done で確定してください"
            return _pack(
                f"{who_label} — 防御ステップ (Defend Step{' · DOMINATE' if is_dom else ''})",
                detail,
                "defend",
            )
        if "pitch_card" in kinds:
            cause = f"「{_fmt_card_short(source_card)}」の" if source_card else ""
            return _pack(
                f"{who_label} — ピッチ支払い (Pitch to Pay Cost)",
                f"{cause}リソースコストを支払うために手札からピッチするカードを選択してください",
                "pitch",
            )
        if "arsenal_put" in kinds or "arsenal_skip" in kinds:
            return _pack(
                f"{who_label} — アーセナル選択 (End Phase)",
                "中央の選択画面または手札からアーセナルに伏せる 1 枚を選ぶか、Skip を選択してください",
                "arsenal",
            )
        if "pitch_return_pick" in kinds:
            return _pack(
                f"{who_label} — ピッチ戻し順 (Pitch Stacking)",
                "中央の選択画面から山札の底へ戻すカードをクリックしてください（先に選んだカードがより下になります）",
                "pitch",
            )
        if "pick_trigger_start" in kinds or "pick_trigger" in kinds:
            trig_names = " / ".join(
                f"[{t['owner_label']}] {_fmt_card_short(t['card'])}" for t in pending_triggers
            )
            detail = (
                f"誘発待ち: {trig_names}"
                if trig_names
                else "同時誘発した効果のスタック積み上げ順を選択してください"
            )
            return _pack(
                f"{who_label} — 誘発効果の順番選択",
                detail,
                "choice",
            )
        if "pick_shuffle_card" in kinds:
            if res.phase == "end_phase":
                cause = f"「{_fmt_card_short(source_card)}」の " if source_card else ""
                return _pack(
                    f"{who_label} — End Phase: Heave 選択",
                    f"{cause}Heave 効果を使うか、Skip Heave を選択してください",
                    "arsenal",
                )
            if isinstance(combat, dict):
                cause = f"「{_fmt_card_short(source_card)}」の効果: " if source_card else ""
                return _pack(
                    f"{who_label} — 誘発効果: 手札公開選択",
                    f"{cause}条件に合うカードを手札から公開するか、公開しない（Skip）を選択してください",
                    "choice",
                )
            cause = f"「{_fmt_card_short(source_card)}」の効果: " if source_card else ""
            return _pack(
                f"{who_label} — カード選択",
                f"{cause}中央の選択画面からカードを選ぶか、選択完了を押してください",
                "choice",
            )
        if "opt_pick" in kinds:
            cause = f"「{_fmt_card_short(source_card)}」の " if source_card else ""
            return _pack(
                f"{who_label} — Opt 選択",
                f"{cause}見たカードを山札の上 (Top) か下 (Bottom) に置きます",
                "choice",
            )
        if "pick_may" in kinds:
            cause = f"「{_fmt_card_short(source_card)}」の任意効果: " if source_card else ""
            return _pack(
                f"{who_label} — 任意効果 (May)",
                f"{cause}効果を実行する (Yes) か見送る (No) か選択してください",
                "choice",
            )
        if "pick_object_target" in kinds:
            cause = f"「{_fmt_card_short(source_card)}」の対象選択: " if source_card else ""
            return _pack(
                f"{who_label} — 対象選択 (Target)",
                f"{cause}効果の対象にするカードを選択してください",
                "choice",
            )
        if isinstance(combat, dict):
            cstep = str(combat.get("step", ""))
            return _pack(
                f"{who_label} — 戦闘優先権 ({cstep.title()} Step)",
                "リアクション・インスタント・起動効果を使用するか Pass してください",
                "combat",
            )
        return _pack(
            f"{who_label} — 優先権 ({_pretty_token(res.phase)})",
            "カードのプレイ・武器攻撃・能力起動、または Pass を選択してください",
            "priority",
        )

    def _build_frame(self, res: StepResult, *, allow_search: bool = True) -> dict[str, Any]:
        actor = res.active_actor if res.active_actor is not None else 0
        persp = self.perspective
        same_as_actor = actor == persp

        view = res.view or {}
        zones_raw = view.get("zones") or {}
        oracle = res.oracle or {}
        oid_map: dict[int, dict[str, Any]] = {}

        # Enrich all visible zones first so `oid_map` has every visible ObjId
        zone_names = (
            "hero",
            "head",
            "chest",
            "arms",
            "legs",
            "weapon",
            "permanent",
            "hand",
            "arsenal",
            "pitch",
            "graveyard",
            "banished",
            "deck",
        )
        side_data: dict[str, dict[str, Any]] = {"self": {}, "opp": {}}
        for prefix in ("self", "opp"):
            for zn in zone_names:
                full_name = f"{prefix}_{zn}"
                cnt, items = self._enrich_zone_items(zones_raw.get(full_name), full_name, oid_map)
                side_data[prefix][zn] = {"count": cnt, "items": items}

        _, combat_items = self._enrich_zone_items(zones_raw.get("combat_chain"), "combat_chain", oid_map)
        _, stack_items = self._enrich_zone_items(zones_raw.get("stack"), "stack", oid_map)

        # Selection choices & visible deck top
        sel_choices: list[dict[str, Any]] = []
        for item in view.get("selection_choices") or []:
            oid = item.get("oid")
            cid = item.get("card_id")
            cinfo = self.card_info(cid)
            entry = {"oid": oid, "card_id": cid, "zone": "selection", "card": cinfo}
            sel_choices.append(entry)
            if oid is not None and int(oid) not in oid_map:
                oid_map[int(oid)] = entry

        deck_top_raw = view.get("deck_top")
        deck_top = None
        if isinstance(deck_top_raw, dict):
            oid = deck_top_raw.get("oid")
            cid = deck_top_raw.get("card_id")
            cinfo = self.card_info(cid)
            deck_top = {"oid": oid, "card_id": cid, "zone": "deck_top", "card": cinfo}
            if oid is not None and int(oid) not in oid_map:
                oid_map[int(oid)] = deck_top

        # Build seat-indexed boards (seat 0 and seat 1)
        def make_seat_board(seat_id: int) -> dict[str, Any]:
            is_actor = seat_id == actor
            prefix = "self" if is_actor else "opp"
            z = side_data[prefix]
            life = int(view.get("self_life" if is_actor else "opp_life", 0))
            ap = int(view.get("self_ap" if is_actor else "opp_ap", 0))
            res_p = int(view.get("self_res" if is_actor else "opp_res", 0))
            chi = int(view.get("self_chi", 0)) if is_actor else 0

            # Always capture true revealed hand/arsenal internally so toggling `reveal_opponent`
            # works seamlessly on both live and historical frames (redacted in `_response_payload`).
            hand_cnt = z["hand"]["count"]
            if is_actor and z["hand"]["items"]:
                true_hand_items = z["hand"]["items"]
            elif not is_actor and isinstance(oracle.get("opp_hand"), list):
                true_hand_items = [
                    {
                        "oid": None,
                        "card_id": cid,
                        "owner": seat_id,
                        "tapped": False,
                        "face_down": False,
                        "plus_p": 0,
                        "minus_d": 0,
                        "zone": "hand",
                        "card": self.card_info(cid),
                    }
                    for cid in oracle["opp_hand"]
                ]
            else:
                true_hand_items = z["hand"]["items"]

            ars_cnt = z["arsenal"]["count"]
            if is_actor and z["arsenal"]["items"]:
                true_ars_items = z["arsenal"]["items"]
            elif not is_actor and isinstance(oracle.get("opp_arsenal"), list) and oracle["opp_arsenal"]:
                raw_opp_ars = z["arsenal"]["items"]
                true_ars_items = [
                    {
                        "oid": raw_opp_ars[i].get("oid") if i < len(raw_opp_ars) else None,
                        "card_id": cid,
                        "owner": seat_id,
                        "tapped": False,
                        "face_down": (
                            bool(raw_opp_ars[i].get("face_down", True))
                            if i < len(raw_opp_ars)
                            else True
                        ),
                        "plus_p": 0,
                        "minus_d": 0,
                        "zone": "arsenal",
                        "card": self.card_info(cid),
                    }
                    for i, cid in enumerate(oracle["opp_arsenal"])
                ]
            else:
                true_ars_items = z["arsenal"]["items"]

            pitch_stack = [self.card_info(cid) for cid in self.history.self_pitch_stack(seat_id)]
            return {
                "seat": seat_id,
                "controller": self.seat_controllers[seat_id],
                "is_active_player": res.active_player == seat_id,
                "has_priority": (not res.done) and (res.active_actor == seat_id),
                "life": life,
                "ap": ap,
                "resources": res_p,
                "chi": chi,
                "hero": z["hero"]["items"],
                "equipment": {
                    "head": z["head"]["items"],
                    "chest": z["chest"]["items"],
                    "arms": z["arms"]["items"],
                    "legs": z["legs"]["items"],
                },
                "weapon": z["weapon"]["items"],
                "permanent": z["permanent"]["items"],
                "hand": {"count": hand_cnt, "items": true_hand_items, "revealed": True},
                "arsenal": {"count": ars_cnt, "items": true_ars_items},
                "pitch": z["pitch"],
                "graveyard": z["graveyard"],
                "banished": z["banished"],
                "deck": {"count": z["deck"]["count"]},
                "pitch_stack": pitch_stack,
            }

        bottom_board = make_seat_board(persp)
        top_board = make_seat_board(1 - persp)

        # Combat chain details
        combat_raw = view.get("combat")
        combat_info = None
        if isinstance(combat_raw, dict):
            atk_p = combat_raw.get("attack_power")
            tot_d = int(combat_raw.get("total_defense") or 0)
            leaking = max(0, int(atk_p) - tot_d) if atk_p is not None else None
            # Split combat_chain cards into attacker (active_player) vs defender
            atk_owner = res.active_player
            attacking = [it for it in combat_items if it.get("owner") == atk_owner]
            defending = [it for it in combat_items if it.get("owner") != atk_owner]
            combat_info = {
                "step": combat_raw.get("step"),
                "links": int(combat_raw.get("links") or 0),
                "attack_power": atk_p,
                "total_defense": tot_d,
                "leaking": leaking,
                "dominate": bool(combat_raw.get("dominate", False)),
                "overpower": bool(combat_raw.get("overpower", False)),
                "go_again": bool(combat_raw.get("go_again", False)),
                "crush": bool(combat_raw.get("crush", False)),
                "defending_from_hand": int(combat_raw.get("defending_from_hand") or 0),
                "attacking": attacking,
                "defending": defending,
                "all_items": combat_items,
            }

        evaluation = self._evaluate_step(res, oid_map, allow_search=allow_search)
        prompt = self._build_prompt(res, evaluation)

        return {
            "step_index": len(self.action_history),
            "turn": res.turn,
            "phase": res.phase,
            "decisions": res.decisions,
            "done": res.done,
            "truncated": res.truncated,
            "result": res.result,
            "winner": res.winner,
            "active_player": res.active_player,
            "active_actor": res.active_actor,
            "perspective": persp,
            "same_as_actor": same_as_actor,
            "bottom": bottom_board,
            "top": top_board,
            "combat": combat_info,
            "stack": stack_items,
            "selection_choices": sel_choices,
            "deck_top": deck_top,
            "prompt": prompt,
            "evaluation": evaluation,
            "chosen_action_idx": None,
        }

    def _response_payload(self, view_frame_idx: int | None = None) -> dict[str, Any]:
        total = len(self.frames)
        if view_frame_idx is None or view_frame_idx >= total - 1:
            idx = max(0, total - 1)
            is_live = True
        else:
            idx = max(0, int(view_frame_idx))
            is_live = idx == total - 1

        raw_frame = self.frames[idx]
        # Apply live `reveal_opponent` visibility cleanly on both live and historical frames
        if self.reveal_opponent:
            frame = raw_frame
        else:
            top_raw = raw_frame["top"]
            top_hidden = {
                **top_raw,
                "pitch_stack": [],
                "hand": {
                    "count": top_raw["hand"]["count"],
                    "items": [
                        {"oid": None, "face_down": True, "zone": "hand", "card": None}
                        for _ in range(top_raw["hand"]["count"])
                    ],
                    "revealed": False,
                },
                "arsenal": {
                    "count": top_raw["arsenal"]["count"],
                    "items": [
                        {"oid": None, "face_down": True, "zone": "arsenal", "card": None}
                        for _ in range(top_raw["arsenal"]["count"])
                    ],
                },
            }
            frame = {**raw_frame, "top": top_hidden}
        timeline = [
            {
                "step": i,
                "turn": f["turn"],
                "phase": f["phase"],
                "actor": f["active_actor"],
                "bottom_win_prob": f["evaluation"]["bottom_win_prob"],
                "bottom_oracle_win_prob": f["evaluation"]["bottom_oracle_win_prob"],
                "bottom_life": f["bottom"]["life"],
                "top_life": f["top"]["life"],
                "entropy": f["evaluation"]["entropy"],
            }
            for i, f in enumerate(self.frames)
        ]

        active_actor = frame["active_actor"]
        active_is_human = (
            is_live
            and (not frame["done"])
            and active_actor is not None
            and self.seat_controllers[active_actor] == "human"
        )
        return {
            "is_live": is_live,
            "view_frame_idx": idx,
            "total_frames": total,
            "active_is_human": active_is_human,
            "settings": {
                "deck_path": self.deck_path,
                "deck_name": self.deck.name,
                "seat0": self.seat_controllers[0],
                "seat1": self.seat_controllers[1],
                "advisor": self.advisor_spec,
                "seed": self.seed,
                "perspective": self.perspective,
                "reveal_opponent": self.reveal_opponent,
                "show_oracle_value": self.show_oracle_value,
            },
            "frame": frame,
            "timeline": timeline,
            "action_log": self.action_log[-80:],
            "last_saved_kifu": self.last_saved_kifu,
            "last_train_summary": self.last_train_summary,
        }
