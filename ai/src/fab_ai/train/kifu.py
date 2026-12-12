"""Kifu (game replay) persistence, deterministic reconstruction, and KL-anchored fine-tuning."""

from __future__ import annotations

import copy
import datetime as dt
import json
import re
import time
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Literal, Self

import numpy as np
import torch
import torch.nn.functional as F
from pydantic import BaseModel, Field, StrictInt, model_validator

from fab_ai.agents.neural import select_device
from fab_ai.cards.catalog import CardCatalog
from fab_ai.decks.fabrary import DeckDefinition, load_deck_file
from fab_ai.encoding.history import HistoryTracker
from fab_ai.encoding.state import EncodedObservation, StateEncoder
from fab_ai.env.backend import (
    DEFAULT_SERVER_BIN,
    REPO_ROOT,
    SessionConfig,
    StepResult,
    SubprocessFabBackend,
)
from fab_ai.env.replay import ReplayIdentity, ReplayTrace, identity, state_key
from fab_ai.model.network import FabPolicyValueNet, ModelConfig

DEFAULT_KIFU_DIR = REPO_ROOT / "replays" / "kifu"
DEFAULT_KIFU_OUT_DIR = REPO_ROOT / "runs" / "kifu_ft"
SAFE_KIFU_ID_RE = re.compile(r"^[A-Za-z0-9_.-]{1,120}$")


class KifuRecord(BaseModel):
    """Lossless deterministic Flesh and Blood match replay record."""

    schema_version: StrictInt = Field(default=1, ge=1, le=2)
    replay: ReplayTrace | None = None
    kifu_id: str
    created_at: str
    format: str = "silver_age"
    deck0_path: str
    deck1_path: str
    deck_name: str = ""
    seed: int = Field(strict=True, ge=0, lt=2**64)
    seat0: str
    seat1: str
    advisor: str = ""
    human_seats: list[int] = Field(default_factory=list)
    done: bool = False
    truncated: bool = False
    result: str = "ongoing"
    winner: int | None = None
    turns: int = 1
    decisions: StrictInt = Field(default=0, ge=0)
    final_life: list[int] = Field(default_factory=lambda: [20, 20])
    actions: list[StrictInt] = Field(default_factory=list)
    moves: list[dict[str, Any]] = Field(default_factory=list)
    note: str = ""
    usage: Literal["local", "private_review"] = "local"

    @model_validator(mode="after")
    def validate_trace(self) -> Self:
        if (self.schema_version == 2) != (self.replay is not None):
            raise ValueError("Replay metadata does not match schema")
        if self.decisions != len(self.actions):
            raise ValueError("Replay decision count mismatch")
        if self.replay is not None:
            if self.replay.identity.seed != self.seed:
                raise ValueError("Replay seed mismatch")
            if (
                len(self.replay.states) != self.decisions + 1
                or len(self.replay.choices) != self.decisions
            ):
                raise ValueError("Incomplete replay trace")
        return self

    def walk(
        self,
        backend: SubprocessFabBackend,
        slot: int,
        matchup: int,
        metadata: ReplayIdentity,
        *,
        oracle: bool,
    ) -> Iterator[tuple[StepResult, int | None]]:
        """Check each transition before yielding it, including the last boundary."""
        self.validate_trace()
        trace = self.replay
        if trace is not None and trace.identity != metadata:
            raise ValueError("Incompatible replay engine, rules, cards or decks")
        state = backend.reset(slot, matchup, self.seed, include_view=True, include_oracle=oracle)
        if trace is not None and trace.states[0] != state_key(state):
            raise ValueError("Replay step 0: initial state mismatch")
        for step, index in enumerate(self.actions):
            if state.done or not 0 <= index < state.num_actions:
                raise ValueError(f"Replay step {step + 1}: invalid action index")
            if self.moves and (
                len(self.moves) != self.decisions
                or self.moves[step].get("actor") != state.active_actor
                or self.moves[step].get("action_idx") != index
            ):
                raise ValueError(f"Replay step {step + 1}: move mismatch")
            if trace is not None:
                index = trace.resolve(state, step)
            try:
                after = backend.step(slot, index, include_view=True, include_oracle=oracle)
            except RuntimeError as exc:
                raise ValueError(f"Replay step {step + 1}: engine rejected action") from exc
            if trace is not None and trace.states[step + 1] != state_key(after):
                raise ValueError(f"Replay step {step + 1}: state mismatch")
            yield state, index
            state = after
        if (self.done, self.truncated, self.result, self.winner, self.turns) != (
            state.done,
            state.truncated,
            state.result,
            state.winner,
            state.turn,
        ):
            raise ValueError(f"Replay step {self.decisions}: result mismatch")
        yield state, None


@dataclass(slots=True)
class KifuSample:
    """One reconstructed decision sample from a saved kifu."""

    obs: EncodedObservation
    oracle: np.ndarray | None
    action: int
    value_target: float
    final_life_diff: float
    remaining_turns: float
    policy_weight: float
    value_weight: float
    is_human: bool


@dataclass(slots=True)
class KifuTrainConfig:
    """Hyperparameters for KL-regularized fine-tuning from saved kifus."""

    mode: str = "human_and_winner"  # "human_and_winner" | "human_only" | "winner_only" | "all"
    epochs: int = 8
    batch_size: int = 128
    lr: float = 1e-4
    weight_decay: float = 1e-4
    kl_coef: float = 0.15  # Anchor to base policy to prevent catastrophic forgetting
    value_coef: float = 0.5
    aux_coef: float = 0.1
    max_grad_norm: float = 0.5
    device: str = "auto"


def _resolve_repo_path(p: str | Path) -> Path:
    path = Path(p)
    return path if path.is_absolute() else REPO_ROOT / path


def make_kifu_id(seed: int, result: str = "ongoing") -> str:
    ts = dt.datetime.now(dt.UTC).astimezone().strftime("%Y%m%d_%H%M%S")
    tag = re.sub(r"[^a-z0-9]+", "", result.lower())[:12] or "game"
    return f"{ts}_s{seed}_{tag}"


def save_kifu(record: KifuRecord, kifu_dir: Path = DEFAULT_KIFU_DIR) -> Path:
    """Save a `KifuRecord` as JSON under `kifu_dir`."""
    kifu_dir.mkdir(parents=True, exist_ok=True)
    if not SAFE_KIFU_ID_RE.match(record.kifu_id):
        raise ValueError(f"Invalid kifu_id: {record.kifu_id}")
    out_path = kifu_dir / f"{record.kifu_id}.json"
    out_path.write_text(record.model_dump_json(indent=2) + "\n", encoding="utf-8")
    return out_path


def load_kifu(kifu_id_or_path: str | Path, kifu_dir: Path = DEFAULT_KIFU_DIR) -> KifuRecord:
    """Load a `KifuRecord` by ID (stem) or file path."""
    cand = Path(kifu_id_or_path)
    if not cand.is_file():
        stem = str(kifu_id_or_path).removesuffix(".json")
        if not SAFE_KIFU_ID_RE.match(stem):
            raise ValueError(f"Invalid kifu_id: {kifu_id_or_path}")
        cand = kifu_dir / f"{stem}.json"
    if not cand.is_file():
        raise FileNotFoundError(f"Kifu not found: {kifu_id_or_path}")
    return KifuRecord.model_validate_json(cand.read_text(encoding="utf-8"))


def list_kifus(kifu_dir: Path = DEFAULT_KIFU_DIR, *, strict: bool = False) -> list[dict[str, Any]]:
    """Return summary dicts for all saved kifus sorted newest-first."""
    if not kifu_dir.exists():
        return []
    out: list[dict[str, Any]] = []
    for p in sorted(kifu_dir.glob("*.json"), key=lambda x: x.stat().st_mtime, reverse=True):
        try:
            rec = KifuRecord.model_validate_json(p.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            if strict:
                raise
            continue
        out.append(
            {
                "kifu_id": rec.kifu_id,
                "path": str(p.relative_to(REPO_ROOT))
                if str(p).startswith(str(REPO_ROOT))
                else str(p),
                "created_at": rec.created_at,
                "deck_name": rec.deck_name,
                "seed": rec.seed,
                "seat0": rec.seat0,
                "seat1": rec.seat1,
                "human_seats": rec.human_seats,
                "done": rec.done,
                "result": rec.result,
                "winner": rec.winner,
                "turns": rec.turns,
                "decisions": len(rec.actions),
                "final_life": rec.final_life,
                "note": rec.note,
            }
        )
    return out


def extract_kifu_samples(
    records: list[KifuRecord],
    catalog: CardCatalog,
    *,
    binary: str | Path = DEFAULT_SERVER_BIN,
    mode: str = "human_and_winner",
    use_oracle: bool = True,
) -> list[KifuSample]:
    """Deterministically replay `records` through `fab-env-server` to build exact training tensors."""
    if not records:
        return []

    # The original practice export predates the usage field. Reserve its UUID namespace.
    if any(
        rec.usage != "local"
        or re.fullmatch(r"[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}", rec.kifu_id)
        for rec in records
    ):
        raise ValueError("Private practice records cannot be used for training")
    samples: list[KifuSample] = []
    matchup_ids: dict[tuple[str, str, str], tuple[int, float, DeckDefinition, DeckDefinition]] = {}
    next_mid = 1

    with SubprocessFabBackend(binary) as backend:
        for rec in records:
            key = (rec.deck0_path, rec.deck1_path, rec.format)
            if key not in matchup_ids:
                d0 = load_deck_file(_resolve_repo_path(rec.deck0_path))
                d1 = load_deck_file(_resolve_repo_path(rec.deck1_path))
                if rec.format != d0.format or rec.format != d1.format:
                    raise ValueError("Replay format mismatch")
                hero_spec = catalog.spec_of(d0.hero)
                s_life = float(hero_spec.life if (hero_spec and hero_spec.life) else 20)
                backend.register_matchup(next_mid, d0, d1, SessionConfig(format=rec.format))
                matchup_ids[key] = (next_mid, s_life, d0, d1)
                next_mid += 1

            mid, starting_life, d0, d1 = matchup_ids[key]
            enc = StateEncoder(catalog, starting_life=starting_life)
            hist = HistoryTracker(catalog)
            metadata = identity(backend.binary_path, d0, d1, rec.seed)

            seat_steps: list[list[tuple[EncodedObservation, np.ndarray | None, int, int, int]]] = [
                [],
                [],
            ]
            final_life = [starting_life, starting_life]

            for res, act_idx in rec.walk(backend, 0, mid, metadata, oracle=use_oracle):
                if act_idx is None:
                    break
                view = res.view or {}
                zones = view.get("zones") or {}
                actor = res.active_actor if res.active_actor is not None else 0
                dc_self = int((zones.get("self_deck") or {}).get("count", 0))
                dc_opp = int((zones.get("opp_deck") or {}).get("count", 0))
                deck_counts = (dc_self, dc_opp) if actor == 0 else (dc_opp, dc_self)
                hist.update(res.events, deck_counts=deck_counts)

                obs = enc.encode(res, hist)
                ora = enc.encode_oracle(res) if use_oracle else None
                seat_steps[actor].append((obs, ora, act_idx, res.turn, res.num_actions))
                final_life[actor] = float(view.get("self_life", final_life[actor]))
                final_life[1 - actor] = float(view.get("opp_life", final_life[1 - actor]))

            end_turn = res.turn
            completed = bool(res.done and not res.truncated)
            human_set = set(rec.human_seats)

            for seat in (0, 1):
                is_human = seat in human_set
                is_winner = completed and (res.winner == seat)
                if completed:
                    r = 1.0 if res.winner == seat else (-1.0 if res.winner == (1 - seat) else 0.0)
                    v_w = 1.0
                else:
                    r = 0.0
                    v_w = 0.0

                if mode == "human_only":
                    p_w = 1.0 if is_human else 0.0
                elif mode == "winner_only":
                    p_w = 1.0 if is_winner else 0.0
                elif mode == "all":
                    p_w = 1.0
                else:
                    # "human_and_winner": prioritize human play (extra if human won) + winning AI lines
                    if is_human and is_winner:
                        p_w = 1.5
                    elif is_human:
                        p_w = 1.0
                    elif is_winner:
                        p_w = 0.7
                    else:
                        p_w = 0.0

                life_diff = (final_life[seat] - final_life[1 - seat]) / max(starting_life, 1.0)
                for obs, ora, act_idx, turn, num_acts in seat_steps[seat]:
                    eff_pw = p_w if num_acts > 1 else 0.0
                    if eff_pw <= 0.0 and v_w <= 0.0:
                        continue
                    samples.append(
                        KifuSample(
                            obs=obs,
                            oracle=ora,
                            action=act_idx,
                            value_target=r,
                            final_life_diff=life_diff,
                            remaining_turns=max(0, end_turn - turn) / 20.0,
                            policy_weight=eff_pw,
                            value_weight=v_w,
                            is_human=is_human,
                        )
                    )
    return samples


def _stack_batch(
    batch: list[KifuSample], device: torch.device, use_oracle: bool
) -> tuple[tuple[torch.Tensor, ...], torch.Tensor | None]:
    obs_list = [b.obs for b in batch]
    obs_t = (
        torch.from_numpy(np.stack([o.global_vec for o in obs_list])).to(device),
        torch.from_numpy(np.stack([o.entity_card_ids for o in obs_list])).long().to(device),
        torch.from_numpy(np.stack([o.entity_state_feats for o in obs_list])).to(device),
        torch.from_numpy(np.stack([o.entity_mask for o in obs_list])).to(device),
        torch.from_numpy(np.stack([o.action_kinds for o in obs_list])).long().to(device),
        torch.from_numpy(np.stack([o.action_obj_slots for o in obs_list])).long().to(device),
        torch.from_numpy(np.stack([o.action_params for o in obs_list])).to(device),
        torch.from_numpy(np.stack([o.action_mask for o in obs_list])).to(device),
    )
    ora_t = (
        torch.from_numpy(np.stack([b.oracle for b in batch if b.oracle is not None])).to(device)
        if use_oracle and batch[0].oracle is not None
        else None
    )
    return obs_t, ora_t


def _eval_agreement(
    model: FabPolicyValueNet,
    samples: list[KifuSample],
    device: torch.device,
    use_oracle: bool,
) -> tuple[float, float]:
    """Return `(top1_acc_on_policy_samples, avg_ce_loss)`."""
    pi_samples = [s for s in samples if s.policy_weight > 0.0]
    if not pi_samples:
        return 0.0, 0.0
    model.eval()
    correct = 0
    ce_sum = 0.0
    total = len(pi_samples)
    with torch.inference_mode():
        for start in range(0, total, 256):
            batch = pi_samples[start : start + 256]
            obs_t, ora_t = _stack_batch(batch, device, use_oracle)
            acts = torch.tensor([b.action for b in batch], dtype=torch.long, device=device)
            logits, _, _, _ = model(*obs_t, oracle_vec=ora_t)
            correct += int((logits.argmax(dim=-1) == acts).sum().item())
            ce_sum += float(F.cross_entropy(logits, acts, reduction="sum").item())
    return correct / total, ce_sum / total


def train_from_kifus(
    base_checkpoint: str | Path,
    kifu_records: list[KifuRecord],
    catalog: CardCatalog,
    *,
    out_dir: str | Path = DEFAULT_KIFU_OUT_DIR,
    binary: str | Path = DEFAULT_SERVER_BIN,
    config: KifuTrainConfig | None = None,
) -> dict[str, Any]:
    """Fine-tune `base_checkpoint` on saved kifus with KL regularization to prevent forgetting."""
    t0 = time.perf_counter()
    cfg = config or KifuTrainConfig()
    base_path = _resolve_repo_path(base_checkpoint)
    if not base_path.is_file():
        raise FileNotFoundError(f"Base checkpoint not found: {base_path}")
    if not kifu_records:
        raise ValueError("No kifu records supplied for training.")

    ckpt = torch.load(base_path, map_location="cpu", weights_only=False)
    mcfg = ModelConfig.from_dict(ckpt["model_config"])
    use_oracle = mcfg.oracle_dim > 0

    samples = extract_kifu_samples(
        kifu_records,
        catalog,
        binary=binary,
        mode=cfg.mode,
        use_oracle=use_oracle,
    )
    if not samples:
        raise ValueError(
            "No usable training samples extracted from selected kifus "
            "(check that kifus have moves matching the selected mode)."
        )

    device = select_device(cfg.device)
    model = FabPolicyValueNet(mcfg, catalog.feature_matrix)
    model.load_state_dict(ckpt["model_state_dict"])
    model.to(device)

    ref_model = copy.deepcopy(model).to(device)
    ref_model.eval()
    for p in ref_model.parameters():
        p.requires_grad_(False)

    acc_before, ce_before = _eval_agreement(model, samples, device, use_oracle)

    opt = torch.optim.AdamW(model.parameters(), lr=cfg.lr, weight_decay=cfg.weight_decay)
    rng = np.random.default_rng(42)
    n = len(samples)

    last_pi = last_v = last_kl = 0.0
    model.train()
    for _ in range(cfg.epochs):
        perm = rng.permutation(n)
        tot_pi = tot_v = tot_kl = 0.0
        batches = 0
        for start in range(0, n, cfg.batch_size):
            idxs = perm[start : start + cfg.batch_size]
            batch = [samples[int(i)] for i in idxs]
            obs_t, ora_t = _stack_batch(batch, device, use_oracle)
            acts = torch.tensor([b.action for b in batch], dtype=torch.long, device=device)
            v_targ = torch.tensor(
                [b.value_target for b in batch], dtype=torch.float32, device=device
            )
            aux_t = torch.tensor(
                [[b.final_life_diff, b.remaining_turns] for b in batch],
                dtype=torch.float32,
                device=device,
            )
            pw = torch.tensor([b.policy_weight for b in batch], dtype=torch.float32, device=device)
            vw = torch.tensor([b.value_weight for b in batch], dtype=torch.float32, device=device)

            logits, value, pub_value, aux_pred = model(*obs_t, oracle_vec=ora_t)

            # Weighted behavioral cloning loss on human/winner multi-choice decisions
            pw_sum = pw.sum()
            if float(pw_sum.item()) > 0.0:
                ce_per = F.cross_entropy(logits, acts, reduction="none")
                loss_pi = (ce_per * pw).sum() / pw_sum
            else:
                loss_pi = torch.tensor(0.0, device=device)

            # Value & Aux loss on completed games (both oracle & public value heads)
            vw_sum = vw.sum()
            if float(vw_sum.item()) > 0.0:
                v_per = (value - v_targ).pow(2)
                if ora_t is not None and model.oracle_value_head is not None:
                    v_per = 0.5 * (v_per + (pub_value - v_targ).pow(2))
                loss_v = (v_per * vw).sum() / vw_sum
                aux_per = (aux_pred - aux_t).pow(2).mean(dim=-1)
                loss_aux = (aux_per * vw).sum() / vw_sum
            else:
                loss_v = torch.tensor(0.0, device=device)
                loss_aux = torch.tensor(0.0, device=device)

            # Soft KL anchor to base checkpoint over multi-choice decisions
            loss_kl = torch.tensor(0.0, device=device)
            if cfg.kl_coef > 0.0:
                with torch.no_grad():
                    ref_logits, _, _, _ = ref_model(*obs_t)
                log_p = F.log_softmax(logits, dim=-1)
                log_q = F.log_softmax(ref_logits, dim=-1)
                p = log_p.exp()
                multi_f = (obs_t[-1].sum(dim=-1) > 1).float()
                kl_item = torch.where(obs_t[-1], p * (log_p - log_q), torch.zeros_like(p)).sum(
                    dim=-1
                )
                loss_kl = (kl_item * multi_f).sum() / multi_f.sum().clamp_min(1.0)

            loss = (
                loss_pi + cfg.value_coef * loss_v + cfg.aux_coef * loss_aux + cfg.kl_coef * loss_kl
            )
            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), cfg.max_grad_norm)
            opt.step()

            tot_pi += float(loss_pi.item())
            tot_v += float(loss_v.item())
            tot_kl += float(loss_kl.item())
            batches += 1

        last_pi = tot_pi / max(batches, 1)
        last_v = tot_v / max(batches, 1)
        last_kl = tot_kl / max(batches, 1)

    acc_after, ce_after = _eval_agreement(model, samples, device, use_oracle)
    wall = time.perf_counter() - t0

    out_root = _resolve_repo_path(out_dir)
    out_root.mkdir(parents=True, exist_ok=True)
    ts = dt.datetime.now(dt.UTC).astimezone().strftime("%Y%m%d_%H%M%S")
    versioned_path = out_root / f"kifu_{ts}.pt"
    latest_path = out_root / "best.pt"

    rel_versioned = (
        str(versioned_path.relative_to(REPO_ROOT))
        if str(versioned_path).startswith(str(REPO_ROOT))
        else str(versioned_path)
    )
    rel_latest = (
        str(latest_path.relative_to(REPO_ROOT))
        if str(latest_path).startswith(str(REPO_ROOT))
        else str(latest_path)
    )

    summary: dict[str, Any] = {
        "base_checkpoint": str(base_checkpoint),
        "saved_checkpoint": rel_versioned,
        "latest_checkpoint": rel_latest,
        "num_kifus": len(kifu_records),
        "kifu_ids": [r.kifu_id for r in kifu_records],
        "num_samples": len(samples),
        "num_policy_samples": sum(1 for s in samples if s.policy_weight > 0.0),
        "num_human_samples": sum(1 for s in samples if s.is_human and s.policy_weight > 0.0),
        "mode": cfg.mode,
        "epochs": cfg.epochs,
        "lr": cfg.lr,
        "kl_coef": cfg.kl_coef,
        "device": str(device),
        "acc_before": round(acc_before, 4),
        "acc_after": round(acc_after, 4),
        "ce_before": round(ce_before, 4),
        "ce_after": round(ce_after, 4),
        "pi_loss": round(last_pi, 4),
        "v_loss": round(last_v, 4),
        "kl": round(last_kl, 4),
        "wall_sec": round(wall, 2),
    }

    payload = {
        "model_config": mcfg.to_dict(),
        "model_state_dict": {k: v.detach().cpu() for k, v in model.state_dict().items()},
        "kifu_train_summary": summary,
    }
    torch.save(payload, versioned_path)
    torch.save(payload, latest_path)
    (out_root / "last_train_summary.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    return summary
