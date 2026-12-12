"""Calibrate `pub_value_head` (and `aux_head`) on fresh self-play games with frozen Actor policy."""

from __future__ import annotations

import argparse
import concurrent.futures
import time
from pathlib import Path

import numpy as np
import torch
import torch.nn.functional as F
from torch import nn

from fab_ai.agents.neural import select_device
from fab_ai.cards.catalog import CardCatalog
from fab_ai.decks.fabrary import DeckDefinition, load_deck_file
from fab_ai.encoding.history import HistoryTracker
from fab_ai.encoding.state import EncodedObservation, StateEncoder
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig, SubprocessFabBackend
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.train.ppo import _stack_obs


def _collect_worker(
    binary: str,
    deck_json: str,
    catalog_path: str,
    ckpt_path: str,
    num_games: int,
    base_seed: int,
    starting_life: float,
) -> list[tuple[EncodedObservation, float, float, float]]:
    torch.set_num_threads(1)
    deck = DeckDefinition.model_validate_json(deck_json)
    cat = CardCatalog.from_json_file(catalog_path)
    enc = StateEncoder(cat, starting_life=starting_life)
    ckpt = torch.load(ckpt_path, map_location="cpu", weights_only=False)
    mcfg = ModelConfig.from_dict(ckpt["model_config"])
    model = FabPolicyValueNet(mcfg, cat.feature_matrix)
    model.load_state_dict(ckpt["model_state_dict"])
    model.eval()

    samples: list[tuple[EncodedObservation, float, float, float]] = []
    with SubprocessFabBackend(binary) as be:
        be.register_matchup(0, deck, deck, SessionConfig(format=deck.format))
        for g in range(num_games):
            hist = HistoryTracker(cat)
            res = be.reset(0, 0, base_seed + g, include_view=True, include_oracle=False)
            seat_obs: list[list[tuple[EncodedObservation, int]]] = [[], []]
            final_life = [0.0, 0.0]
            while not res.done:
                view = res.view or {}
                zones = view.get("zones") or {}
                actor = res.active_actor if res.active_actor is not None else 0
                dc_s = int((zones.get("self_deck") or {}).get("count", 0))
                dc_o = int((zones.get("opp_deck") or {}).get("count", 0))
                hist.update(res.events, deck_counts=(dc_s, dc_o) if actor == 0 else (dc_o, dc_s))
                obs = enc.encode(res, hist)
                with torch.inference_mode():
                    logits, _, _, _ = model(*_stack_obs([obs], torch.device("cpu")))
                    # Mild temperature sampling (T=0.45) for broad realistic state coverage
                    dist = torch.distributions.Categorical(logits=logits[0] / 0.45)
                    act_idx = int(dist.sample().item())
                if res.num_actions > 1:
                    seat_obs[actor].append((obs, res.turn))
                final_life[actor] = float(view.get("self_life", 0))
                final_life[1 - actor] = float(view.get("opp_life", 0))
                res = be.step(0, act_idx, include_view=True, include_oracle=False)

            end_turn = res.turn
            for seat in (0, 1):
                if res.truncated or res.winner is None:
                    z = 0.0
                elif res.winner == seat:
                    z = 1.0
                else:
                    z = -1.0
                ldiff = (final_life[seat] - final_life[1 - seat]) / max(starting_life, 1.0)
                for obs, t_turn in seat_obs[seat]:
                    samples.append((obs, z, ldiff, max(0, end_turn - t_turn) / 20.0))
    return samples


def main() -> int:
    parser = argparse.ArgumentParser(description="Calibrate PublicValueHead with frozen Actor.")
    parser.add_argument("--ckpt", required=True)
    parser.add_argument("--out", default=None, help="Output checkpoint (default: overwrite --ckpt)")
    parser.add_argument("--deck", default="decks/silver_age/sample.json")
    parser.add_argument("--catalog", default="artifacts/cards_silver_age.json")
    parser.add_argument("--games", type=int, default=80)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--epochs", type=int, default=10)
    parser.add_argument("--seed", type=int, default=99000)
    args = parser.parse_args()

    t0 = time.perf_counter()
    cat = CardCatalog.from_json_file(args.catalog)
    deck = load_deck_file(args.deck)
    hero_spec = cat.spec_of(deck.hero)
    starting_life = float(hero_spec.life if (hero_spec and hero_spec.life) else 20)
    deck_json = deck.model_dump_json()

    w = max(1, min(args.workers, args.games))
    per_w = [args.games // w + (1 if i < args.games % w else 0) for i in range(w)]
    data: list[tuple[EncodedObservation, float, float, float]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=w) as ex:
        futs = []
        off = 0
        for n in per_w:
            if n > 0:
                futs.append(
                    ex.submit(
                        _collect_worker,
                        str(DEFAULT_SERVER_BIN),
                        deck_json,
                        args.catalog,
                        args.ckpt,
                        n,
                        args.seed + off,
                        starting_life,
                    )
                )
                off += n
        for fut in futs:
            data.extend(fut.result())

    print(
        f"[Calibrate] Collected {len(data)} samples from {args.games} self-play games in {time.perf_counter()-t0:.1f}s",
        flush=True,
    )

    device = select_device("auto")
    ckpt = torch.load(args.ckpt, map_location="cpu", weights_only=False)
    mcfg = ModelConfig.from_dict(ckpt["model_config"])
    model = FabPolicyValueNet(mcfg, cat.feature_matrix)
    model.load_state_dict(ckpt["model_state_dict"])
    model.to(device)

    # Freeze EVERYTHING except pub_value_head & aux_head (Actor policy stays 100% identical!)
    for p in model.parameters():
        p.requires_grad_(False)
    # Re-initialize pub_value_head cleanly to eliminate any Tanh saturation from upsampled BC
    for m in model.pub_value_head.modules():
        if isinstance(m, nn.Linear):
            nn.init.xavier_uniform_(m.weight, gain=0.5)
            nn.init.zeros_(m.bias)
    for p in model.pub_value_head.parameters():
        p.requires_grad_(True)
    for p in model.aux_head.parameters():
        p.requires_grad_(True)

    # Precompute frozen CLS embeddings once -> ultra-fast (<2s) head calibration!
    model.eval()
    cls_list: list[torch.Tensor] = []
    z_list: list[float] = []
    aux_list: list[list[float]] = []
    bsz = 256
    with torch.inference_mode():
        for start in range(0, len(data), bsz):
            batch = data[start : start + bsz]
            g, cids, ef, em, _, _, _, _ = _stack_obs([b[0] for b in batch], device)
            card_emb = model.card_emb(cids)
            card_static = F.embedding(cids, model.card_feature_matrix)
            ent_tokens = model.entity_in(torch.cat([card_emb, card_static, ef], dim=-1))
            cls_tok = model.global_in(g).unsqueeze(1)
            seq = torch.cat([cls_tok, ent_tokens], dim=1)
            cls_valid = torch.ones((g.shape[0], 1), dtype=torch.bool, device=device)
            pad_mask = ~torch.cat([cls_valid, em], dim=1)
            encoded = model.final_norm(model.encoder(seq, src_key_padding_mask=pad_mask))
            cls_list.append(encoded[:, 0, :].cpu())
            for b in batch:
                z_list.append(b[1])
                aux_list.append([b[2], b[3]])

    X = torch.cat(cls_list, dim=0).to(device)
    y_z = torch.tensor(z_list, dtype=torch.float32, device=device)
    y_aux = torch.tensor(aux_list, dtype=torch.float32, device=device)
    # 90/10 train/val split by sample (game-balanced)
    n_tot = X.shape[0]
    n_val = max(256, n_tot // 10)
    X_tr, y_tr, a_tr = X[:-n_val], y_z[:-n_val], y_aux[:-n_val]
    X_va, y_va = X[-n_val:], y_z[-n_val:]

    opt = torch.optim.AdamW(
        [*model.pub_value_head.parameters(), *model.aux_head.parameters()],
        lr=1e-3,
        weight_decay=1e-2,
    )
    rng = np.random.default_rng(args.seed)
    best_brier = 1e9
    best_state: dict[str, torch.Tensor] | None = None
    for ep in range(args.epochs):
        model.pub_value_head.train()
        model.aux_head.train()
        perm = rng.permutation(X_tr.shape[0])
        for start in range(0, X_tr.shape[0], 256):
            idx = torch.from_numpy(perm[start : start + 256]).to(device)
            pv = model.pub_value_head(X_tr[idx]).squeeze(-1)
            pa = model.aux_head(X_tr[idx])
            # Smooth MSE + mild L2 confidence regularizer so early-game predictions stay calibrated
            loss = F.mse_loss(pv, y_tr[idx]) + 0.1 * F.mse_loss(pa, a_tr[idx]) + 0.01 * (pv * pv).mean()
            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()

        model.pub_value_head.eval()
        with torch.inference_mode():
            va_pv = model.pub_value_head(X_va).squeeze(-1)
            va_mse = float(F.mse_loss(va_pv, y_va).item())
            va_brier = float(((0.5 * (va_pv + 1.0) - 0.5 * (y_va + 1.0)) ** 2).mean().item())
            va_abs = float(va_pv.abs().mean().item())
        if va_brier < best_brier:
            best_brier = va_brier
            best_state = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
        if ep in (0, args.epochs - 1):
            print(f"  [Calib Ep {ep+1:02d}] val_mse={va_mse:.4f} brier={va_brier:.4f} mean_|v|={va_abs:.3f}", flush=True)

    out_path = Path(args.out or args.ckpt)
    ckpt["model_state_dict"] = best_state or {k: v.detach().cpu() for k, v in model.state_dict().items()}
    torch.save(ckpt, out_path)
    print(f"[Calibrate] Saved calibrated checkpoint to {out_path} (wall={time.perf_counter()-t0:.1f}s)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
