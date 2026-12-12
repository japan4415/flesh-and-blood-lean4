"""Training entrypoint for M2/M2.5: BC+Kifu warm-start + Self-Play Asymmetric Critic Masked PPO."""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import subprocess
import time
from pathlib import Path
from typing import Any

import torch

from fab_ai.agents.base import GreedyHeuristicBot
from fab_ai.agents.neural import NeuralAgent, select_device
from fab_ai.cards.catalog import CardCatalog
from fab_ai.decks.fabrary import DeckDefinition, load_deck_file
from fab_ai.encoding.state import ORACLE_DIM
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig
from fab_ai.env.vec_env import VectorizedFabEnv
from fab_ai.eval.arena import (
    DuplicateMatchSummary,
    evaluate_duplicate_match,
    wilson_ci,
    win_rate_to_elo,
)
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.train.kifu import extract_kifu_samples, list_kifus, load_kifu
from fab_ai.train.ppo import PPOConfig, PPOTrainer, Transition, collect_bc_dataset, train_bc


def _ensure_catalog(binary: Path, catalog_path: Path) -> CardCatalog:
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


def _eval_worker(
    ckpt_path: str,
    opp_spec: str,
    deck_json: str,
    catalog_path: str,
    binary: str,
    num_pairs: int,
    base_seed: int,
    starting_life: float,
) -> DuplicateMatchSummary:
    torch.set_num_threads(1)
    deck = DeckDefinition.model_validate_json(deck_json)
    cat = CardCatalog.from_json_file(catalog_path)
    agent_a = NeuralAgent.from_checkpoint(
        ckpt_path, catalog=cat, device="cpu", greedy=True, starting_life=starting_life
    )
    if opp_spec == "heuristic":
        agent_b = GreedyHeuristicBot(cat)
    else:
        agent_b = NeuralAgent.from_checkpoint(
            opp_spec, catalog=cat, device="cpu", greedy=True, starting_life=starting_life
        )
    return evaluate_duplicate_match(
        agent_a,
        agent_b,
        deck,
        deck,
        num_pairs=num_pairs,
        base_seed=base_seed,
        config=SessionConfig(format=deck.format),
        catalog=cat,
        binary=binary,
    )


def _eval_parallel(
    ckpt_path: Path,
    opp_spec: str,
    deck: DeckDefinition,
    catalog_path: Path,
    binary: Path,
    *,
    num_pairs: int,
    workers: int,
    base_seed: int,
    starting_life: float,
) -> DuplicateMatchSummary:
    deck_json = deck.model_dump_json()
    w = max(1, min(workers, num_pairs))
    per_w = [num_pairs // w + (1 if i < num_pairs % w else 0) for i in range(w)]
    summaries: list[DuplicateMatchSummary] = []
    if w == 1:
        summaries.append(
            _eval_worker(
                str(ckpt_path),
                opp_spec,
                deck_json,
                str(catalog_path),
                str(binary),
                per_w[0],
                base_seed,
                starting_life,
            )
        )
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=w) as ex:
            futs = []
            off = 0
            for n in per_w:
                if n > 0:
                    futs.append(
                        ex.submit(
                            _eval_worker,
                            str(ckpt_path),
                            opp_spec,
                            deck_json,
                            str(catalog_path),
                            str(binary),
                            n,
                            base_seed + off,
                            starting_life,
                        )
                    )
                    off += n
            for fut in futs:
                summaries.append(fut.result())

    total_games = sum(s.total_games for s in summaries)
    a_wins = sum(s.a_wins for s in summaries)
    b_wins = sum(s.b_wins for s in summaries)
    draws = sum(s.draws for s in summaries)
    trunc = sum(s.truncated for s in summaries)
    decs = sum(s.total_decisions for s in summaries)
    score = a_wins + 0.5 * (draws + trunc)
    wr = score / max(total_games, 1)
    lo, hi = wilson_ci(score, total_games)
    return DuplicateMatchSummary(
        total_games=total_games,
        a_wins=a_wins,
        b_wins=b_wins,
        draws=draws,
        truncated=trunc,
        total_decisions=decs,
        a_win_rate=round(wr, 4),
        ci_low=round(lo, 4),
        ci_high=round(hi, 4),
        elo_diff=round(win_rate_to_elo(wr), 1),
    )


def _ev_dict(ev: DuplicateMatchSummary) -> dict[str, Any]:
    return {
        "games": ev.total_games,
        "wins": ev.a_wins,
        "losses": ev.b_wins,
        "draws": ev.draws,
        "truncated": ev.truncated,
        "win_rate": ev.a_win_rate,
        "ci_low": ev.ci_low,
        "ci_high": ev.ci_high,
        "elo_diff": ev.elo_diff,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Train Sample Silver Age PPO agent (M2/M2.5).")
    parser.add_argument(
        "--deck",
        default="decks/silver_age/sample.json",
        help="Target deck JSON",
    )
    parser.add_argument("--binary", default=str(DEFAULT_SERVER_BIN))
    parser.add_argument("--catalog", default="artifacts/cards_silver_age.json")
    parser.add_argument("--out-dir", default="runs/m25_sample")
    parser.add_argument("--device", default="auto")
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--bc-games", type=int, default=48, help="Teacher mirror games for BC warm-start")
    parser.add_argument(
        "--teacher-ckpt",
        default=None,
        help="Optional strong neural checkpoint to generate BC warm-start games (else HeuristicBot)",
    )
    parser.add_argument(
        "--cycle-teacher",
        action="store_true",
        help="Use Idea 1 CycleLookaheadAgent (with --teacher-ckpt backbone) as BC Expert Iteration teacher",
    )
    parser.add_argument(
        "--mix-heuristic-bc-games",
        type=int,
        default=0,
        help="Optional additional Bravo-aware HeuristicBot mirror games to mix into BC warm-start",
    )
    parser.add_argument(
        "--kifu-dir",
        default=None,
        help="Optional directory of saved human/AI kifus to mix into BC warm-start",
    )
    parser.add_argument("--kifu-repeat", type=int, default=20, help="Upsample factor for human kifu samples")
    parser.add_argument(
        "--expert-coef",
        type=float,
        default=0.0,
        help="Optional continuous offline-to-online expert/kifu policy CE anchor weight during PPO",
    )
    parser.add_argument("--bc-epochs", type=int, default=12)
    parser.add_argument("--iters", type=int, default=40, help="PPO outer iterations")
    parser.add_argument("--games-per-iter", type=int, default=40)
    parser.add_argument(
        "--batched",
        action="store_true",
        help="Use Idea 2 VectorizedFabEnv + single batched MPS/GPU forward pass per tick",
    )
    parser.add_argument(
        "--slots-per-worker",
        type=int,
        default=8,
        help="Concurrent game slots per Lean worker in --batched mode",
    )
    parser.add_argument("--eval-every", type=int, default=8)
    parser.add_argument("--eval-pairs", type=int, default=15)
    parser.add_argument(
        "--sparring-ckpt",
        default=None,
        help="Optional past champion .pt for PPO opponent pool and head-to-head eval",
    )
    parser.add_argument("--d-model", type=int, default=128)
    parser.add_argument("--n-layers", type=int, default=4)
    parser.add_argument("--lr", type=float, default=2.5e-4)
    parser.add_argument("--lr-end", type=float, default=5e-5)
    parser.add_argument("--kl-coef", type=float, default=0.0)
    parser.add_argument("--entropy-coef", type=float, default=0.008)
    parser.add_argument("--entropy-end", type=float, default=0.0015)
    parser.add_argument("--gae-lambda", type=float, default=0.99)
    parser.add_argument("--no-oracle", action="store_true", help="Disable Asymmetric Critic oracle")
    parser.add_argument("--resume", default=None, help="Optional checkpoint .pt to resume PPO from")
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    torch.manual_seed(args.seed)
    device = select_device(args.device)
    binary = Path(args.binary)
    catalog_path = Path(args.catalog)
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    cat = _ensure_catalog(binary, catalog_path)
    deck = load_deck_file(args.deck)
    hero_spec = cat.spec_of(deck.hero)
    starting_life = float(hero_spec.life if (hero_spec and hero_spec.life) else 20)

    oracle_dim = 0 if args.no_oracle else ORACLE_DIM
    if args.resume:
        ckpt = torch.load(args.resume, map_location="cpu", weights_only=False)
        mcfg = ModelConfig.from_dict(ckpt["model_config"])
        model = FabPolicyValueNet(mcfg, cat.feature_matrix)
        model.load_state_dict(ckpt["model_state_dict"])
        use_oracle = mcfg.oracle_dim > 0
    else:
        mcfg = ModelConfig(
            vocab_size=cat.vocab_size,
            d_model=args.d_model,
            n_heads=4,
            n_layers=args.n_layers,
            d_ff=args.d_model * 3,
            oracle_dim=oracle_dim,
        )
        model = FabPolicyValueNet(mcfg, cat.feature_matrix)
        use_oracle = oracle_dim > 0

    sparring_sd: dict[str, torch.Tensor] | None = None
    sparring_cfg: dict[str, Any] | None = None
    if args.sparring_ckpt and Path(args.sparring_ckpt).is_file():
        s_ckpt = torch.load(args.sparring_ckpt, map_location="cpu", weights_only=False)
        sparring_cfg = ModelConfig.from_dict(s_ckpt["model_config"]).to_dict()
        sparring_sd = {k: v.detach().cpu() for k, v in s_ckpt["model_state_dict"].items()}

    n_params = sum(p.numel() for p in model.parameters())
    print(
        f"[Train] device={device} | params={n_params:,} | g={mcfg.global_dim} ap={mcfg.action_param_dim} "
        f"oracle={mcfg.oracle_dim} | deck={deck.name} (life={starting_life})",
        flush=True,
    )

    history_log: list[dict[str, object]] = []
    ref_model: FabPolicyValueNet | None = None
    expert_pool: list[Transition] = []

    # Load human kifu transitions once (used for BC warm-start and/or --expert-coef anchor)
    k_trans: list[Transition] = []
    if args.kifu_dir and Path(args.kifu_dir).exists():
        k_items = list_kifus(Path(args.kifu_dir))
        if k_items:
            k_recs = [load_kifu(it["kifu_id"], kifu_dir=Path(args.kifu_dir)) for it in k_items]
            k_samples = extract_kifu_samples(
                k_recs, cat, binary=binary, mode="human_and_winner", use_oracle=use_oracle
            )
            k_trans = [
                Transition(
                    obs=ks.obs,
                    action=ks.action,
                    log_prob=0.0,
                    value=ks.value_target,
                    reward=ks.value_target,
                    done=True,
                    final_life_diff=ks.final_life_diff,
                    remaining_turns=ks.remaining_turns,
                    oracle=ks.oracle,
                )
                for ks in k_samples
                if ks.policy_weight > 0.0
            ]
            expert_pool.extend(k_trans)

    # --- Phase A: BC + Optional Human Kifu Warm-Start ---
    if args.bc_games > 0 and not args.resume:
        t0 = time.perf_counter()
        bc_data = collect_bc_dataset(
            deck,
            catalog_path,
            num_games=args.bc_games,
            workers=args.workers,
            base_seed=args.seed * 1000,
            binary=binary,
            starting_life=starting_life,
            use_oracle=use_oracle,
            teacher_ckpt=args.teacher_ckpt,
            use_cycle_teacher=args.cycle_teacher,
        )
        if args.cycle_teacher:
            # Retain CycleLookahead expert moves as part of the offline-to-online anchor pool
            expert_pool.extend(bc_data)
        if args.mix_heuristic_bc_games > 0 and args.teacher_ckpt is not None:
            bc_h = collect_bc_dataset(
                deck,
                catalog_path,
                num_games=args.mix_heuristic_bc_games,
                workers=args.workers,
                base_seed=args.seed * 1000 + 50_000,
                binary=binary,
                starting_life=starting_life,
                use_oracle=use_oracle,
                teacher_ckpt=None,
            )
            bc_data.extend(bc_h)
        kifu_added = 0
        if k_trans:
            for _ in range(max(1, args.kifu_repeat)):
                bc_data.extend(k_trans)
            kifu_added = len(k_trans) * max(1, args.kifu_repeat)

        teacher_label = (
            f"cycle:{args.teacher_ckpt}"
            if (args.cycle_teacher and args.teacher_ckpt)
            else (args.teacher_ckpt or "heuristic")
        )
        print(
            f"[BC Collect] games={args.bc_games} teacher={teacher_label} "
            f"kifu_samples={kifu_added} total={len(bc_data)} wall={time.perf_counter()-t0:.1f}s",
            flush=True,
        )
        bc_metrics = train_bc(model, bc_data, device=device, epochs=args.bc_epochs)
        print(
            f"[BC Train] pi_loss={bc_metrics['bc_pi_loss']:.4f} v_loss={bc_metrics['bc_v_loss']:.4f} "
            f"acc={bc_metrics['bc_acc']*100:.1f}%",
            flush=True,
        )
        ref_model = model
        history_log.append({"stage": "bc", "kifu_samples": kifu_added, **bc_metrics})
    elif args.resume:
        ref_model = model

    ppo_cfg = PPOConfig(
        lr=args.lr,
        kl_coef=args.kl_coef,
        entropy_coef=args.entropy_coef,
        gae_lambda=args.gae_lambda,
    )
    trainer = PPOTrainer(model, device=device, config=ppo_cfg, ref_model=ref_model)
    init_ckpt = trainer.save_checkpoint(out_dir / "ckpt_init.pt")

    best_score = -1.0

    def _run_evals(ckpt_p: Path, label: str, iter_num: int) -> tuple[dict[str, Any], float]:
        out: dict[str, Any] = {}
        ev_h = _eval_parallel(
            ckpt_p,
            "heuristic",
            deck,
            catalog_path,
            binary,
            num_pairs=args.eval_pairs,
            workers=args.workers,
            base_seed=900_000,
            starting_life=starting_life,
        )
        print(
            f"  >>> [Eval {label}] vs GreedyHeuristic ({ev_h.total_games}g): "
            f"{ev_h.a_wins}W-{ev_h.b_wins}L (trunc={ev_h.truncated}) | "
            f"WR={ev_h.a_win_rate*100:.1f}% CI=[{ev_h.ci_low*100:.1f}%, {ev_h.ci_high*100:.1f}%] "
            f"Elo={ev_h.elo_diff:+.1f}",
            flush=True,
        )
        out["eval_vs_heuristic"] = _ev_dict(ev_h)
        score = ev_h.a_win_rate

        if args.sparring_ckpt and Path(args.sparring_ckpt).is_file():
            ev_s = _eval_parallel(
                ckpt_p,
                args.sparring_ckpt,
                deck,
                catalog_path,
                binary,
                num_pairs=args.eval_pairs,
                workers=args.workers,
                base_seed=950_000,
                starting_life=starting_life,
            )
            print(
                f"  >>> [Eval {label}] vs Champion ({ev_s.total_games}g): "
                f"{ev_s.a_wins}W-{ev_s.b_wins}L (trunc={ev_s.truncated}) | "
                f"WR={ev_s.a_win_rate*100:.1f}% CI=[{ev_s.ci_low*100:.1f}%, {ev_s.ci_high*100:.1f}%] "
                f"Elo={ev_s.elo_diff:+.1f}",
                flush=True,
            )
            out["eval_vs_champion"] = _ev_dict(ev_s)
            score = 0.65 * ev_s.a_win_rate + 0.35 * ev_h.a_win_rate
        return out, score

    if args.eval_pairs > 0:
        ev0_dict, score0 = _run_evals(init_ckpt, "Iter 00 (Init/BC)", 0)
        best_score = score0
        trainer.save_checkpoint(out_dir / "best.pt", extra={"iter": 0, "score": best_score})
        history_log.append({"iter": 0, **ev0_dict})

    snapshots: list[dict[str, torch.Tensor]] = [
        {k: v.detach().cpu() for k, v in model.state_dict().items()}
    ]

    # Optional persistent VectorizedFabEnv + reusable GPU/MPS opponent nets for Idea 2 batched mode
    vec_env: VectorizedFabEnv | None = None
    snap_net_a: FabPolicyValueNet | None = None
    snap_net_b: FabPolicyValueNet | None = None
    sparring_net: FabPolicyValueNet | None = None
    if args.batched and args.iters > 0:
        vec_env = VectorizedFabEnv(
            deck,
            deck,
            num_workers=args.workers,
            slots_per_worker=args.slots_per_worker,
            config=SessionConfig(format=deck.format),
            binary=binary,
        )
        snap_net_a = FabPolicyValueNet(mcfg, cat.feature_matrix).to(device)
        snap_net_b = FabPolicyValueNet(mcfg, cat.feature_matrix).to(device)
        if sparring_sd is not None and sparring_cfg is not None:
            sparring_net = FabPolicyValueNet(
                ModelConfig.from_dict(sparring_cfg), cat.feature_matrix
            ).to(device)
            sparring_net.load_state_dict(sparring_sd)
            sparring_net.eval()
        print(
            f"[BatchedEnv] {args.workers} workers x {args.slots_per_worker} slots = "
            f"{vec_env.num_envs} concurrent games on {device}",
            flush=True,
        )

    # --- Phase B: Self-Play Heavy Masked PPO (75% Self/Snapshot + 12.5% Champion + 12.5% Heuristic) ---
    try:
        for it in range(1, args.iters + 1):
            frac = (it - 1) / max(args.iters - 1, 1)
            # Cosine LR decay + linear entropy annealing
            cur_lr = args.lr_end + 0.5 * (args.lr - args.lr_end) * (1.0 + math.cos(math.pi * frac))
            cur_ent = args.entropy_coef + (args.entropy_end - args.entropy_coef) * frac
            trainer.set_lr(cur_lr)
            trainer.cfg.entropy_coef = cur_ent

            snap_a = snapshots[(it * 3) % len(snapshots)]
            snap_b = snapshots[(it * 5 + 1) % len(snapshots)]
            if vec_env is not None and snap_net_a is not None and snap_net_b is not None:
                snap_net_a.load_state_dict(snap_a)
                snap_net_b.load_state_dict(snap_b)
                opp_slots: list[tuple[str, FabPolicyValueNet | None]] = [
                    ("self", None),
                    ("self", None),
                    ("self", None),
                    ("self", None),
                    ("snapshot", snap_net_a),
                    ("snapshot", snap_net_b),
                    ("ckpt", sparring_net) if sparring_net is not None else ("snapshot", snap_net_a),
                    ("heuristic", None),
                ]
                trajs, r_stats, wall = trainer.collect_rollouts_batched(
                    vec_env,
                    cat,
                    total_games=args.games_per_iter,
                    base_seed=args.seed * 100_000 + it * 1000,
                    opp_slots=opp_slots,
                    starting_life=starting_life,
                )
            else:
                opp_schedule: list[
                    tuple[str, dict[str, torch.Tensor] | None]
                    | tuple[str, dict[str, torch.Tensor] | None, dict[str, Any] | None]
                ] = [
                    ("self", None),
                    ("self", None),
                    ("self", None),
                    ("self", None),
                    ("snapshot", snap_a),
                    ("snapshot", snap_b),
                    ("ckpt", sparring_sd, sparring_cfg) if sparring_sd is not None else ("snapshot", snap_a),
                    ("heuristic", None),
                ]
                trajs, r_stats, wall = trainer.collect_rollouts(
                    deck,
                    catalog_path,
                    total_games=args.games_per_iter,
                    workers=args.workers,
                    base_seed=args.seed * 100_000 + it * 1000,
                    opp_schedule=opp_schedule,
                    binary=binary,
                    starting_life=starting_life,
                )
            upd = trainer.update(
                trajs,
                expert_transitions=expert_pool if (expert_pool and args.expert_coef > 0.0) else None,
                expert_coef=args.expert_coef,
            )
            steps_s = upd["steps"] / max(wall, 1e-6)
            w_n = r_stats["learner_wins"]
            l_n = r_stats["learner_losses"]
            opp_wr = w_n / max(w_n + l_n, 1)

            print(
                f"[Iter {it:02d}/{args.iters}] lr={cur_lr:.1e} ent_c={cur_ent:.4f} | "
                f"steps={int(upd['steps'])} ({steps_s:.1f} step/s, {wall:.1f}s) | "
                f"pi={upd['pi_loss']:.4f} v={upd['v_loss']:.4f} ent={upd['entropy']:.3f} | "
                f"rollout vs opp: {w_n}W-{l_n}L ({opp_wr*100:.1f}%) trunc={r_stats['truncated']}",
                flush=True,
            )
            rec: dict[str, object] = {
                "iter": it,
                "lr": round(cur_lr, 6),
                "entropy_coef": round(cur_ent, 5),
                "wall_sec": round(wall, 2),
                "steps_per_sec": round(steps_s, 2),
                "rollout_stats": r_stats,
                **{k: round(v, 5) for k, v in upd.items()},
            }

            if it % 3 == 0:
                snapshots.append({k: v.detach().cpu() for k, v in model.state_dict().items()})
                if len(snapshots) > 16:
                    snapshots.pop(1)  # Always retain init anchor at index 0

            if args.eval_pairs > 0 and (it % args.eval_every == 0 or it == args.iters):
                ckpt_path = trainer.save_checkpoint(out_dir / f"ckpt_iter_{it:03d}.pt", extra={"iter": it})
                ev_dict, score = _run_evals(ckpt_path, f"Iter {it:02d}", it)
                rec.update(ev_dict)
                if score > best_score:
                    best_score = score
                    trainer.save_checkpoint(out_dir / "best.pt", extra={"iter": it, "score": best_score})

            history_log.append(rec)
            (out_dir / "metrics.json").write_text(json.dumps(history_log, indent=2) + "\n", encoding="utf-8")
    finally:
        if vec_env is not None:
            vec_env.close()

    print(f"[Done] Best combined eval score: {best_score*100:.1f}%", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
