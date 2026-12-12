"""M0 throughput benchmark: Sample Silver Age mirror rollouts.

Measures:
1. Single-worker Python step_batch loop (with full PlayerView JSON serialization)
2. Multi-worker parallel Python step_batch loop (default: 8 workers, 1,000 games total)
3. Multi-worker Lean-native `run_random` upper-bound speed (no per-step IPC)
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import random
import time
from dataclasses import dataclass
from pathlib import Path

from fab_ai.decks.fabrary import DeckDefinition, load_deck_file
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig, SubprocessFabBackend


@dataclass(slots=True)
class WorkerResult:
    games: int
    p0_wins: int
    p1_wins: int
    draws: int
    truncated: int
    decisions: int
    elapsed_sec: float


def _run_python_worker(
    binary: str,
    deck_json: str,
    num_games: int,
    base_seed: int,
    batch_slots: int,
    include_view: bool,
) -> WorkerResult:
    deck = DeckDefinition.model_validate_json(deck_json)
    cfg = SessionConfig(format=deck.format)
    rng = random.Random(base_seed ^ 0xA5A5A5A5)

    p0_wins = p1_wins = draws = truncated = decisions = completed = 0
    t0 = time.perf_counter()

    with SubprocessFabBackend(binary) as backend:
        backend.register_matchup(0, deck, deck, cfg)
        next_seed = base_seed
        active_slots: dict[int, int] = {}  # slot -> num_actions

        # Initialize batch slots
        init_count = min(batch_slots, num_games)
        for slot in range(init_count):
            res = backend.reset(slot, 0, next_seed, include_view=include_view)
            next_seed += 1
            if res.done:
                completed += 1
                decisions += res.decisions
                if res.truncated:
                    truncated += 1
                elif res.winner == 0:
                    p0_wins += 1
                elif res.winner == 1:
                    p1_wins += 1
                else:
                    draws += 1
            else:
                active_slots[slot] = res.num_actions

        while active_slots:
            batch_cmds = [(slot, rng.randrange(n_act)) for slot, n_act in active_slots.items()]
            results = backend.step_batch(batch_cmds, include_view=include_view)
            for res in results:
                if res.done:
                    completed += 1
                    decisions += res.decisions
                    if res.truncated:
                        truncated += 1
                    elif res.winner == 0:
                        p0_wins += 1
                    elif res.winner == 1:
                        p1_wins += 1
                    else:
                        draws += 1
                    if next_seed < base_seed + num_games:
                        r2 = backend.reset(res.slot, 0, next_seed, include_view=include_view)
                        next_seed += 1
                        if r2.done:
                            completed += 1
                            decisions += r2.decisions
                            if r2.truncated:
                                truncated += 1
                            elif r2.winner == 0:
                                p0_wins += 1
                            elif r2.winner == 1:
                                p1_wins += 1
                            else:
                                draws += 1
                            active_slots.pop(res.slot, None)
                        else:
                            active_slots[res.slot] = r2.num_actions
                    else:
                        active_slots.pop(res.slot, None)
                else:
                    active_slots[res.slot] = res.num_actions

    elapsed = time.perf_counter() - t0
    return WorkerResult(
        games=completed,
        p0_wins=p0_wins,
        p1_wins=p1_wins,
        draws=draws,
        truncated=truncated,
        decisions=decisions,
        elapsed_sec=elapsed,
    )


def _run_native_worker(
    binary: str,
    deck_json: str,
    num_games: int,
    base_seed: int,
) -> WorkerResult:
    deck = DeckDefinition.model_validate_json(deck_json)
    cfg = SessionConfig(format=deck.format)
    t0 = time.perf_counter()
    with SubprocessFabBackend(binary) as backend:
        backend.register_matchup(0, deck, deck, cfg)
        stats = backend.run_random(0, num_games, base_seed)
    elapsed = time.perf_counter() - t0
    return WorkerResult(
        games=stats.completed,
        p0_wins=stats.p0_wins,
        p1_wins=stats.p1_wins,
        draws=stats.draws_or_truncated,
        truncated=0,
        decisions=stats.total_decisions,
        elapsed_sec=elapsed,
    )


def run_suite(
    label: str,
    *,
    mode: str,
    binary: Path,
    deck: DeckDefinition,
    total_games: int,
    workers: int,
    batch_slots: int,
    include_view: bool,
    base_seed: int,
) -> dict[str, object]:
    deck_json = deck.model_dump_json()
    per_worker = [total_games // workers + (1 if i < total_games % workers else 0) for i in range(workers)]
    t0 = time.perf_counter()
    results: list[WorkerResult] = []
    if workers == 1:
        if mode == "native":
            results.append(_run_native_worker(str(binary), deck_json, per_worker[0], base_seed))
        else:
            results.append(
                _run_python_worker(
                    str(binary), deck_json, per_worker[0], base_seed, batch_slots, include_view
                )
            )
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
            futs = []
            offset = 0
            for n in per_worker:
                if n == 0:
                    continue
                if mode == "native":
                    futs.append(ex.submit(_run_native_worker, str(binary), deck_json, n, base_seed + offset))
                else:
                    futs.append(
                        ex.submit(
                            _run_python_worker,
                            str(binary),
                            deck_json,
                            n,
                            base_seed + offset,
                            batch_slots,
                            include_view,
                        )
                    )
                offset += n
            for fut in futs:
                results.append(fut.result())

    wall = time.perf_counter() - t0
    games = sum(r.games for r in results)
    decisions = sum(r.decisions for r in results)
    p0 = sum(r.p0_wins for r in results)
    p1 = sum(r.p1_wins for r in results)
    draws = sum(r.draws for r in results)
    trunc = sum(r.truncated for r in results)

    summary = {
        "label": label,
        "mode": mode,
        "workers": workers,
        "batch_slots": batch_slots if mode != "native" else 1,
        "include_view": include_view if mode != "native" else False,
        "games": games,
        "p0_wins": p0,
        "p1_wins": p1,
        "draws": draws,
        "truncated": trunc,
        "total_decisions": decisions,
        "avg_decisions_per_game": round(decisions / max(games, 1), 2),
        "wall_sec": round(wall, 3),
        "games_per_sec": round(games / max(wall, 1e-9), 2),
        "steps_per_sec": round(decisions / max(wall, 1e-9), 2),
    }
    print(
        f"[{label}] games={games} (P0={p0}, P1={p1}, draw={draws}, trunc={trunc}) | "
        f"steps={decisions} (avg {summary['avg_decisions_per_game']}/game) | "
        f"wall={summary['wall_sec']}s | {summary['games_per_sec']} games/s | "
        f"{summary['steps_per_sec']} steps/s",
        flush=True,
    )
    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description="Benchmark fab-env-server throughput on Silver Age Sample mirror.")
    parser.add_argument(
        "--deck",
        default="decks/silver_age/sample.json",
        help="Path to normalized deck JSON",
    )
    parser.add_argument("--binary", default=str(DEFAULT_SERVER_BIN), help="Path to fab-env-server")
    parser.add_argument("--games-single", type=int, default=100, help="Games for 1-worker benchmark")
    parser.add_argument("--games-parallel", type=int, default=1000, help="Games for multi-worker benchmark")
    parser.add_argument("--workers", type=int, default=8, help="Number of parallel server processes")
    parser.add_argument("--batch-slots", type=int, default=8, help="Concurrent slots per worker")
    parser.add_argument("--out", default="artifacts/bench_m0.json", help="Output JSON summary path")
    args = parser.parse_args()

    deck = load_deck_file(args.deck)
    binary = Path(args.binary)

    with SubprocessFabBackend(binary) as b:
        pruned = b.register_matchup(0, deck, deck, SessionConfig(format=deck.format))
    print(f"Deck: {deck.name} ({deck.deck_id}, hero={deck.hero}) | Pruned CardDB size: {pruned} cards")

    suites = [
        run_suite(
            "1-worker Python IPC (with view)",
            mode="python",
            binary=binary,
            deck=deck,
            total_games=args.games_single,
            workers=1,
            batch_slots=args.batch_slots,
            include_view=True,
            base_seed=1000,
        ),
        run_suite(
            f"{args.workers}-worker Python IPC (with view)",
            mode="python",
            binary=binary,
            deck=deck,
            total_games=args.games_parallel,
            workers=args.workers,
            batch_slots=args.batch_slots,
            include_view=True,
            base_seed=10_000,
        ),
        run_suite(
            f"{args.workers}-worker Lean native (no per-step IPC)",
            mode="native",
            binary=binary,
            deck=deck,
            total_games=args.games_parallel,
            workers=args.workers,
            batch_slots=1,
            include_view=False,
            base_seed=20_000,
        ),
    ]

    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(
        json.dumps(
            {
                "deck_id": deck.deck_id,
                "deck_name": deck.name,
                "pruned_cards": pruned,
                "suites": suites,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    print(f"Saved benchmark report to {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
