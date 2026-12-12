"""CLI evaluation entrypoint: Duplicate Match arena between baseline and neural agents."""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import subprocess
from dataclasses import asdict
from pathlib import Path

from fab_ai.agents.base import Agent, GreedyHeuristicBot, RandomBot
from fab_ai.cards.catalog import CardCatalog
from fab_ai.decks.fabrary import DeckDefinition, load_deck_file
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig
from fab_ai.eval.arena import (
    DuplicateMatchSummary,
    evaluate_duplicate_match,
    wilson_ci,
    win_rate_to_elo,
)


def _load_catalog(binary: Path, catalog_path: Path | None) -> CardCatalog:
    if catalog_path is not None and catalog_path.exists():
        return CardCatalog.from_json_file(catalog_path)
    proc = subprocess.run(
        [str(binary), "--export-cards", "--format", "silver_age"],
        capture_output=True,
        text=True,
        check=True,
    )
    data = json.loads(proc.stdout)
    if catalog_path is not None:
        catalog_path.parent.mkdir(parents=True, exist_ok=True)
        catalog_path.write_text(proc.stdout, encoding="utf-8")
    return CardCatalog(data["cards"])


def _build_agent(spec: str, catalog: CardCatalog, seed: int) -> Agent:
    if spec == "random":
        return RandomBot(seed=seed)
    if spec == "heuristic":
        return GreedyHeuristicBot(catalog)
    if spec.startswith("cycle:"):
        from fab_ai.agents.cycle_search import CycleLookaheadAgent

        ckpt = spec.split(":", 1)[1]
        return CycleLookaheadAgent.from_checkpoint(ckpt, catalog=catalog, device="cpu", starting_life=20.0)
    if spec.startswith("mcts"):
        # Formats: "mcts:<ckpt>" (4x16=64 sims) or "mcts<D>x<S>:<ckpt>" (e.g. "mcts4x16:runs/m26/best.pt")
        from fab_ai.agents.search import DeterminizedMCTSAgent, SearchConfig

        prefix, ckpt = spec.split(":", 1)
        d, s = 4, 16
        if len(prefix) > 4 and "x" in prefix[4:]:
            ds = prefix[4:].split("x", 1)
            d, s = int(ds[0]), int(ds[1])
        return DeterminizedMCTSAgent.from_checkpoint(
            ckpt,
            catalog=catalog,
            device="cpu",
            starting_life=20.0,
            config=SearchConfig(num_determinizations=d, sims_per_det=s),
        )
    # Neural checkpoint path
    from fab_ai.agents.neural import NeuralAgent

    return NeuralAgent.from_checkpoint(spec, catalog=catalog, greedy=True)


def _eval_chunk(
    spec_a: str,
    spec_b: str,
    deck_json: str,
    catalog_json_path: str,
    binary: str,
    num_pairs: int,
    base_seed: int,
) -> DuplicateMatchSummary:
    import torch

    torch.set_num_threads(1)
    deck = DeckDefinition.model_validate_json(deck_json)
    cat = CardCatalog.from_json_file(catalog_json_path)
    agent_a = _build_agent(spec_a, cat, seed=base_seed ^ 0x1111)
    agent_b = _build_agent(spec_b, cat, seed=base_seed ^ 0x2222)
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


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Duplicate Match evaluation arena.")
    parser.add_argument("--agent-a", default="heuristic", help="random | heuristic | checkpoint.pt")
    parser.add_argument("--agent-b", default="random", help="random | heuristic | checkpoint.pt")
    parser.add_argument(
        "--deck",
        default="decks/silver_age/sample.json",
        help="Normalized deck JSON",
    )
    parser.add_argument("--pairs", type=int, default=20, help="Number of Duplicate Match pairs (2*pairs games)")
    parser.add_argument("--workers", type=int, default=4, help="Parallel worker processes")
    parser.add_argument("--base-seed", type=int, default=10_000)
    parser.add_argument("--binary", default=str(DEFAULT_SERVER_BIN))
    parser.add_argument("--catalog", default="artifacts/cards_silver_age.json")
    parser.add_argument("--out", default=None, help="Optional JSON output path")
    args = parser.parse_args()

    binary = Path(args.binary)
    catalog_path = Path(args.catalog)
    _load_catalog(binary, catalog_path)
    deck = load_deck_file(args.deck)
    deck_json = deck.model_dump_json()

    workers = max(1, min(args.workers, args.pairs))
    per_w = [args.pairs // workers + (1 if i < args.pairs % workers else 0) for i in range(workers)]

    summaries: list[DuplicateMatchSummary] = []
    if workers == 1:
        summaries.append(
            _eval_chunk(
                args.agent_a,
                args.agent_b,
                deck_json,
                str(catalog_path),
                str(binary),
                per_w[0],
                args.base_seed,
            )
        )
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
            futs = []
            off = 0
            for n in per_w:
                if n > 0:
                    futs.append(
                        ex.submit(
                            _eval_chunk,
                            args.agent_a,
                            args.agent_b,
                            deck_json,
                            str(catalog_path),
                            str(binary),
                            n,
                            args.base_seed + off,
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
    agg = DuplicateMatchSummary(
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

    print(
        f"[Arena] {args.agent_a} vs {args.agent_b} | games={agg.total_games} "
        f"(A={agg.a_wins}, B={agg.b_wins}, draw={agg.draws}, trunc={agg.truncated}) | "
        f"A win_rate={agg.a_win_rate*100:.1f}% (95% CI [{agg.ci_low*100:.1f}%, {agg.ci_high*100:.1f}%]) | "
        f"Elo diff={agg.elo_diff:+.1f}"
    )

    if args.out:
        out_p = Path(args.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(asdict(agg), indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
