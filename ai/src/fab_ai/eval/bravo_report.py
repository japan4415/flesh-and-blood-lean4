"""Paired estimates over complete common seeds. Never treat seats as independent."""

import argparse
import json
from collections import Counter
from pathlib import Path
from statistics import mean

import numpy as np

from fab_ai.eval.bravo_match import roster


def read_pairs(root: Path):
    manifest = json.loads((root / "manifest.json").read_text())
    _, matches = roster(
        manifest.get("imitation", False),
        manifest.get("head_to_head", False),
        manifest.get("compare_fixed", False),
        manifest.get("successor", False),
        manifest.get("pitch", False),
        manifest.get("planner", False),
        manifest.get("payment_search", False),
    )
    complete = {match: [] for match in matches}
    missing = 0
    for seed in range(manifest["seed"], manifest["seed"] + manifest["pairs"]):
        block = {}
        openings = set()
        for a, b in matches:
            path = root / f"{seed}-{a}-{b}.json"
            if not path.exists():
                missing += 1
                continue
            rows = json.loads(path.read_text())
            if len(rows) != 2 or {r["seat"] for r in rows} != {0, 1}:
                raise ValueError(f"Invalid seats in {path.name}")
            for first, r in zip((True, False), rows, strict=True):
                if (r["seed"], r["a"], r["b"], r["first"]) != (seed, a, b, first):
                    raise ValueError(f"Incorrect pair in {path.name}")
                if r["result"] not in ("win", "loss", "draw", "truncated"):
                    raise ValueError(f"Unknown result in {path.name}")
                openings.add((r["opening"], r["seat"] if first else 1 - r["seat"]))
            block[a, b] = rows
        if len(openings) > 1:
            raise ValueError(f"Opening mismatch for seed {seed}")
        if len(block) == len(matches):
            for key, rows in block.items():
                complete[key].append(rows)
    return complete, missing


def estimate(values):
    """Percentile bootstrap over seed-level observations, with deterministic resampling."""
    n = len(values)
    result = {"mean": mean(values), "ci95": None}
    if n >= 30 and len(set(values)) > 1:
        rng = np.random.default_rng(419)
        data = np.asarray(values, dtype=float)
        samples = np.concatenate([rng.choice(data, size=(100, n)).mean(axis=1) for _ in range(100)])
        result["ci95"] = np.quantile(samples, [0.025, 0.975]).tolist()
    return result


def wins(pair):
    return sum(r["result"] == "win" for r in pair) / 2


def summarize(pairs):
    games = [r for pair in pairs for r in pair]
    counts = Counter(r["result"] for r in games)
    return {
        "games": len(games),
        **{k: counts[k] for k in ("win", "loss", "draw", "truncated")},
        "rollbacks": sum(r["rollbacks"] for r in games),
        "first_wins": sum(r["first"] and r["result"] == "win" for r in games),
        "second_wins": sum(not r["first"] and r["result"] == "win" for r in games),
        "sweeps": sum(wins(p) == 1 for p in pairs),
        "swept": sum(all(r["result"] == "loss" for r in p) for p in pairs),
        "mean_turns": mean(r["turns"] for r in games),
        "mean_life_margin": mean(r["margin"] for r in games),
        "win_rate": None if counts["truncated"] else estimate([wins(p) for p in pairs]),
    }


def compare(left, right):
    changes = Counter()
    delta = []
    for p, q in zip(left, right, strict=True):
        for x, y in zip(p, q, strict=True):
            if (x["seed"], x["first"]) != (y["seed"], y["first"]):
                raise ValueError("Unpaired fixed games")
            if "truncated" in (x["result"], y["result"]):
                return None
            changes[y["result"], x["result"]] += 1
        delta.append(wins(p) - wins(q))
    return {
        "loss_to_win": changes["loss", "win"],
        "win_to_loss": changes["win", "loss"],
        "win_rate_delta": estimate(delta),
    }


def report(root, partial=False):
    pairs, missing = read_pairs(root)
    if missing and not partial:
        raise ValueError(f"{missing} missing pairs, use --partial for interim results")
    n = len(next(iter(pairs.values())))
    if not n:
        raise ValueError("No complete seed")
    result = {
        "common_seeds": n,
        "missing_pairs": missing,
        "matches": {f"{a}-{b}": summarize(rows) for (a, b), rows in pairs.items()},
        "against_fixed": {
            f"{a}-{b}": compare(pairs[a, "fixed"], pairs[b, "fixed"])
            for a, b in pairs
            if (a, "fixed") in pairs and (b, "fixed") in pairs
        },
    }
    policy = "planner" if ("candidate", "planner") in pairs else "pitch"
    if ("candidate", "payment") in pairs:
        policy = "payment"
    if ("candidate", policy) in pairs:
        games = [g for pair in pairs["candidate", policy] for g in pair]
        if policy in ("planner", "payment"):
            counts = Counter()
            for game in games:
                counts.update(game["planning"])
            result["planning"] = dict(counts)
        result["pitch_memory"] = {
            "inferred_decisions": sum(g["inferred"] for g in games),
            "games_with_inference": sum(g["inferred"] > 0 for g in games),
            "extra_blocks": sum(g["extra_blocks"] for g in games),
            "games_with_extra_blocks": sum(g["extra_blocks"] > 0 for g in games),
        }
    if ("sparring", "finetune") in pairs:
        result["sparring_vs_fixed"] = compare(
            pairs["sparring", "finetune"], pairs["fixed", "finetune"]
        )
    return result


def payment_comparison(root: Path, control: Path):
    """Compare complete runs from the fixed strategies' point of view."""
    current, previous = [json.loads((p / "manifest.json").read_text()) for p in (root, control)]
    if not current.pop("payment_search", False) or not previous.pop("planner", False):
        raise ValueError("Expected payment search and planner control")
    current["hashes"].pop("fab_ai.eval.bravo_payment")
    if current != previous:
        raise ValueError("Different benchmark inputs")

    def fixed_results(path, policy):
        pairs, missing = read_pairs(path)
        if missing or not pairs["candidate", policy]:
            raise ValueError("Incomplete payment comparison")
        reverse = {"win": "loss", "loss": "win"}
        return [
            [{**g, "result": reverse.get(g["result"], g["result"])} for g in pair]
            for pair in pairs["candidate", policy]
        ]

    new = fixed_results(root, "payment")
    old = fixed_results(control, "planner")
    for left, right in zip(new, old, strict=True):
        for a, b in zip(left, right, strict=True):
            if (a["opening"], a["seat"]) != (b["opening"], b["seat"]):
                raise ValueError("Unpaired opening")
    return compare(new, old)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--partial", action="store_true")
    parser.add_argument("--planner-control", type=Path)
    args = parser.parse_args()
    output = report(args.root, args.partial)
    if args.planner_control:
        output["payment_vs_planner"] = payment_comparison(args.root, args.planner_control)
    print(json.dumps(output, indent=2))
