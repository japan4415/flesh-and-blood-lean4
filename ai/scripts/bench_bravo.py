"""Run a private, resumable Bravo mirror benchmark."""

import argparse
import json
import multiprocessing as mp
import subprocess
import time
from pathlib import Path

import torch

from fab_ai.env.backend import DEFAULT_SERVER_BIN
from fab_ai.eval import (
    bravo_fixed,
    bravo_match,
    bravo_payment,
    bravo_pitch,
    bravo_planner,
    bravo_sparring,
)
from fab_ai.eval.bravo_match import CONFIG, IMITATION, MODELS, roster, sha, worker
from fab_ai.model.release import engine_revision, verified_checkpoint
from fab_ai.ui import payment


def validate_comparison(settings, seed, pairs):
    provenance = []
    for arm in IMITATION[:2]:
        path, expected = settings[arm]
        ck = verified_checkpoint(Path(path).read_bytes(), expected)
        if ck["initialization"] != arm or ck["base_sha256"] != (
            settings["m35"][1] if arm == "finetune" else None
        ):
            raise ValueError("Unexpected model initialization")
        if set(ck["training_seeds"]).intersection(range(seed, seed + pairs)):
            raise ValueError("Evaluation overlaps training")
        provenance.append(
            [ck[k] for k in ("dataset_sha256", "training_seeds", "model_config", "epochs", "seed")]
        )
    if provenance[0] != provenance[1]:
        raise ValueError("Training conditions differ")


def run(args):
    root = args.output
    root.mkdir(parents=True, exist_ok=True, mode=0o700)
    if args.pairs < 1 or args.workers < 1 or not 0 <= args.seed <= 2**64 - args.pairs:
        raise ValueError("Invalid seed range or workers")
    settings = {"deck": args.deck, "catalog": args.catalog, "binary": args.binary}
    hashes = {k: sha(v) for k, v in settings.items()}
    if not hashes["binary"].startswith(engine_revision()):
        raise ValueError("Expected the pinned Linux engine")
    catalog = subprocess.check_output([args.binary, "--export-cards", "--format", "silver_age"])
    if json.loads(catalog) != json.loads(args.catalog.read_text()):
        raise ValueError("Catalog does not match engine")
    hashes["runner"] = sha(__file__)
    models, matches = roster(
        args.imitation,
        args.head_to_head,
        args.compare_fixed,
        args.successor,
        args.pitch,
        args.planner,
        args.payment_search,
    )
    settings["models"] = models[:2] if args.head_to_head else models
    for n in models:
        if getattr(args, n) is None:
            raise ValueError(f"Missing --{n}")
        path, expected = getattr(args, n)
        if sha(path) != expected:
            raise ValueError(f"Incorrect digest for {n}")
        hashes[n] = expected
        settings[n] = path, expected
    if args.successor:
        bravo_match.validate_successor(settings, args.seed, args.pairs)
    if args.imitation:
        validate_comparison(settings, args.seed, args.pairs)
    for module in [bravo_fixed, bravo_match, payment]:
        hashes[module.__name__] = sha(module.__file__)
    manifest = {
        "seed": args.seed,
        "imitation": args.imitation,
        "pairs": args.pairs,
        "hashes": hashes,
        "config": CONFIG.to_dict(),
        "torch": str(torch.__version__),
    }
    if args.successor:
        manifest["successor"] = True
    if args.pitch or args.planner or args.payment_search:
        if args.payment_search:
            manifest["payment_search"] = True
            hashes[bravo_payment.__name__] = sha(bravo_payment.__file__)
        else:
            manifest["planner" if args.planner else "pitch"] = True
        if args.planner or args.payment_search:
            hashes[bravo_planner.__name__] = sha(bravo_planner.__file__)
        hashes[bravo_pitch.__name__] = sha(bravo_pitch.__file__)
        hashes[bravo_sparring.__name__] = sha(bravo_sparring.__file__)
        path, expected = settings["candidate"]
        ck = verified_checkpoint(Path(path).read_bytes(), expected)
        if any(args.seed <= s < args.seed + args.pairs for s in ck["training_seeds"]):
            raise ValueError("Evaluation overlaps training")
    if args.compare_fixed:
        manifest["compare_fixed"] = True
        hashes[bravo_sparring.__name__] = sha(bravo_sparring.__file__)
    if args.head_to_head:
        manifest["head_to_head"] = True
    path = root / "manifest.json"
    if path.exists():
        if json.loads(path.read_text()) != manifest:
            raise ValueError("Cannot resume with different inputs")
    else:
        if any(root.iterdir()):
            raise ValueError("Output must be empty on first run")
        path.write_text(json.dumps(manifest, indent=2))
    ctx = mp.get_context("spawn")
    jobs = ctx.Queue()
    jobs.cancel_join_thread()
    workers = [ctx.Process(target=worker, args=(settings, jobs)) for _ in range(args.workers)]
    for proc in workers:
        proc.start()
    try:
        for seed in range(args.seed, args.seed + args.pairs):
            for a, b in matches:
                path = root / f"{seed}-{a}-{b}.json"
                if not path.exists():
                    jobs.put((seed, a, b, path))
        for _ in workers:
            jobs.put(None)
        while any(proc.is_alive() for proc in workers):
            if any(proc.exitcode for proc in workers):
                raise RuntimeError("Worker failed. Inspect error and resume.")
            time.sleep(1)
        if any(proc.exitcode for proc in workers):
            raise RuntimeError("Worker failed")
    finally:
        for proc in workers:
            if proc.is_alive():
                proc.terminate()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--imitation", action="store_true", help="Use finetune and scratch in place of v6 and v5"
    )
    p.add_argument(
        "--head-to-head",
        action="store_true",
        help="Run only finetune vs scratch (with --imitation) or v6 vs v5",
    )
    p.add_argument(
        "--compare-fixed",
        action="store_true",
        help="Compare frozen and sparring policies against --finetune",
    )
    p.add_argument(
        "--successor",
        action="store_true",
        help="Run --candidate against its --base with training seed checks",
    )
    p.add_argument(
        "--payment-search", action="store_true", help="Run --candidate against BravoPayment"
    )
    p.add_argument("--planner", action="store_true", help="Run --candidate against BravoPlanner")
    p.add_argument("--pitch", action="store_true", help="Run --candidate against BravoPitch")
    for name in dict.fromkeys(MODELS + IMITATION + ("candidate", "base")):
        p.add_argument("--" + name, nargs=2, metavar=("FILE", "SHA256"))
    for name in ["deck", "catalog", "output"]:
        p.add_argument("--" + name, required=True, type=Path)
    p.add_argument("--binary", type=Path, default=DEFAULT_SERVER_BIN)
    p.add_argument("--pairs", type=int, default=500)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--seed", type=int, default=3100000000)
    run(p.parse_args())
