"""CLI entrypoint for `fab-train-kifu`: fine-tune a checkpoint from saved kifus."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from fab_ai.env.backend import DEFAULT_SERVER_BIN
from fab_ai.train.kifu import (
    DEFAULT_KIFU_DIR,
    DEFAULT_KIFU_OUT_DIR,
    KifuTrainConfig,
    list_kifus,
    load_kifu,
    train_from_kifus,
)
from fab_ai.ui.inspector import DEFAULT_CATALOG_PATH, discover_checkpoints, ensure_catalog


def main() -> int:
    parser = argparse.ArgumentParser(description="Fine-tune a FaB AI checkpoint from saved kifus.")
    parser.add_argument(
        "--base",
        default=None,
        help="Base checkpoint .pt (defaults to newest best.pt under runs/)",
    )
    parser.add_argument(
        "--kifu-dir",
        default=str(DEFAULT_KIFU_DIR),
        help="Directory containing saved kifu JSON files",
    )
    parser.add_argument(
        "--kifu-ids",
        nargs="*",
        default=None,
        help="Optional specific kifu IDs (defaults to all kifus in --kifu-dir)",
    )
    parser.add_argument("--out-dir", default=str(DEFAULT_KIFU_OUT_DIR))
    parser.add_argument(
        "--mode",
        default="human_and_winner",
        choices=["human_and_winner", "human_only", "winner_only", "all"],
    )
    parser.add_argument("--epochs", type=int, default=8)
    parser.add_argument("--lr", type=float, default=1e-4)
    parser.add_argument("--kl-coef", type=float, default=0.15)
    parser.add_argument("--device", default="auto")
    parser.add_argument("--binary", default=str(DEFAULT_SERVER_BIN))
    parser.add_argument("--catalog", default=str(DEFAULT_CATALOG_PATH))
    args = parser.parse_args()

    kifu_dir = Path(args.kifu_dir)
    if args.kifu_ids:
        records = [load_kifu(kid, kifu_dir=kifu_dir) for kid in args.kifu_ids]
    else:
        summaries = list_kifus(kifu_dir, strict=True)
        records = [load_kifu(s["kifu_id"], kifu_dir=kifu_dir) for s in summaries]

    if not records:
        print(f"[Kifu Train] No kifus found in {kifu_dir}. Play and save games in the UI first.")
        return 1

    base = args.base
    if base is None:
        ckpts = discover_checkpoints()
        if not ckpts:
            print("[Kifu Train] No base checkpoint found under runs/. Pass --base <ckpt.pt>.")
            return 1
        base = ckpts[0]

    cat = ensure_catalog(Path(args.binary), Path(args.catalog))
    cfg = KifuTrainConfig(
        mode=args.mode,
        epochs=args.epochs,
        lr=args.lr,
        kl_coef=args.kl_coef,
        device=args.device,
    )
    summary = train_from_kifus(
        base,
        records,
        cat,
        out_dir=args.out_dir,
        binary=args.binary,
        config=cfg,
    )
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    return 0
