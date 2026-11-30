#!/usr/bin/env python3
"""Build the Monarch release catalog from a pinned the-fab-cube checkout."""

import argparse
import json
import pathlib
import subprocess

from fetch import REPO, filter_set_cards
from normalize import normalize_card
from normalize_cru import ROOT, canonical_ids

# Resolve same-day reprints to the booster first, then by deck code.
PRODUCTS = (("MON", 0, 306), ("BOL", 1, 30), ("CHN", 1, 30),
            ("LEV", 1, 29), ("PSM", 1, 30))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=pathlib.Path, help="Local the-fab-cube repository")
    parser.add_argument("--out", type=pathlib.Path, default=ROOT / "data/normalized/mon_cards.json")
    args = parser.parse_args()

    git = ["git", "-C", str(args.source)]
    commit = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    cards = json.loads(subprocess.check_output([*git, "show", f"{commit}:json/english/card.json"]))
    earlier = canonical_ids(cards)
    cru_path = ROOT / "data/normalized/cru_cards.json"
    for card in json.loads(cru_path.read_text(encoding="utf-8"))["cards"]:
        earlier.setdefault(card["unique_id"], card.get("reprint_of", card["card_id"]))

    normalized = {}
    for code, first, last in PRODUCTS:
        product = filter_set_cards(cards, code)
        found = sorted(number for raw in product for number in raw["target_print_ids"])
        expected = [f"{code}{number:03}" for number in range(first, last + 1)]
        if found != expected:
            raise ValueError(f"{code} must cover {expected[0]} through {expected[-1]} exactly once")
        for raw in product:
            identity = raw["unique_id"]
            if identity in normalized:
                card = normalized[identity]
                card["printing_ids"].extend(raw["target_print_ids"])
                card["sets"].append(code)
                continue
            card = normalize_card(raw)
            del card["functional_text"]
            card["printing_ids"] = raw["target_print_ids"]
            if canonical := earlier.get(identity):
                card["reprint_of"] = canonical
            normalized[identity] = card

    release_cards = list(normalized.values())
    printings = sum(len(card["printing_ids"]) for card in release_cards)
    payload = {
        "source_repo": REPO,
        "source_commit": commit,
        "set_code": "MON",
        "card_count": len(release_cards),
        "printing_count": printings,
        "cards": release_cards,
    }
    args.out.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Normalized {len(release_cards)} card identities from {printings} Monarch collector numbers")


if __name__ == "__main__":
    main()
