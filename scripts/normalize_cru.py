#!/usr/bin/env python3
"""Build the CRU catalog from a pinned local checkout of the-fab-cube card data."""

import argparse
import json
import pathlib
import subprocess

from fetch import REPO, filter_set_cards
from normalize import make_card_id, normalize_card, parse_opt_int

ROOT = pathlib.Path(__file__).resolve().parents[1]
IRA_FIRST_PRINTINGS = {
    "IRA001", "IRA002", "IRA003", "IRA004", "IRA005", "IRA006", "IRA007",
    "IRA010", "IRA011", "IRA012",
}


def canonical_ids(cards: list[dict]) -> dict[str, str]:
    earlier: dict[str, str] = {}
    for code in ("wtr", "arc"):
        path = ROOT / "data" / "normalized" / f"{code}_cards.json"
        for card in json.loads(path.read_text(encoding="utf-8"))["cards"]:
            earlier.setdefault(card["unique_id"], card["card_id"])
    for card in filter_set_cards(cards, "IRA"):
        number = card["primary_print_id"]
        if number in IRA_FIRST_PRINTINGS:
            earlier[card["unique_id"]] = make_card_id(number, parse_opt_int(card.get("pitch")))
    return earlier


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=pathlib.Path, help="Local the-fab-cube repository")
    parser.add_argument("--out", type=pathlib.Path, default=ROOT / "data/normalized/cru_cards.json")
    args = parser.parse_args()

    commit = subprocess.check_output(
        ["git", "-C", str(args.source), "rev-parse", "HEAD"], text=True
    ).strip()
    committed_data = subprocess.check_output(
        ["git", "-C", str(args.source), "show", f"{commit}:json/english/card.json"]
    )
    cards = json.loads(committed_data)
    earlier = canonical_ids(cards)
    normalized = []
    for raw in filter_set_cards(cards, "CRU"):
        card = normalize_card(raw)
        del card["functional_text"]
        card["printing_ids"] = raw["target_print_ids"]
        if canonical := earlier.get(card["unique_id"]):
            card["reprint_of"] = canonical
        elif set(raw["set_ids"]) & {"WTR", "ARC", "IRA"}:
            raise ValueError(f"Missing canonical ID for {card['primary_print_id']}")
        normalized.append(card)

    found = sorted(number for card in normalized for number in card["printing_ids"])
    expected = [f"CRU{number:03}" for number in range(198)]
    if found != expected:
        raise ValueError("CRU catalog must cover CRU000 through CRU197 exactly once")
    payload = {
        "source_repo": REPO,
        "source_commit": commit,
        "set_code": "CRU",
        "card_count": len(normalized),
        "printing_count": len(found),
        "cards": normalized,
    }
    args.out.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Normalized {len(normalized)} card identities from {len(found)} CRU collector numbers")


if __name__ == "__main__":
    main()
