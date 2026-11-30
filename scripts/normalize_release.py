#!/usr/bin/env python3
"""Build a release catalog from a pinned the-fab-cube checkout."""

import argparse
import json
import pathlib
import subprocess

from fetch import REPO, filter_set_cards
from normalize import normalize_card
from normalize_cru import ROOT, canonical_ids

# Put the booster first so a same-day reprint in a launch deck shares the
# booster identity. Keep the launch decks in collector-code order.
RELEASES = {
    "ELE": (
        (("ELE", 0, 237), ("BRI", 1, 31), ("LXI", 1, 30), ("OLD", 1, 32)),
        ("cru", "mon"),
    ),
    "EVR": ((("EVR", 0, 197),), ("cru", "mon", "ele")),
    "RVD": ((("RVD", 1, 27), ("DVR", 1, 28)), ("cru", "mon", "ele", "evr")),
    "UPR": (
        (("UPR", 0, 225), ("FAI", 1, 27), ("DRO", 1, 28)),
        ("cru", "mon", "ele", "evr", "rvd"),
    ),
    "DYN": ((("DYN", 0, 246),), ("cru", "mon", "ele", "evr", "rvd", "upr")),
    "OUT": (
        (("OUT", 0, 238), ("ARA", 1, 29), ("AZL", 1, 30), ("BEN", 1, 26),
         ("KAT", 1, 26), ("RIP", 1, 30), ("UZU", 1, 31)),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn"),
    ),
    "DTD": ((("DTD", 0, 235),), ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out")),
    "TCC": ((("TCC", 1, 108),), ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd")),
    "EVO": ((("EVO", 0, 250),), ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc")),
    # HVY255 is a perforated physical sheet representing four separate tokens.
    "HVY": (
        (("HVY", 0, 254), ("BET", 1, 30), ("KSI", 1, 30), ("KYO", 1, 29),
         ("OLA", 1, 30), ("RHI", 1, 29), ("VIC", 1, 30)),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo"),
    ),
}


DOUBLE_FACES = {
    "EVO": {"EVO010": ({"Action", "Construct"}, {"Demi-Hero", "Equipment"})},
    "DTD": {
        **{f"DTD{n:03}": ({"Instant", "Figment"}, {"Ally", "Angel"}) for n in range(5, 13)},
        "DTD164": ({"Demi-Hero"}, {"Demi-Hero", "Demon"}),
    },
    "UPR": {f"UPR{n:03}": ({"Action", "Invocation"}, {"Ally", "Dragon"}) for n in range(6, 18)},
    "DYN": {
        "DYN092": ({"Action", "Construct"}, {"Equipment", "Weapon"}),
        "DYN212": ({"Action", "Invocation"}, {"Ally", "Angel"}),
    },
}


def pair_printing_faces(
    product: list[dict], pairs: dict[str, tuple[set[str], set[str]]],
) -> tuple[list[dict], dict[str, dict]]:
    backs: dict[str, dict] = {}
    fronts: set[str] = set()
    first_faces = []
    for card in product:
        numbers = card["target_print_ids"]
        if len(numbers) != 1 or numbers[0] not in pairs:
            first_faces.append(card)
            continue
        number = numbers[0]
        front_types, back_types = pairs[number]
        types = set(card["types"])
        if not card["double_sided"]:
            raise ValueError(f"{number} is missing a double-sided printing")
        if back_types <= types and number not in backs:
            backs[number] = card
        elif front_types <= types and number not in fronts:
            first_faces.append(card)
            fronts.add(number)
        else:
            raise ValueError(f"{number} has an unexpected face: {sorted(types)}")
    if fronts != pairs.keys() or backs.keys() != pairs.keys():
        raise ValueError("Incomplete double-sided print pairs")
    return first_faces, backs


def normalize_release(cards: list[dict], release: str, commit: str) -> dict:
    products, prior_releases = RELEASES[release]
    earlier = canonical_ids(cards)
    for code in prior_releases:
        previous = ROOT / "data" / "normalized" / f"{code}_cards.json"
        for card in json.loads(previous.read_text(encoding="utf-8"))["cards"]:
            canonical = card.get("reprint_of", card["card_id"])
            earlier.setdefault(card["unique_id"], canonical)
            if back := card.get("back"):
                earlier.setdefault(back["unique_id"], canonical)

    normalized: dict[str, dict] = {}
    for code, first, last in products:
        product = filter_set_cards(cards, code)
        backs: dict[str, dict] = {}
        if pairs := DOUBLE_FACES.get(code):
            product, backs = pair_printing_faces(product, pairs)
        found = sorted(number for raw in product for number in raw["target_print_ids"])
        expected = [f"{code}{number:03}" for number in range(first, last + 1)]
        if found != expected:
            missing = sorted(set(expected) - set(found))
            extra = sorted(set(found) - set(expected))
            raise ValueError(f"{code}: expected {len(expected)} printings, found {len(found)}; "
                             f"missing {missing}, unexpected {extra}")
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
            if raw_back := backs.get(raw["primary_print_id"]):
                back = normalize_card(raw_back)
                del back["functional_text"]
                card["back"] = back
            if canonical := earlier.get(identity):
                card["reprint_of"] = canonical
            normalized[identity] = card

    identities = list(normalized.values())
    return {
        "source_repo": REPO,
        "source_commit": commit,
        "set_code": release,
        "card_count": len(identities),
        "printing_count": sum(len(card["printing_ids"]) for card in identities),
        "cards": identities,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", choices=RELEASES)
    parser.add_argument("source", type=pathlib.Path, help="Local the-fab-cube repository")
    parser.add_argument("--out", type=pathlib.Path)
    args = parser.parse_args()

    git = ["git", "-C", str(args.source)]
    commit = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    cards = json.loads(subprocess.check_output([*git, "show", f"{commit}:json/english/card.json"]))
    payload = normalize_release(cards, args.release, commit)
    output = args.out or ROOT / "data" / "normalized" / f"{args.release.lower()}_cards.json"
    output.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Normalized {payload['card_count']} {args.release} identities "
          f"from {payload['printing_count']} collector numbers")


if __name__ == "__main__":
    main()
