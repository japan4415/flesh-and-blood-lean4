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
    "MST": (
        (("MST", 0, 238), ("ENG", 1, 29), ("NUU", 1, 29), ("ZEN", 1, 29)),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy"),
    ),
    "FST": (
        (("AUR", 1, 29), ("TER", 1, 30)),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy", "mst"),
    ),
    "ROS": (
        (("ROS", 0, 256), ("AUA", 1, 29), ("FLR", 1, 29), ("OSC", 1, 29), ("VER", 1, 28)),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy", "mst", "fst"),
    ),
    "HNT": (
        (("HNT", 0, 264), ("ARK", 1, 27), ("CIN", 1, 29), ("FNG", 1, 29), ("WOD", 1, 34)),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy", "mst", "fst", "ros"),
    ),
    "SEA": (
        (("SEA", 0, 264), ("AGB", 1, 31),),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy", "mst", "fst", "ros", "hnt"),
    ),
    "MPG": (
        (("MPG", 0, 129), ("BDD", 1, 19), ("SMP", 1, 34),),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy", "mst", "fst", "ros", "hnt", "sea"),
    ),
    "SUP": (
        (("SUP", 0, 275),),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy", "mst", "fst", "ros", "hnt", "sea", "mpg"),
    ),
    "PEN": (
        (("PEN", 1, 348), ("ANQ", 0, 37),),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy", "mst", "fst", "ros", "hnt", "sea", "mpg", "sup"),
    ),
    "OMN": (
        (("OMN", 0, 250),),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy", "mst", "fst", "ros", "hnt", "sea", "mpg", "sup", "pen"),
    ),
    "MPW": (
        (("MPW", 1, 156), ("DDD", 1, 16),),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy", "mst", "fst", "ros", "hnt", "sea", "mpg", "sup", "pen", "omn"),
    ),
    "IAR": (
        (("IAR", 0, 262),),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy", "mst", "fst", "ros", "hnt", "sea", "mpg", "sup", "pen", "omn", "mpw"),
    ),
    "MPA": (
        (("MPA", 1, 157), ("AMO", 1, 33)),
        ("cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo", "hvy",
         "mst", "fst", "ros", "hnt", "sea", "mpg", "sup", "pen", "omn", "mpw", "iar"),
    ),
}


DOUBLE_FACES = {
    "IAR": {f"IAR{n:03}": ({"Hero"}, {"Hero", "Demon"}) for n in (106, 107)},
    "MST": {f"MST{n:03}": ({"Instant"}, {"Resource", "Chi"})
            for n in (0, 10, 32, 53, *range(95, 103))},
    "ENG": {f"ENG{n:03}": ({"Instant"}, {"Resource", "Chi"}) for n in range(25, 29)},
    "NUU": {f"NUU{n:03}": ({"Instant"}, {"Resource", "Chi"}) for n in (26, 27)},
    "ZEN": {f"ZEN{n:03}": ({"Instant"}, {"Resource", "Chi"}) for n in range(25, 29)},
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
        paired = [number for number in numbers if number in pairs]
        if not paired:
            first_faces.append(card)
            continue
        if paired != numbers or not card["double_sided"]:
            raise ValueError(f"Inconsistent double-sided printing for {numbers!r}")
        types = set(card["types"])
        if all(pairs[number][1] <= types and number not in backs for number in numbers):
            backs.update((number, card) for number in numbers)
            continue
        if len(numbers) == 1:
            number = numbers[0]
            front_types, _ = pairs[number]
            if front_types <= types and number not in fronts:
                first_faces.append(card)
                fronts.add(number)
                continue
        raise ValueError(f"Unexpected face of {numbers!r}: {sorted(types)}")
    if fronts != pairs.keys() or backs.keys() != pairs.keys():
        raise ValueError("Incomplete double-sided print pairs")
    return first_faces, backs


def normalize_release_card(raw: dict) -> dict:
    if "Meld" not in raw.get("card_keywords", []):
        card = normalize_card(raw)
        del card["functional_text"]
        if raw["target_set"] == "HNT" and raw["name"] == "Marked" and not raw["types"]:
            card["types"] = ["placeholder"]
        return card

    names = raw["name"].split(" // ")
    boxes = raw["type_text"].split(" // ")
    texts = raw["functional_text_plain"].split("\n//\n")
    if len(names) != 2 or len(boxes) != 2 or len(texts) != 2:
        raise ValueError(f"Unsupported split card layout for {raw['name']!r}")
    if set(word for box in boxes for word in box.split()) != set(raw["types"]):
        raise ValueError(f"Split card type mismatch for {raw['name']!r}")
    left, right = (
        normalize_card({**raw, "name": name, "type_text": box, "types": box.split(),
                        "functional_text_plain": part.removesuffix(". Go again") + ".\nGo again"
                        if part.endswith(". Go again") else part,
                        "card_keywords": [kw for kw in raw["card_keywords"] if kw.casefold() in part.casefold()]})
        for name, box, part in zip(names, boxes, texts, strict=True)
    )
    del left["functional_text"], right["functional_text"]
    right["power"] = None
    right["defense"] = None
    left["split_right"] = right
    return left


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
        if code == "MPA":
            # The three numbered Diseases share a perforated Basic printing.
            # The source lists the Silver Marvel but not those token faces.
            diseases = {"Bloodrot Pox": "MPA151", "Frailty": "MPA152", "Inertia": "MPA153"}
            earlier_diseases = {card["name"]: card for card in filter_set_cards(cards, "OUT")
                                if card["name"] in diseases}
            if earlier_diseases.keys() != diseases.keys():
                raise ValueError("Missing canonical Disease tokens for Mastery Pack Assassin")
            for name, number in diseases.items():
                product.append({**earlier_diseases[name], "target_set": code,
                                "primary_print_id": number, "target_print_ids": [number]})
        if code == "ROS":
            # The perforated ROS257 printing contains three earlier tokens.
            sheet = {card["name"] for card in product if "ROS257" in card["target_print_ids"]}
            if sheet != {"Embodiment of Earth", "Embodiment of Lightning", "Runechant"}:
                raise ValueError(f"Unexpected ROS257 contents: {sheet}")
            for card in product:
                if "ROS257" in card["target_print_ids"]:
                    card["target_print_ids"].remove("ROS257")
            product = [card for card in product if card["target_print_ids"]]
        if code == "IAR":
            # This printing offers a choice between two distinct token faces.
            tokens = {card["name"] for card in product if "IAR158" in card["target_print_ids"]}
            if tokens != {"Runechant", "Gate to i'Arathael"}:
                raise ValueError(f"Unexpected IAR158 contents: {tokens}")
            for card in product:
                if "IAR158" in card["target_print_ids"]:
                    card["target_print_ids"].remove("IAR158")
                    if card["target_print_ids"]:
                        card["primary_print_id"] = card["target_print_ids"][0]
            product = [card for card in product if card["target_print_ids"]]
        backs: dict[str, dict] = {}
        if pairs := DOUBLE_FACES.get(code):
            product, backs = pair_printing_faces(product, pairs)
        found = sorted(number for raw in product for number in raw["target_print_ids"])
        expected = [f"{code}{number:03}" for number in range(first, last + 1)]
        if code == "AMO":
            expected = [number for number in expected if number not in {"AMO030", "AMO031", "AMO032"}]
        if code == "BDD":
            expected.remove("BDD002")  # Nonfunctional demo marker.
        if code == "IAR":
            expected.remove("IAR158")
            expected.append("IAR666")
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
            card = normalize_release_card(raw)
            card["printing_ids"] = raw["target_print_ids"]
            if raw_back := backs.get(raw["primary_print_id"]):
                back = normalize_card(raw_back)
                del back["functional_text"]
                card["back"] = back
            if canonical := earlier.get(identity):
                card["reprint_of"] = canonical
            normalized[identity] = card

    identities = list(normalized.values())
    if release in {"SEA", "MPG", "SUP", "PEN", "OMN", "MPW", "IAR", "MPA"}:
        # Increasing ASCII IDs let Lean verify uniqueness with adjacent comparisons.
        identities.sort(key=lambda card: (len(card["card_id"]), card["card_id"]))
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
    parser.add_argument("--ref", default="HEAD", help="Source Git commit or ref")
    args = parser.parse_args()

    git = ["git", "-C", str(args.source)]
    commit = subprocess.check_output([*git, "rev-parse", args.ref], text=True).strip()
    cards = json.loads(subprocess.check_output([*git, "show", f"{commit}:json/english/card.json"]))
    payload = normalize_release(cards, args.release, commit)
    output = args.out or ROOT / "data" / "normalized" / f"{args.release.lower()}_cards.json"
    output.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Normalized {payload['card_count']} {args.release} identities "
          f"from {payload['printing_count']} collector numbers")


if __name__ == "__main__":
    main()
