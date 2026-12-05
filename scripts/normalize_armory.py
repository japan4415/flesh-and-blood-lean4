#!/usr/bin/env python3
"""Build normalized catalogs for the Armory Deck products, SPW, and promos.

The 26 booster-era releases already cover their printings. This script adds the
products that were first sold as Armory Decks plus the two Smash Palace products
and the constructed-format promos that are not part of those decks.

Each product is normalized to one logical card per `(name, pitch)` pair. Cards
that already have a canonical identifier in `data/normalized/` stay reprints and
keep their existing identifier, so the cumulative catalog never gains a second
definition for a card that is already implemented.

Run with a local `the-fab-cube/flesh-and-blood-cards` checkout:

    uv run --no-project scripts/normalize_armory.py <checkout>
"""

from __future__ import annotations

import argparse
import json
import pathlib
import subprocess

from fetch import REPO, filter_set_cards
from normalize import normalize_card

ROOT = pathlib.Path(__file__).resolve().parent.parent

# Armory Deck products in release order (docs/card-data.md §6).
ARMORY_PRODUCTS = (
    "AKO",  # Armory Deck - Kayo (2024-05-03)
    "ASB",  # Armory Deck - Boltyn (2024-07-12)
    "AAZ",  # Armory Deck - Azalea (2024-08-02)
    "AIO",  # Armory Deck - Dash I/O (2024-10-18)
    "AJV",  # Armory Deck Origins - Jarl Vetreiði (2024-11-29)
    "AST",  # Armory Deck - Aurora (2025-03-14)
    "AMX",  # Armory Deck - Maxx (2025-04-17)
    "ASR",  # Armory Deck - Ira (2025-07-11)
    "APR",  # Armory Deck Legends - Prism (2025-07-24)
    "AVS",  # Armory Deck Legends - Viserai (2025-07-24)
    "APS",  # Armory Deck - Pleiades (2025-09-19)
    "ARR",  # Armory Deck - Rhinar (2025-11-14)
    "AAC",  # Armory Deck - Arakni (2025-12-12)
    "AHA",  # Armory Deck Origins - Hala (2026-04-17)
    "AZS",  # Armory Deck - Zyggy (2026-05-29)
    "AOL",  # Armory Deck - Olympia (2026-08-07)
)

SMASH_PALACE_PRODUCTS = ("SPW",)

PROMO_PRODUCTS = ("FAB", "HER", "JDG", "LGS")

# Constructed-format promos first printed in a promo set (issue #1159 §3).
PROMO_PRINTS = {
    "FAB": ("FAB165",),
    "HER": ("HER117",),
    "LGS": ("LGS176", "LGS177", "LGS178", "LGS361", "LGS387"),
}

# Special-use judge / social promos (issue #1159 §4). The LSS print numbers are
# registered separately by `FabCards/LSS.lean`.
SPECIAL_PROMO_PRINTS = {
    "FAB": ("FAB094",),
    "HER": ("HER100",),
    "JDG": (
        "JDG000", "JDG001", "JDG003", "JDG005", "JDG006", "JDG009", "JDG019",
        "JDG024", "JDG025", "JDG030", "JDG038", "JDG060", "JDG062",
    ),
    "LGS": ("LGS099", "LGS355", "LGS360"),
    "LSS": (
        "LSS001", "LSS003", "LSS004", "LSS005", "LSS006", "LSS007", "LSS008",
        "LSS009", "LSS019", "LSS021", "LSS022", "LSS023",
    ),
}

RELEASES = {
    "ARD": (ARMORY_PRODUCTS, None),
    "SPW": (SMASH_PALACE_PRODUCTS, None),
    "PRM": (PROMO_PRODUCTS, {
        code: tuple(sorted(PROMO_PRINTS.get(code, ()) + SPECIAL_PROMO_PRINTS.get(code, ())))
        for code in PROMO_PRODUCTS
    }),
    "LSS": (("LSS",), {"LSS": SPECIAL_PROMO_PRINTS["LSS"]}),
}


def earlier_canonical_ids(exclude: set[str]) -> dict[str, str]:
    """Map every already-normalized physical card to its stable logical identifier."""
    earlier: dict[str, str] = {}
    for path in sorted((ROOT / "data" / "normalized").glob("*_cards.json")):
        if path.stem.removesuffix("_cards") in exclude:
            continue
        payload = json.loads(path.read_text(encoding="utf-8"))
        for card in payload.get("cards", []):
            canonical = card.get("reprint_of", card["card_id"])
            earlier.setdefault(card["unique_id"], canonical)
            if back := card.get("back"):
                earlier.setdefault(back["unique_id"], canonical)
    return earlier


def printing_face_order(raw: dict) -> dict[str, bool]:
    """Collect `print id -> is_front` for a double-sided printing."""
    order: dict[str, bool] = {}
    for printing in raw.get("printings") or []:
        info = printing.get("double_sided_card_info") or []
        if info and isinstance(printing.get("id"), str):
            order[printing["id"]] = bool(info[0].get("is_front", True))
    return order


def pair_double_faces(entries: list[dict], cards_by_id: dict[str, dict]) -> tuple[list[dict], dict[str, dict]]:
    """Merge the two physical faces of a double-sided Armory Deck card."""
    by_number: dict[str, list[dict]] = {}
    for entry in entries:
        for number in entry["target_print_ids"]:
            by_number.setdefault(number, []).append(entry)
    fronts: list[dict] = []
    backs: dict[str, dict] = {}
    dropped: set[str] = set()
    for number, group in by_number.items():
        if len(group) != 2 or group[0]["name"] == group[1]["name"]:
            continue
        first, second = group
        first_front = printing_face_order(cards_by_id[first["unique_id"]]).get(number)
        second_front = printing_face_order(cards_by_id[second["unique_id"]]).get(number)
        if first_front is None or second_front is None or first_front == second_front:
            raise ValueError(f"Ambiguous double-sided printing {number}")
        front, back = (first, second) if first_front else (second, first)
        if front["unique_id"] in dropped or back["unique_id"] in dropped:
            continue
        backs[front["unique_id"]] = back
        dropped.add(back["unique_id"])
    for entry in entries:
        if entry["unique_id"] not in dropped:
            fronts.append(entry)
    return fronts, backs


def normalize_release(
    cards: list[dict], products: tuple[str, ...], only_prints: dict[str, tuple[str, ...]] | None,
    earlier: dict[str, str],
) -> dict:
    cards_by_id = {card["unique_id"]: card for card in cards}
    normalized: dict[str, dict] = {}
    for code in products:
        product = filter_set_cards(cards, code)
        if only_prints is not None:
            wanted = set(only_prints.get(code, ()))
            product = [card for card in product if wanted & set(card["target_print_ids"])]
        found = {number for card in product for number in card["target_print_ids"]}
        missing = (set(only_prints.get(code, ())) - found) if only_prints is not None else set()
        if missing:
            raise ValueError(f"{code}: missing printings {sorted(missing)}")
        product, backs = pair_double_faces(product, cards_by_id)
        for raw in product:
            identity = raw["unique_id"]
            if identity in normalized:
                card = normalized[identity]
                card["printing_ids"] = sorted(set(card["printing_ids"]) | set(raw["target_print_ids"]))
                if code not in card["sets"]:
                    card["sets"].append(code)
                continue
            card = normalize_card(raw)
            del card["functional_text"]
            card["printing_ids"] = list(raw["target_print_ids"])
            if back_raw := backs.get(identity):
                back = normalize_card(back_raw)
                del back["functional_text"]
                card["back"] = back
            if canonical := earlier.get(identity):
                card["reprint_of"] = canonical
            elif (back_raw := backs.get(identity)) and (canonical := earlier.get(back_raw["unique_id"])):
                card["reprint_of"] = canonical
            normalized[identity] = card

    identities = list(normalized.values())
    identities.sort(key=lambda card: (len(card["card_id"]), card["card_id"]))
    return {
        "source_repo": REPO,
        "source_commit": "",
        "set_code": "",
        "card_count": len(identities),
        "printing_count": sum(len(card["printing_ids"]) for card in identities),
        "cards": identities,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=pathlib.Path, help="Local the-fab-cube repository")
    parser.add_argument("--out-dir", type=pathlib.Path, default=ROOT / "data" / "normalized")
    parser.add_argument("--check", action="store_true", help="Verify the committed files instead of writing")
    args = parser.parse_args()

    git = ["git", "-C", str(args.source)]
    commit = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    cards = json.loads(subprocess.check_output([*git, "show", f"{commit}:json/english/card.json"]))

    earlier = earlier_canonical_ids({release.lower() for release in RELEASES})
    seen_ids = {canonical for canonical in earlier.values()}
    outputs: list[tuple[pathlib.Path, str, str]] = []
    for release, (products, only_prints) in RELEASES.items():
        payload = normalize_release(cards, products, only_prints, earlier)
        payload["source_commit"] = commit
        payload["set_code"] = release
        duplicates = {card["card_id"] for card in payload["cards"]} & seen_ids
        if duplicates:
            raise ValueError(f"{release}: identifiers already in the catalog: {sorted(duplicates)}")
        for card in payload["cards"]:
            seen_ids.add(card["card_id"])
            earlier.setdefault(card["unique_id"], card["card_id"])
            if back := card.get("back"):
                earlier.setdefault(back["unique_id"], card["card_id"])
        rendered = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
        outputs.append((args.out_dir / f"{release.lower()}_cards.json", rendered, release))

    for path, rendered, release in outputs:
        if args.check:
            if not path.is_file() or path.read_text(encoding="utf-8") != rendered:
                print(f"normalize_armory --check: {path} is out of date")
                return 1
        else:
            path.write_text(rendered, encoding="utf-8")
        payload = json.loads(rendered)
        print(f"{release}: {payload['card_count']} logical cards "
              f"({payload['printing_count']} printings) -> {path}")
    if args.check:
        print("normalize_armory --check: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
