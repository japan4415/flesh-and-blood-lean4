#!/usr/bin/env python3
"""Normalize raw the-fab-cube snapshot JSON into canonical Lean-ready card data.

Classifies types into Supertypes / CardTypes / Subtypes, assigns stable CardIds
with color suffixes for pitched cards, extracts true printed ability keywords
(distinguishing conditional mentions like 'this gets go again' from standalone
printed keywords), and validates that no unknown tokens are silently dropped.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys

CLASS_MAP = {
    "Adjudicator": "adjudicator",
    "Assassin": "assassin",
    "Bard": "bard",
    "Brute": "brute",
    "Guardian": "guardian",
    "Illusionist": "illusionist",
    "Mechanologist": "mechanologist",
    "Merchant": "merchant",
    "Necromancer": "necromancer",
    "Ninja": "ninja",
    "Pirate": "pirate",
    "Ranger": "ranger",
    "Runeblade": "runeblade",
    "Shapeshifter": "shapeshifter",
    "Thief": "thief",
    "Warrior": "warrior",
    "Wizard": "wizard",
}

TALENT_MAP = {
    "Chaos": "chaos",
    "Draconic": "draconic",
    "Earth": "earth",
    "Elemental": "elemental",
    "Ice": "ice",
    "Light": "light",
    "Lightning": "lightning",
    "Mystic": "mystic",
    "Revered": "revered",
    "Reviled": "reviled",
    "Royal": "royal",
    "Shadow": "shadow",
}

CARD_TYPE_MAP = {
    "Action": "action",
    "Attack Reaction": "attackReaction",
    "Block": "block",
    "Companion": "companion",
    "Defense Reaction": "defenseReaction",
    "Demi-Hero": "demiHero",
    "Equipment": "equipment",
    "Event": "event",
    "Hero": "hero",
    "Instant": "instant",
    "Macro": "macro",
    "Mentor": "mentor",
    "Placeholder Card": "placeholder",
    "Resource": "resource",
    "Token": "token",
    "Weapon": "weapon",
}

SUBTYPE_MAP = {
    "Affliction": "affliction",
    "Ally": "ally",
    "Angel": "angel",
    "Arms": "arms",
    "Arrow": "arrow",
    "Ash": "ash",
    "Attack": "attack",
    "Aura": "aura",
    "Axe": "axe",
    "Base": "base",
    "Book": "book",
    "Bow": "bow",
    "Chest": "chest",
    "Chi": "chi",
    "Claw": "claw",
    "Club": "club",
    "Construct": "construct",
    "Dagger": "dagger",
    "Demon": "demon",
    "Disease": "disease",
    "Dragon": "dragon",
    "Evo": "evo",
    "Fiddle": "fiddle",
    "Figment": "figment",
    "Flail": "flail",
    "Gem": "gem",
    "Gun": "gun",
    "Hammer": "hammer",
    "Head": "head",
    "Invocation": "invocation",
    "Item": "item",
    "Landmark": "landmark",
    "Legs": "legs",
    "Mercenary": "mercenary",
    "Off-Hand": "offHand",
    "1H": "oneHanded",
    "Orb": "orb",
    "Pistol": "pistol",
    "Pit-Fighter": "pitFighter",
    "Polearm": "polearm",
    "Quiver": "quiver",
    "Rock": "rock",
    "Rosetta": "rosetta",
    "Scepter": "scepter",
    "Shuriken": "shuriken",
    "Scroll": "scroll",
    "Scythe": "scythe",
    "Song": "song",
    "Staff": "staff",
    "Sword": "sword",
    "Trap": "trap",
    "2H": "twoHanded",
    "Wrench": "wrench",
    "Young": "young",
    "Brush": "brush",
    "Cannon": "cannon",
    "Cog": "cog",
    "High Seas": "highSeas",
    "Log": "log",
    "Lute": "lute",
    "Omens of the Third Age": "omensOfTheThirdAge",
    "Zombie": "zombie",
}

PITCH_SUFFIX = {1: ("R", "red"), 2: ("Y", "yellow"), 3: ("B", "blue")}

# Effect keywords (CR 8.5) that the-fab-cube puts in card_keywords but belong in IR Prim.
EFFECT_ONLY_KEYWORDS = {"Intimidate", "Opt", "Charge", "Transform", "Negate", "Attack Reaction", "Instant", "Freeze", "Clash", "Wager", "Mark", "Retrieve", "Attack", "Go Fish", "Steal", "Awaken", "Sharpen", "Traverse", "Cure"}


def parse_opt_int(val: object) -> int | None:
    if val is None:
        return None
    s = str(val).strip()
    if s == "":
        return None
    return int(s)


def make_card_id(primary_print_id: str, pitch: int | None) -> str:
    m = re.match(r"^([A-Z]+)(\d+)$", primary_print_id)
    if m:
        base = f"{m.group(1)}_{m.group(2)}"
    else:
        base = re.sub(r"[^A-Za-z0-9_]", "_", primary_print_id)
    if pitch in PITCH_SUFFIX:
        return f"{base}_{PITCH_SUFFIX[pitch][0]}"
    return base


def keyword_supertype(label: str) -> dict:
    if label == "Generic":
        return {"kind": "generic"}
    if label in CLASS_MAP:
        return {"kind": "class_", "val": CLASS_MAP[label]}
    if label in TALENT_MAP:
        return {"kind": "talent", "val": TALENT_MAP[label]}
    raise ValueError(f"Unknown supertype {label!r} in keyword")


ADDITIONAL_KEYWORDS = {
    "Watery Grave": "wateryGrave",
    "Perched": "perched",
    "High Tide": "highTide",
    "The Crowd Cheers": "crowdCheers",
    "The Crowd Boos": "crowdBoos",
    "Suspense": "suspense",
    "Ice Bond": "iceBond",
    "Lightning Bond": "lightningBond",
    "Fragment": "fragment",
    "Quickstrike": "quickstrike",
    "Starfall": "starfall",
    "Binds": "binds",
    "Usurp": "usurp",
    "Decay": "decay",
    "Incarnate": "incarnate",
    "Unique": "unique",
    "Heavy": "heavy",
    "Pairs": "pairs",
}


def extract_keywords(card: dict) -> list[dict]:
    """Extract printed KeywordInsts, avoiding conditional text false positives."""
    text = card.get("functional_text_plain") or ""
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    raw_kws = card.get("card_keywords") or []
    result: list[dict] = []

    # The source splits comma-separated keyword headings into separate entries.
    essence_line = next((line for line in lines if line.startswith("Essence of ") and "," in line), "")
    fragments = [part.strip() for part in essence_line.split(",")] if essence_line else []
    if fragments and all(part in raw_kws for part in fragments):
        raw_kws = [essence_line if kw == fragments[0] else kw for kw in raw_kws if kw not in fragments[1:]]

    for kw in raw_kws:
        if kw in EFFECT_ONLY_KEYWORDS or kw == "Reload" or kw.startswith(("Opt ", "Amp ")):
            continue
        if kw == "Go again":
            # Only treat as printed static keyword if 'Go again' stands on its own line.
            if any(ln == "Go again" for ln in lines):
                result.append({"kind": "goAgain"})
        elif kw == "Boost":
            result.append({"kind": "boost"})
        elif kw in ADDITIONAL_KEYWORDS:
            result.append({"kind": ADDITIONAL_KEYWORDS[kw]})
        elif kw == "Arcane Barrier X":
            result.append({"kind": "arcaneBarrierVariable"})
        elif kw.startswith("Shadow Resist "):
            amount = kw.removeprefix("Shadow Resist ")
            if not amount.isdecimal():
                raise ValueError(f"Invalid Shadow Resist amount {amount!r}")
            result.append({"kind": "shadowResist", "arg": int(amount)})
        elif kw.startswith("Arcane Barrier "):
            amount = kw.removeprefix("Arcane Barrier ")
            if not amount.isdecimal():
                raise ValueError(f"Invalid Arcane Barrier amount {amount!r}")
            result.append({"kind": "arcaneBarrier", "arg": int(amount)})
        elif kw == "Dominate":
            if any(ln == "Dominate" for ln in lines):
                result.append({"kind": "dominate"})
        elif kw == "Overpower":
            if any(ln == "Overpower" for ln in lines):
                result.append({"kind": "overpower"})
        elif kw == "Battleworn":
            result.append({"kind": "battleworn"})
        elif kw.casefold() == "blade break":
            result.append({"kind": "bladeBreak"})
        elif kw == "Temper":
            result.append({"kind": "temper"})
        elif kw == "Guardwell":
            result.append({"kind": "guardwell"})
        elif kw == "Combo":
            result.append({"kind": "combo"})
        elif kw == "Crush":
            result.append({"kind": "crush"})
        elif kw == "Reprise":
            result.append({"kind": "reprise"})
        elif kw == "Phantasm":
            result.append({"kind": "phantasm"})
        elif kw == "Spectra":
            result.append({"kind": "spectra"})
        elif kw in ("Material", "Rupture", "Contract", "Ephemeral", "Surge", "Stealth"):
            result.append({"kind": kw.lower()})
        elif kw in ("Solflare", "Unity", "Rune Gate", "Mirage"):
            result.append({"kind": "runeGate" if kw == "Rune Gate" else kw.lower()})
        elif kw == "Beat Chest":
            result.append({"kind": "beatChest"})
        elif kw in ("Earth Bond", "Lightning Flow"):
            result.append({"kind": "earthBond" if kw == "Earth Bond" else "lightningFlow"})
        elif kw.startswith("Arcane Shelter "):
            amount = kw.removeprefix("Arcane Shelter ")
            if not amount.isdecimal():
                raise ValueError(f"Invalid Arcane Shelter amount {amount!r}")
            result.append({"kind": "arcaneShelter", "arg": int(amount)})
        elif kw == "Spellvoid X":
            result.append({"kind": "spellvoidVariable"})
        elif kw == "Evo Upgrade":
            result.append({"kind": "evoUpgrade"})
        elif kw in ("Crank", "Scrap", "Galvanize", "Protect", "Tower", "Modular", "Ambush", "Transcend", "Cloaked", "Meld", "Decompose"):
            result.append({"kind": kw.lower()})
        elif kw == "Blood Debt":
            result.append({"kind": "bloodDebt"})
        elif kw == "Ward X":
            result.append({"kind": "wardVariable"})
        elif kw.startswith(("Spellvoid ", "Ward ", "Heave ", "Quell ", "Piercing ")):
            keyword, _, amount = kw.partition(" ")
            if not amount.isdecimal():
                raise ValueError(f"Invalid {keyword} amount {amount!r}")
            result.append({"kind": keyword.lower(), "arg": int(amount)})
        elif kw.startswith("Essence of "):
            names = re.split(r",\s*(?:and\s+)?|\s+and\s+", kw.removeprefix("Essence of "))
            result.append({"kind": "essence", "supertypes": [keyword_supertype(name) for name in names]})
        elif kw.endswith(" Fusion"):
            joiner = " and/or " if " and/or " in kw else " and "
            names = kw.removesuffix(" Fusion").split(joiner)
            result.append({
                "kind": "fusion",
                "supertypes": [keyword_supertype(name) for name in names],
                "requires_all": joiner == " and ",
            })
        elif kw.startswith("Channel "):
            result.append({"kind": "channel", "supertype": keyword_supertype(kw.removeprefix("Channel "))})
        elif kw == "Legendary":
            result.append({"kind": "legendary"})
        elif kw == "Unlimited":
            result.append({"kind": "unlimited"})
        elif kw == "Universal":
            result.append({"kind": "universal"})
        elif kw.endswith(" Specialization"):
            hero = kw[: -len(" Specialization")].strip()
            result.append({"kind": "specialization", "arg": hero})
        else:
            raise ValueError(f"Unknown keyword {kw!r} on card {card.get('name')!r}")

    return result


def hybrid_supertypes(type_text: str, supertypes: list[dict]) -> list[list[dict]] | None:
    type_box = type_text.partition(" - ")[0]
    left, slash, right = type_box.partition(" / ")
    if not slash:
        return None
    supertype_labels = CLASS_MAP.keys() | TALENT_MAP.keys() | {"Generic"}
    groups = [
        [keyword_supertype(label) for label in part.split() if label in supertype_labels]
        for part in (left, right)
    ]
    reported = groups[0] + groups[1]
    if not all(groups) or any(value not in supertypes for value in reported) or any(
        value not in reported for value in supertypes
    ):
        raise ValueError(f"Invalid hybrid supertype groups in {type_text!r}")
    return groups


def normalize_card(card: dict) -> dict:
    supertypes: list[dict] = []
    card_types: list[str] = []
    subtypes: list[str] = []

    printed_specializations = []
    types = card.get("types") or []
    for t in types:
        if (t == "Arakni" and "Mentor" in types) or (
            t in ("Puffin", "Scurv") and "Companion" in types
        ):
            printed_specializations.append({"kind": "specialization", "arg": t})
            continue
        if t == "Generic":
            supertypes.append({"kind": "generic"})
        elif t in CLASS_MAP:
            supertypes.append({"kind": "class_", "val": CLASS_MAP[t]})
        elif t in TALENT_MAP:
            supertypes.append({"kind": "talent", "val": TALENT_MAP[t]})
        elif t in CARD_TYPE_MAP:
            card_types.append(CARD_TYPE_MAP[t])
        elif t in SUBTYPE_MAP:
            subtypes.append(SUBTYPE_MAP[t])
        else:
            raise ValueError(f"Unknown type token {t!r} on card {card.get('name')!r}")

    pitch = parse_opt_int(card.get("pitch"))
    color = PITCH_SUFFIX[pitch][1] if pitch in PITCH_SUFFIX else None
    printed_cost = card.get("cost")
    multiplied_cost = re.fullmatch(r"X([1-9]\d*)", str(printed_cost))
    variable_factor = (
        int(multiplied_cost.group(1)) if multiplied_cost
        else len(printed_cost) if re.fullmatch(r"X+", str(printed_cost))
        else 0
    )
    cost_res = 0 if variable_factor else parse_opt_int(printed_cost)
    is_action_card = "action" in card_types and "token" not in card_types
    cost = (
        {"actionPoints": 1 if is_action_card else 0, "resources": cost_res}
        if cost_res is not None
        else None
    )

    text = (card.get("functional_text_plain") or "").strip()
    text_hash = hashlib.sha256(text.encode("utf-8")).hexdigest()[:12]
    variable_power = card.get("power") in ("X", "*")
    variable_defense = card.get("defense") == "*"
    variable_life = card.get("health") == "*"

    card_id = make_card_id(card["primary_print_id"], pitch)
    type_text = card.get("type_text") or ""
    hybrid = hybrid_supertypes(type_text, supertypes)

    return {
        "card_id": card_id,
        "unique_id": card.get("unique_id", ""),
        "primary_print_id": card["primary_print_id"],
        "name": card["name"],
        "supertypes": supertypes,
        **({"hybrid_supertypes": hybrid} if hybrid is not None else {}),
        "types": card_types,
        "subtypes": subtypes,
        "color": color,
        "pitch": pitch,
        **({"pitch_asset": "chi"} if "chi" in subtypes else {}),
        "cost": cost,
        **({"variable_cost_factor": variable_factor} if variable_factor else {}),
        "power": None if variable_power else parse_opt_int(card.get("power")),
        **({"variable_power": True} if variable_power else {}),
        "defense": None if variable_defense else parse_opt_int(card.get("defense")),
        **({"variable_defense": True} if variable_defense else {}),
        "intellect": parse_opt_int(card.get("intelligence")),
        "life": None if variable_life else parse_opt_int(card.get("health")),
        **({"variable_life": True} if variable_life else {}),
        "keywords": extract_keywords(card) + printed_specializations,
        "sets": [card.get("target_set", "WTR")],
        "all_print_sets": card.get("set_ids") or [],
        "type_text": type_text,
        "functional_text": text,
        "text_hash": text_hash,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--in", dest="in_path", default="data/raw/wtr_cards.json")
    parser.add_argument("--out", dest="out_path", default="data/normalized/wtr_cards.json")
    parser.add_argument("--metadata-only", action="store_true", help="Omit functional text from the output")
    args = parser.parse_args()

    raw = json.loads(pathlib.Path(args.in_path).read_text(encoding="utf-8"))
    norm_cards = [normalize_card(c) for c in raw["cards"]]

    if args.metadata_only:
        for card in norm_cards:
            del card["functional_text"]

    # Verify uniqueness of (card_id) and (name, pitch)
    ids = [c["card_id"] for c in norm_cards]
    if len(ids) != len(set(ids)):
        raise ValueError("Duplicate normalized card_id detected")
    keys = [(c["name"], c["pitch"]) for c in norm_cards]
    if len(keys) != len(set(keys)):
        raise ValueError("Duplicate (name, pitch) detected")

    out_payload = {
        "source_repo": raw.get("source_repo"),
        "source_commit": raw.get("source_commit"),
        "set_code": raw.get("set_code"),
        "card_count": len(norm_cards),
        "cards": norm_cards,
    }
    out_path = pathlib.Path(args.out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps(out_payload, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"Normalized {len(norm_cards)} cards -> {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
