#!/usr/bin/env python3
"""Generate Lean 4 metadata definitions from normalized card JSON.

Writes `FabCards/<Set>/Meta.lean` containing one `CardDef` per logical card with
printed characteristics and optional card-text docstrings.
Run with `--check` (as in `scripts/verify.sh`) to verify generated files are up to date.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import sys


def lean_str(s: str) -> str:
    esc = (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "")
    )
    return f'"{esc}"'


def lean_docstring(card: dict) -> str:
    header = f"{card['name']} ({card['primary_print_id']} — {card['type_text']})"
    if card.get("variable_power") and card.get("variable_defense"):
        header += " · variable printed power and defense"
    elif card.get("variable_power"):
        header += " · printed power X"
    elif card.get("variable_defense"):
        header += " · variable printed defense"
    if "functional_text" not in card:
        return f"/-- {header} -/"
    text = card["functional_text"] or "(No functional text)"
    # Avoid accidental Lean comment terminators or bare CR references inside card text.
    safe_text = text.replace("/-", "/ -").replace("-/", "- /")
    lines = [header, ""] + safe_text.splitlines()
    if len(lines) == 1:
        return f"/-- {lines[0]} -/"
    body = "\n".join(lines)
    return f"/--\n{body}\n-/"


def fmt_supertype(st: dict) -> str:
    if st["kind"] == "generic":
        return ".generic"
    if st["kind"] == "class_":
        return f".class_ .{st['val']}"
    if st["kind"] == "talent":
        return f".talent .{st['val']}"
    raise ValueError(f"Unknown supertype {st}")


def fmt_keyword(kw: dict) -> str:
    if kw["kind"] in ("essence", "fusion"):
        supertypes = "[" + ", ".join(fmt_supertype(supertype) for supertype in kw["supertypes"]) + "]"
        if kw["kind"] == "essence":
            return f".essence {supertypes}"
        requires_all = "true" if kw["requires_all"] else "false"
        return f".fusion {supertypes} {requires_all}"
    if kw["kind"] == "channel":
        return f".channel ({fmt_supertype(kw['supertype'])})"
    if kw["kind"] == "specialization":
        return f".specialization {lean_str(kw['arg'])}"
    if kw["kind"] in ("arcaneBarrier", "spellvoid", "ward", "heave", "quell", "piercing", "arcaneShelter", "shadowResist"):
        return f".{kw['kind']} {kw['arg']}"
    return f".{kw['kind']}"


def fmt_opt_int(val: int | None) -> str:
    if val is None:
        return "none"
    return f"some ({val})" if val < 0 else f"some {val}"


def fmt_opt_nat(val: int | None) -> str:
    return "none" if val is None else f"some {val}"


def fmt_cost(cost: dict | None) -> str:
    if cost is None:
        return "none"
    return f"some {{ actionPoints := {cost['actionPoints']}, resources := {cost['resources']} }}"


def fmt_face_fields(card: dict) -> str:
    supers = ", ".join(fmt_supertype(s) for s in card["supertypes"])
    tys = ", ".join(f".{t}" for t in card["types"])
    subs = ", ".join(f".{s}" for s in card["subtypes"])
    kws = ", ".join(fmt_keyword(k) for k in card["keywords"])
    color = "none" if card["color"] is None else f"some .{card['color']}"

    fields = [
        f"name := {lean_str(card['name'])}",
        f"supertypes := [{supers}]",
        f"types := [{tys}]",
    ]
    if hybrid := card.get("hybrid_supertypes"):
        left, right = (", ".join(fmt_supertype(s) for s in group) for group in hybrid)
        fields.append(f"hybridSupertypes := some ([{left}], [{right}])")
    if subs:
        fields.append(f"subtypes := [{subs}]")
    if card["color"] is not None:
        fields.append(f"color := {color}")
    if card["pitch"] is not None:
        fields.append(f"pitch := {fmt_opt_nat(card['pitch'])}")
    if asset := card.get("pitch_asset"):
        fields.append(f"pitchAsset := .{asset}")
    if card["cost"] is not None:
        fields.append(f"cost := {fmt_cost(card['cost'])}")
    if card.get("variable_cost_factor"):
        fields.append(f"xCostFactor := {card['variable_cost_factor']}")
    if card["power"] is not None:
        fields.append(f"power := {fmt_opt_int(card['power'])}")
    if card["defense"] is not None:
        fields.append(f"defense := {fmt_opt_int(card['defense'])}")
    if card["intellect"] is not None:
        fields.append(f"intellect := {fmt_opt_nat(card['intellect'])}")
    if card["life"] is not None:
        fields.append(f"life := {fmt_opt_int(card['life'])}")
    if kws:
        fields.append(f"keywords := [{kws}]")

    return "\n        ".join(fields)


def fmt_card_def(card: dict) -> str:
    cid = card["card_id"]
    sets = ", ".join(
        f".{code.lower()}" if code in {"WTR", "ARC", "CRU", "MON"} else f"⟨{lean_str(code)}⟩"
        for code in card["sets"]
    )
    front_body = fmt_face_fields(card)
    back = card.get("back")
    back_body = f"    back := some\n      {{ {fmt_face_fields(back)} }}\n" if back else ""
    right = card.get("split_right")
    right_body = f"    splitRight := some\n      {{ {fmt_face_fields(right)} }}\n" if right else ""
    doc = lean_docstring(card)
    return (
        f"{doc}\n"
        f"def {cid}_meta : CardDef :=\n"
        f"  {{ id := ⟨{lean_str(cid)}⟩\n"
        f"    front :=\n"
        f"      {{ {front_body} }}\n"
        f"{back_body}{right_body}"
        f"    sets := [{sets}]\n"
        f"    status := .todo }}\n"
    )


def render_meta_module(payload: dict) -> str:
    set_code = payload["set_code"]
    commit = (payload.get("source_commit") or "unknown")[:12]
    catalog = payload["cards"]
    cards = [card for card in catalog if "reprint_of" not in card]

    parts = [
        "module",
        "",
        "public import Fab.Card.CardDB",
        "",
        "/-!",
        f"# Generated {set_code} card metadata",
        "",
        f"AUTO-GENERATED by `scripts/gen_lean.py` from `data/normalized/{set_code.lower()}_cards.json`",
        f"(upstream snapshot `{payload.get('source_repo')}@{commit}`, {len(cards)} logical cards).",
        f"Do not edit by hand; update handwritten IR overrides in `FabCards/{set_code}.lean` instead.",
        "-/",
        "",
        "@[expose] public section",
        "",
        f"namespace FabCards.{set_code}.Meta",
        "",
        "open Fab",
        "",
    ]

    for c in cards:
        parts.append(fmt_card_def(c))

    id_list = ",\n  ".join(f"{c['card_id']}_meta" for c in cards)
    parts.append(
        f"/-- All {len(cards)} generated {set_code} metadata card definitions. -/\n"
        f"def allMeta : List CardDef := [\n  {id_list}\n]\n"
    )
    if all("printing_ids" in card for card in catalog):
        printings = sorted(
            (number, card.get("reprint_of", card["card_id"]))
            for card in catalog
            for number in card["printing_ids"]
        )
        if len({number for number, _ in printings}) != len(printings):
            raise ValueError(f"Duplicate {set_code} printing number")
        lines = [
            f"/-- Resolve a {set_code} collector number to its stable logical card identifier. -/",
            "def printingCardId? : String → Option CardId",
            *(f"  | {lean_str(number)} => some ⟨{lean_str(cid)}⟩" for number, cid in printings),
            "  | _ => none\n",
        ]
        parts.append("\n".join(lines))
    parts.append(f"end FabCards.{set_code}.Meta\n")
    parts.append("end\n")
    return "\n".join(parts)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--in", dest="in_path", default="data/normalized/wtr_cards.json")
    parser.add_argument("--out", dest="out_path", default="FabCards/WTR/Meta.lean")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Exit non-zero if generated output differs from disk",
    )
    args = parser.parse_args()

    payload = json.loads(pathlib.Path(args.in_path).read_text(encoding="utf-8"))
    rendered = render_meta_module(payload)
    out_path = pathlib.Path(args.out_path)
    definition_count = sum("reprint_of" not in card for card in payload["cards"])

    if args.check:
        if not out_path.exists():
            print(f"MISSING generated file: {out_path}", file=sys.stderr)
            return 1
        existing = out_path.read_text(encoding="utf-8")
        if existing != rendered:
            print(f"STALE generated file: {out_path} (run uv run scripts/gen_lean.py)", file=sys.stderr)
            return 1
        print(f"gen_lean --check: OK ({out_path}, {definition_count} definitions)")
        return 0

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(rendered, encoding="utf-8")
    print(f"Generated {out_path} ({definition_count} definitions)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
