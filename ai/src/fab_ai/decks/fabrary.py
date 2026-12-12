"""FaBrary deck importer and normalized deck JSON utilities.

Follows the card-resolution conventions established in `flesh-and-blood-lean4/web/fabrary.mjs`
and `scripts/serve-wasm.mjs`:
- Uses `../data/normalized/{silver-age,classic-constructed}-cards.json` for name / alias / printing
  resolution to Lean `CardId`s.
- Supports FaBrary API fetch (`FABRARY_API_KEY`) as well as "Copy Card List" plain text parsing.
- Enforces explicit `default_loadout` validation (exact 40 deck cards for Silver Age, etc.).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import unicodedata
from pathlib import Path
from typing import Any, Literal
from urllib.parse import urlparse

import httpx
from pydantic import BaseModel, Field, model_validator

FABRARY_API_BASE = "https://atofkpq0x8.execute-api.us-east-2.amazonaws.com/prod/v1/decks"
ULID_RE = re.compile(r"^/decks/([0-9A-HJKMNP-TV-Z]{26})/?$", re.IGNORECASE)
VARIANT_RE = re.compile(
    r"^(.*?)\s*(?:\(([123rby]|red|yellow|blue)\)|[ _–-]+([123rby]|red|yellow|blue))$",
    re.IGNORECASE,
)
ROW_RE = re.compile(r"^(\d+)\s*[x×]?\s+(.+)$", re.IGNORECASE)
HERO_RE = re.compile(r"^Hero(?: card)?\s*:\s*(.+)$", re.IGNORECASE)
HEADING_RE = re.compile(
    r"^(?:(?:starting )?(?:main |side)?deck(?: cards)?|"
    r"(?:arena|inventory|sideboard|equipment|weapons?|tokens?|maybeboard|hero|heroes)(?: cards)?)"
    r"(?: \(\d+(?:\s*/\s*\d+)?\))?:?$",
    re.IGNORECASE,
)
META_SKIP_RE = re.compile(
    r"^(?:Name|Deck Name|Format|Author|Class|Created by|See the full deck)\s*[:@]",
    re.IGNORECASE,
)

PITCH_MAP: dict[str, int] = {
    "1": 1,
    "red": 1,
    "r": 1,
    "2": 2,
    "yellow": 2,
    "y": 2,
    "3": 3,
    "blue": 3,
    "b": 3,
}

FormatName = Literal["silver_age", "classic_constructed"]

FORMAT_SPECS: dict[FormatName, dict[str, Any]] = {
    "silver_age": {"max_pool": 55, "deck_rule": "exact", "deck_size": 40, "max_copies": 2},
    "classic_constructed": {
        "max_pool": 80,
        "deck_rule": "at_least",
        "deck_size": 60,
        "max_copies": 3,
    },
}

EQUIP_SLOTS = {"Head", "Chest", "Arms", "Legs", "Off-Hand"}


def _norm_key(name: str) -> str:
    nfkd = unicodedata.normalize("NFKD", name).lower()
    nfkd = nfkd.replace("’", "").replace("'", "")
    return re.sub(r"[^a-z0-9]+", " ", nfkd).strip()


def extract_fabrary_deck_id(url_or_id: str) -> str | None:
    """Extract the 26-char ULID from a FaBrary share URL (or return None if not a URL)."""
    text = url_or_id.strip()
    if re.fullmatch(r"[0-9A-HJKMNP-TV-Z]{26}", text, re.IGNORECASE):
        return text.upper()
    if not re.match(r"^https?://", text, re.IGNORECASE):
        return None
    parsed = urlparse(text)
    if parsed.scheme not in {"http", "https"} or parsed.netloc.lower() != "fabrary.net":
        raise ValueError(f"Expected a https://fabrary.net/decks/<ULID> URL, got: {text}")
    m = ULID_RE.match(parsed.path)
    if not m:
        raise ValueError(f"Invalid FaBrary deck path: {parsed.path}")
    return m.group(1).upper()


class DefaultLoadout(BaseModel):
    """Explicit default Start-of-Game loadout applied when `auto_loadout=True`."""

    equip: list[str] = Field(default_factory=list, description="CardIds equipped to Arena zones")
    deck: list[str] = Field(default_factory=list, description="CardIds placed into starting deck")


class DeckDefinition(BaseModel):
    """Normalized deck definition ready for `lean_bridge` validation and RL environments."""

    deck_id: str
    name: str
    format: FormatName = "silver_age"
    source_url: str | None = None
    hero: str
    pool: list[str]
    default_loadout: DefaultLoadout

    @model_validator(mode="after")
    def _validate_structure(self) -> DeckDefinition:
        spec = FORMAT_SPECS[self.format]
        if len(self.pool) > spec["max_pool"]:
            raise ValueError(
                f"Card pool size {len(self.pool)} exceeds {self.format} max {spec['max_pool']}"
            )
        deck_len = len(self.default_loadout.deck)
        if spec["deck_rule"] == "exact" and deck_len != spec["deck_size"]:
            raise ValueError(
                f"default_loadout.deck must have exactly {spec['deck_size']} cards "
                f"for {self.format}, got {deck_len}"
            )
        if spec["deck_rule"] == "at_least" and deck_len < spec["deck_size"]:
            raise ValueError(
                f"default_loadout.deck must have at least {spec['deck_size']} cards "
                f"for {self.format}, got {deck_len}"
            )
        # Verify default_loadout is a sub-multiset of pool
        pool_counts: dict[str, int] = {}
        for cid in self.pool:
            pool_counts[cid] = pool_counts.get(cid, 0) + 1
        used_counts: dict[str, int] = {}
        for cid in self.default_loadout.equip + self.default_loadout.deck:
            used_counts[cid] = used_counts.get(cid, 0) + 1
            if used_counts[cid] > pool_counts.get(cid, 0):
                raise ValueError(
                    f"default_loadout uses {used_counts[cid]}x {cid}, "
                    f"but pool only contains {pool_counts.get(cid, 0)}x"
                )
        return self

    def pool_space_separated(self) -> str:
        """Space-separated `<hero> <pool...>` encoding matching `BrowserConstructed`."""
        return " ".join([self.hero, *self.pool])


class FabraryImporter:
    """Resolves FaBrary deck lists (API or Copy Card List text) against normalized card JSON."""

    def __init__(self, catalog_cards: dict[str, dict[str, Any]], fmt: FormatName = "silver_age"):
        self.cards = catalog_cards
        self.format: FormatName = fmt
        self.printings: dict[str, list[str]] = {}
        self.names: dict[str, list[str]] = {}

        for cid, card in catalog_cards.items():
            self._index(self.printings, cid, cid)
            for num in card.get("printings", []):
                self._index(self.printings, num, cid)
            for nm in [card["name"], *card.get("aliases", [])]:
                self._index(self.names, nm, cid)

    @classmethod
    def from_normalized_json(
        cls, json_path: str | Path, fmt: FormatName = "silver_age"
    ) -> FabraryImporter:
        data = json.loads(Path(json_path).read_text(encoding="utf-8"))
        return cls(data["cards"], fmt=fmt)

    @staticmethod
    def _index(mapping: dict[str, list[str]], raw_key: str, cid: str) -> None:
        k = _norm_key(raw_key)
        entries = mapping.setdefault(k, [])
        if cid not in entries:
            entries.append(cid)

    def resolve(self, raw: str) -> str:
        """Resolve a card name (with optional color/pitch) or collector number to a `CardId`."""
        direct = self.printings.get(_norm_key(raw))
        if direct and len(direct) == 1:
            return direct[0]

        candidates = self.names.get(_norm_key(raw), [])
        m = VARIANT_RE.match(raw.strip())
        if m and not candidates:
            pitch_token = (m.group(2) or m.group(3)).lower()
            pitch = PITCH_MAP[pitch_token]
            base_cands = self.names.get(_norm_key(m.group(1)), [])
            candidates = [cid for cid in base_cands if self.cards[cid].get("pitch") == pitch]

        if len(candidates) == 1:
            return candidates[0]
        if len(candidates) > 1 or (direct and len(direct) > 1):
            raise ValueError(f"Ambiguous card identifier (specify pitch/color): {raw}")
        raise ValueError(f"Unsupported or unknown card in catalog: {raw}")

    def _is_arena_card(self, cid: str) -> bool:
        types = set(self.cards[cid].get("types", []))
        return bool(types & {"Equipment", "Weapon"})

    def _default_equip_from_arena(self, arena_ids: list[str]) -> list[str]:
        """Select a legal default equipment/weapon loadout (1 per slot, respecting 1H/2H)."""
        chosen: list[str] = []
        used_slots: set[str] = set()
        hands_used = 0
        for cid in arena_ids:
            types = set(self.cards[cid].get("types", []))
            if "Weapon" in types:
                need = 2 if "2H" in types else 1
                if hands_used + need <= 2:
                    chosen.append(cid)
                    hands_used += need
            elif "Off-Hand" in types:
                if "Off-Hand" not in used_slots and hands_used + 1 <= 2:
                    chosen.append(cid)
                    used_slots.add("Off-Hand")
                    hands_used += 1
            else:
                slot = next((s for s in EQUIP_SLOTS if s in types), None)
                if slot is not None and slot not in used_slots:
                    chosen.append(cid)
                    used_slots.add(slot)
        return chosen

    def build_deck(
        self,
        rows: list[dict[str, Any]],
        *,
        deck_id: str,
        name: str,
        source_url: str | None = None,
        explicit_equip: list[str] | None = None,
    ) -> DeckDefinition:
        spec = FORMAT_SPECS[self.format]
        heroes: list[str] = []
        main_arena: list[str] = []
        main_deck: list[str] = []
        sideboard_cards: list[str] = []

        for row in rows:
            raw_name = row["name"]
            total = int(row["total"])
            sb = int(row.get("sideboard", 0))
            if total < 1 or sb < 0 or sb > total:
                raise ValueError(f"Invalid counts for {raw_name}: total={total}, sideboard={sb}")
            cid = self.resolve(raw_name)
            types = set(self.cards[cid].get("types", []))
            if "Hero" in types:
                heroes.extend([cid] * total)
                continue
            if "Token" in types:
                continue
            main_count = total - sb
            if self._is_arena_card(cid):
                main_arena.extend([cid] * main_count)
                sideboard_cards.extend([cid] * sb)
            else:
                main_deck.extend([cid] * main_count)
                sideboard_cards.extend([cid] * sb)

        if len(heroes) != 1:
            raise ValueError(f"Expected exactly 1 hero, found {len(heroes)}")

        pool = main_arena + main_deck + sideboard_cards
        if len(pool) > spec["max_pool"]:
            raise ValueError(f"Card pool has {len(pool)} cards, exceeds max {spec['max_pool']}")

        if spec["deck_rule"] == "exact" and len(main_deck) != spec["deck_size"]:
            raise ValueError(
                f"Main deck has {len(main_deck)} cards, but {self.format} requires "
                f"exact {spec['deck_size']} cards. Separate sideboard cards explicitly."
            )

        equip = (
            [self.resolve(e) for e in explicit_equip]
            if explicit_equip is not None
            else self._default_equip_from_arena(main_arena + [c for c in sideboard_cards if self._is_arena_card(c)])
        )

        return DeckDefinition(
            deck_id=deck_id,
            name=name,
            format=self.format,
            source_url=source_url,
            hero=heroes[0],
            pool=pool,
            default_loadout=DefaultLoadout(equip=equip, deck=main_deck),
        )

    def from_text(
        self,
        text: str,
        *,
        deck_id: str,
        name: str | None = None,
        source_url: str | None = None,
        explicit_equip: list[str] | None = None,
    ) -> DeckDefinition:
        rows: list[dict[str, Any]] = []
        section = "main"
        parsed_name = name

        for raw in text.splitlines():
            line = raw.strip()
            if not line:
                continue
            if line.lower().startswith(("name:", "deck name:")) and parsed_name is None:
                parsed_name = line.split(":", 1)[1].strip()
                continue
            if META_SKIP_RE.match(line):
                continue
            if re.match(r"^Made with .* at (?:the )?FaBrary$", line, re.IGNORECASE):
                continue
            if re.match(r"^https://fabrary\.net/decks/", line, re.IGNORECASE):
                if source_url is None:
                    source_url = line
                continue
            hero_m = HERO_RE.match(line)
            if hero_m:
                rows.append({"name": hero_m.group(1).strip(), "total": 1, "sideboard": 0})
                continue
            if HEADING_RE.match(line):
                if re.match(r"^(?:tokens?|maybeboard)", line, re.IGNORECASE):
                    section = "ignore"
                elif re.match(r"^(?:inventory|sideboard|side ?deck)", line, re.IGNORECASE):
                    section = "sideboard"
                else:
                    section = "main"
                continue
            if section == "ignore":
                continue

            row_m = ROW_RE.match(line)
            total = int(row_m.group(1)) if row_m else 1
            card_name = row_m.group(2) if row_m else line
            card_name = re.sub(r"\s*\[([0-9a-z-]+)\]$", r" (\1)", card_name, flags=re.IGNORECASE).strip()
            rows.append(
                {
                    "name": card_name,
                    "total": total,
                    "sideboard": total if section == "sideboard" else 0,
                }
            )

        return self.build_deck(
            rows,
            deck_id=deck_id,
            name=parsed_name or deck_id,
            source_url=source_url,
            explicit_equip=explicit_equip,
        )

    def from_api_payload(
        self,
        payload: dict[str, Any],
        *,
        deck_id: str,
        source_url: str | None = None,
        explicit_equip: list[str] | None = None,
    ) -> DeckDefinition:
        raw_cards = payload.get("cards")
        if not isinstance(raw_cards, list) or len(raw_cards) > 128:
            raise ValueError("Invalid FaBrary API response: missing cards array")
        rows = []
        for entry in raw_cards:
            ident = entry.get("identifier") or entry.get("cardIdentifier")
            if not isinstance(ident, str):
                raise TypeError(f"Missing card identifier in FaBrary API payload: {entry}")
            rows.append(
                {
                    "name": ident,
                    "total": int(entry["total"]),
                    "sideboard": int(entry.get("sideboardTotal") or 0),
                }
            )
        return self.build_deck(
            rows,
            deck_id=deck_id,
            name=str(payload.get("name") or deck_id),
            source_url=source_url or f"https://fabrary.net/decks/{deck_id}",
            explicit_equip=explicit_equip,
        )

    def fetch_from_url(
        self,
        url_or_id: str,
        *,
        api_key: str | None = None,
        timeout: float = 10.0,
        explicit_equip: list[str] | None = None,
    ) -> DeckDefinition:
        deck_id = extract_fabrary_deck_id(url_or_id)
        if deck_id is None:
            raise ValueError(f"Not a valid FaBrary URL or ULID: {url_or_id}")
        key = api_key or os.environ.get("FABRARY_API_KEY")
        if not key:
            raise RuntimeError(
                "FABRARY_API_KEY is not set. Set FABRARY_API_KEY to fetch from FaBrary API, "
                "or pass a 'Copy Card List' text file with --from-text."
            )
        resp = httpx.get(
            f"{FABRARY_API_BASE}/{deck_id}",
            headers={"x-api-key": key, "Accept": "application/json"},
            timeout=timeout,
            follow_redirects=False,
        )
        resp.raise_for_status()
        return self.from_api_payload(
            resp.json(),
            deck_id=deck_id,
            source_url=f"https://fabrary.net/decks/{deck_id}",
            explicit_equip=explicit_equip,
        )


def save_deck_file(deck: DeckDefinition, path: str | Path) -> Path:
    out = Path(path)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(deck.model_dump(), indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return out


def load_deck_file(path: str | Path) -> DeckDefinition:
    return DeckDefinition.model_validate_json(Path(path).read_text(encoding="utf-8"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Import and normalize a FaBrary deck list.")
    parser.add_argument("--catalog", required=True, help="Path to normalized *-cards.json")
    parser.add_argument(
        "--format",
        default="silver_age",
        choices=["silver_age", "classic_constructed"],
        help="Target format",
    )
    parser.add_argument("--url", help="FaBrary share URL or 26-char ULID (requires FABRARY_API_KEY)")
    parser.add_argument("--from-text", help="Path to FaBrary 'Copy Card List' text file")
    parser.add_argument("--deck-id", help="Deck ID (required with --from-text if URL not in text)")
    parser.add_argument("--name", help="Override deck name")
    parser.add_argument("--out", required=True, help="Output JSON path")
    args = parser.parse_args(argv)

    importer = FabraryImporter.from_normalized_json(args.catalog, fmt=args.format)
    if args.url:
        deck = importer.fetch_from_url(args.url)
    elif args.from_text:
        text = Path(args.from_text).read_text(encoding="utf-8")
        deck_id = args.deck_id or Path(args.from_text).stem
        deck = importer.from_text(text, deck_id=deck_id, name=args.name)
    else:
        parser.error("Specify either --url or --from-text")

    out = save_deck_file(deck, args.out)
    print(f"Wrote {out} (hero={deck.hero}, pool={len(deck.pool)}, equip={len(deck.default_loadout.equip)}, deck={len(deck.default_loadout.deck)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
