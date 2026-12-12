"""Data-driven static card feature catalog generated from Lean `CardDB` (`--export-cards`)."""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np

COLOR_VOCAB = ("red", "yellow", "blue")
TYPE_VOCAB = (
    "action",
    "attackReaction",
    "defenseReaction",
    "instant",
    "equipment",
    "weapon",
    "hero",
    "resource",
    "token",
    "block",
    "mentor",
    "demiHero",
)
SUBTYPE_VOCAB = (
    "attack",
    "head",
    "chest",
    "arms",
    "legs",
    "offHand",
    "oneHanded",
    "twoHanded",
    "hammer",
    "sword",
    "axe",
    "aura",
    "item",
    "ally",
    "arrow",
    "dagger",
    "claw",
    "young",
    "pitFighter",
    "affliction",
)
SUPERTYPE_VOCAB = (
    "generic",
    "guardian",
    "warrior",
    "brute",
    "ninja",
    "wizard",
    "runeblade",
    "mechanologist",
    "ranger",
    "illusionist",
    "assassin",
    "bard",
    "light",
    "shadow",
    "ice",
    "lightning",
    "earth",
    "draconic",
    "elemental",
    "royal",
)
KEYWORD_VOCAB = (
    "goAgain",
    "dominate",
    "overpower",
    "battleworn",
    "temper",
    "bladeBreak",
    "guardwell",
    "combo",
    "crush",
    "clash",
    "intimidate",
    "arcaneBarrier",
    "spellvoid",
    "quell",
    "ward",
    "boost",
    "phantasm",
    "spectra",
    "stealth",
    "reprise",
    "opt",
    "meld",
    "cloaked",
    "modular",
)

# Feature layout sizes:
# color(4) + pitch(5) + cost(4) + power(2) + defense(2) + intellect(1) + life(1)
# + flags(8) + types(12) + subtypes(20) + supertypes(20) + keywords(24) = 103
CARD_FEAT_DIM = (
    4
    + 5
    + 4
    + 2
    + 2
    + 1
    + 1
    + 8
    + len(TYPE_VOCAB)
    + len(SUBTYPE_VOCAB)
    + len(SUPERTYPE_VOCAB)
    + len(KEYWORD_VOCAB)
)

_TOKEN_RE = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


def _extract_tokens(items: list[str]) -> set[str]:
    out: set[str] = set()
    for raw in items:
        for tok in _TOKEN_RE.findall(raw):
            out.add(tok.lower())
    return out


@dataclass(slots=True)
class CardSpec:
    """Lightweight parsed card metadata used by both encoders and heuristic bots."""

    card_idx: int
    card_id: str
    name: str
    color: str | None
    pitch: int | None
    resource_cost: int
    ap_cost: int
    power: int | None
    defense: int | None
    intellect: int | None
    life: int | None
    types: frozenset[str]
    subtypes: frozenset[str]
    keywords: frozenset[str]
    has_play_effect: bool
    num_abilities: int
    is_deck_card: bool
    is_weapon: bool
    is_young_hero: bool


class CardCatalog:
    """Maps `CardId` strings to integer indices and dense static feature vectors.

    Index 0 is reserved for padding / hidden (`faceDown`) tokens.
    """

    def __init__(self, raw_cards: list[dict[str, Any]]) -> None:
        self.id_to_idx: dict[str, int] = {}
        self.idx_to_id: list[str] = ["<PAD>"]
        self.specs: dict[str, CardSpec] = {}

        feats = np.zeros((len(raw_cards) + 1, CARD_FEAT_DIM), dtype=np.float32)

        for i, entry in enumerate(raw_cards, start=1):
            cid = str(entry["id"])
            self.id_to_idx[cid] = i
            self.idx_to_id.append(cid)

            cost_obj = entry.get("cost") or {}
            res_cost = int(cost_obj.get("resources", 0))
            chi_cost = int(cost_obj.get("chi", 0))
            ap_cost = int(cost_obj.get("action_points", 0))
            life_cost = int(cost_obj.get("life", 0))

            color = entry.get("color")
            pitch = entry.get("pitch")
            power = entry.get("power")
            defense = entry.get("defense")
            intellect = entry.get("intellect")
            life = entry.get("life")

            type_toks = _extract_tokens(entry.get("types") or [])
            subtype_toks = _extract_tokens(entry.get("subtypes") or [])
            supertype_toks = _extract_tokens(entry.get("supertypes") or [])
            keyword_toks = _extract_tokens(entry.get("keywords") or [])

            self.specs[cid] = CardSpec(
                card_idx=i,
                card_id=cid,
                name=str(entry.get("name", cid)),
                color=color,
                pitch=int(pitch) if pitch is not None else None,
                resource_cost=res_cost,
                ap_cost=ap_cost,
                power=int(power) if power is not None else None,
                defense=int(defense) if defense is not None else None,
                intellect=int(intellect) if intellect is not None else None,
                life=int(life) if life is not None else None,
                types=frozenset(type_toks),
                subtypes=frozenset(subtype_toks),
                keywords=frozenset(keyword_toks),
                has_play_effect=bool(entry.get("has_play_effect", False)),
                num_abilities=int(entry.get("num_abilities", 0)),
                is_deck_card=bool(entry.get("is_deck_card", False)),
                is_weapon=bool(entry.get("is_weapon", False)),
                is_young_hero=bool(entry.get("is_young_hero", False)),
            )

            vec = feats[i]
            off = 0
            # Color (4: red, yellow, blue, none)
            if color == "red":
                vec[off + 0] = 1.0
            elif color == "yellow":
                vec[off + 1] = 1.0
            elif color == "blue":
                vec[off + 2] = 1.0
            else:
                vec[off + 3] = 1.0
            off += 4

            # Pitch (5: has_pitch, 1, 2, 3, normalized value)
            if pitch is not None:
                p_val = int(pitch)
                vec[off + 0] = 1.0
                if 1 <= p_val <= 3:
                    vec[off + p_val] = 1.0
                vec[off + 4] = p_val / 3.0
            off += 5

            # Cost (4)
            vec[off + 0] = min(res_cost, 10) / 10.0
            vec[off + 1] = min(chi_cost, 5) / 5.0
            vec[off + 2] = min(ap_cost, 2) / 2.0
            vec[off + 3] = min(life_cost, 10) / 10.0
            off += 4

            # Power (2)
            if power is not None:
                vec[off + 0] = 1.0
                vec[off + 1] = float(power) / 10.0
            off += 2

            # Defense (2)
            if defense is not None:
                vec[off + 0] = 1.0
                vec[off + 1] = float(defense) / 10.0
            off += 2

            # Intellect & Life (2)
            vec[off + 0] = float(intellect or 0) / 5.0
            vec[off + 1] = float(life or 0) / 40.0
            off += 2

            # Structural flags (8)
            vec[off + 0] = 1.0 if entry.get("has_play_effect") else 0.0
            vec[off + 1] = min(int(entry.get("num_abilities", 0)), 4) / 4.0
            vec[off + 2] = 1.0 if entry.get("has_back") else 0.0
            vec[off + 3] = 1.0 if entry.get("has_split_right") else 0.0
            vec[off + 4] = 1.0 if entry.get("is_deck_card") else 0.0
            vec[off + 5] = 1.0 if entry.get("is_weapon") else 0.0
            vec[off + 6] = 1.0 if entry.get("is_young_hero") else 0.0
            vec[off + 7] = 1.0 if entry.get("is_adult_hero") else 0.0
            off += 8

            for k, name in enumerate(TYPE_VOCAB):
                if name.lower() in type_toks:
                    vec[off + k] = 1.0
            off += len(TYPE_VOCAB)

            for k, name in enumerate(SUBTYPE_VOCAB):
                if name.lower() in subtype_toks:
                    vec[off + k] = 1.0
            off += len(SUBTYPE_VOCAB)

            for k, name in enumerate(SUPERTYPE_VOCAB):
                if name.lower() in supertype_toks:
                    vec[off + k] = 1.0
            off += len(SUPERTYPE_VOCAB)

            for k, name in enumerate(KEYWORD_VOCAB):
                if name.lower() in keyword_toks:
                    vec[off + k] = 1.0

        self.feature_matrix = feats

    @classmethod
    def from_json_file(cls, path: str | Path) -> CardCatalog:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
        return cls(data["cards"])

    @property
    def vocab_size(self) -> int:
        return len(self.idx_to_id)

    def idx_of(self, card_id: str | None) -> int:
        if not card_id:
            return 0
        return self.id_to_idx.get(card_id, 0)

    def spec_of(self, card_id: str | None) -> CardSpec | None:
        if not card_id:
            return None
        return self.specs.get(card_id)
