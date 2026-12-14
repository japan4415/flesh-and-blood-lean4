"""Convert Kodachi's ordered SA pool to a deterministic Lean loadout."""

import re

from fab_ai.cards import CardCatalog
from fab_ai.decks.fabrary import DeckDefinition, DefaultLoadout


def practice_deck(text: str, catalog: CardCatalog) -> DeckDefinition:
    if not isinstance(text, str) or not re.fullmatch(r"[A-Z0-9_]{1,64}(?: [A-Z0-9_]{1,64}){40,55}", text):
        raise ValueError("Invalid Silver Age pool")
    hero, *pool = text.split(" ")
    spec = catalog.spec_of(hero)
    if not spec or not spec.is_young_hero:
        raise ValueError("Expected a young hero")
    cards, equipment = [], []
    for cid in pool:
        card = catalog.spec_of(cid)
        if not card:
            raise ValueError("Unknown card")
        (cards if card.is_deck_card else equipment).append(cid)
    # Lean validates class, copies and legality and equips legal items in inventory order.
    return DeckDefinition(
        deck_id="practice", name=spec.name, hero=hero, pool=pool,
        default_loadout=DefaultLoadout(equip=equipment, deck=cards[:40]),
    )
