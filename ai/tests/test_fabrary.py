"""Unit tests for FaBrary deck importer and Sample deck normalization."""

from __future__ import annotations

from pathlib import Path

import pytest

from fab_ai.decks.fabrary import (
    DeckDefinition,
    DefaultLoadout,
    FabraryImporter,
    extract_fabrary_deck_id,
    load_deck_file,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
SAMPLE_DECK_PATH = REPO_ROOT / "decks" / "silver_age" / "sample.json"


def test_extract_fabrary_deck_id() -> None:
    assert (
        extract_fabrary_deck_id("https://fabrary.net/decks/0000000000000000000000000A")
        == "0000000000000000000000000A"
    )
    assert (
        extract_fabrary_deck_id("https://fabrary.net/decks/0000000000000000000000000a?foo=bar")
        == "0000000000000000000000000A"
    )
    assert extract_fabrary_deck_id("0000000000000000000000000A") == "0000000000000000000000000A"
    assert extract_fabrary_deck_id("Hero: Bravo\n2x Snatch (red)") is None
    with pytest.raises(ValueError):
        extract_fabrary_deck_id("https://example.com/decks/0000000000000000000000000A")


def test_sample_deck_file_valid() -> None:
    deck = load_deck_file(SAMPLE_DECK_PATH)
    assert deck.deck_id == "sample"
    assert deck.format == "silver_age"
    assert deck.hero == "BDD_001"
    assert len(deck.pool) == 42
    assert len(deck.default_loadout.deck) == 40
    assert len(deck.default_loadout.equip) == 2


def test_importer_rejects_excess_main_deck() -> None:
    catalog = {
        "H": {"name": "Test Hero", "pitch": None, "printings": [], "aliases": [], "types": ["Hero", "Young"]},
        "C1": {"name": "Card One", "pitch": 1, "printings": [], "aliases": [], "types": ["Action"]},
    }
    importer = FabraryImporter(catalog, fmt="silver_age")
    with pytest.raises(ValueError, match="exact 40"):
        importer.build_deck(
            [{"name": "Test Hero", "total": 1}, {"name": "Card One (red)", "total": 42}],
            deck_id="TEST",
            name="Too many",
        )


def test_deck_definition_rejects_loadout_outside_pool() -> None:
    with pytest.raises(ValueError, match="default_loadout uses"):
        DeckDefinition(
            deck_id="BAD",
            name="Bad",
            format="silver_age",
            hero="BDD_001",
            pool=["WTR_066_R"] * 40,
            default_loadout=DefaultLoadout(equip=["NON_EXISTENT"], deck=["WTR_066_R"] * 40),
        )
