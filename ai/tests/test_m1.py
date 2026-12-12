"""M1 tests: CardCatalog, HistoryTracker, StateEncoder, and I10 observation non-interference."""

from __future__ import annotations

import copy
import json
import subprocess
from pathlib import Path

import numpy as np
import pytest

from fab_ai.agents.base import GreedyHeuristicBot, RandomBot
from fab_ai.cards.catalog import CARD_FEAT_DIM, CardCatalog
from fab_ai.decks.fabrary import load_deck_file
from fab_ai.encoding.history import HistoryTracker
from fab_ai.encoding.state import (
    ACTION_PARAM_DIM,
    ENTITY_STATE_DIM,
    GLOBAL_DIM,
    MAX_ACTIONS,
    MAX_ENTITIES,
    StateEncoder,
)
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig, StepResult, SubprocessFabBackend

REPO_ROOT = Path(__file__).resolve().parents[1]
SAMPLE_DECK_PATH = REPO_ROOT / "decks" / "silver_age" / "sample.json"


def _sample_catalog() -> CardCatalog:
    return CardCatalog(
        [
            {
                "id": "BDD_001",
                "name": "Bravo, Flattering Showman",
                "color": None,
                "pitch": None,
                "cost": None,
                "power": None,
                "defense": None,
                "intellect": 4,
                "life": 19,
                "supertypes": ["Supertype.class_ Class.guardian"],
                "types": ["CardType.hero"],
                "subtypes": ["Subtype.young"],
                "keywords": [],
                "has_play_effect": False,
                "num_abilities": 1,
                "is_deck_card": False,
                "is_weapon": False,
                "is_young_hero": True,
                "is_adult_hero": False,
            },
            {
                "id": "WTR_066_R",
                "name": "Debilitate",
                "color": "red",
                "pitch": 1,
                "cost": {"resources": 3, "chi": 0, "action_points": 1, "life": 0},
                "power": 7,
                "defense": 3,
                "intellect": None,
                "life": None,
                "supertypes": ["Supertype.class_ Class.guardian"],
                "types": ["CardType.action"],
                "subtypes": ["Subtype.attack"],
                "keywords": ["KeywordInst.crush"],
                "has_play_effect": False,
                "num_abilities": 1,
                "is_deck_card": True,
                "is_weapon": False,
                "is_young_hero": False,
                "is_adult_hero": False,
            },
            {
                "id": "WTR_059_B",
                "name": "Buckling Blow",
                "color": "blue",
                "pitch": 3,
                "cost": {"resources": 3, "chi": 0, "action_points": 1, "life": 0},
                "power": 5,
                "defense": 3,
                "intellect": None,
                "life": None,
                "supertypes": ["Supertype.class_ Class.guardian"],
                "types": ["CardType.action"],
                "subtypes": ["Subtype.attack"],
                "keywords": ["KeywordInst.crush"],
                "has_play_effect": False,
                "num_abilities": 1,
                "is_deck_card": True,
                "is_weapon": False,
                "is_young_hero": False,
                "is_adult_hero": False,
            },
        ]
    )


def test_card_catalog_features() -> None:
    cat = _sample_catalog()
    assert cat.vocab_size == 4
    assert cat.feature_matrix.shape == (4, CARD_FEAT_DIM)
    assert np.all(cat.feature_matrix[0] == 0.0)
    assert cat.idx_of("WTR_066_R") == 2
    assert cat.spec_of("WTR_066_R").power == 7  # type: ignore[union-attr]


def test_history_tracker_pitch_stack_and_shuffles() -> None:
    hist = HistoryTracker()
    hist.update([{"kind": "self_deck_bottom", "owner": 0, "card_id": "WTR_059_B"}])
    hist.update([{"kind": "self_deck_bottom", "owner": 0, "card_id": "WTR_066_R"}])
    assert hist.self_pitch_stack(0) == ["WTR_059_B", "WTR_066_R"]
    assert hist.self_pitch_stack(1) == []

    # Prefix shuffle of top 4 when deck has 20 cards preserves bottom 2
    hist.update([{"kind": "deck_prefix_shuffled", "owner": 0, "count": 4}], deck_counts=(20, 20))
    assert hist.self_pitch_stack(0) == ["WTR_059_B", "WTR_066_R"]

    # Prefix shuffle reaching into pitch stack invalidates it
    hist.update([{"kind": "deck_prefix_shuffled", "owner": 0, "count": 19}], deck_counts=(20, 20))
    assert hist.self_pitch_stack(0) == []

    hist.update([{"kind": "self_deck_bottom", "owner": 0, "card_id": "WTR_059_B"}])
    hist.update([{"kind": "deck_shuffled", "owner": 0, "count": 20}], deck_counts=(20, 20))
    assert hist.self_pitch_stack(0) == []


def test_state_encoder_shapes_pointer_and_non_interference() -> None:
    cat = _sample_catalog()
    enc = StateEncoder(cat, starting_life=19.0)

    step1 = StepResult(
        slot=0,
        done=False,
        truncated=False,
        result="ongoing",
        winner=None,
        turn=1,
        phase="action_phase",
        decisions=0,
        active_player=0,
        active_actor=0,
        num_actions=2,
        legal_actions=[
            {"idx": 0, "kind": "pass", "obj1": None, "obj2": None, "obj3": None, "as_instant": False},
            {
                "idx": 1,
                "kind": "play_card",
                "obj1": 10,
                "obj2": None,
                "obj3": None,
                "as_instant": False,
                "meld_mode": "left",
            },
        ],
        view={
            "self_life": 19,
            "opp_life": 19,
            "self_ap": 1,
            "self_res": 0,
            "self_chi": 0,
            "opp_ap": 0,
            "opp_res": 0,
            "combat": None,
            "deck_top": None,
            "selection_choices": [],
            "zones": {
                "self_hero": {"count": 1, "items": [{"oid": 1, "card_id": "BDD_001", "owner": 0}]},
                "self_hand": {
                    "count": 2,
                    "items": [
                        {"oid": 10, "card_id": "WTR_066_R", "owner": 0},
                        {"oid": 11, "card_id": "WTR_059_B", "owner": 0},
                    ],
                },
                "opp_hand": {"count": 4},
                "opp_deck": {"count": 36},
                "opp_arsenal": {"count": 1, "items": [{"oid": 99, "face_down": True}]},
            },
        },
        events=[],
    )

    obs1 = enc.encode(step1)
    assert obs1.global_vec.shape == (GLOBAL_DIM,)
    assert obs1.entity_card_ids.shape == (MAX_ENTITIES,)
    assert obs1.entity_state_feats.shape == (MAX_ENTITIES, ENTITY_STATE_DIM)
    assert obs1.action_params.shape == (MAX_ACTIONS, ACTION_PARAM_DIM)
    # Action 0 (pass) has NO_OBJ (0); Action 1 (play_card oid=10) resolves to non-zero entity slot
    assert obs1.action_obj_slots[0, 0] == 0
    assert obs1.action_obj_slots[1, 0] > 0

    # Non-interference check: opponent face-down card identity or hidden metadata must NOT change Actor tensor
    step2 = copy.deepcopy(step1)
    assert step2.view is not None
    step2.view["zones"]["opp_arsenal"]["items"][0]["card_id"] = "WTR_066_R"  # leaked card_id on face_down must be ignored
    obs2 = enc.encode(step2)
    assert np.array_equal(obs1.global_vec, obs2.global_vec)
    assert np.array_equal(obs1.entity_card_ids, obs2.entity_card_ids)
    assert np.array_equal(obs1.entity_state_feats, obs2.entity_state_feats)
    assert np.array_equal(obs1.action_obj_slots, obs2.action_obj_slots)
    assert np.array_equal(obs1.action_params, obs2.action_params)


@pytest.mark.skipif(not DEFAULT_SERVER_BIN.exists(), reason="fab-env-server not built")
def test_heuristic_bot_plays_legal_game() -> None:
    proc = subprocess.run(
        [str(DEFAULT_SERVER_BIN), "--export-cards", "--format", "silver_age"],
        capture_output=True,
        text=True,
        check=True,
    )
    cat = CardCatalog(json.loads(proc.stdout)["cards"])
    deck = load_deck_file(SAMPLE_DECK_PATH)
    bot = GreedyHeuristicBot(cat)
    rand = RandomBot(seed=99)
    enc = StateEncoder(cat, starting_life=19.0)

    with SubprocessFabBackend() as backend:
        backend.register_matchup(0, deck, deck, SessionConfig(format="silver_age"))
        res = backend.reset(0, 0, seed=1234)
        hist = HistoryTracker(cat)
        steps = 0
        while not res.done and steps < 50:
            obs = enc.encode(res, hist)
            assert obs.num_actions == res.num_actions
            actor = res.active_actor or 0
            idx = bot.select_action(res, hist) if actor == 0 else rand.select_action(res, hist)
            res = backend.step(0, idx)
            hist.update(res.events)
            steps += 1
        assert steps > 0
