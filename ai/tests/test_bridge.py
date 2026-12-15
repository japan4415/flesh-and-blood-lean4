"""Integration tests for `FabBridge` (`fab-env-server`) on Silver Age Sample."""

from __future__ import annotations

import json
import random
import subprocess
from pathlib import Path

import pytest

from fab_ai.decks.fabrary import load_deck_file
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig, SubprocessFabBackend
from fab_ai.ui.kodachi import actor_board

REPO_ROOT = Path(__file__).resolve().parents[1]
SAMPLE_DECK_PATH = REPO_ROOT / "decks" / "silver_age" / "sample.json"

pytestmark = pytest.mark.skipif(
    not DEFAULT_SERVER_BIN.exists(),
    reason="fab-env-server binary not built yet (run ./scripts/build_bridge.sh)",
)


def test_validate_deck_cli_sample() -> None:
    deck = load_deck_file(SAMPLE_DECK_PATH)
    proc = subprocess.run(
        [str(DEFAULT_SERVER_BIN), "--validate-deck", "silver_age", deck.hero, *deck.pool],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"stderr={proc.stderr}"
    assert proc.stdout.strip() == "ok"


@pytest.mark.parametrize("fmt", ["silver_age", "classic_constructed"])
def test_export_matches_browser_catalog(fmt: str) -> None:
    proc = subprocess.run(
        [str(DEFAULT_SERVER_BIN), "--export-cards", "--format", fmt],
        capture_output=True,
        text=True,
        check=True,
    )
    data = json.loads(proc.stdout)
    assert data["format"] == fmt
    path = REPO_ROOT.parent / "data" / "normalized" / f"{fmt.replace('_', '-')}-cards.json"
    ids = {c["id"] for c in data["cards"]}
    assert data["count"] == len(ids)
    assert ids == json.loads(path.read_text())["cards"].keys()
    assert {"AOL_006", "APS_008_R"} <= ids


def test_sample_mirror_full_game_and_reproducibility() -> None:
    deck = load_deck_file(SAMPLE_DECK_PATH)
    cfg = SessionConfig(format="silver_age")

    def play_trace(seed: int) -> tuple[str, int | None, int, list[int]]:
        rng = random.Random(seed ^ 0x1234)
        chosen: list[int] = []
        with SubprocessFabBackend() as backend:
            assert backend.ping()
            pruned = backend.register_matchup(0, deck, deck, cfg)
            assert 30 < pruned < 500
            res = backend.reset(0, 0, seed)
            assert not res.done
            assert res.view is not None
            assert res.view["zones"]["opp_hand"]["count"] >= 0
            assert "items" not in res.view["zones"]["opp_hand"]
            assert "items" not in res.view["zones"]["opp_deck"]

            while not res.done:
                assert res.num_actions > 0
                if any(a["kind"] == "pitch_card" for a in res.legal_actions):
                    payment = actor_board(res)["progress"]
                    assert payment["kind"] == "payment"
                    assert payment["resources"] + payment["chi"] > 0
                    assert set(payment["gains"]) <= {
                        str(a["obj1"]) for a in res.legal_actions if a["kind"] == "pitch_card"
                    }
                idx = rng.randrange(res.num_actions)
                chosen.append(idx)
                res = backend.step(0, idx)
            return res.result, res.winner, res.decisions, chosen

    r1 = play_trace(seed=42)
    r2 = play_trace(seed=42)
    assert r1 == r2
    assert r1[0] in {"won", "draw", "truncated"}
    assert r1[2] > 0


def test_duplicate_match_deck_shuffle_independence() -> None:
    """Changing `chooseFirstPlayer` choice must NOT desynchronize initial deck shuffles."""
    deck = load_deck_file(SAMPLE_DECK_PATH)
    cfg = SessionConfig(format="silver_age", first_player_policy="agent")

    with SubprocessFabBackend() as backend:
        backend.register_matchup(0, deck, deck, cfg)
        # First game: choose action 0 at chooseFirstPlayer
        g0 = backend.reset(0, 0, seed=777)
        assert g0.phase == "setup"
        assert g0.num_actions == 2
        g0_t1 = backend.step(0, 0)

        # Second game: choose action 1 at chooseFirstPlayer
        g1 = backend.reset(1, 0, seed=777)
        assert g1.phase == "setup"
        g1_t1 = backend.step(1, 1)

        # Both started Turn 1 with opposite first players
        assert g0_t1.active_player != g1_t1.active_player
        assert g0_t1.view is not None and g1_t1.view is not None
        # Opening hands are non-empty and legal
        assert g0_t1.view["zones"]["self_hand"]["count"] == 4
        assert g1_t1.view["zones"]["self_hand"]["count"] == 4


@pytest.mark.parametrize(
    "fmt,hero,copies,banned",
    [("silver_age", "WTR_039", 2, "WTR_215_R"), ("classic_constructed", "WTR_038", 3, "ARC_040")],
)
def test_armory_and_registration_limits(fmt, hero, copies, banned):
    cards = load_deck_file(SAMPLE_DECK_PATH).default_loadout.deck
    pool = list(dict.fromkeys(cards)) * copies + ["AOL_006"]

    def accepted(hero_id, *extra):
        result = subprocess.run(
            [str(DEFAULT_SERVER_BIN), "--validate-deck", fmt, hero_id, *pool, *extra],
            check=False,
            capture_output=True,
        )
        assert result.returncode in (0, 1)
        return result.returncode == 0

    assert accepted(hero)
    assert not accepted(hero, cards[0])
    assert not accepted(hero, banned)
    assert not accepted("WTR_038" if copies == 2 else "WTR_039")
    if fmt == "classic_constructed":
        assert accepted(hero, "APS_008_R")
        assert not accepted("ARC_113")  # Living Legend


def test_invalid_requests_leave_cached_decision_unchanged():
    deck = load_deck_file(SAMPLE_DECK_PATH)
    with SubprocessFabBackend() as backend:
        backend.register_matchup(0, deck, deck)
        start = backend.reset(0, 0, 1)
        backend.clone_slot(0, 1)
        assert start.active_actor is not None
        with pytest.raises(RuntimeError, match="out of bounds"):
            backend.step(0, start.num_actions)
        with pytest.raises(RuntimeError, match="out of bounds"):
            backend.step_batch([(0, start.num_actions)])
        for observer in (1 - start.active_actor, 2):
            with pytest.raises(RuntimeError, match="active seat"):
                backend.determinize_slot(0, 0, observer, 10)
        actual = backend.step(0, 0)
        expected = backend.step(1, 0)
        expected.slot = actual.slot
        assert actual == expected
        assert actual.oracle is None
        for zone in ("opp_hand", "opp_deck"):
            assert "items" not in actual.view["zones"][zone]


def test_selection_inspection_only_includes_visible_legal_choices():
    deck = load_deck_file(SAMPLE_DECK_PATH)
    with SubprocessFabBackend() as backend:
        backend.register_matchup(0, deck, deck, SessionConfig(format="silver_age"))
        state = backend.reset(0, 0, 42)
    assert state.view
    assert "progress" not in actor_board(state)
    state.view["decision_progress"] = {
        "kind": "selection",
        "count": 0,
        "limit": 1,
        "automatic": False,
    }
    state.view["selection_choices"] = [
        {"oid": 10001, "card_id": "eligible"},
        {"oid": 10002, "card_id": "other"},
    ]
    state.legal_actions = [
        {"kind": "pick_shuffle_card", "obj1": 10001},
        {"kind": "pick_shuffle_card", "obj1": None},
    ]
    board = actor_board(state)
    assert board["zones"]["inspection"] == {
        "count": 1,
        "cards": [{"id": "10001", "card": "eligible"}],
    }
    assert board["progress"]["count"] == 0
    state.done = True
    assert "inspection" not in actor_board(state)["zones"]
    assert "progress" not in actor_board(state)


def test_face_down_arsenal_visible_only_to_owner():
    deck = load_deck_file(SAMPLE_DECK_PATH)
    seen = set()
    with SubprocessFabBackend() as backend:
        backend.register_matchup(0, deck, deck, SessionConfig(duel_log=True))
        state = backend.reset(0, 0, 1)
        for _ in range(20):
            assert state.view
            zones = actor_board(state)["zones"]
            if zones["self_arsenal"]["count"] and zones["opp_arsenal"]["count"]:
                (item,) = state.view["zones"]["self_arsenal"]["items"]
                assert item["face_down"] and item["owner"] == state.active_actor
                assert zones["self_arsenal"]["cards"] == [
                    {"id": str(item["oid"]), "card": item["card_id"], "faceDown": True}
                ]
                assert zones["opp_arsenal"] == {"count": 1, "cards": []}
                seen.add(state.active_actor)
                if seen == {0, 1}:
                    break
            action = next(
                (a for a in state.legal_actions if a["kind"] in {"arsenal_put", "pass", "defend_done"}),
                state.legal_actions[0],
            )
            state = backend.step(0, action["idx"])
    assert seen == {0, 1}


def test_practice_rejects_unpayable_buckling_blow_without_advancing_live_slot():
    from types import SimpleNamespace

    import numpy as np

    from fab_ai.env.replay import state_key
    from fab_ai.ui.payment import practice_action

    deck = load_deck_file(SAMPLE_DECK_PATH)
    with SubprocessFabBackend() as backend:
        backend.register_matchup(0, deck, deck, SessionConfig(duel_log=True))
        root = backend.reset(1, 0, 4)
        # Blue Buckling Blow costs four. Only three reds remain after announcing it.
        hand = root.view["zones"]["self_hand"]["items"]
        blue = next(c["oid"] for c in hand if c["card_id"] == "WTR_059_B")
        attack = next(
            a["idx"] for a in root.legal_actions
            if a["kind"] == "play_card" and a["obj1"] == blue
        )
        weapon = next(a["idx"] for a in root.legal_actions if a["kind"] == "attack_weapon")
        backend.clone_slot(1, 2)
        result = backend.step(2, attack)
        assert not result.rolled_back
        for _ in range(2):
            assert result.legal_actions[0]["kind"] == "pitch_card"
            result = backend.step(2, 0)
        assert result.rolled_back

        def predict(obs):
            assert obs.action_mask[weapon]
            return (attack if obs.action_mask[attack] else weapon), 0, 0

        mask = np.ones(root.num_actions, dtype=bool)
        agent = SimpleNamespace(
            encoder=SimpleNamespace(encode=lambda _: SimpleNamespace(action_mask=mask)),
            act_encoded=predict,
        )
        backend.clone_slot(1, 2)
        expected = backend.step(2, weapon)
        assert practice_action(backend, agent, root) == weapon
        actual = backend.step(1, weapon)
        assert state_key(actual) == state_key(expected)
        assert actual.duel_log == expected.duel_log
