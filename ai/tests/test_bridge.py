"""Integration tests for `lean_bridge` (`fab-env-server`) on Silver Age Sample."""

from __future__ import annotations

import json
import random
import subprocess
from pathlib import Path

import pytest

from fab_ai.decks.fabrary import load_deck_file
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig, SubprocessFabBackend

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


def test_export_cards_cli() -> None:
    proc = subprocess.run(
        [str(DEFAULT_SERVER_BIN), "--export-cards", "--format", "silver_age"],
        capture_output=True,
        text=True,
        check=True,
    )
    data = json.loads(proc.stdout)
    assert data["format"] == "silver_age"
    assert data["count"] > 4000
    ids = {c["id"] for c in data["cards"]}
    assert "BDD_001" in ids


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
