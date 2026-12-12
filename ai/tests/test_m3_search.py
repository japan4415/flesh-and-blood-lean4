"""Tests for M2.6 protocol extensions, I10-safe determinization, and M3 Determinized PUCT search."""

from __future__ import annotations

import pytest

from fab_ai.cards.catalog import CardCatalog
from fab_ai.decks.fabrary import load_deck_file
from fab_ai.encoding.state import ACTION_PARAM_DIM, GLOBAL_DIM, StateEncoder
from fab_ai.env.backend import DEFAULT_SERVER_BIN, REPO_ROOT, SessionConfig, SubprocessFabBackend
from fab_ai.ui.inspector import DEFAULT_CATALOG_PATH, GameInspectorSession

DECK_PATH = REPO_ROOT / "decks" / "silver_age" / "sample.json"


def _load_catalog() -> CardCatalog:
    if DEFAULT_CATALOG_PATH.exists():
        return CardCatalog.from_json_file(DEFAULT_CATALOG_PATH)
    import subprocess

    proc = subprocess.run(
        [str(DEFAULT_SERVER_BIN), "--export-cards", "--format", "silver_age"],
        capture_output=True,
        text=True,
        check=True,
    )
    DEFAULT_CATALOG_PATH.parent.mkdir(parents=True, exist_ok=True)
    DEFAULT_CATALOG_PATH.write_text(proc.stdout, encoding="utf-8")
    return CardCatalog.from_json_file(DEFAULT_CATALOG_PATH)


def test_protocol_extensions_and_determinization_preserve_observer_view() -> None:
    cat = _load_catalog()
    deck = load_deck_file(DECK_PATH)
    enc = StateEncoder(cat, starting_life=20.0)

    with SubprocessFabBackend() as be:
        be.register_matchup(1, deck, deck, SessionConfig(format=deck.format))
        sr = be.reset(0, 1, 123457, include_view=True, include_oracle=False)
        assert sr.rolled_back is False
        assert isinstance((sr.view or {}).get("active_effects"), dict)

        obs = enc.encode(sr)
        assert obs.global_vec.shape == (GLOBAL_DIM,)
        assert obs.action_params.shape == (64, ACTION_PARAM_DIM)

        # Clone & determinize must keep observer's view and legal actions 100% identical (I10)
        actor = sr.active_actor if sr.active_actor is not None else 0
        be.clone_slot(0, 50)
        det = be.determinize_slot(0, 51, actor, 12345, self_keep_bottom=0, include_view=True)
        assert det.num_actions == sr.num_actions
        assert det.legal_actions == sr.legal_actions
        assert (det.view or {})["zones"]["self_hand"] == (sr.view or {})["zones"]["self_hand"]
        assert (det.view or {})["zones"]["opp_hand"]["count"] == (sr.view or {})["zones"]["opp_hand"]["count"]
        assert (det.view or {})["zones"]["opp_deck"]["count"] == (sr.view or {})["zones"]["opp_deck"]["count"]
        be.drop_slot(50)
        be.drop_slot(51)


@pytest.mark.parametrize("mode", ["mcts2x8", "cycle"])
def test_ui_search_controller_and_advisor(tmp_path, mode) -> None:
    import torch

    from fab_ai.model.network import FabPolicyValueNet, ModelConfig

    catalog = _load_catalog()
    config = ModelConfig(vocab_size=catalog.vocab_size, d_model=32, n_layers=1)
    with torch.random.fork_rng(devices=[]):
        torch.manual_seed(42)
        model = FabPolicyValueNet(config, catalog.feature_matrix)
    checkpoint = tmp_path / "synthetic.pt"
    torch.save({"model_config": config.to_dict(), "model_state_dict": model.state_dict()}, checkpoint)
    sess = GameInspectorSession(
        default_deck=DECK_PATH,
        default_checkpoint=str(checkpoint),
        allow_image_network=False,
    )
    try:
        spec = f"{mode}:{checkpoint}"
        payload = sess.new_game(
            seat0="human",
            seat1=spec,
            advisor=spec,
            seed=123456,
        )
        ev = payload["frame"]["evaluation"]
        assert ev["advisor"] == spec
        assert ev["actions"] and ev["has_neural"]
        if mode == "mcts2x8":
            assert ev["search"]
            assert ev["actions"][0]["search_visits"] > 0
        nxt = sess.step_ai(use_advisor=True)
        assert nxt["frame"]["step_index"] == 1
    finally:
        sess.close()
