"""Tests for VectorizedFabEnv and batched PPO."""

from __future__ import annotations

import torch

from fab_ai.cards.catalog import CardCatalog
from fab_ai.decks.fabrary import load_deck_file
from fab_ai.encoding.state import ORACLE_DIM
from fab_ai.env.backend import DEFAULT_SERVER_BIN, REPO_ROOT, SessionConfig
from fab_ai.env.vec_env import VectorizedFabEnv
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.train.ppo import PPOConfig, PPOTrainer
from fab_ai.ui.inspector import DEFAULT_CATALOG_PATH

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


def test_vectorized_fab_env_and_batched_ppo_update() -> None:
    """Idea 2 VectorizedFabEnv + collect_rollouts_batched + expert-anchored PPO update."""
    torch.set_num_threads(1)
    cat = _load_catalog()
    deck = load_deck_file(DECK_PATH)

    mcfg = ModelConfig(
        vocab_size=cat.vocab_size,
        d_model=32,
        n_heads=2,
        n_layers=1,
        d_ff=64,
        oracle_dim=ORACLE_DIM,
    )
    model = FabPolicyValueNet(mcfg, cat.feature_matrix)
    trainer = PPOTrainer(
        model,
        device=torch.device("cpu"),
        config=PPOConfig(ppo_epochs=1, minibatch_size=64),
    )

    with VectorizedFabEnv(
        deck,
        deck,
        num_workers=2,
        slots_per_worker=2,
        config=SessionConfig(format=deck.format, max_decisions=250),
    ) as vec_env:
        assert vec_env.num_envs == 4
        trajs, stats, wall = trainer.collect_rollouts_batched(
            vec_env,
            cat,
            total_games=4,
            base_seed=12345,
            opp_slots=[("self", None), ("heuristic", None)],
            starting_life=20.0,
        )
        assert stats["games"] == 4
        assert len(trajs) >= 4
        assert wall > 0.0

    # Expert-anchored PPO update using a small subset of collected transitions as dummy expert pool
    expert_slice = [tr for traj in trajs for tr in traj][:32]
    upd = trainer.update(trajs, expert_transitions=expert_slice, expert_coef=0.1)
    assert upd["steps"] > 0
    assert torch.isfinite(torch.tensor(upd["pi_loss"]))
    assert torch.isfinite(torch.tensor(upd["v_loss"]))
