"""Fine-tune only Bravo (seat 1) from a verified private mirror release."""

import argparse
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import torch

from fab_ai.decks.fabrary import load_deck_file
from fab_ai.decks.practice import serving_bravo
from fab_ai.env.backend import DEFAULT_SERVER_BIN
from fab_ai.env.replay import deck_digest
from fab_ai.env.vec_env import VectorizedFabEnv
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.model.release import Release, Storage, load_release
from fab_ai.train.ppo import PPOConfig, PPOTrainer
from fab_ai.ui.inspector import ensure_catalog


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("opponent", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--games", type=int, default=16)
    parser.add_argument("--iterations", type=int, default=4)
    parser.add_argument("--seed", type=int, default=123456)
    args = parser.parse_args()
    bravo = serving_bravo()
    opponent = load_deck_file(args.opponent)
    if opponent.format != "silver_age" or min(args.games, args.iterations) < 1:
        parser.error("Expected a Silver Age opponent and positive counts")
    mirror = Release.model_validate_json(os.environ.pop("FAB_MODEL_RELEASE"))
    reader = Storage.model_validate_json(os.environ.pop("FAB_MODEL_READER"))
    source = load_release(reader, mirror)
    if "opponent_hero" in source:
        parser.error("The starting release must be a mirror model")
    with TemporaryDirectory() as tmp:
        catalog = ensure_catalog(DEFAULT_SERVER_BIN, Path(tmp) / "catalog.json")
    model = FabPolicyValueNet(ModelConfig.from_dict(source["model_config"]), catalog.feature_matrix)
    model.load_state_dict(source["model_state_dict"])
    trainer = PPOTrainer(model, device=torch.device("cpu"), config=PPOConfig(lr=1e-5), ref_model=model)
    with VectorizedFabEnv(opponent, bravo, num_workers=1, slots_per_worker=min(8, args.games)) as env:
        for i in range(args.iterations):
            trajectories, stats, _ = trainer.collect_rollouts_batched(
                env, catalog, total_games=args.games, base_seed=args.seed + i * args.games,
                opp_slots=[("heuristic", None)], learner_seat=1,
                starting_life=float(catalog.spec_of(bravo.hero).life or 20),
            )
            metrics = trainer.update(trajectories)
            if not metrics["steps"] or not all(torch.isfinite(p).all() for p in model.parameters()):
                raise RuntimeError("No valid PPO update")
            print(opponent.hero, i + 1, stats, metrics["steps"], flush=True)
    os.umask(0o077)
    trainer.save_checkpoint(args.out, extra={
        "source_release": mirror.model_dump(), "opponent_hero": opponent.hero,
        "engine": mirror.engine, "bravo_digest": deck_digest(bravo), "games": args.games * args.iterations,
    })


if __name__ == "__main__":
    main()
