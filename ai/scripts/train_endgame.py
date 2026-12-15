"""Generate Bravo mirror probes, train a private candidate and report held-out decisions."""

import argparse
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import torch

from fab_ai.agents.neural import NeuralAgent
from fab_ai.decks.practice import serving_bravo
from fab_ai.encoding.state import StateEncoder
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig, SubprocessFabBackend
from fab_ai.env.replay import deck_digest
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.model.release import Release, Storage, load_release
from fab_ai.train.endgame import collect, evaluate, fit
from fab_ai.ui.inspector import ensure_catalog


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--games", type=int, default=24)
    parser.add_argument("--eval-games", type=int, default=12)
    parser.add_argument("--seed", type=int, default=70100)
    parser.add_argument("--steps", type=int, default=40)
    args = parser.parse_args()
    if min(args.games, args.eval_games, args.steps) < 1 or args.seed < 0:
        parser.error("Use positive counts and a nonnegative seed")
    if args.out.exists():
        parser.error("Choose a new private checkpoint path")
    os.umask(0o077)
    deck = serving_bravo()
    release = Release.model_validate_json(os.environ.pop("FAB_MODEL_RELEASE"))
    source = load_release(Storage.model_validate_json(os.environ.pop("FAB_MODEL_READER")), release)
    if "opponent_hero" in source:
        parser.error("Expected a mirror release")
    with TemporaryDirectory() as tmp:
        catalog = ensure_catalog(DEFAULT_SERVER_BIN, Path(tmp) / "catalog.json")
    model = FabPolicyValueNet(ModelConfig.from_dict(source["model_config"]), catalog.feature_matrix)
    model.load_state_dict(source["model_state_dict"])
    encoder = StateEncoder(catalog, starting_life=float(catalog.spec_of(deck.hero).life or 20))
    agent = NeuralAgent(model, encoder)
    train, test = [], []
    with SubprocessFabBackend() as env:
        env.register_matchup(0, deck, deck, SessionConfig(format=deck.format))
        for i in range(args.games + args.eval_games):
            target = train if i < args.games else test
            target.extend(collect(env, agent, args.seed + i))
            print(
                f"Games {i + 1}, training probes {len(train)}, evaluation probes {len(test)}",
                flush=True,
            )
    before = evaluate(model, test)
    fit(model, train, args.steps)
    after = evaluate(model, test)
    metrics = {"before": before, "after": after}
    print(json.dumps(metrics))
    with args.out.open("xb") as output:
        torch.save(
            {
                "source_release": release.model_dump(),
                "engine": release.engine,
                "bravo_digest": deck_digest(deck),
                "model_config": model.config.to_dict(),
                "model_state_dict": model.state_dict(),
                "seed": args.seed,
                "games": args.games,
                "eval_games": args.eval_games,
                "steps": args.steps,
                "metrics": metrics,
            },
            output,
        )


if __name__ == "__main__":
    main()
