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
from fab_ai.model.release import (
    Release,
    Storage,
    engine_revision,
    load_release,
    verified_checkpoint,
)
from fab_ai.train import endgame, planning
from fab_ai.train.endgame import evaluate, fit
from fab_ai.ui.inspector import ensure_catalog


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--games", type=int, default=24)
    parser.add_argument("--eval-games", type=int, default=12)
    parser.add_argument("--seed", type=int, default=70100)
    parser.add_argument("--steps", type=int, default=40)
    parser.add_argument("--planning", action="store_true", help="Compare six multi-turn decisions")
    parser.add_argument("--parent", type=Path, help="Private mirror checkpoint from a previous run")
    parser.add_argument("--parent-sha256", help="Expected digest of the private checkpoint")
    args = parser.parse_args()
    if bool(args.parent) != bool(args.parent_sha256):
        parser.error("Specify both --parent and --parent-sha256")
    task = planning if args.planning else endgame
    if min(args.games, args.eval_games, args.steps) < 1 or args.seed < 0:
        parser.error("Use positive counts and a nonnegative seed")
    if args.out.exists():
        parser.error("Choose a new private checkpoint path")
    os.umask(0o077)
    deck = serving_bravo()
    if args.parent:
        source = verified_checkpoint(args.parent.read_bytes(), args.parent_sha256)
        release = Release.model_validate(source["source_release"])
        start = source["seed"]
        stop = start + source["games"] + source["eval_games"]
        if args.seed < stop and args.seed + args.games + args.eval_games > start:
            parser.error("Use a seed range disjoint from the parent run")
        if (
            source["bravo_digest"] != deck_digest(deck)
            or source["engine"] != release.engine
            or release.engine != engine_revision()
        ):
            parser.error("Incompatible checkpoint, engine or Bravo deck")
    else:
        release = Release.model_validate_json(os.environ.pop("FAB_MODEL_RELEASE"))
        source = load_release(
            Storage.model_validate_json(os.environ.pop("FAB_MODEL_READER")), release
        )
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
            target.extend(task.collect(env, agent, args.seed + i))
            print(
                f"Games {i + 1}, training probes {len(train)}, evaluation probes {len(test)}",
                flush=True,
            )
    before = evaluate(model, test, task.KINDS)
    imitation = 0.25 if args.planning else 0.0
    fit(model, train, args.steps, task.KINDS, imitation=imitation)
    after = evaluate(model, test, task.KINDS)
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
                "planning": args.planning,
                "imitation": imitation,
                "parent_sha256": args.parent_sha256,
            },
            output,
        )


if __name__ == "__main__":
    main()
