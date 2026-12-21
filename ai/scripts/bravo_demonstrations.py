"""Replay private JSONL teacher traces into policy-only tensors."""

import argparse
import json
from pathlib import Path

import torch

from fab_ai.decks.fabrary import load_deck_file
from fab_ai.encoding.state import StateEncoder
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig, SubprocessFabBackend
from fab_ai.env.replay import ReplayTrace, identity, state_key
from fab_ai.eval.bravo_fixed import BravoFixed
from fab_ai.eval.bravo_sparring import BravoSparring
from fab_ai.train.ppo import _stack_obs
from fab_ai.ui.inspector import ensure_catalog

TEACHERS = {"fixed": BravoFixed, "sparring": BravoSparring}


def collect(env, records, deck, catalog, teacher="fixed"):
    encoder = StateEncoder(catalog, starting_life=20)
    obs, targets, seeds, kinds = [], [], [], []
    seen = set()
    for record in records:
        trace = ReplayTrace.model_validate(record["trace"])
        seat = record["seat"]
        seed = trace.identity.seed
        if (
            seat not in (0, 1)
            or seed in seen
            or trace.identity != identity(DEFAULT_SERVER_BIN, deck, deck, seed)
        ):
            raise ValueError("Invalid teacher seat, repeated seed or mismatched replay")
        seen.add(seed)
        if len(trace.states) != len(trace.choices) + 1:
            raise ValueError("Incomplete replay")
        policy = TEACHERS[teacher](catalog)
        state = env.reset(0, 0, seed, include_oracle=False)
        for n in range(len(trace.choices)):
            if state.done or trace.states[n] != state_key(state):
                raise ValueError("Unexpected decision state")
            index = trace.resolve(state, n)
            if state.active_actor == seat:
                if policy.select(state) != index:
                    raise ValueError("Recorded move not reproduced by fixed policy")
                if state.num_actions > 1:
                    obs.append(encoder.encode(state))
                    targets.append(index)
                    seeds.append(seed)
                    kinds.append(state.legal_actions[index]["kind"])
            else:
                policy.weapon = policy.reaction_offered = False
            state = env.step(0, index, include_oracle=False)
        if not state.done or state.truncated or trace.states[-1] != state_key(state):
            raise ValueError("Unexpected terminal state")
    if not obs:
        raise ValueError("No teacher decisions")
    return {
        "teacher": teacher,
        "inputs": _stack_obs(obs, torch.device("cpu")),
        "targets": torch.tensor(targets),
        "seeds": torch.tensor(seeds),
        "kinds": kinds,
        "identity": trace.identity.model_dump(mode="json"),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("deck", "catalog", "records", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--teacher", choices=TEACHERS, default="fixed")
    args = parser.parse_args()
    deck = load_deck_file(args.deck)
    catalog = ensure_catalog(DEFAULT_SERVER_BIN, args.catalog)
    with SubprocessFabBackend() as env, args.records.open() as records:
        env.register_matchup(0, deck, deck, SessionConfig())
        data = collect(env, map(json.loads, records), deck, catalog, args.teacher)
    with args.output.open("xb") as output:
        torch.save(data, output)


if __name__ == "__main__":
    main()
