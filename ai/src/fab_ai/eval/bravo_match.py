"""Paired Bravo evaluation. No training, sampling or oracle observations."""

import hashlib
import json
from itertools import combinations
from pathlib import Path

from fab_ai.agents.neural import NeuralAgent
from fab_ai.cards.catalog import CardCatalog
from fab_ai.decks.fabrary import load_deck_file
from fab_ai.encoding.state import StateEncoder
from fab_ai.env.backend import SessionConfig, SubprocessFabBackend
from fab_ai.env.replay import deck_digest, state_key
from fab_ai.eval.bravo_fixed import BravoFixed
from fab_ai.eval.bravo_payment import BravoPayment
from fab_ai.eval.bravo_pitch import BravoPitch
from fab_ai.eval.bravo_planner import BravoPlanner
from fab_ai.eval.bravo_sparring import BravoSparring
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.model.release import engine_revision, verified_checkpoint
from fab_ai.ui.payment import practice_action

MODELS = ("v6", "v5", "m35")
MATCHES = tuple(combinations((*MODELS, "fixed"), 2))
IMITATION = ("finetune", "scratch", "m35")
CONFIG = SessionConfig()


def roster(
    imitation,
    head_to_head=False,
    compare_fixed=False,
    successor=False,
    pitch=False,
    planner=False,
    payment_search=False,
):
    if payment_search:
        if any((imitation, head_to_head, compare_fixed, successor, pitch, planner)):
            raise ValueError("--payment-search runs only the candidate against BravoPayment")
        return ("candidate",), (("candidate", "payment"),)
    if planner:
        if imitation or head_to_head or compare_fixed or successor or pitch:
            raise ValueError("--planner runs only the candidate against BravoPlanner")
        return ("candidate",), (("candidate", "planner"),)
    if pitch:
        if imitation or head_to_head or compare_fixed or successor:
            raise ValueError("--pitch runs only the candidate against the pitch policy")
        return ("candidate",), (("candidate", "pitch"),)
    if successor:
        if imitation or head_to_head or compare_fixed:
            raise ValueError("--successor runs only the candidate against its base")
        return ("candidate", "base"), (("candidate", "base"),)
    if compare_fixed:
        if imitation or head_to_head:
            raise ValueError("--compare-fixed runs only the two fixed policies against --finetune")
        return ("finetune",), (("fixed", "finetune"), ("sparring", "finetune"))
    models = IMITATION if imitation else MODELS
    if head_to_head:
        return models, ((models[0], models[1]),)
    return models, tuple(combinations((*models, "fixed"), 2))


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def validate_successor(settings, seed, pairs):
    for name in ("candidate", "base"):
        path, expected = settings[name]
        ck = verified_checkpoint(Path(path).read_bytes(), expected)
        if name == "candidate" and (
            ck.get("initialization") != "finetune" or ck.get("base_sha256") != settings["base"][1]
        ):
            raise ValueError("Candidate was not fine-tuned from this base")
        if not ck.get("training_seeds"):
            raise ValueError("Missing training seeds")
        if any(seed <= s < seed + pairs for s in ck["training_seeds"]):
            raise ValueError("Evaluation overlaps training")


def load_model(path, expected, catalog, deck):
    ck = verified_checkpoint(Path(path).read_bytes(), expected)
    if ck["engine"] != engine_revision() or ck.get(
        "bravo_digest", deck_digest(deck)
    ) != deck_digest(deck):
        raise ValueError("Incompatible engine or deck")
    model = FabPolicyValueNet(ModelConfig.from_dict(ck["model_config"]), catalog.feature_matrix)
    model.load_state_dict(ck["model_state_dict"])
    return NeuralAgent(model, StateEncoder(catalog, starting_life=20))


def play(env, agents, catalog, seed, a, b, first):
    s = env.reset(0, 0, seed, include_oracle=False)
    if s.active_player not in (0, 1):
        raise ValueError("Missing starting seat")
    opening = state_key(s)
    seat = s.active_player if first else 1 - s.active_player
    fixed = BravoSparring(catalog) if "sparring" in (a, b) else BravoFixed(catalog)
    if "pitch" in (a, b):
        fixed = BravoPitch(catalog)
    if "planner" in (a, b):
        fixed = BravoPlanner(catalog)
    if "payment" in (a, b):
        fixed = BravoPayment(catalog)
    rollbacks = 0
    while not s.done:
        if s.active_actor not in (0, 1):
            raise ValueError("Missing actor")
        if isinstance(fixed, BravoPitch):
            fixed.memory.observe(s, seat if a in ("pitch", "planner", "payment") else 1 - seat)
        actor = a if s.active_actor == seat else b
        if actor in ("fixed", "sparring", "pitch", "planner", "payment"):
            index = fixed.select(s)
        else:
            fixed.weapon = fixed.reaction_offered = False
            index = practice_action(env, agents[actor], s)
        s = env.step(0, index, include_oracle=False)
        rollbacks += int(s.rolled_back)
    # At terminal states FabBridge uses seat zero for the view (no active actor).
    margin = s.view["self_life"] - s.view["opp_life"]
    if seat != (s.active_actor or 0):
        margin = -margin
    return {
        "seed": seed,
        "a": a,
        "b": b,
        "first": first,
        "seat": seat,
        "opening": opening,
        "result": "truncated"
        if s.truncated
        else "draw"
        if s.winner is None
        else "win"
        if s.winner == seat
        else "loss",
        "margin": margin,
        "turns": s.turn,
        "decisions": s.decisions,
        "rollbacks": rollbacks,
        **({"planning": dict(fixed.stats)} if isinstance(fixed, BravoPlanner) else {}),
        **(
            {"inferred": fixed.inferred, "extra_blocks": fixed.extra_blocks}
            if isinstance(fixed, BravoPitch)
            else {}
        ),
    }


def worker(settings, jobs):
    import torch

    torch.set_num_threads(1)
    deck = load_deck_file(Path(settings["deck"]))
    catalog = CardCatalog.from_json_file(Path(settings["catalog"]))
    agents = {n: load_model(*settings[n], catalog, deck) for n in settings["models"]}
    with SubprocessFabBackend(settings["binary"]) as env:
        env.register_matchup(0, deck, deck, CONFIG)
        while (job := jobs.get()) is not None:
            seed, a, b, path = job
            rows = [play(env, agents, catalog, seed, a, b, first) for first in (True, False)]
            if rows[0]["opening"] != rows[1]["opening"] or rows[0]["seat"] == rows[1]["seat"]:
                raise RuntimeError("Unpaired opening")
            tmp = path.with_suffix(".tmp")
            tmp.write_text(json.dumps(rows))
            tmp.replace(path)
            print(seed, a, b, *(r["result"] for r in rows), flush=True)
