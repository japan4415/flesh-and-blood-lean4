"""Unit tests for M2 model forward pass, masking, and PPO update step."""

from __future__ import annotations

import numpy as np
import torch

from fab_ai.cards.catalog import CardCatalog
from fab_ai.encoding.state import ORACLE_DIM, StateEncoder
from fab_ai.env.backend import StepResult
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.train.ppo import PPOConfig, PPOTrainer, Transition


def _dummy_setup() -> tuple[FabPolicyValueNet, StateEncoder, StepResult]:
    cat = CardCatalog(
        [
            {
                "id": "BDD_001",
                "name": "Bravo",
                "types": ["CardType.hero"],
                "subtypes": ["Subtype.young"],
                "life": 19,
                "intellect": 4,
            },
            {
                "id": "WTR_066_R",
                "name": "Debilitate",
                "color": "red",
                "pitch": 1,
                "cost": {"resources": 3, "action_points": 1},
                "power": 7,
                "defense": 3,
                "types": ["CardType.action"],
                "subtypes": ["Subtype.attack"],
            },
        ]
    )
    cfg = ModelConfig(vocab_size=cat.vocab_size, d_model=64, n_heads=4, n_layers=2, d_ff=128)
    model = FabPolicyValueNet(cfg, cat.feature_matrix)
    enc = StateEncoder(cat, starting_life=19.0)
    step = StepResult(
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
            {"idx": 1, "kind": "play_card", "obj1": 10, "obj2": None, "obj3": None, "as_instant": False},
        ],
        view={
            "self_life": 19,
            "opp_life": 19,
            "self_ap": 1,
            "self_res": 0,
            "self_chi": 0,
            "opp_ap": 0,
            "opp_res": 0,
            "zones": {
                "self_hero": {"count": 1, "items": [{"oid": 1, "card_id": "BDD_001", "owner": 0}]},
                "self_hand": {"count": 1, "items": [{"oid": 10, "card_id": "WTR_066_R", "owner": 0}]},
            },
        },
        events=[],
    )
    return model, enc, step


def test_model_forward_masking_and_ppo_step() -> None:
    model, enc, step = _dummy_setup()
    obs = enc.encode(step)
    trainer = PPOTrainer(model, device=torch.device("cpu"), config=PPOConfig(ppo_epochs=2, minibatch_size=4))

    # Verify masked actions receive ~0 probability
    with torch.no_grad():
        logits, val, pub_v, aux = model(
            torch.from_numpy(obs.global_vec).unsqueeze(0),
            torch.from_numpy(obs.entity_card_ids).long().unsqueeze(0),
            torch.from_numpy(obs.entity_state_feats).unsqueeze(0),
            torch.from_numpy(obs.entity_mask).unsqueeze(0),
            torch.from_numpy(obs.action_kinds).long().unsqueeze(0),
            torch.from_numpy(obs.action_obj_slots).long().unsqueeze(0),
            torch.from_numpy(obs.action_params).unsqueeze(0),
            torch.from_numpy(obs.action_mask).unsqueeze(0),
        )
        probs = torch.softmax(logits[0], dim=-1).numpy()
        assert probs.shape == (64,)
        assert np.isclose(probs[:2].sum(), 1.0, atol=1e-5)
        assert float(probs[2:].sum()) < 1e-6
        assert -1.0 <= float(val[0]) <= 1.0
        assert -1.0 <= float(pub_v[0]) <= 1.0
        assert aux.shape == (1, 2)

    # Verify one PPO update runs cleanly without NaN
    trajs = [
        [
            Transition(obs=obs, action=0, log_prob=-0.7, value=0.1, reward=0.0, done=False),
            Transition(obs=obs, action=1, log_prob=-0.7, value=0.2, reward=1.0, done=True),
        ],
        [
            Transition(obs=obs, action=1, log_prob=-0.7, value=-0.1, reward=-1.0, done=True),
        ],
    ]
    metrics = trainer.update(trajs)
    assert metrics["steps"] == 3.0
    assert np.isfinite(metrics["pi_loss"])
    assert np.isfinite(metrics["v_loss"])


def test_asymmetric_oracle_invariance_for_actor() -> None:
    _, enc, step = _dummy_setup()
    cfg = ModelConfig(
        vocab_size=enc.catalog.vocab_size,
        d_model=64,
        n_heads=4,
        n_layers=2,
        d_ff=128,
        oracle_dim=ORACLE_DIM,
    )
    model = FabPolicyValueNet(cfg, enc.catalog.feature_matrix)
    model.eval()
    obs = enc.encode(step)

    step_o1 = StepResult(**{k: getattr(step, k) for k in step.__slots__})
    step_o1.oracle = {"opp_hand": ["WTR_066_R", "WTR_066_R"], "opp_arsenal": ["WTR_066_R"]}
    step_o2 = StepResult(**{k: getattr(step, k) for k in step.__slots__})
    step_o2.oracle = {"opp_hand": [], "opp_arsenal": []}
    o1 = enc.encode_oracle(step_o1)
    o2 = enc.encode_oracle(step_o2)
    assert not np.allclose(o1, o2)

    obs_args = (
        torch.from_numpy(obs.global_vec).unsqueeze(0),
        torch.from_numpy(obs.entity_card_ids).long().unsqueeze(0),
        torch.from_numpy(obs.entity_state_feats).unsqueeze(0),
        torch.from_numpy(obs.entity_mask).unsqueeze(0),
        torch.from_numpy(obs.action_kinds).long().unsqueeze(0),
        torch.from_numpy(obs.action_obj_slots).long().unsqueeze(0),
        torch.from_numpy(obs.action_params).unsqueeze(0),
        torch.from_numpy(obs.action_mask).unsqueeze(0),
    )
    with torch.no_grad():
        logits1, val1, pub1, _ = model(*obs_args, oracle_vec=torch.from_numpy(o1).unsqueeze(0))
        logits2, val2, pub2, _ = model(*obs_args, oracle_vec=torch.from_numpy(o2).unsqueeze(0))
    assert torch.allclose(logits1, logits2, atol=1e-6), "Actor logits must not depend on oracle!"
    assert torch.allclose(pub1, pub2, atol=1e-6), "Public value head must not depend on oracle!"
    assert not torch.allclose(val1, val2, atol=1e-6), "Oracle critic should use oracle features!"

    trainer = PPOTrainer(model, device=torch.device("cpu"), config=PPOConfig(ppo_epochs=1, minibatch_size=2))
    metrics = trainer.update(
        [[Transition(obs=obs, action=1, log_prob=-0.7, value=0.0, reward=1.0, done=True, oracle=o1)]]
    )
    assert np.isfinite(metrics["v_loss"])


def test_endgame_fit_only_updates_action_scorer():
    from fab_ai.train.endgame import Probe, evaluate, fit

    model, encoder, step = _dummy_setup()
    probes = []
    for kind, actions in [
        ("attack", ("attack_weapon", "activate_ability")),
        ("defense", ("defend_card", "defend_done")),
        ("payment", ("pass", "play_card")),
    ]:
        for action, name in zip(step.legal_actions, actions, strict=True):
            action["kind"] = name
        probes.append(Probe(kind, encoder.encode(step), 0, 1))
    initial = {key: value.clone() for key, value in model.state_dict().items()}
    fit(model, probes, 2)
    changed = {key for key, value in model.state_dict().items() if not torch.equal(initial[key], value)}
    assert changed and all(key.startswith("action_scorer.") for key in changed)
    for counts in evaluate(model, probes).values():
        assert counts["total"] == counts["greedy_preferred"] + counts["greedy_rejected"] == 1
