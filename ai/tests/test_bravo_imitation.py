from types import SimpleNamespace

import numpy as np
import pytest
import torch

from fab_ai.cards.catalog import CARD_FEAT_DIM
from fab_ai.encoding.state import ACTION_PARAM_DIM, ENTITY_STATE_DIM, GLOBAL_DIM
from fab_ai.eval.bravo_agreement import agreement
from fab_ai.eval.bravo_match import roster
from fab_ai.model.network import ModelConfig
from fab_ai.train.bravo_imitation import batch, initialize, train


def inputs():
    return (
        torch.zeros(2, GLOBAL_DIM),
        torch.zeros(2, 4, dtype=torch.long),
        torch.zeros(2, 4, ENTITY_STATE_DIM),
        torch.tensor([[True, True, False, False]] * 2),
        torch.tensor([[0, 1, 0]] * 2),
        torch.tensor([[[0, 0, 0], [2, 0, 0], [0, 0, 0]]] * 2),
        torch.zeros(2, 3, ACTION_PARAM_DIM),
        torch.tensor([[True, True, False]] * 2),
    )


def test_initialization_and_training():
    torch.manual_seed(42)
    catalog = SimpleNamespace(feature_matrix=np.zeros((4, CARD_FEAT_DIM), dtype=np.float32))
    base = {"model_config": ModelConfig(vocab_size=4, n_layers=1).to_dict()}
    original = initialize(base, catalog, "scratch")
    base["model_state_dict"] = original.state_dict()
    teacher = initialize(base, catalog, "finetune")
    cold = initialize(base, catalog, "scratch")
    assert torch.equal(teacher.card_emb.weight, original.card_emb.weight)
    assert not torch.equal(cold.card_emb.weight, original.card_emb.weight)
    x = inputs()
    ix = torch.arange(2)
    teacher.eval()
    torch.testing.assert_close(teacher(*x)[0][:, :2], teacher(*batch(x, ix))[0])
    data = {"inputs": x, "targets": torch.tensor([0, 0]), "kinds": ["pass"] * 2}
    train(teacher, data, 1, 731)
    assert any(
        not torch.equal(a, b)
        for a, b in zip(teacher.parameters(), original.parameters(), strict=True)
    )
    assert agreement(teacher, data)["total"] == 2
    data["targets"][0] = 2
    with pytest.raises(ValueError, match="Illegal"):
        train(teacher, data, 1, 731)


def test_rosters():
    models, matches = roster(True)
    assert models == ("finetune", "scratch", "m35")
    assert len(matches) == 6
    assert ("finetune", "scratch") in matches
    for arm in models[:2]:
        for opponent in ("fixed", "m35"):
            assert (arm, opponent) in matches
    assert roster(False)[0] == ("v6", "v5", "m35")
