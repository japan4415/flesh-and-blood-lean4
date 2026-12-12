"""NeuralAgent wrapper for fast inference and checkpoint loading."""

from __future__ import annotations

from pathlib import Path

import torch

from fab_ai.cards.catalog import CardCatalog
from fab_ai.encoding.history import HistoryTracker
from fab_ai.encoding.state import EncodedObservation, StateEncoder
from fab_ai.env.backend import StepResult
from fab_ai.model.network import FabPolicyValueNet, ModelConfig


def select_device(prefer: str = "auto") -> torch.device:
    if prefer != "auto":
        return torch.device(prefer)
    if torch.cuda.is_available():
        return torch.device("cuda")
    if torch.backends.mps.is_available():
        return torch.device("mps")
    return torch.device("cpu")


class NeuralAgent:
    """Wraps `FabPolicyValueNet` + `StateEncoder` as an `Agent`."""

    def __init__(
        self,
        model: FabPolicyValueNet,
        encoder: StateEncoder,
        *,
        device: torch.device | str = "cpu",
        greedy: bool = True,
        temperature: float = 1.0,
    ) -> None:
        self.device = torch.device(device)
        self.model = model.to(self.device)
        self.model.eval()
        self.encoder = encoder
        self.greedy = greedy
        self.temperature = temperature

    @classmethod
    def from_checkpoint(
        cls,
        path: str | Path,
        *,
        catalog: CardCatalog,
        device: str = "cpu",
        greedy: bool = True,
        starting_life: float = 19.0,
    ) -> NeuralAgent:
        ckpt = torch.load(Path(path), map_location="cpu", weights_only=False)
        cfg = ModelConfig.from_dict(ckpt["model_config"])
        model = FabPolicyValueNet(cfg, catalog.feature_matrix)
        model.load_state_dict(ckpt["model_state_dict"])
        encoder = StateEncoder(catalog, starting_life=starting_life)
        return cls(model, encoder, device=device, greedy=greedy)

    @torch.inference_mode()
    def _predict(self, obs: EncodedObservation) -> tuple[torch.Tensor, torch.Tensor]:
        g = torch.from_numpy(obs.global_vec).unsqueeze(0).to(self.device)
        cids = torch.from_numpy(obs.entity_card_ids).long().unsqueeze(0).to(self.device)
        ef = torch.from_numpy(obs.entity_state_feats).unsqueeze(0).to(self.device)
        em = torch.from_numpy(obs.entity_mask).unsqueeze(0).to(self.device)
        ak = torch.from_numpy(obs.action_kinds).long().unsqueeze(0).to(self.device)
        aos = torch.from_numpy(obs.action_obj_slots).long().unsqueeze(0).to(self.device)
        ap = torch.from_numpy(obs.action_params).unsqueeze(0).to(self.device)
        am = torch.from_numpy(obs.action_mask).unsqueeze(0).to(self.device)

        logits, _, pub_v, _ = self.model(g, cids, ef, em, ak, aos, ap, am)
        return logits, pub_v

    @torch.inference_mode()
    def review(self, state: StepResult) -> dict:
        """Actor perspective. Return policy probabilities, not action values."""
        logits, value = self._predict(self.encoder.encode(state))
        policy = logits[0, : state.num_actions].softmax(dim=-1)
        if (
            len(policy) != state.num_actions
            or not torch.isfinite(policy).all()
            or not torch.isfinite(value).all()
        ):
            raise ValueError("Invalid review output")
        return {"value": value.item(), "policy": policy.tolist()}

    @torch.inference_mode()
    def act_encoded(self, obs: EncodedObservation) -> tuple[int, float, float]:
        """Returns `(action_idx, log_prob, pub_value)`."""
        logits, pub_v = self._predict(obs)
        if self.greedy:
            idx = int(torch.argmax(logits[0]).item())
            log_prob = float(torch.log_softmax(logits[0], dim=-1)[idx].item())
        else:
            scaled = logits[0] / max(self.temperature, 1e-4)
            dist = torch.distributions.Categorical(logits=scaled)
            act_t = dist.sample()
            idx = int(act_t.item())
            log_prob = float(dist.log_prob(act_t).item())
        return idx, log_prob, float(pub_v[0].item())

    def select_action(self, res: StepResult, history: HistoryTracker | None = None) -> int:
        if res.num_actions <= 1:
            return 0
        obs = self.encoder.encode(res, history)
        idx, _, _ = self.act_encoded(obs)
        return idx
