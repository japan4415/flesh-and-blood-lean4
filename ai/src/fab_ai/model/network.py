"""EntityTransformer + Multi-Pointer Action Head + Public/Asymmetric Value & Auxiliary Heads."""

from __future__ import annotations

from dataclasses import asdict, dataclass
from typing import Any

import numpy as np
import torch
import torch.nn.functional as F
from torch import nn

from fab_ai.cards.catalog import CARD_FEAT_DIM
from fab_ai.encoding.state import (
    ACTION_KIND_VOCAB,
    ACTION_PARAM_DIM,
    ENTITY_STATE_DIM,
    GLOBAL_DIM,
)


@dataclass(slots=True)
class ModelConfig:
    """Hyperparameters for `FabPolicyValueNet`."""

    vocab_size: int
    d_model: int = 128
    n_heads: int = 4
    n_layers: int = 3
    d_ff: int = 384
    card_emb_dim: int = 48
    action_kind_emb_dim: int = 32
    oracle_dim: int = 0
    dropout: float = 0.0
    global_dim: int = GLOBAL_DIM
    action_param_dim: int = ACTION_PARAM_DIM

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> ModelConfig:
        # Backward compatibility with legacy M2 checkpoints (global_dim=64, action_param_dim=12)
        merged = dict(d)
        merged.setdefault("global_dim", 64)
        merged.setdefault("action_param_dim", 12)
        return cls(**merged)


class FabPolicyValueNet(nn.Module):
    """Searchless Entity Transformer with Multi-Pointer Action Head and Value/Aux Heads."""

    def __init__(self, config: ModelConfig, card_feature_matrix: np.ndarray) -> None:
        super().__init__()
        self.config = config
        self.register_buffer(
            "card_feature_matrix",
            torch.as_tensor(card_feature_matrix, dtype=torch.float32),
        )

        d = config.d_model
        # Entity embedder: CardId Emb + static card feats + live entity state feats
        self.card_emb = nn.Embedding(config.vocab_size, config.card_emb_dim, padding_idx=0)
        self.entity_in = nn.Sequential(
            nn.Linear(config.card_emb_dim + CARD_FEAT_DIM + ENTITY_STATE_DIM, d),
            nn.LayerNorm(d),
            nn.GELU(),
            nn.Linear(d, d),
            nn.LayerNorm(d),
        )

        # Global context embedder -> prepended as [GLOBAL] token
        self.global_in = nn.Sequential(
            nn.Linear(config.global_dim, d),
            nn.LayerNorm(d),
            nn.GELU(),
            nn.Linear(d, d),
            nn.LayerNorm(d),
        )

        # Pre-LN Transformer Encoder over {[GLOBAL], entity_1, ..., entity_N}
        enc_layer = nn.TransformerEncoderLayer(
            d_model=d,
            nhead=config.n_heads,
            dim_feedforward=config.d_ff,
            dropout=config.dropout,
            activation="gelu",
            batch_first=True,
            norm_first=True,
        )
        self.encoder = nn.TransformerEncoder(
            enc_layer, num_layers=config.n_layers, enable_nested_tensor=False
        )
        self.final_norm = nn.LayerNorm(d)

        # Learnable NO_OBJ vector at index 0 for actions without an object target
        self.no_obj_emb = nn.Parameter(torch.zeros(1, 1, d))
        nn.init.normal_(self.no_obj_emb, std=0.02)

        # Multi-Pointer Action Head (up to 3 referenced entity slots + kind + params + global)
        self.action_kind_emb = nn.Embedding(len(ACTION_KIND_VOCAB), config.action_kind_emb_dim)
        self.action_scorer = nn.Sequential(
            nn.Linear(config.action_kind_emb_dim + 3 * d + config.action_param_dim + d, d),
            nn.LayerNorm(d),
            nn.GELU(),
            nn.Linear(d, d // 2),
            nn.GELU(),
            nn.Linear(d // 2, 1),
        )

        # Public observation value head V_pub(o) in [-1, 1]
        self.pub_value_head = nn.Sequential(
            nn.Linear(d, d // 2),
            nn.GELU(),
            nn.Linear(d // 2, 1),
            nn.Tanh(),
        )

        # Optional Asymmetric Oracle Critic V_oracle(o, oracle) in [-1, 1]
        if config.oracle_dim > 0:
            self.oracle_value_head: nn.Module | None = nn.Sequential(
                nn.Linear(d + config.oracle_dim, d),
                nn.GELU(),
                nn.Linear(d, 1),
                nn.Tanh(),
            )
        else:
            self.oracle_value_head = None

        # Auxiliary heads (final_life_diff / 20.0, remaining_turns / 20.0)
        self.aux_head = nn.Sequential(
            nn.Linear(d, d // 2),
            nn.GELU(),
            nn.Linear(d // 2, 2),
        )

    def forward(
        self,
        global_vec: torch.Tensor,  # [B, GLOBAL_DIM]
        entity_card_ids: torch.Tensor,  # [B, E] long
        entity_state_feats: torch.Tensor,  # [B, E, ENTITY_STATE_DIM]
        entity_mask: torch.Tensor,  # [B, E] bool (True = valid)
        action_kinds: torch.Tensor,  # [B, A] long
        action_obj_slots: torch.Tensor,  # [B, A, 3] long (0 = NO_OBJ, 1..E = entity)
        action_params: torch.Tensor,  # [B, A, ACTION_PARAM_DIM]
        action_mask: torch.Tensor,  # [B, A] bool (True = valid)
        oracle_vec: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        """Returns `(masked_logits [B, A], value [B], pub_value [B], aux_pred [B, 2])`."""
        if global_vec.shape[-1] != self.config.global_dim:
            global_vec = global_vec[..., : self.config.global_dim]
        if action_params.shape[-1] != self.config.action_param_dim:
            action_params = action_params[..., : self.config.action_param_dim]

        bsz = entity_card_ids.shape[0]
        num_act = action_kinds.shape[1]

        card_emb = self.card_emb(entity_card_ids)
        card_static = F.embedding(entity_card_ids, self.card_feature_matrix)
        ent_in = torch.cat([card_emb, card_static, entity_state_feats], dim=-1)
        ent_tokens = self.entity_in(ent_in)  # [B, E, D]

        cls_token = self.global_in(global_vec).unsqueeze(1)  # [B, 1, D]
        seq = torch.cat([cls_token, ent_tokens], dim=1)  # [B, 1+E, D]

        # key_padding_mask expects True for IGNORED positions
        cls_valid = torch.ones((bsz, 1), dtype=torch.bool, device=entity_mask.device)
        pad_mask = ~torch.cat([cls_valid, entity_mask], dim=1)  # [B, 1+E]
        encoded = self.final_norm(self.encoder(seq, src_key_padding_mask=pad_mask))

        h_global = encoded[:, 0, :]  # [B, D]
        h_entities = encoded[:, 1:, :]  # [B, E, D]

        # Prepend NO_OBJ at index 0 -> [B, 1+E, D]
        no_obj = self.no_obj_emb.expand(bsz, 1, -1)
        ent_table = torch.cat([no_obj, h_entities], dim=1)  # [B, 1+E, D]
        d = ent_table.shape[-1]

        # Gather 3 pointer slots per action: [B, A, 3] -> [B, A, 3*D]
        flat_slots = action_obj_slots.reshape(bsz, num_act * 3).unsqueeze(-1).expand(-1, -1, d)
        gathered = torch.gather(ent_table, dim=1, index=flat_slots).reshape(bsz, num_act, 3 * d)

        kind_e = self.action_kind_emb(action_kinds)  # [B, A, K]
        g_exp = h_global.unsqueeze(1).expand(-1, num_act, -1)  # [B, A, D]
        act_in = torch.cat([kind_e, gathered, action_params, g_exp], dim=-1)
        logits = self.action_scorer(act_in).squeeze(-1)  # [B, A]
        masked_logits = logits.masked_fill(~action_mask, -1e9)

        pub_value = self.pub_value_head(h_global).squeeze(-1)
        if self.oracle_value_head is not None and oracle_vec is not None:
            value = self.oracle_value_head(torch.cat([h_global, oracle_vec], dim=-1)).squeeze(-1)
        else:
            value = pub_value

        aux_pred = self.aux_head(h_global)
        return masked_logits, value, pub_value, aux_pred
