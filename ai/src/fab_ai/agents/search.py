"""M3 Tactical Lookahead: I10-Safe Determinized PUCT Search (ISMCTS) backed by Lean 4 O(1) cloning."""

from __future__ import annotations

import contextlib
import math
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import numpy as np
import torch

from fab_ai.cards.catalog import CardCatalog
from fab_ai.encoding.history import HistoryTracker
from fab_ai.encoding.state import StateEncoder
from fab_ai.env.backend import StepResult, SubprocessFabBackend
from fab_ai.model.network import FabPolicyValueNet, ModelConfig

# Tactical action kinds that benefit from lookahead search
TACTICAL_KINDS = frozenset(
    {
        "play_card",
        "activate_ability",
        "attack_weapon",
        "defend_card",
        "defend_done",
        "arsenal_put",
        "arsenal_skip",
        "pitch_card",
        "pass",
    }
)


@dataclass(slots=True)
class SearchConfig:
    """Hyperparameters for M3 Hybrid Tactical Verifier + Determinized PUCT Lookahead."""

    mode: str = "tactical"  # "tactical" (fast verified policy + lethal/dominate PUCT) | "full"
    num_determinizations: int = 2
    sims_per_det: int = 10
    c_puct: float = 1.45
    root_uniform_mix: float = 0.22
    max_depth: int = 12
    skip_confident_prior: float = 0.992
    rollback_value_penalty: float = -0.98
    noop_defend_penalty: float = -0.25
    scratch_slot_base: int = 100


@dataclass(slots=True)
class SearchActionStats:
    """Per-root-action search telemetry for UI inspection & diagnostics."""

    action_idx: int
    visits: int
    q_value: float  # in [-1, 1] from root actor's perspective
    win_prob: float  # (q_value + 1) / 2 in [0, 1]
    prior: float
    visit_share: float


@dataclass(slots=True)
class SearchResult:
    """Full result of one M3 Determinized PUCT search call."""

    best_action: int
    root_value: float  # weighted Q in [-1, 1] from root actor perspective
    total_sims: int
    determinizations: int
    skipped_search: bool
    actions: list[SearchActionStats] = field(default_factory=list)


@dataclass(slots=True)
class _MCTSNode:
    """One node inside a single determinized PUCT tree."""

    slot: int
    res: StepResult
    history: HistoryTracker
    actor: int
    prior: np.ndarray  # [num_actions] float32
    visits: np.ndarray  # [num_actions] int32
    value_sum: np.ndarray  # [num_actions] float64 (always from this node's actor perspective)
    children: dict[int, _MCTSNode] = field(default_factory=dict)
    terminal_children: dict[int, float] = field(default_factory=dict)  # action -> value for node.actor


class DeterminizedMCTSAgent:
    """M3 Tactical Lookahead Agent combining `FabPolicyValueNet` with I10-safe Lean determinization.

    Uses `SubprocessFabBackend.determinize_slot` to sample opponent hidden cards (`opp_hand` + `opp_deck`)
    and unknown upper `self_deck` cards (preserving the known self Pitch Stack bottom), then runs
    O(1)-cloned PUCT rollouts evaluated by `PublicValueHead` + exact terminal/rollback signals.
    """

    def __init__(
        self,
        model: FabPolicyValueNet,
        encoder: StateEncoder,
        *,
        device: torch.device | str = "cpu",
        config: SearchConfig | None = None,
    ) -> None:
        self.device = torch.device(device)
        self.model = model.to(self.device)
        self.model.eval()
        self.encoder = encoder
        self.cfg = config or SearchConfig()
        self._search_counter = 0

    @classmethod
    def from_checkpoint(
        cls,
        path: str | Path,
        *,
        catalog: CardCatalog,
        device: str = "cpu",
        starting_life: float = 20.0,
        config: SearchConfig | None = None,
    ) -> DeterminizedMCTSAgent:
        ckpt = torch.load(Path(path), map_location="cpu", weights_only=False)
        mcfg = ModelConfig.from_dict(ckpt["model_config"])
        model = FabPolicyValueNet(mcfg, catalog.feature_matrix)
        model.load_state_dict(ckpt["model_state_dict"])
        encoder = StateEncoder(catalog, starting_life=starting_life)
        return cls(model, encoder, device=device, config=config)

    @torch.inference_mode()
    def _eval_net(
        self, res: StepResult, history: HistoryTracker
    ) -> tuple[np.ndarray, float]:
        """Return `(prior_probs [num_actions], pub_value in [-1, 1])` for `res.active_actor`."""
        obs = self.encoder.encode(res, history)
        g = torch.from_numpy(obs.global_vec).unsqueeze(0).to(self.device)
        cids = torch.from_numpy(obs.entity_card_ids).long().unsqueeze(0).to(self.device)
        ef = torch.from_numpy(obs.entity_state_feats).unsqueeze(0).to(self.device)
        em = torch.from_numpy(obs.entity_mask).unsqueeze(0).to(self.device)
        ak = torch.from_numpy(obs.action_kinds).long().unsqueeze(0).to(self.device)
        aos = torch.from_numpy(obs.action_obj_slots).long().unsqueeze(0).to(self.device)
        ap = torch.from_numpy(obs.action_params).unsqueeze(0).to(self.device)
        am = torch.from_numpy(obs.action_mask).unsqueeze(0).to(self.device)

        logits, _, pub_v, _ = self.model(g, cids, ef, em, ak, aos, ap, am)
        probs = torch.softmax(logits[0, : res.num_actions], dim=-1).cpu().numpy().astype(np.float32)

        # Suppress provable no-ops (unpayable plays, 0-def inert equipment, overblocks) inside search tree
        # using StateEncoder's exact action_params flags: p[12]=is_payable, p[19]=is_zero_def_noop, p[20]=is_overblock
        ap_np = obs.action_params[: res.num_actions]
        good = np.ones(res.num_actions, dtype=np.bool_)
        for i, act in enumerate(res.legal_actions):
            k = act.get("kind")
            is_unpayable = (
                k in ("play_card", "attack_weapon", "activate_ability") and ap_np[i, 12] < 0.5
            )
            is_dead_defend = k == "defend_card" and (ap_np[i, 19] > 0.5 or ap_np[i, 20] > 0.5)
            if is_unpayable or is_dead_defend:
                good[i] = False
        if good.any() and not good.all():
            masked = np.where(good, probs, 0.0)
            s = float(masked.sum())
            probs = (masked / s) if s > 1e-8 else (good.astype(np.float32) / float(good.sum()))

        return probs, float(pub_v[0].item())

    def _is_tactical_frame(self, res: StepResult) -> bool:
        if res.num_actions <= 1:
            return False
        kinds = {str(a.get("kind", "")) for a in res.legal_actions}
        return bool(kinds & TACTICAL_KINDS)

    def _prior_only_result(
        self, res: StepResult, prior: np.ndarray, pub_v: float
    ) -> SearchResult:
        best = int(np.argmax(prior))
        actions = [
            SearchActionStats(
                action_idx=i,
                visits=0,
                q_value=pub_v,
                win_prob=0.5 * (pub_v + 1.0),
                prior=float(prior[i]),
                visit_share=float(prior[i]),
            )
            for i in range(res.num_actions)
        ]
        return SearchResult(
            best_action=best,
            root_value=pub_v,
            total_sims=0,
            determinizations=0,
            skipped_search=True,
            actions=actions,
        )

    def _needs_deep_lookahead(self, res: StepResult, filtered_prior: np.ndarray) -> bool:
        """Return True when exact multi-ply tactical verification is critical (lethal/Dominate/endgame)."""
        if self.cfg.mode == "full":
            return True
        # Skip deep search when <= 1 non-pruned move remains (e.g., all plays unpayable -> only pass)
        if int((filtered_prior > 1e-6).sum()) <= 1:
            return False
        kinds = {str(a.get("kind", "")) for a in res.legal_actions}
        # Never burn multi-second PUCT on pitch/arsenal housekeeping prompts
        if kinds <= {"pitch_card", "cancel_play"} or kinds <= {"arsenal_put", "arsenal_skip"}:
            return False
        view = res.view or {}
        combat = view.get("combat")
        self_life = int(view.get("self_life", 20))
        opp_life = int(view.get("opp_life", 20))
        if isinstance(combat, dict) and combat.get("step") in ("defend", "reaction"):
            atk_p = int(combat.get("attack_power") or 0)
            tot_d = int(combat.get("total_defense") or 0)
            leaking = max(0, atk_p - tot_d)
            # Always run exact PUCT lookahead on lethal threats or Dominate attacks!
            if leaking >= self_life or bool(combat.get("dominate", False)):
                return True
        # Endgame lethal check only when actively choosing an attack/defend in kill range
        return bool(self_life <= 4 or opp_life <= 5)

    def _verify_policy_no_rollback(
        self,
        backend: SubprocessFabBackend,
        live_slot: int,
        res: StepResult,
        prior: np.ndarray,
        pub_v: float,
    ) -> SearchResult:
        """Fast 1-ply Lean verification: pick highest filtered-prior move that does NOT roll back."""
        order = sorted(range(res.num_actions), key=lambda i: (-float(prior[i]), i))
        chosen = order[0]
        probe_slot = self.cfg.scratch_slot_base
        probed = 0
        rolled_set: set[int] = set()
        try:
            for cand in order[:4]:
                k = str(res.legal_actions[cand].get("kind", ""))
                if k not in ("play_card", "attack_weapon", "activate_ability"):
                    chosen = cand
                    break
                backend.clone_slot(live_slot, probe_slot)
                probe = backend.step(probe_slot, cand, include_view=False, include_oracle=False)
                probed += 1
                if not probe.rolled_back:
                    chosen = cand
                    break
                rolled_set.add(cand)
        finally:
            if probed > 0:
                with contextlib.suppress(RuntimeError, OSError):
                    backend.drop_slot(probe_slot)

        # Zero out verified-rolling-back actions in returned distribution
        clean_p = prior.copy()
        for r_idx in rolled_set:
            clean_p[r_idx] = 0.0
        s = float(clean_p.sum())
        if s > 1e-8:
            clean_p = clean_p / s
        actions = [
            SearchActionStats(
                action_idx=i,
                visits=1 if i == chosen else 0,
                q_value=self.cfg.rollback_value_penalty if i in rolled_set else pub_v,
                win_prob=0.0 if i in rolled_set else 0.5 * (pub_v + 1.0),
                prior=float(prior[i]),
                visit_share=float(clean_p[i]),
            )
            for i in range(res.num_actions)
        ]
        return SearchResult(
            best_action=chosen,
            root_value=pub_v,
            total_sims=probed,
            determinizations=0,
            skipped_search=False,
            actions=actions,
        )

    def search(
        self,
        backend: SubprocessFabBackend,
        live_slot: int,
        res: StepResult,
        history: HistoryTracker,
        *,
        seed: int | None = None,
    ) -> SearchResult:
        """Run M3 Hybrid Tactical Verifier + I10-safe Determinized PUCT search from `live_slot`."""
        num_act = res.num_actions
        if num_act <= 1:
            return SearchResult(
                best_action=0,
                root_value=0.0,
                total_sims=0,
                determinizations=0,
                skipped_search=True,
                actions=[
                    SearchActionStats(
                        action_idx=0, visits=1, q_value=0.0, win_prob=0.5, prior=1.0, visit_share=1.0
                    )
                ],
            )

        root_prior, root_pub_v = self._eval_net(res, history)
        if not self._is_tactical_frame(res):
            return self._prior_only_result(res, root_prior, root_pub_v)

        # In tactical mode (default), use fast O(1) No-Op pruning + 1-step Lean rollback verification
        # on normal turns, and trigger deep Determinized PUCT on lethal/Dominate/endgame positions.
        if not self._needs_deep_lookahead(res, root_prior):
            return self._verify_policy_no_rollback(backend, live_slot, res, root_prior, root_pub_v)

        view = res.view or {}
        combat = view.get("combat")
        in_combat_defend = isinstance(combat, dict) and combat.get("step") in ("defend", "reaction")
        if (
            self.cfg.mode == "full"
            and float(np.max(root_prior)) >= self.cfg.skip_confident_prior
            and not in_combat_defend
        ):
            return self._prior_only_result(res, root_prior, root_pub_v)

        root_actor = res.active_actor if res.active_actor is not None else 0
        keep_bottom = len(history.self_pitch_stack(root_actor))
        self._search_counter += 1
        base_seed = seed if seed is not None else (self._search_counter * 2654435761 + res.decisions * 31)

        total_visits = np.zeros(num_act, dtype=np.int64)
        total_value = np.zeros(num_act, dtype=np.float64)
        proven_loss = np.zeros(num_act, dtype=np.bool_)
        proven_win = np.zeros(num_act, dtype=np.bool_)
        total_sims_run = 0
        allocated_slots: list[int] = []

        try:
            for d_idx in range(self.cfg.num_determinizations):
                next_slot = self.cfg.scratch_slot_base
                det_slot = next_slot
                next_slot += 1
                allocated_slots.append(det_slot)

                det_seed = (base_seed + d_idx * 1000003) & 0xFFFFFFFFFFFFFFFF
                backend.determinize_slot(
                    live_slot,
                    det_slot,
                    root_actor,
                    det_seed,
                    self_keep_bottom=keep_bottom,
                    include_view=False,
                )

                # Mix slight uniform exploration over non-masked root actions so low-prior
                # tactical moves (e.g., Bravo activation or Dominate lethal blocks) are always checked.
                active_mask = root_prior > 1e-6
                if active_mask.any():
                    unif = active_mask.astype(np.float32) / float(active_mask.sum())
                    mix = self.cfg.root_uniform_mix
                    mixed_root_prior = (1.0 - mix) * root_prior + mix * unif
                else:
                    mixed_root_prior = root_prior.copy()

                root_node = _MCTSNode(
                    slot=det_slot,
                    res=res,
                    history=history.clone(),
                    actor=root_actor,
                    prior=mixed_root_prior,
                    visits=np.zeros(num_act, dtype=np.int32),
                    value_sum=np.zeros(num_act, dtype=np.float64),
                )

                for _ in range(self.cfg.sims_per_det):
                    path: list[tuple[_MCTSNode, int]] = []
                    node = root_node
                    depth = 0
                    leaf_val_for_leaf_actor = 0.0
                    leaf_actor = node.actor

                    while depth < self.cfg.max_depth:
                        # PUCT selection over active (non-pruned) actions
                        n_tot = int(node.visits.sum())
                        sqrt_n = math.sqrt(max(1, n_tot))
                        q_vals = np.where(
                            node.visits > 0,
                            node.value_sum / np.maximum(node.visits, 1),
                            0.0,
                        )
                        u_vals = self.cfg.c_puct * node.prior * (sqrt_n / (1.0 + node.visits))
                        scores = q_vals + u_vals
                        # Never pick a pruned (zero-prior) no-op action when productive actions exist
                        if (node.prior > 0.0).any():
                            scores = np.where(node.prior > 0.0, scores, -1e9)
                        act = int(np.argmax(scores))
                        path.append((node, act))

                        # Already-evaluated terminal/rollback edge?
                        if act in node.terminal_children:
                            leaf_val_for_leaf_actor = node.terminal_children[act]
                            leaf_actor = node.actor
                            break

                        # Already-expanded child node?
                        if act in node.children:
                            node = node.children[act]
                            depth += 1
                            continue

                        # Expand this child via Lean O(1) clone + step
                        child_slot = next_slot
                        next_slot += 1
                        allocated_slots.append(child_slot)
                        backend.clone_slot(node.slot, child_slot)

                        pre_combat = (node.res.view or {}).get("combat")
                        pre_tot_d = (
                            int(pre_combat.get("total_defense") or 0)
                            if isinstance(pre_combat, dict)
                            else 0
                        )
                        chosen_kind = str(node.res.legal_actions[act].get("kind", ""))

                        child_res = backend.step(child_slot, act, include_view=True, include_oracle=False)

                        # 1. Hard penalty for Lean-verified unpayable rollback
                        if child_res.rolled_back:
                            leaf_val_for_leaf_actor = self.cfg.rollback_value_penalty
                            leaf_actor = node.actor
                            node.terminal_children[act] = leaf_val_for_leaf_actor
                            break

                        # 2. Exact terminal win/loss/draw outcome
                        if child_res.done:
                            if child_res.truncated:
                                val = 0.0
                            elif child_res.winner == node.actor:
                                val = 1.0
                            elif child_res.winner == (1 - node.actor):
                                val = -1.0
                            else:
                                val = 0.0
                            leaf_val_for_leaf_actor = val
                            leaf_actor = node.actor
                            node.terminal_children[act] = val
                            break

                        # 3. Update cloned HistoryTracker & evaluate neural leaf
                        child_hist = node.history.clone()
                        cview = child_res.view or {}
                        czones = cview.get("zones") or {}
                        cactor = child_res.active_actor if child_res.active_actor is not None else 0
                        dc_s = int((czones.get("self_deck") or {}).get("count", 0))
                        dc_o = int((czones.get("opp_deck") or {}).get("count", 0))
                        dc_pair = (dc_s, dc_o) if cactor == 0 else (dc_o, dc_s)
                        child_hist.update(child_res.events, deck_counts=dc_pair)

                        child_prior, child_val = self._eval_net(child_res, child_hist)

                        # Discourage zero-defense no-op defend loops
                        noop_pen = 0.0
                        if chosen_kind == "defend_card":
                            post_c = cview.get("combat")
                            if (
                                isinstance(post_c, dict)
                                and post_c.get("step") == "defend"
                                and int(post_c.get("total_defense") or 0) <= pre_tot_d
                                and not child_res.events
                            ):
                                noop_pen = self.cfg.noop_defend_penalty

                        child_node = _MCTSNode(
                            slot=child_slot,
                            res=child_res,
                            history=child_hist,
                            actor=cactor,
                            prior=child_prior,
                            visits=np.zeros(child_res.num_actions, dtype=np.int32),
                            value_sum=np.zeros(child_res.num_actions, dtype=np.float64),
                        )
                        node.children[act] = child_node

                        if noop_pen != 0.0:
                            # Convert child_val to parent's perspective and apply no-op offset
                            v_parent = child_val if cactor == node.actor else -child_val
                            leaf_val_for_leaf_actor = max(-1.0, v_parent + noop_pen)
                            leaf_actor = node.actor
                        else:
                            leaf_val_for_leaf_actor = child_val
                            leaf_actor = cactor
                        break
                    else:
                        # Max depth reached: evaluate current node
                        _, leaf_val_for_leaf_actor = self._eval_net(node.res, node.history)
                        leaf_actor = node.actor

                    # Backpropagate signed value along the path
                    for p_node, p_act in reversed(path):
                        v_for_p = (
                            leaf_val_for_leaf_actor
                            if p_node.actor == leaf_actor
                            else -leaf_val_for_leaf_actor
                        )
                        p_node.visits[p_act] += 1
                        p_node.value_sum[p_act] += v_for_p
                    total_sims_run += 1

                total_visits += root_node.visits.astype(np.int64)
                total_value += root_node.value_sum
                for a_idx in range(num_act):
                    if a_idx in root_node.terminal_children:
                        tv = root_node.terminal_children[a_idx]
                        if tv <= -0.95:
                            proven_loss[a_idx] = True
                        elif tv >= 0.99:
                            proven_win[a_idx] = True
                    elif a_idx in root_node.children:
                        # If a root action's ONLY non-pruned continuation is a proven loss (e.g.
                        # blocking 3 vs 8 Dominate at 5 HP -> sole non-pruned move defend_done dies),
                        # mark this root action as a proven loss!
                        ch = root_node.children[a_idx]
                        active_ch = [j for j in range(ch.res.num_actions) if ch.prior[j] > 0.0]
                        if (
                            ch.actor == root_actor
                            and active_ch
                            and all(
                                (j in ch.terminal_children and ch.terminal_children[j] <= -0.95)
                                for j in active_ch
                            )
                        ):
                            proven_loss[a_idx] = True

                # Drop this determinization's scratch slots immediately to keep HashMap small
                for sl in allocated_slots:
                    backend.drop_slot(sl)
                allocated_slots.clear()
        finally:
            for sl in allocated_slots:
                with contextlib.suppress(RuntimeError, OSError):
                    backend.drop_slot(sl)

        # Aggregate across all determinizations
        sum_v = int(total_visits.sum())
        q_arr = np.where(
            total_visits > 0,
            total_value / np.maximum(total_visits, 1),
            root_pub_v,
        )
        # Hybrid tactical / AlphaZero root selection:
        # 1) Immediate proven win always wins
        # 2) Proven lethal loss / rollback is avoided whenever any surviving move exists
        # 3) In tactical mode, stay faithful to the strong filtered neural prior among safe moves
        #    (so noisy value heads cannot cause random turn-passing), while full mode uses PUCT visits.
        has_surviving = bool((~proven_loss & (total_visits > 0)).any())

        if self.cfg.mode == "tactical":
            def _root_score_tactical(i: int) -> tuple[int, int, float, int]:
                win_flag = 1 if proven_win[i] else 0
                safe_flag = 0 if (has_surviving and proven_loss[i]) else 1
                return (win_flag, safe_flag, float(root_prior[i]), int(total_visits[i]))

            best_action = max(range(num_act), key=_root_score_tactical)
        else:
            def _root_score_full(i: int) -> tuple[int, int, int, float, float]:
                win_flag = 1 if proven_win[i] else 0
                safe_flag = 0 if (has_surviving and proven_loss[i]) else 1
                return (win_flag, safe_flag, int(total_visits[i]), float(q_arr[i]), float(root_prior[i]))

            best_action = max(range(num_act), key=_root_score_full)
        root_q = (
            float(total_value.sum() / sum_v)
            if sum_v > 0
            else root_pub_v
        )
        action_stats = [
            SearchActionStats(
                action_idx=i,
                visits=int(total_visits[i]),
                q_value=float(q_arr[i]),
                win_prob=float(0.5 * (q_arr[i] + 1.0)),
                prior=float(root_prior[i]),
                visit_share=float(total_visits[i] / max(sum_v, 1)),
            )
            for i in range(num_act)
        ]
        return SearchResult(
            best_action=best_action,
            root_value=root_q,
            total_sims=total_sims_run,
            determinizations=self.cfg.num_determinizations,
            skipped_search=False,
            actions=action_stats,
        )

    def select_action_with_backend(
        self,
        backend: SubprocessFabBackend,
        slot: int,
        res: StepResult,
        history: HistoryTracker,
        *,
        seed: int | None = None,
    ) -> int:
        return self.search(backend, slot, res, history, seed=seed).best_action

    def select_action(
        self, res: StepResult, history: HistoryTracker | None = None
    ) -> int:
        """Fallback 1-ply interface when no live backend handle is passed."""
        if res.num_actions <= 1:
            return 0
        prior, _ = self._eval_net(res, history or HistoryTracker(self.encoder.catalog))
        return int(np.argmax(prior))

    def to_info_dict(self) -> dict[str, Any]:
        return {
            "num_determinizations": self.cfg.num_determinizations,
            "sims_per_det": self.cfg.sims_per_det,
            "total_sims": self.cfg.num_determinizations * self.cfg.sims_per_det,
            "c_puct": self.cfg.c_puct,
            "max_depth": self.cfg.max_depth,
        }
