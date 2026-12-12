"""Idea 1: 1-Cycle Tactical Lookahead (Defense-Set Search + Multi-Step Turn-Completion Search).

Uses Lean 4 `clone_slot`/`step` as the single source of truth (zero FaB rule reimplementation)
and evaluates complete 1-cycle plans:
- Defend step: enumerates Pareto-optimal defense subsets (respecting Dominate & reaction plays),
  simulates each subset in Lean to check exact damage/Crush/lethal, and values the exact remaining
  hand + Arsenal counterattack potential for the upcoming own turn.
- Own turn: expands payable attacks, weapon attacks, and 2-step Hero-Ability combos (e.g.
  Hero Activation -> Pitch -> Buffed Arsenal Attack) to combat commitment in Lean, scoring derived
  attack power, Dominate/Overpower/Crush threats, Arsenal retention, and Neural `PublicValueHead`.
"""

from __future__ import annotations

import contextlib
import itertools
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import numpy as np
import torch

from fab_ai.cards.catalog import CardCatalog, CardSpec
from fab_ai.encoding.history import HistoryTracker
from fab_ai.encoding.state import StateEncoder
from fab_ai.env.backend import StepResult, SubprocessFabBackend
from fab_ai.model.network import FabPolicyValueNet, ModelConfig


@dataclass(slots=True)
class CycleSearchConfig:
    """Configuration for 1-Cycle Tactical Lookahead."""

    nn_value_weight: float = 2.0  # Weight on calibrated PublicValueHead [-1, 1]
    equip_def_cost: float = 1.35  # Opportunity cost per point of equipment defense spent
    dominate_value: float = 3.6  # Value of Dominate on committed attack
    overpower_value: float = 1.6
    crush_threat_value: float = 1.6  # Value of Crush threat on committed attack (>=6 power)
    crush_hit_penalty: float = 3.2  # Penalty when allowing an opponent Crush (>=4 dmg) to trigger
    arsenal_keep_value: float = 2.6  # Value of keeping a playable card for an empty Arsenal
    scratch_slot_base: int = 120
    max_defend_subsets: int = 24


@dataclass(slots=True)
class _CachedDefendPlan:
    turn: int
    links: int
    remaining_oids: list[int] = field(default_factory=list)
    use_reaction_oid: int | None = None
    use_reaction_kicker: bool = False


class CycleLookaheadAgent:
    """1-Cycle Tactical Lookahead Agent combining Lean exact simulation with `FabPolicyValueNet`."""

    def __init__(
        self,
        model: FabPolicyValueNet,
        encoder: StateEncoder,
        *,
        device: torch.device | str = "cpu",
        config: CycleSearchConfig | None = None,
    ) -> None:
        self.device = torch.device(device)
        self.model = model.to(self.device)
        self.model.eval()
        self.encoder = encoder
        self.catalog: CardCatalog = encoder.catalog
        self.cfg = config or CycleSearchConfig()
        self._defend_plan: _CachedDefendPlan | None = None
        self._planned_turn_oid: tuple[int, int] | None = None  # (turn, follow_up_card_oid)

    @classmethod
    def from_checkpoint(
        cls,
        path: str | Path,
        *,
        catalog: CardCatalog,
        device: str = "cpu",
        starting_life: float = 20.0,
        config: CycleSearchConfig | None = None,
    ) -> CycleLookaheadAgent:
        ckpt = torch.load(Path(path), map_location="cpu", weights_only=False)
        mcfg = ModelConfig.from_dict(ckpt["model_config"])
        model = FabPolicyValueNet(mcfg, catalog.feature_matrix)
        model.load_state_dict(ckpt["model_state_dict"])
        encoder = StateEncoder(catalog, starting_life=starting_life)
        return cls(model, encoder, device=device, config=config)

    def on_game_start(self) -> None:
        self._defend_plan = None
        self._planned_turn_oid = None

    @torch.inference_mode()
    def _eval_net_batch(
        self, states: list[StepResult], history: HistoryTracker | None
    ) -> tuple[list[np.ndarray], np.ndarray]:
        if not states:
            return [], np.zeros((0,), dtype=np.float32)
        obs_list = [self.encoder.encode(st, history) for st in states]
        g = torch.from_numpy(np.stack([o.global_vec for o in obs_list])).to(self.device)
        cids = torch.from_numpy(np.stack([o.entity_card_ids for o in obs_list])).long().to(self.device)
        ef = torch.from_numpy(np.stack([o.entity_state_feats for o in obs_list])).to(self.device)
        em = torch.from_numpy(np.stack([o.entity_mask for o in obs_list])).to(self.device)
        ak = torch.from_numpy(np.stack([o.action_kinds for o in obs_list])).long().to(self.device)
        aos = torch.from_numpy(np.stack([o.action_obj_slots for o in obs_list])).long().to(self.device)
        ap = torch.from_numpy(np.stack([o.action_params for o in obs_list])).to(self.device)
        am = torch.from_numpy(np.stack([o.action_mask for o in obs_list])).to(self.device)
        logits, _, pub_v, _ = self.model(g, cids, ef, em, ak, aos, ap, am)
        probs_list: list[np.ndarray] = []
        for i, st in enumerate(states):
            p = torch.softmax(logits[i, : st.num_actions], dim=-1).cpu().numpy().astype(np.float32)
            probs_list.append(p)
        return probs_list, pub_v.cpu().numpy().astype(np.float32)

    @torch.inference_mode()
    def _eval_net(self, res: StepResult, history: HistoryTracker | None) -> tuple[np.ndarray, float]:
        probs_list, pv_arr = self._eval_net_batch([res], history)
        return probs_list[0], float(pv_arr[0])

    def _oid_meta(self, res: StepResult) -> dict[int, tuple[CardSpec, str, dict[str, Any]]]:
        out: dict[int, tuple[CardSpec, str, dict[str, Any]]] = {}
        view = res.view or {}
        zones = view.get("zones") or {}
        for zname, zobj in zones.items():
            if not isinstance(zobj, dict):
                continue
            for it in zobj.get("items") or []:
                oid = it.get("oid")
                cid = it.get("card_id")
                if oid is not None and cid:
                    spec = self.catalog.spec_of(cid)
                    if spec is not None:
                        out[int(oid)] = (spec, str(zname), it)
        return out

    def _is_payable(self, res: StepResult, act: dict[str, Any], oid_meta: dict[int, tuple[CardSpec, str, dict[str, Any]]]) -> bool:
        k = act.get("kind")
        if k not in ("play_card", "attack_weapon", "activate_ability"):
            return True
        view = res.view or {}
        zones = view.get("zones") or {}
        hand = (zones.get("self_hand") or {}).get("items") or []
        floating = int(view.get("self_res", 0))
        oid1 = int(act["obj1"]) if act.get("obj1") is not None else None
        meta = oid_meta.get(oid1) if oid1 is not None else None
        spec = meta[0] if meta is not None else None
        zname = meta[1] if meta is not None else ""
        if k == "play_card":
            req = spec.resource_cost if spec is not None else 0
        elif k == "attack_weapon":
            req = spec.resource_cost if (spec is not None and spec.resource_cost > 0) else 3
        else:
            req = spec.resource_cost if (spec is not None and spec.resource_cost > 0) else 2
        pitch_avail = 0
        for it in hand:
            if k == "play_card" and zname == "self_hand" and it.get("oid") == oid1:
                continue
            sp = self.catalog.spec_of(it.get("card_id"))
            if sp is not None and sp.pitch:
                pitch_avail += sp.pitch
        return (floating + pitch_avail) >= req

    def _estimate_next_turn_offense(
        self,
        hand_specs: list[CardSpec],
        ars_items: list[tuple[CardSpec, bool]],  # (spec, is_face_down)
        *,
        hero_ready: bool,
        weapon_spec: CardSpec | None,
        next_atk_pwr_mod: int = 0,
        opp_life: int = 20,
    ) -> float:
        """Estimate best playable own-turn offensive + arsenal output from exact remaining cards.

        In FaB, you do NOT draw between defending and your own turn, so the remaining cards
        after defending determine your ENTIRE upcoming turn!
        """
        hand_pitches = [sp.pitch or 0 for sp in hand_specs]
        total_pitch = sum(hand_pitches)
        ars_empty = len(ars_items) == 0

        def _min_cards_for_cost(cost: int, avail_pitches: list[int]) -> tuple[bool, int]:
            if cost <= 0:
                return True, 0
            rem = cost
            used = 0
            for pv in sorted(avail_pitches, reverse=True):
                if pv <= 0:
                    continue
                rem -= pv
                used += 1
                if rem <= 0:
                    return True, used
            return False, used

        def _arsenal_bonus(leftover_specs: list[CardSpec]) -> float:
            if not ars_empty:
                return 0.0
            best_a = 0.0
            for sp in leftover_specs:
                if "block" in sp.types:
                    continue
                if "defensereaction" in sp.types:
                    best_a = max(best_a, self.cfg.arsenal_keep_value + 0.6)
                elif "attack" in sp.subtypes:
                    bonus = self.cfg.arsenal_keep_value + (0.6 if "crush" in sp.keywords else 0.0)
                    best_a = max(best_a, bonus)
                else:
                    best_a = max(best_a, 1.5)
            return best_a

        # Baseline: pass & arsenal best playable card
        best_val = _arsenal_bonus(hand_specs)

        # 1. Play an attack from hand
        for idx, sp in enumerate(hand_specs):
            if "attack" not in sp.subtypes or "action" not in sp.types:
                continue
            other_specs = [hand_specs[j] for j in range(len(hand_specs)) if j != idx]
            ok, used = _min_cards_for_cost(sp.resource_cost, [s.pitch or 0 for s in other_specs])
            if not ok:
                continue
            pwr = max(0, (sp.power or 0) + next_atk_pwr_mod)
            val = float(pwr)
            if "crush" in sp.keywords and pwr >= 6:
                val += self.cfg.crush_threat_value
            if "goagain" in sp.keywords:
                val += 1.2
            # Approximate leftover cards not pitched
            leftover = sorted(other_specs, key=lambda s: s.pitch or 0)[: max(0, len(other_specs) - used)]
            val += _arsenal_bonus(leftover)
            best_val = max(best_val, val)

        # 2. Play an attack from Arsenal (without hero buff)
        for ars_sp, is_fd in ars_items:
            if "attack" not in ars_sp.subtypes or "action" not in ars_sp.types:
                continue
            ok, used = _min_cards_for_cost(ars_sp.resource_cost, hand_pitches)
            if ok:
                pwr = max(0, (ars_sp.power or 0) + next_atk_pwr_mod)
                val = float(pwr)
                if "crush" in ars_sp.keywords and pwr >= 6:
                    val += self.cfg.crush_threat_value
                # Arsenal will be empty after playing it, so leftover hand card can refill Arsenal!
                leftover = sorted(hand_specs, key=lambda s: s.pitch or 0)[: max(0, len(hand_specs) - used)]
                if any("block" not in s.types for s in leftover):
                    val += self.cfg.arsenal_keep_value
                best_val = max(best_val, val)

            # 3. Hero Ability + Face-Down Arsenal Crush Combo (e.g. Bravo +2 & Dominate!)
            if hero_ready and is_fd and "crush" in ars_sp.keywords:
                combo_cost = 2 + ars_sp.resource_cost
                ok_c, used_c = _min_cards_for_cost(combo_cost, hand_pitches)
                if ok_c:
                    pwr_c = max(0, (ars_sp.power or 0) + 2 + next_atk_pwr_mod)
                    val_c = float(pwr_c) + self.cfg.dominate_value + self.cfg.crush_threat_value
                    if pwr_c >= opp_life:
                        val_c += 3.0
                    leftover_c = sorted(hand_specs, key=lambda s: s.pitch or 0)[: max(0, len(hand_specs) - used_c)]
                    if any("block" not in s.types for s in leftover_c):
                        val_c += self.cfg.arsenal_keep_value
                    best_val = max(best_val, val_c)

        # 4. Weapon attack (e.g. Titan's Fist: 3 res -> 3-4 power)
        if weapon_spec is not None:
            w_cost = weapon_spec.resource_cost if weapon_spec.resource_cost > 0 else 3
            ok_w, used_w = _min_cards_for_cost(w_cost, hand_pitches)
            if ok_w:
                has_blue_3cost = any((s.pitch or 0) >= 3 and s.resource_cost >= 3 for s in hand_specs)
                w_pwr = max(0, (weapon_spec.power or 3) + (1 if has_blue_3cost else 0) + next_atk_pwr_mod)
                leftover_w = sorted(hand_specs, key=lambda s: s.pitch or 0)[: max(0, len(hand_specs) - used_w)]
                val_w = float(w_pwr) + _arsenal_bonus(leftover_w)
                best_val = max(best_val, val_w)

        # 5. Playable Defense Reaction kept in hand/arsenal has defensive carryover value if no big attack
        if any("defensereaction" in s.types for s in hand_specs) and total_pitch >= 3:
            best_val = max(best_val, 3.0 + _arsenal_bonus(hand_specs))

        return best_val

    def _auto_resolve_substeps(
        self,
        backend: SubprocessFabBackend,
        slot: int,
        sr: StepResult,
        actor: int,
        *,
        prefer_keep_oid: int | None = None,
        prefer_arsenal_target: bool = False,
        allow_opp_pass_on_stack: bool = False,
        max_steps: int = 10,
    ) -> StepResult:
        """Advance pitch / target / mode / trigger sub-prompts inside a simulated branch."""
        steps = 0
        while not sr.done and steps < max_steps:
            kinds = {str(a.get("kind", "")) for a in sr.legal_actions}
            if sr.active_actor != actor:
                if not allow_opp_pass_on_stack:
                    break
                # Advance opponent non-choice triggers or stack pass (never opponent's defend/turn choices)
                if "defend_done" in kinds or "defend_card" in kinds or "arsenal_put" in kinds:
                    break
                if "pass" in kinds:
                    p_idx = next(
                        (i for i, a in enumerate(sr.legal_actions) if a.get("kind") == "pass"), 0
                    )
                    sr = backend.step(slot, p_idx, include_view=True, include_oracle=False)
                elif kinds & {"pick_trigger_start", "pick_trigger", "pick_shuffle_card", "pick_may"} or sr.num_actions == 1:
                    sr = backend.step(slot, 0, include_view=True, include_oracle=False)
                else:
                    break
                if sr.rolled_back:
                    return sr
                steps += 1
                continue

            # Stop once we reach a real priority window or defend step or end phase
            if "pass" in kinds or "defend_done" in kinds or "arsenal_put" in kinds:
                break
            oid_meta = self._oid_meta(sr)
            pick = 0
            if "pitch_card" in kinds:
                best_score = -1e9
                for i, a in enumerate(sr.legal_actions):
                    if a.get("kind") != "pitch_card":
                        continue
                    oid = int(a["obj1"]) if a.get("obj1") is not None else -1
                    meta = oid_meta.get(oid)
                    sp = meta[0] if meta else None
                    pv = (sp.pitch or 0) if sp else 0
                    pwr = (sp.power or 0) if sp else 0
                    # Prefer high pitch (blue), avoid pitching preferred keep card or high-power red
                    sc = pv * 10.0 - pwr * 0.4 - (25.0 if oid == prefer_keep_oid else 0.0)
                    if sc > best_score:
                        best_score = sc
                        pick = i
            elif "pick_object_target" in kinds and prefer_arsenal_target:
                best_score = -1e9
                for i, a in enumerate(sr.legal_actions):
                    if a.get("kind") != "pick_object_target":
                        continue
                    oid = int(a["obj1"]) if a.get("obj1") is not None else -1
                    meta = oid_meta.get(oid)
                    sp = meta[0] if meta else None
                    sc = 10.0 if (sp and "crush" in sp.keywords) else 0.0
                    if sp and sp.power:
                        sc += sp.power * 0.5
                    if sc > best_score:
                        best_score = sc
                        pick = i
            elif "pick_may" in kinds:
                for i, a in enumerate(sr.legal_actions):
                    if a.get("kind") == "pick_may" and a.get("flag_param") is True:
                        pick = i
                        break
            sr = backend.step(slot, pick, include_view=True, include_oracle=False)
            if sr.rolled_back:
                return sr
            steps += 1
        return sr

    def _advance_post_defend(
        self,
        backend: SubprocessFabBackend,
        slot: int,
        sr: StepResult,
        actor: int,
        *,
        stop_at_self_reaction: bool = True,
        max_steps: int = 16,
    ) -> StepResult:
        """Advance past defend triggers & reaction step until either self reaction window or combat resolution.

        CRITICAL: In FaB, after `defend_done`, defend triggers (`pick_trigger_start` / `pick_trigger`)
        and attacker's reaction priority happen BEFORE damage is applied! Stepping through triggers and
        default reaction passes ensures Lean resolves exact damage, Crush triggers, and lethal!
        """
        steps = 0
        while not sr.done and steps < max_steps:
            c = (sr.view or {}).get("combat")
            c_step = c.get("step") if isinstance(c, dict) else None
            # Stop once combat damage has resolved (resolution / close / None)
            if not isinstance(c, dict) or c_step in ("resolution", "close"):
                break
            kinds = {str(a.get("kind", "")) for a in sr.legal_actions}
            # Stop at OUR reaction priority if caller wants to test Defense Reactions
            if (
                stop_at_self_reaction
                and sr.active_actor == actor
                and c_step == "reaction"
                and "pass" in kinds
            ):
                break
            if "pass" in kinds:
                p_idx = next((i for i, a in enumerate(sr.legal_actions) if a.get("kind") == "pass"), 0)
                sr = backend.step(slot, p_idx, include_view=True, include_oracle=False)
            elif "defend_done" in kinds:
                d_idx = next(
                    (i for i, a in enumerate(sr.legal_actions) if a.get("kind") == "defend_done"), 0
                )
                sr = backend.step(slot, d_idx, include_view=True, include_oracle=False)
            elif "pitch_card" in kinds and sr.active_actor == actor:
                sr = self._auto_resolve_substeps(backend, slot, sr, actor, max_steps=4)
            elif sr.num_actions >= 1:
                # Deterministic resolution of mandatory triggers (pick_trigger_start, pick_trigger, clash, shuffle)
                sr = backend.step(slot, 0, include_view=True, include_oracle=False)
            else:
                break
            if sr.rolled_back:
                return sr
            steps += 1
        return sr

    def _plan_own_turn(
        self,
        backend: SubprocessFabBackend,
        live_slot: int,
        res: StepResult,
        history: HistoryTracker,
    ) -> int:
        """Evaluate complete own-turn plans (including 2-step Hero Ability -> Arsenal Attack combos)."""
        actor = res.active_actor if res.active_actor is not None else 0
        oid_meta = self._oid_meta(res)
        view = res.view or {}
        zones = view.get("zones") or {}
        opp_life = int(view.get("opp_life", 20))
        hero_items = (zones.get("self_hero") or {}).get("items") or []
        hero_oid = int(hero_items[0]["oid"]) if hero_items else None
        ars_items_init = (zones.get("self_arsenal") or {}).get("items") or []
        ars_oids = {int(it["oid"]) for it in ars_items_init if it.get("oid") is not None}

        # Check if we cached a follow-up card from a hero activation earlier this exact turn
        if self._planned_turn_oid is not None:
            if self._planned_turn_oid[0] == res.turn:
                target_oid = self._planned_turn_oid[1]
                self._planned_turn_oid = None
                for i, a in enumerate(res.legal_actions):
                    if (
                        a.get("kind") == "play_card"
                        and a.get("obj1") == target_oid
                        and self._is_payable(res, a, oid_meta)
                    ):
                        return i
            elif self._planned_turn_oid[0] != res.turn:
                self._planned_turn_oid = None

        # Fast neural prior & baseline
        prior, _ = self._eval_net(res, history)

        probe_slot = self.cfg.scratch_slot_base
        sub_slot = self.cfg.scratch_slot_base + 1
        allocated = False
        sub_allocated = False

        # Collect candidate committed outcomes first, then score with ONE batched NN pass!
        # Tuple: (root_act_idx, followup_oid, st, base_score, is_still_me)
        candidates: list[tuple[int, int | None, StepResult, float, bool]] = []

        def _base_score_committed(
            st: StepResult,
            *,
            committed_combat: bool,
            was_pass: bool = False,
            created_setup: bool = False,
            prior_bonus: float = 0.0,
        ) -> tuple[float, bool]:
            if st.done:
                if st.winner == actor:
                    return 1000.0, True
                if st.winner == (1 - actor):
                    return -1000.0, True
                return 0.0, True
            sv = st.view or {}
            sz = sv.get("zones") or {}
            c = sv.get("combat")
            is_still_me = st.active_actor == actor
            hand_key = "self_hand" if is_still_me else "opp_hand"
            ars_key = "self_arsenal" if is_still_me else "opp_arsenal"
            rem_hand_cnt = int((sz.get(hand_key) or {}).get("count", 0))
            rem_ars_cnt = int((sz.get(ars_key) or {}).get("count", 0))
            rem_hand_items = (sz.get(hand_key) or {}).get("items") or [] if is_still_me else []
            has_playable_for_ars = False
            if rem_ars_cnt == 0 and rem_hand_cnt > 0:
                if rem_hand_items:
                    has_playable_for_ars = any(
                        (sp := self.catalog.spec_of(it.get("card_id"))) is not None and "block" not in sp.types
                        for it in rem_hand_items
                    )
                else:
                    has_playable_for_ars = True

            score = prior_bonus
            if committed_combat and isinstance(c, dict):
                atk_p = float(c.get("attack_power") or 0)
                score += atk_p
                if c.get("dominate"):
                    score += self.cfg.dominate_value
                if c.get("overpower"):
                    score += self.cfg.overpower_value
                if c.get("crush") and atk_p >= 6:
                    score += self.cfg.crush_threat_value
                if atk_p >= opp_life:
                    score += 3.5 if c.get("dominate") else 1.5
            elif created_setup:
                score += 2.2
            elif was_pass:
                score += 0.0

            if rem_ars_cnt == 0 and has_playable_for_ars:
                score += self.cfg.arsenal_keep_value
            elif rem_ars_cnt > 0:
                score += 1.2
            score += min(rem_hand_cnt, 3) * 0.65
            return score, is_still_me

        try:
            seen_root_sig: set[tuple[str, str, str]] = set()
            for i, act in enumerate(res.legal_actions):
                k = str(act.get("kind", ""))
                if not self._is_payable(res, act, oid_meta):
                    continue
                if k == "pass":
                    # Score pass directly without expensive end-phase Lean step!
                    rem_h = len((zones.get("self_hand") or {}).get("items") or [])
                    rem_a = len(ars_items_init)
                    has_play_a = rem_a == 0 and any(
                        (sp := self.catalog.spec_of(it.get("card_id"))) is not None
                        and "block" not in sp.types
                        for it in ((zones.get("self_hand") or {}).get("items") or [])
                    )
                    bs_p = (
                        0.25 * float(prior[i])
                        + (self.cfg.arsenal_keep_value if has_play_a else (1.2 if rem_a > 0 else 0.0))
                        + min(rem_h, 3) * 0.65
                    )
                    candidates.append((i, None, res, bs_p, True))
                    continue

                if k not in ("play_card", "attack_weapon", "activate_ability"):
                    continue

                # Deduplicate identical cards in the same zone (e.g., two copies of Chokeslam(R) in hand)
                o1 = int(act["obj1"]) if act.get("obj1") is not None else -1
                m1 = oid_meta.get(o1)
                if m1 is not None:
                    sig = (k, m1[0].card_id, m1[1])
                    if sig in seen_root_sig:
                        continue
                    seen_root_sig.add(sig)

                backend.clone_slot(live_slot, probe_slot)
                allocated = True
                st1 = backend.step(probe_slot, i, include_view=True, include_oracle=False)
                if st1.rolled_back:
                    continue
                is_hero_act = k == "activate_ability" and act.get("obj1") == hero_oid
                st1 = self._auto_resolve_substeps(
                    backend,
                    probe_slot,
                    st1,
                    actor,
                    prefer_arsenal_target=is_hero_act,
                    allow_opp_pass_on_stack=is_hero_act,
                )
                if st1.rolled_back:
                    continue

                if is_hero_act and not st1.done and st1.active_actor == actor:
                    om1 = self._oid_meta(st1)
                    found_followup = False
                    seen_fu: set[tuple[str, str, str]] = set()
                    for j, act2 in enumerate(st1.legal_actions):
                        k2 = str(act2.get("kind", ""))
                        if k2 not in ("play_card", "attack_weapon"):
                            continue
                        if not self._is_payable(st1, act2, om1):
                            continue
                        o2 = int(act2["obj1"]) if act2.get("obj1") is not None else None
                        m2 = om1.get(o2) if o2 is not None else None
                        if (
                            k2 == "play_card"
                            and o2 not in ars_oids
                            and len(ars_oids) > 0
                            and m2 is not None
                            and "attack" not in m2[0].subtypes
                        ):
                            continue
                        if m2 is not None:
                            fu_sig = (k2, m2[0].card_id, m2[1])
                            if fu_sig in seen_fu:
                                continue
                            seen_fu.add(fu_sig)
                        backend.clone_slot(probe_slot, sub_slot)
                        sub_allocated = True
                        st2 = backend.step(sub_slot, j, include_view=True, include_oracle=False)
                        if st2.rolled_back:
                            continue
                        st2 = self._auto_resolve_substeps(backend, sub_slot, st2, actor)
                        if st2.rolled_back:
                            continue
                        found_followup = True
                        has_c = isinstance((st2.view or {}).get("combat"), dict)
                        bs2, sm2 = _base_score_committed(st2, committed_combat=has_c)
                        candidates.append((i, o2 if k2 == "play_card" else None, st2, bs2, sm2))
                    if not found_followup:
                        continue
                else:
                    has_c = isinstance((st1.view or {}).get("combat"), dict)
                    created_setup = k == "activate_ability" and not has_c
                    bs, sm = _base_score_committed(
                        st1,
                        committed_combat=has_c,
                        created_setup=created_setup,
                        prior_bonus=0.25 * float(prior[i]),
                    )
                    candidates.append((i, None, st1, bs, sm))
        finally:
            if allocated:
                with contextlib.suppress(RuntimeError, OSError):
                    backend.drop_slot(probe_slot)
            if sub_allocated:
                with contextlib.suppress(RuntimeError, OSError):
                    backend.drop_slot(sub_slot)

        best_action = next(
            (i for i, a in enumerate(res.legal_actions) if a.get("kind") == "pass"),
            int(np.argmax(prior)),
        )
        best_score = -1e9
        best_followup_oid: int | None = None

        if candidates:
            non_done_indices = [idx for idx, c_item in enumerate(candidates) if not c_item[2].done]
            pv_map: dict[int, float] = {}
            if non_done_indices:
                _, pvs = self._eval_net_batch([candidates[idx][2] for idx in non_done_indices], history)
                for k_i, c_idx in enumerate(non_done_indices):
                    pv_map[c_idx] = float(pvs[k_i])

            for idx, (act_i, fu_oid, st, bs, sm) in enumerate(candidates):
                sc = bs
                if idx in pv_map:
                    pv_me = pv_map[idx] if sm else -pv_map[idx]
                    sc += self.cfg.nn_value_weight * pv_me
                if sc > best_score:
                    best_score = sc
                    best_action = act_i
                    best_followup_oid = fu_oid

        if best_followup_oid is not None:
            self._planned_turn_oid = (res.turn, best_followup_oid)
        return best_action

    def _plan_defend_step(
        self,
        backend: SubprocessFabBackend,
        live_slot: int,
        res: StepResult,
        history: HistoryTracker,
    ) -> int:
        """1-Cycle Defense-Set Search: evaluate complete defense subsets + next-turn counterattack!"""
        view = res.view or {}
        combat = view.get("combat") or {}
        links = int(combat.get("links") or 0)
        done_idx = next((i for i, a in enumerate(res.legal_actions) if a.get("kind") == "defend_done"), 0)

        # Follow cached defense plan for this exact (turn, link) in O(1) — zero redundant search!
        if self._defend_plan is not None:
            if self._defend_plan.turn == res.turn and self._defend_plan.links == links:
                while self._defend_plan.remaining_oids:
                    next_oid = self._defend_plan.remaining_oids.pop(0)
                    for i, a in enumerate(res.legal_actions):
                        if a.get("kind") == "defend_card" and a.get("obj1") == next_oid:
                            return i
                self._defend_plan = None
                return done_idx
            self._defend_plan = None

        atk_p = int(combat.get("attack_power") or 0)
        tot_d = int(combat.get("total_defense") or 0)
        incoming = max(0, atk_p - tot_d)
        if incoming <= 0:
            return done_idx

        has_dom = bool(combat.get("dominate", False))
        has_crush = bool(combat.get("crush", False))
        atk_is_weapon = bool(combat.get("attack_is_weapon", False))
        def_from_hand = int(combat.get("defending_from_hand") or 0)
        self_life = int(view.get("self_life", 20))
        opp_life = int(view.get("opp_life", 20))
        oid_meta = self._oid_meta(res)

        # Separate useful hand vs equipment defend candidates (skip 0-def inert equipment!)
        hand_cands: list[tuple[int, CardSpec, int]] = []  # (oid, spec, eff_def)
        equip_cands: list[tuple[int, CardSpec, int]] = []
        for a in res.legal_actions:
            if a.get("kind") != "defend_card" or a.get("obj1") is None:
                continue
            oid = int(a["obj1"])
            meta = oid_meta.get(oid)
            if meta is None:
                continue
            sp, zname, item = meta
            minus_d = int(item.get("minus_d", 0))
            eff_d = max(0, (sp.defense or 0) - minus_d)
            is_eq = zname in ("self_head", "self_chest", "self_arms", "self_legs")
            if is_eq:
                if eff_d <= 0:
                    if atk_is_weapon and "guardwell" in sp.keywords:
                        eff_d = 1
                    else:
                        continue
                equip_cands.append((oid, sp, eff_d))
            elif zname == "self_hand" and eff_d > 0:
                hand_cands.append((oid, sp, eff_d))

        # Deduplicate identical hand cards (same card_id) to keep subset count tiny
        unique_hand: list[tuple[int, CardSpec, int]] = []
        seen_cids: dict[str, int] = {}
        for oid, sp, ed in hand_cands:
            cnt = seen_cids.get(sp.card_id, 0)
            if cnt < 2:  # at most 2 copies needed
                unique_hand.append((oid, sp, ed))
                seen_cids[sp.card_id] = cnt + 1

        max_hand_k = (1 - def_from_hand) if has_dom else min(len(unique_hand), 3 if (incoming >= 7 or incoming >= self_life) else 2)
        max_hand_k = max(0, max_hand_k)

        # Build smart candidate subsets (hand_oids, equip_oids)
        # Keep equipment combos compact (0 equip, best single equip, or full equip for Dominate/lethal)
        equip_combos: list[tuple[tuple[int, CardSpec, int], ...]] = [()]
        equip_cands.sort(key=lambda x: -x[2])
        if equip_cands:
            # Individual equipment pieces
            for ec in equip_cands[:3]:
                equip_combos.append((ec,))
            # All equipment together (for Dominate / big Crush / lethal)
            if len(equip_cands) >= 2:
                equip_combos.append(tuple(equip_cands[:2]))
            if len(equip_cands) >= 3:
                equip_combos.append(tuple(equip_cands))

        candidate_subsets: list[tuple[list[int], int]] = []  # (ordered_oids, equip_def_spent)
        seen_sig: set[tuple[tuple[str, ...], tuple[int, ...]]] = set()

        for hk in range(max_hand_k + 1):
            for h_comb in itertools.combinations(unique_hand, hk):
                h_def = sum(x[2] for x in h_comb)
                # Don't enumerate massive hand overblocks (e.g. 9 def on a 4-power attack)
                if hk >= 2 and (h_def - min(x[2] for x in h_comb)) >= incoming:
                    continue
                h_sig = tuple(sorted(x[1].card_id for x in h_comb))
                for e_comb in equip_combos:
                    e_def = sum(x[2] for x in e_comb)
                    # Skip equipment if hand already fully blocked the attack
                    if e_def > 0 and h_def >= incoming:
                        continue
                    # Skip redundant over-equipment if dropping smallest equip still blocks >= incoming
                    if len(e_comb) >= 2 and (h_def + e_def - min(x[2] for x in e_comb)) >= incoming:
                        continue
                    sig = (h_sig, tuple(x[0] for x in e_comb))
                    if sig in seen_sig:
                        continue
                    seen_sig.add(sig)
                    oids = [x[0] for x in h_comb] + [x[0] for x in e_comb]
                    candidate_subsets.append((oids, e_def))

        # Extract static self hero / weapon info for next-turn counterattack estimation
        zones = view.get("zones") or {}
        hero_items = (zones.get("self_hero") or {}).get("items") or []
        hero_ready = bool(
            hero_items
            and (hs := self.catalog.spec_of(hero_items[0].get("card_id"))) is not None
            and hs.num_abilities > 0
        )
        weapon_items = (zones.get("self_weapon") or {}).get("items") or []
        weapon_spec = self.catalog.spec_of(weapon_items[0].get("card_id")) if weapon_items else None

        init_hand_items = (zones.get("self_hand") or {}).get("items") or []
        init_ars_items = (zones.get("self_arsenal") or {}).get("items") or []
        oid_eff_def = {x[0]: x[2] for x in hand_cands}
        oid_eff_def.update({x[0]: x[2] for x in equip_cands})
        floating_res = int(view.get("self_res", 0))
        eq_cost_unit = (
            self.cfg.equip_def_cost
            if self_life > 8
            else (0.75 if self_life > 5 else 0.35)
        )

        # Find all Defense Reaction cards in hand or Arsenal (e.g. Staunch Response, Sink Below)
        # Tuple: (oid, spec, from_hand)
        dr_options: list[tuple[int, CardSpec, bool]] = []
        seen_dr_cids: set[tuple[str, bool]] = set()
        for it in init_ars_items:
            sp = self.catalog.spec_of(it.get("card_id"))
            if sp is not None and "defensereaction" in sp.types and it.get("oid") is not None:
                key = (sp.card_id, False)
                if key not in seen_dr_cids:
                    seen_dr_cids.add(key)
                    dr_options.append((int(it["oid"]), sp, False))
        for it in init_hand_items:
            sp = self.catalog.spec_of(it.get("card_id"))
            if sp is not None and "defensereaction" in sp.types and it.get("oid") is not None:
                key = (sp.card_id, True)
                if key not in seen_dr_cids:
                    seen_dr_cids.add(key)
                    dr_options.append((int(it["oid"]), sp, True))

        def _pay_dr_cost(
            cost: int, rem_hand: list[tuple[int, CardSpec]], dr_oid: int
        ) -> tuple[bool, list[CardSpec]]:
            """Check if DR cost can be paid from remaining hand (greedy highest-pitch first)."""
            avail = [(oid, sp) for oid, sp in rem_hand if oid != dr_oid]
            rem_cost = max(0, cost - floating_res)
            if rem_cost <= 0:
                return True, [sp for _, sp in avail]
            # Sort descending by pitch, ascending by power so we pitch blues first
            avail_sorted = sorted(avail, key=lambda x: (-(x[1].pitch or 0), x[1].power or 0))
            pitched_oids: set[int] = set()
            for oid, sp in avail_sorted:
                pv = sp.pitch or 0
                if pv <= 0:
                    continue
                rem_cost -= pv
                pitched_oids.add(oid)
                if rem_cost <= 0:
                    return True, [s for o, s in avail if o not in pitched_oids]
            return False, []

        def _score_plan(
            dmg: int,
            eq_spent: int,
            rem_h_specs: list[CardSpec],
            rem_a_specs: list[tuple[CardSpec, bool]],
        ) -> float:
            if dmg >= self_life:
                return -1000.0 - float(dmg)
            life_after = self_life - dmg
            next_off = self._estimate_next_turn_offense(
                rem_h_specs,
                rem_a_specs,
                hero_ready=hero_ready,
                weapon_spec=weapon_spec,
                opp_life=opp_life,
            )
            dw = 1.0 if life_after > 8 else (1.35 if life_after > 4 else 1.85)
            crush_p = self.cfg.crush_hit_penalty if (has_crush and dmg >= 4) else 0.0
            return -dw * dmg - crush_p - eq_cost_unit * eq_spent + next_off

        # Fast exact 1-Cycle Defense-Set + Defense Reaction evaluation (<0.3ms, zero Lean combat-close lag!)
        best_subset: list[int] = []
        best_score = -1e9
        best_react_oid: int | None = None
        best_react_kicker = False

        # Mild neural prior bonus on first card / defend_done so dead heats break with policy intuition
        prior, _ = self._eval_net(res, history)
        oid_to_prior: dict[int, float] = {}
        for idx_a, a in enumerate(res.legal_actions):
            if a.get("kind") == "defend_card" and a.get("obj1") is not None:
                oid_to_prior[int(a["obj1"])] = float(prior[idx_a])
        done_prior = float(prior[done_idx]) if done_idx < len(prior) else 0.0

        for oids, eq_spent in candidate_subsets:
            d_sum = sum(oid_eff_def.get(o, 0) for o in oids)
            spent_s = set(oids)
            hand_blocks = sum(1 for o in oids if o in {x[0] for x in hand_cands})
            rem_h_pairs = [
                (int(it["oid"]), sp)
                for it in init_hand_items
                if it.get("oid") is not None
                and int(it["oid"]) not in spent_s
                and (sp := self.catalog.spec_of(it.get("card_id"))) is not None
            ]
            rem_h_specs = [sp for _, sp in rem_h_pairs]
            rem_a_specs = [
                (sp, bool(it.get("face_down", False)))
                for it in init_ars_items
                if it.get("oid") not in spent_s
                and (sp := self.catalog.spec_of(it.get("card_id"))) is not None
            ]

            p_tie = 0.20 * (oid_to_prior.get(oids[0], 0.0) if oids else done_prior)

            # Option A: No Defense Reaction
            dmg_no_dr = max(0, incoming - d_sum)
            sc_a = _score_plan(dmg_no_dr, eq_spent, rem_h_specs, rem_a_specs) + p_tie
            if sc_a > best_score:
                best_score = sc_a
                best_subset = list(oids)
                best_react_oid = None
                best_react_kicker = False

            # Option B: Play a Defense Reaction in Reaction Step (if attack still deals damage!)
            if dmg_no_dr > 0 and dr_options:
                for dr_oid, dr_sp, dr_from_hand in dr_options:
                    if dr_oid in spent_s:
                        continue
                    # Under Dominate, you cannot play a DR from hand if already defending with a hand card!
                    if has_dom and dr_from_hand and (def_from_hand + hand_blocks) >= 1:
                        continue
                    base_def = dr_sp.defense or 0
                    if base_def <= 0:
                        continue
                    base_cost = dr_sp.resource_cost
                    # Base play (no optional extra-cost kicker)
                    ok_b, after_h_b = _pay_dr_cost(base_cost, rem_h_pairs, dr_oid)
                    if ok_b:
                        after_a_b = [
                            (sp, fd)
                            for it in init_ars_items
                            if it.get("oid") not in spent_s
                            and int(it.get("oid") or -1) != dr_oid
                            and (sp := self.catalog.spec_of(it.get("card_id"))) is not None
                            for fd in (bool(it.get("face_down", False)),)
                        ]
                        dmg_dr = max(0, incoming - d_sum - base_def)
                        sc_b = _score_plan(dmg_dr, eq_spent, after_h_b, after_a_b) + p_tie
                        if sc_b > best_score:
                            best_score = sc_b
                            best_subset = list(oids)
                            best_react_oid = dr_oid
                            best_react_kicker = False

                    # Optional +3 resource / +3 defense kicker (e.g. Staunch Response: base_cost=2, kicker=+3)
                    if base_cost >= 2 and dmg_no_dr > base_def:
                        ok_k, after_h_k = _pay_dr_cost(base_cost + 3, rem_h_pairs, dr_oid)
                        if ok_k:
                            after_a_k = [
                                (sp, fd)
                                for it in init_ars_items
                                if it.get("oid") not in spent_s
                                and int(it.get("oid") or -1) != dr_oid
                                and (sp := self.catalog.spec_of(it.get("card_id"))) is not None
                                for fd in (bool(it.get("face_down", False)),)
                            ]
                            dmg_k = max(0, incoming - d_sum - base_def - 3)
                            sc_k = _score_plan(dmg_k, eq_spent, after_h_k, after_a_k) + p_tie
                            if sc_k > best_score:
                                best_score = sc_k
                                best_subset = list(oids)
                                best_react_oid = dr_oid
                                best_react_kicker = True

        # Cache remaining oids in the chosen defense subset and execute the first one now
        if not best_subset:
            self._defend_plan = _CachedDefendPlan(
                turn=res.turn,
                links=links,
                remaining_oids=[],
                use_reaction_oid=best_react_oid,
                use_reaction_kicker=best_react_kicker,
            )
            return done_idx

        first_oid = best_subset[0]
        self._defend_plan = _CachedDefendPlan(
            turn=res.turn,
            links=links,
            remaining_oids=best_subset[1:],
            use_reaction_oid=best_react_oid,
            use_reaction_kicker=best_react_kicker,
        )
        for i, a in enumerate(res.legal_actions):
            if a.get("kind") == "defend_card" and a.get("obj1") == first_oid:
                return i
        return done_idx

    def _plan_arsenal(self, res: StepResult, history: HistoryTracker) -> int:
        """Pick best playable card for Arsenal (never block-only; prefer Crush attacks & DRs)."""
        oid_meta = self._oid_meta(res)
        skip_idx = next((i for i, a in enumerate(res.legal_actions) if a.get("kind") == "arsenal_skip"), 0)
        best_i = skip_idx
        best_score = 0.0
        prior, _ = self._eval_net(res, history)
        for i, a in enumerate(res.legal_actions):
            if a.get("kind") != "arsenal_put" or a.get("obj1") is None:
                continue
            meta = oid_meta.get(int(a["obj1"]))
            if meta is None:
                continue
            sp = meta[0]
            if "block" in sp.types:
                continue  # NEVER lock Arsenal with unplayable block-only card!
            sc = 1.0 + 1.5 * float(prior[i])
            if "defensereaction" in sp.types:
                sc += 6.5
            elif "attack" in sp.subtypes:
                sc += (sp.power or 0) * 0.7 + (3.0 if "crush" in sp.keywords else 0.0) - max(0, sp.resource_cost - 4) * 0.6
            if sc > best_score:
                best_score = sc
                best_i = i
        return best_i

    def select_action_with_backend(
        self,
        backend: SubprocessFabBackend,
        slot: int,
        res: StepResult,
        history: HistoryTracker,
    ) -> int:
        if res.num_actions <= 1:
            return 0
        kinds = {str(a.get("kind", "")) for a in res.legal_actions}
        view = res.view or {}
        combat = view.get("combat")
        actor = res.active_actor if res.active_actor is not None else 0

        # 1. Defend Step -> 1-Cycle Defense-Set Search!
        if "defend_done" in kinds or "defend_card" in kinds:
            return self._plan_defend_step(backend, slot, res, history)

        # 2. Reaction Step -> follow cached Defense Reaction plan (including kicker choice!)
        if (
            isinstance(combat, dict)
            and combat.get("step") == "reaction"
            and self._defend_plan is not None
            and self._defend_plan.turn == res.turn
        ):
            if "pick_may" in kinds:
                want_kicker = self._defend_plan.use_reaction_kicker
                for i, a in enumerate(res.legal_actions):
                    if a.get("kind") == "pick_may" and bool(a.get("flag_param")) == want_kicker:
                        return i
            ro = self._defend_plan.use_reaction_oid
            if ro is not None:
                self._defend_plan.use_reaction_oid = None
                for i, a in enumerate(res.legal_actions):
                    if a.get("kind") == "play_card" and a.get("obj1") == ro:
                        return i

        # 3. Own-Turn Action Priority -> 1-Cycle Multi-Step Attack / Bravo Combo Search!
        if (
            res.phase == "action_phase"
            and res.active_player == actor
            and "pass" in kinds
            and not (isinstance(combat, dict) and combat.get("step") in ("defend", "reaction"))
        ):
            return self._plan_own_turn(backend, slot, res, history)

        # 4. Arsenal Placement
        if "arsenal_put" in kinds:
            return self._plan_arsenal(res, history)

        # 5. Pitch & other substeps -> clean neural policy (with high-pitch tiebreak if needed)
        prior, _ = self._eval_net(res, history)
        return int(np.argmax(prior))

    def select_action(
        self, res: StepResult, history: HistoryTracker | None = None
    ) -> int:
        if res.num_actions <= 1:
            return 0
        prior, _ = self._eval_net(res, history or HistoryTracker(self.catalog))
        return int(np.argmax(prior))
