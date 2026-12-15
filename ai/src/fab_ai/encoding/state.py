"""Converts `StepResult` (`PlayerView` + structured legal actions) into fixed-shape NumPy arrays."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np

from fab_ai.cards.catalog import CardCatalog
from fab_ai.encoding.history import HistoryTracker
from fab_ai.env.backend import StepResult

MAX_ENTITIES = 96
MAX_ACTIONS = 64

PHASE_VOCAB = ("setup", "start_phase", "action_phase", "end_phase")
COMBAT_STEP_VOCAB = ("layer", "attack", "defend", "reaction", "damage", "resolution", "close")

ZONE_VOCAB = (
    "self_hero",
    "self_head",
    "self_chest",
    "self_arms",
    "self_legs",
    "self_weapon",
    "self_permanent",
    "self_hand",
    "self_arsenal",
    "self_pitch",
    "self_graveyard",
    "self_banished",
    "self_deck",
    "opp_hero",
    "opp_head",
    "opp_chest",
    "opp_arms",
    "opp_legs",
    "opp_weapon",
    "opp_permanent",
    "opp_hand",
    "opp_arsenal",
    "opp_pitch",
    "opp_graveyard",
    "opp_banished",
    "opp_deck",
    "combat_chain",
    "stack",
    "selection",
    "deck_top",
    "pitch_stack",
)
ZONE_TO_IDX = {z: i for i, z in enumerate(ZONE_VOCAB)}

ACTION_KIND_VOCAB = (
    "pass",
    "play_card",
    "attack_weapon",
    "activate_ability",
    "defend_card",
    "defend_done",
    "pitch_card",
    "cancel_play",
    "pick_mode",
    "pick_hero_target",
    "pick_weapon_target",
    "pick_object_target",
    "pick_may",
    "pick_variable_resources",
    "hand_to_deck_pick",
    "pick_discard_card",
    "pick_shuffle_card",
    "pick_hand_cost_card",
    "pick_graveyard_cost",
    "opt_pick",
    "arsenal_put",
    "arsenal_skip",
    "pitch_return_pick",
    "pick_first_player",
    "loadout_equip",
    "loadout_to_deck",
    "loadout_done",
    "pick_trigger_start",
    "pick_trigger",
    "pick_trigger_graveyard",
    "pick_replacement",
    "concede",
    "offer_draw",
    "accept_draw",
    "decline_draw",
    "other",
)
ACTION_KIND_TO_IDX = {k: i for i, k in enumerate(ACTION_KIND_VOCAB)}

# Global vector layout:
# turn(1) + phase(4) + is_my_turn(1) + life(5) + pools(5) + combat(11)
# + zone_counts(28) + history_stats(8) + decisions(1)
# + resource/equip/arsenal tactical summary(8)
# + combat keywords(6) + active_effects(6) + lethal/combo readiness(2) = 86
GLOBAL_DIM = 86

# Per-entity state features (excluding static card features looked up by card_idx):
# zone_one_hot(31) + owner_is_me(1) + tapped(1) + face_down(1) + plus_p(1) + minus_d(1) + pos_norm(1) = 37
ENTITY_STATE_DIM = len(ZONE_VOCAB) + 6

# Per-action numeric/categorical parameters:
# as_instant(1) + meld_mode(3) + rel_player(3: none/me/opp) + num_param(2: has, val) + flag_param(3: none/false/true)
# + tactical action flags(6: is_payable, resource_surplus, is_block_only, from_arsenal, from_equip, dmg_prevented)
# + defend quality flags(4: eff_def_norm, is_zero_def_noop, is_overblock, prevents_lethal) = 22
ACTION_PARAM_DIM = 22
ZERO_DEF_EQUIPMENT = 19

# Training-only Asymmetric Critic oracle feature vector (never fed to Actor):
# opp_hand summary(8) + opp_arsenal(6) + self_deck_top4(5) + opp_deck_top4(5) = 24
ORACLE_DIM = 24


@dataclass(slots=True)
class EncodedObservation:
    """Actor-safe encoded observation strictly derived from `PlayerView` + sanitized history."""

    global_vec: np.ndarray  # [GLOBAL_DIM] float32
    entity_card_ids: np.ndarray  # [MAX_ENTITIES] int32
    entity_state_feats: np.ndarray  # [MAX_ENTITIES, ENTITY_STATE_DIM] float32
    entity_mask: np.ndarray  # [MAX_ENTITIES] bool (True = valid token)
    action_kinds: np.ndarray  # [MAX_ACTIONS] int32
    action_obj_slots: np.ndarray  # [MAX_ACTIONS, 3] int32 (index into entity array, 0 if none)
    action_params: np.ndarray  # [MAX_ACTIONS, ACTION_PARAM_DIM] float32
    action_mask: np.ndarray  # [MAX_ACTIONS] bool (True = valid legal action)
    num_actions: int


class StateEncoder:
    """Encodes a `StepResult` into fixed-shape tensors for `EntityTransformer` + `MultiPointer`."""

    def __init__(self, catalog: CardCatalog, starting_life: float = 20.0) -> None:
        self.catalog = catalog
        self.starting_life = max(starting_life, 1.0)

    def encode(
        self,
        res: StepResult,
        history: HistoryTracker | None = None,
    ) -> EncodedObservation:
        g = np.zeros(GLOBAL_DIM, dtype=np.float32)
        entity_card_ids = np.zeros(MAX_ENTITIES, dtype=np.int32)
        entity_state_feats = np.zeros((MAX_ENTITIES, ENTITY_STATE_DIM), dtype=np.float32)
        entity_mask = np.zeros(MAX_ENTITIES, dtype=np.bool_)

        action_kinds = np.zeros(MAX_ACTIONS, dtype=np.int32)
        # Index 0 in entity slots corresponds to the special NO_OBJ slot (handled in model)
        # Real entities occupy indices [0..MAX_ENTITIES-1] and are shifted by +1 in action_obj_slots
        # so 0 unambiguously means "no object reference".
        action_obj_slots = np.zeros((MAX_ACTIONS, 3), dtype=np.int32)
        action_params = np.zeros((MAX_ACTIONS, ACTION_PARAM_DIM), dtype=np.float32)
        action_mask = np.zeros(MAX_ACTIONS, dtype=np.bool_)

        actor = res.active_actor if res.active_actor is not None else 0
        opp = 1 - actor
        view = res.view or {}
        zones: dict[str, Any] = view.get("zones") or {}

        # --- 1. Global Context Vector ---
        off = 0
        g[off] = min(res.turn, 60) / 50.0
        off += 1
        if res.phase in PHASE_VOCAB:
            g[off + PHASE_VOCAB.index(res.phase)] = 1.0
        off += 4
        g[off] = 1.0 if res.active_player == actor else 0.0
        off += 1

        self_life = float(view.get("self_life", 0))
        opp_life = float(view.get("opp_life", 0))
        g[off + 0] = self_life / self.starting_life
        g[off + 1] = opp_life / self.starting_life
        g[off + 2] = self_life / 40.0
        g[off + 3] = opp_life / 40.0
        g[off + 4] = (self_life - opp_life) / self.starting_life
        off += 5

        g[off + 0] = min(float(view.get("self_ap", 0)), 4.0) / 4.0
        g[off + 1] = min(float(view.get("self_res", 0)), 10.0) / 10.0
        g[off + 2] = min(float(view.get("self_chi", 0)), 5.0) / 5.0
        g[off + 3] = min(float(view.get("opp_ap", 0)), 4.0) / 4.0
        g[off + 4] = min(float(view.get("opp_res", 0)), 10.0) / 10.0
        off += 5

        combat = view.get("combat")
        if isinstance(combat, dict):
            g[off + 0] = 1.0
            cstep = combat.get("step")
            if cstep in COMBAT_STEP_VOCAB:
                g[off + 1 + COMBAT_STEP_VOCAB.index(cstep)] = 1.0
            atk_p = float(combat.get("attack_power") or 0)
            tot_d = float(combat.get("total_defense") or 0)
            g[off + 8] = atk_p / 15.0
            g[off + 9] = tot_d / 15.0
            g[off + 10] = (atk_p - tot_d) / 15.0
        off += 11

        # 28 zone counts (first 28 zones of ZONE_VOCAB)
        for zi in range(28):
            zname = ZONE_VOCAB[zi]
            cnt = float((zones.get(zname) or {}).get("count", 0))
            g[off + zi] = min(cnt, 55.0) / 40.0
        off += 28

        if history is not None:
            g[off + 0] = min(history.pitched_count[actor], 40) / 40.0
            g[off + 1] = min(history.pitched_count[opp], 40) / 40.0
            g[off + 2] = min(history.pitched_resources[actor], 100) / 100.0
            g[off + 3] = min(history.pitched_resources[opp], 100) / 100.0
            g[off + 4] = min(history.damage_taken[actor], 40) / 40.0
            g[off + 5] = min(history.damage_taken[opp], 40) / 40.0
            g[off + 6] = min(history.clashes_won[actor], 10) / 10.0
            g[off + 7] = min(history.clashes_won[opp], 10) / 10.0
        off += 8

        g[off] = min(res.decisions, 1000) / 500.0
        off += 1

        # --- 1b. Tactical Resource / Equipment / Arsenal Summary (8 dims, PlayerView-only) ---
        self_res_f = float(view.get("self_res", 0))
        hand_items = (zones.get("self_hand") or {}).get("items") or []
        hand_pitch_total = 0.0
        hand_def_total = 0.0
        hand_pitch_by_oid: dict[int, float] = {}
        for it in hand_items:
            spec = self.catalog.spec_of(it.get("card_id"))
            if spec is None:
                continue
            pv = float(spec.pitch or 0)
            hand_pitch_total += pv
            hand_def_total += float(spec.defense or 0)
            if it.get("oid") is not None:
                hand_pitch_by_oid[int(it["oid"])] = pv

        def _equip_def_total(prefix: str) -> float:
            tot = 0.0
            for slot_nm in ("head", "chest", "arms", "legs"):
                for it in (zones.get(f"{prefix}_{slot_nm}") or {}).get("items") or []:
                    spec = self.catalog.spec_of(it.get("card_id"))
                    if spec is not None and spec.defense is not None:
                        tot += max(0.0, float(spec.defense) - float(it.get("minus_d", 0)))
            return tot

        self_ars_items = (zones.get("self_arsenal") or {}).get("items") or []
        ars_playable = 0.0
        ars_crush = 0.0
        ars_face_up = 0.0
        ars_crush_fd_cost: float | None = None
        for it in self_ars_items:
            spec = self.catalog.spec_of(it.get("card_id"))
            is_fd = bool(it.get("face_down", False))
            if spec is not None:
                if "block" not in spec.types:
                    ars_playable = 1.0
                if "crush" in spec.keywords:
                    ars_crush = 1.0
                    if is_fd:
                        ars_crush_fd_cost = float(spec.resource_cost)
            if not is_fd:
                ars_face_up = 1.0

        g[off + 0] = min(hand_pitch_total, 12.0) / 12.0
        g[off + 1] = min(self_res_f + hand_pitch_total, 12.0) / 12.0
        g[off + 2] = min(hand_def_total, 15.0) / 15.0
        g[off + 3] = min(_equip_def_total("self"), 10.0) / 10.0
        g[off + 4] = min(_equip_def_total("opp"), 10.0) / 10.0
        g[off + 5] = ars_playable
        g[off + 6] = ars_crush
        g[off + 7] = ars_face_up
        off += 8

        # --- 1c. Combat Keywords, Active Continuous Effects, and Lethal/Combo Flags (14 dims) ---
        atk_is_weapon = False
        if isinstance(combat, dict):
            g[off + 0] = 1.0 if combat.get("dominate") else 0.0
            g[off + 1] = 1.0 if combat.get("overpower") else 0.0
            g[off + 2] = 1.0 if combat.get("go_again") else 0.0
            g[off + 3] = 1.0 if combat.get("crush") else 0.0
            g[off + 4] = min(float(combat.get("defending_from_hand") or 0), 4.0) / 4.0
            atk_is_weapon = bool(combat.get("attack_is_weapon", False))
            g[off + 5] = 1.0 if atk_is_weapon else 0.0
        off += 6

        ae = view.get("active_effects")
        if isinstance(ae, dict):
            g[off + 0] = 1.0 if ae.get("self_next_atk_dominate") else 0.0
            g[off + 1] = max(-1.0, min(1.0, float(ae.get("self_next_atk_power_mod") or 0) / 6.0))
            g[off + 2] = 1.0 if ae.get("opp_next_atk_dominate") else 0.0
            g[off + 3] = max(-1.0, min(1.0, float(ae.get("opp_next_atk_power_mod") or 0) / 6.0))
            g[off + 4] = 1.0 if ae.get("self_cant_gain_power") else 0.0
            g[off + 5] = 1.0 if ae.get("opp_cant_gain_power") else 0.0
        off += 6

        incoming_lethal = 0.0
        if isinstance(combat, dict) and combat.get("step") in ("defend", "reaction"):
            leaking_now = max(
                0.0,
                float(combat.get("attack_power") or 0) - float(combat.get("total_defense") or 0),
            )
            if leaking_now >= self_life:
                incoming_lethal = 1.0

        hero_items = (zones.get("self_hero") or {}).get("items") or []
        hero_ready = False
        if hero_items:
            h_it = hero_items[0]
            h_spec = self.catalog.spec_of(h_it.get("card_id"))
            if h_spec is not None and h_spec.num_abilities > 0 and not bool(h_it.get("tapped", False)):
                hero_ready = True
        bravo_combo_ready = (
            1.0
            if (
                hero_ready
                and ars_crush_fd_cost is not None
                and (self_res_f + hand_pitch_total) >= (2.0 + ars_crush_fd_cost)
            )
            else 0.0
        )
        g[off + 0] = incoming_lethal
        g[off + 1] = bravo_combo_ready

        # --- 2. Entity Tokens (with ObjId -> slot index map for Pointer Head) ---
        oid_to_slot: dict[int, int] = {}
        oid_to_meta: dict[int, tuple[str, str | None, int]] = {}  # oid -> (zone, card_id, minus_d)
        cursor = 0

        def push_entity(
            *,
            zone_name: str,
            card_id: str | None,
            owner_is_me: bool,
            tapped: bool = False,
            face_down: bool = False,
            plus_p: int = 0,
            minus_d: int = 0,
            pos_norm: float = 0.0,
            oid: int | None = None,
        ) -> None:
            nonlocal cursor
            if cursor >= MAX_ENTITIES:
                return
            # Defense-in-depth I10: always mask opponent face-down cards even if a card_id
            # were ever leaked, while preserving owner-visible face-down cards (e.g. own arsenal).
            hidden_face_down = face_down and not owner_is_me
            entity_card_ids[cursor] = 0 if hidden_face_down else self.catalog.idx_of(card_id)
            feat = entity_state_feats[cursor]
            zidx = ZONE_TO_IDX.get(zone_name)
            if zidx is not None:
                feat[zidx] = 1.0
            base = len(ZONE_VOCAB)
            feat[base + 0] = 1.0 if owner_is_me else 0.0
            feat[base + 1] = 1.0 if tapped else 0.0
            feat[base + 2] = 1.0 if face_down else 0.0
            feat[base + 3] = min(plus_p, 10) / 10.0
            feat[base + 4] = min(minus_d, 10) / 10.0
            feat[base + 5] = pos_norm
            entity_mask[cursor] = True
            if oid is not None and oid not in oid_to_slot:
                oid_to_slot[oid] = cursor + 1  # 1-based; 0 = NO_OBJ
                oid_to_meta[int(oid)] = (
                    zone_name,
                    None if hidden_face_down else card_id,
                    minus_d,
                )
            cursor += 1

        # High-priority live zones first so they are never truncated
        priority_zones = (
            "self_hero",
            "self_hand",
            "self_arsenal",
            "self_weapon",
            "self_head",
            "self_chest",
            "self_arms",
            "self_legs",
            "self_permanent",
            "self_pitch",
            "combat_chain",
            "stack",
            "opp_hero",
            "opp_weapon",
            "opp_head",
            "opp_chest",
            "opp_arms",
            "opp_legs",
            "opp_permanent",
            "opp_arsenal",
            "opp_pitch",
            "self_deck",
            "self_graveyard",
            "opp_graveyard",
            "self_banished",
            "opp_banished",
        )
        for zname in priority_zones:
            zobj = zones.get(zname)
            if not isinstance(zobj, dict):
                continue
            items = zobj.get("items")
            if not isinstance(items, list):
                continue
            # Cap graveyard/banished individual tokens to 8 most recent
            capped = items[:8] if ("graveyard" in zname or "banished" in zname) else items
            total = max(len(capped), 1)
            for idx_in_z, item in enumerate(capped):
                face_down = bool(item.get("face_down", False))
                owner_val = item.get("owner")
                owner_is_me = (
                    (owner_val == actor) if owner_val is not None else zname.startswith("self_")
                )
                push_entity(
                    zone_name=zname,
                    card_id=item.get("card_id"),
                    owner_is_me=owner_is_me,
                    tapped=bool(item.get("tapped", False)),
                    face_down=face_down,
                    plus_p=int(item.get("plus_p", 0)),
                    minus_d=int(item.get("minus_d", 0)),
                    pos_norm=idx_in_z / total,
                    oid=item.get("oid"),
                )

        # Selection choices (Opt / Deck search / Discard candidates outside visible zones)
        sel_choices = view.get("selection_choices") or []
        for idx_s, item in enumerate(sel_choices):
            oid = item.get("oid")
            if oid is not None and oid in oid_to_slot:
                continue
            push_entity(
                zone_name="selection",
                card_id=item.get("card_id"),
                owner_is_me=True,
                pos_norm=idx_s / max(len(sel_choices), 1),
                oid=oid,
            )

        # Visible deck top
        deck_top = view.get("deck_top")
        if isinstance(deck_top, dict):
            oid = deck_top.get("oid")
            if oid is None or oid not in oid_to_slot:
                push_entity(
                    zone_name="deck_top",
                    card_id=deck_top.get("card_id"),
                    owner_is_me=True,
                    oid=oid,
                )

        # Self Pitch Stack bottom history tokens
        if history is not None:
            pstack = history.self_pitch_stack(actor)
            for idx_p, cid in enumerate(pstack):
                push_entity(
                    zone_name="pitch_stack",
                    card_id=cid,
                    owner_is_me=True,
                    pos_norm=idx_p / max(len(pstack), 1),
                )

        # --- 3. Legal Action Tokens (Multi-Pointer) ---
        actions = res.legal_actions[:MAX_ACTIONS]
        num_actions = len(actions)
        for i, act in enumerate(actions):
            action_mask[i] = True
            kind_str = str(act.get("kind", "other"))
            action_kinds[i] = ACTION_KIND_TO_IDX.get(kind_str, ACTION_KIND_TO_IDX["other"])
            for s_idx, key in enumerate(("obj1", "obj2", "obj3")):
                oid = act.get(key)
                if oid is not None:
                    action_obj_slots[i, s_idx] = oid_to_slot.get(int(oid), 0)

            p = action_params[i]
            p[0] = 1.0 if act.get("as_instant") else 0.0
            meld = act.get("meld_mode")
            if meld == "left":
                p[1] = 1.0
            elif meld == "right":
                p[2] = 1.0
            elif meld == "both":
                p[3] = 1.0
            rel_p = act.get("rel_player")
            if rel_p is None:
                p[4] = 1.0
            elif rel_p == "me":
                p[5] = 1.0
            else:
                p[6] = 1.0
            num_p = act.get("num_param")
            if num_p is not None:
                p[7] = 1.0
                p[8] = min(float(num_p), 20.0) / 20.0
            flag_p = act.get("flag_param")
            if flag_p is None:
                p[9] = 1.0
            elif flag_p is False:
                p[10] = 1.0
            else:
                p[11] = 1.0

            # Tactical per-action features (indices 12..17)
            oid1 = act.get("obj1")
            meta1 = oid_to_meta.get(int(oid1)) if oid1 is not None else None
            z1 = meta1[0] if meta1 is not None else ""
            spec1 = self.catalog.spec_of(meta1[1]) if meta1 is not None else None
            minus_d1 = meta1[2] if meta1 is not None else 0

            # Payability & resource surplus for plays / weapon attacks / hero-or-equip activations
            if kind_str in ("play_card", "attack_weapon", "activate_ability"):
                if kind_str == "play_card" and spec1 is not None:
                    req_cost = float(spec1.resource_cost)
                elif kind_str == "attack_weapon":
                    req_cost = float(spec1.resource_cost if (spec1 and spec1.resource_cost > 0) else 3)
                else:
                    req_cost = float(spec1.resource_cost if (spec1 and spec1.resource_cost > 0) else 2)
                excl = hand_pitch_by_oid.get(int(oid1), 0.0) if (kind_str == "play_card" and oid1 is not None) else 0.0
                avail = self_res_f + max(0.0, hand_pitch_total - excl)
                p[12] = 1.0 if avail >= req_cost else 0.0
                p[13] = max(-1.0, min(1.0, (avail - req_cost) / 6.0))
            else:
                p[12] = 1.0
                p[13] = 0.0

            p[14] = 1.0 if (spec1 is not None and "block" in spec1.types) else 0.0
            p[15] = 1.0 if z1 == "self_arsenal" else 0.0
            p[16] = 1.0 if z1 in ("self_head", "self_chest", "self_arms", "self_legs") else 0.0

            if kind_str == "defend_card" and spec1 is not None and isinstance(combat, dict):
                atk_p = float(combat.get("attack_power") or 0)
                tot_d = float(combat.get("total_defense") or 0)
                leaking = max(0.0, atk_p - tot_d)
                eff_def = max(0.0, float(spec1.defense or 0) - float(minus_d1))
                p[17] = min(eff_def, leaking) / 10.0
                p[18] = min(eff_def, 10.0) / 10.0
                is_equip_slot = z1 in ("self_head", "self_chest", "self_arms", "self_legs")
                might_gain_vs_weapon = is_equip_slot and atk_is_weapon and ("guardwell" in spec1.keywords)
                p[ZERO_DEF_EQUIPMENT] = 1.0 if (eff_def <= 0.0 and is_equip_slot and not might_gain_vs_weapon) else 0.0
                p[20] = 1.0 if leaking <= 0.0 else 0.0
                p[21] = 1.0 if (leaking >= self_life and (leaking - eff_def) < self_life) else 0.0

        return EncodedObservation(
            global_vec=g,
            entity_card_ids=entity_card_ids,
            entity_state_feats=entity_state_feats,
            entity_mask=entity_mask,
            action_kinds=action_kinds,
            action_obj_slots=action_obj_slots,
            action_params=action_params,
            action_mask=action_mask,
            num_actions=num_actions,
        )

    def encode_oracle(self, res: StepResult) -> np.ndarray:
        """Encode training-only hidden oracle summary (`[ORACLE_DIM]`). Never passed to Actor."""
        out = np.zeros(ORACLE_DIM, dtype=np.float32)
        oracle = res.oracle
        if not isinstance(oracle, dict):
            return out

        # 1. Opponent hand summary (8 dims)
        opp_hand: list[str] = oracle.get("opp_hand") or []
        red = yel = blu = tot_pitch = tot_def = max_pwr = n_dreact = n_atk = 0
        for cid in opp_hand:
            spec = self.catalog.spec_of(cid)
            if spec is None:
                continue
            p = spec.pitch or 0
            if p == 1:
                red += 1
            elif p == 2:
                yel += 1
            elif p >= 3:
                blu += 1
            tot_pitch += p
            tot_def += spec.defense or 0
            max_pwr = max(max_pwr, spec.power or 0)
            if "defense_reaction" in spec.types:
                n_dreact += 1
            if "action" in spec.types and "attack" in spec.subtypes:
                n_atk += 1
        out[0] = min(red, 6) / 6.0
        out[1] = min(yel, 6) / 6.0
        out[2] = min(blu, 6) / 6.0
        out[3] = min(tot_pitch, 15) / 15.0
        out[4] = min(tot_def, 18) / 18.0
        out[5] = min(max_pwr, 15) / 15.0
        out[6] = min(n_dreact, 4) / 4.0
        out[7] = min(n_atk, 6) / 6.0

        # 2. Opponent arsenal card (6 dims)
        opp_ars: list[str] = oracle.get("opp_arsenal") or []
        if opp_ars:
            spec = self.catalog.spec_of(opp_ars[0])
            out[8] = 1.0
            if spec is not None:
                out[9] = (spec.pitch or 0) / 3.0
                out[10] = min(spec.power or 0, 15) / 15.0
                out[11] = min(spec.defense or 0, 6) / 6.0
                out[12] = 1.0 if "defense_reaction" in spec.types else 0.0
                out[13] = 1.0 if ("action" in spec.types and "attack" in spec.subtypes) else 0.0

        # 3 & 4. Self / Opp deck top-4 summary (5 dims each)
        def _summarize_top(cids: list[str], offset: int) -> None:
            if not cids:
                return
            n = float(len(cids))
            sp = spwr = sdef = sred = sblu = 0.0
            for cid in cids:
                spec = self.catalog.spec_of(cid)
                if spec is None:
                    continue
                p = spec.pitch or 0
                sp += p / 3.0
                spwr += min(spec.power or 0, 15) / 15.0
                sdef += min(spec.defense or 0, 6) / 6.0
                if p == 1:
                    sred += 1.0
                elif p >= 3:
                    sblu += 1.0
            out[offset + 0] = sp / n
            out[offset + 1] = spwr / n
            out[offset + 2] = sdef / n
            out[offset + 3] = sred / n
            out[offset + 4] = sblu / n

        _summarize_top(oracle.get("self_deck_top4") or [], 14)
        _summarize_top(oracle.get("opp_deck_top4") or [], 19)
        return out
