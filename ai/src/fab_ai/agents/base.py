"""Agent protocol, RandomBot, and data-driven GreedyHeuristicBot for Flesh and Blood."""

from __future__ import annotations

import random
from typing import Protocol

from fab_ai.cards.catalog import CardCatalog, CardSpec
from fab_ai.encoding.history import HistoryTracker
from fab_ai.env.backend import StepResult


class Agent(Protocol):
    """Any agent capable of choosing an index in `res.legal_actions`."""

    def select_action(
        self, res: StepResult, history: HistoryTracker | None = None
    ) -> int: ...


class RandomBot:
    """Uniform random legal action selector."""

    def __init__(self, seed: int = 0) -> None:
        self._rng = random.Random(seed)

    def select_action(
        self, res: StepResult, history: HistoryTracker | None = None
    ) -> int:
        return self._rng.randrange(res.num_actions)


class GreedyHeuristicBot:
    """Data-driven Flesh and Blood heuristic baseline using `CardCatalog`.

    Strategy principles (format/hero agnostic):
    - Priority: prefer playable attacks (checking total pitchable hand resources + floating
      resources so we avoid wasteful unpayable announcements), then weapon attacks, then
      productive abilities, then pass.
    - Pitch: pitch highest-pitch (blue 3 -> yellow 2 -> red 1) and lowest-power cards first.
    - Defend: block lethal damage aggressively; otherwise block efficiently (avoiding heavy
      overblock, preferring defense/block cards or high-defense low-offense cards while
      preserving at least 1-2 cards to counter-attack).
    - Arsenal: tuck an attack/reaction card into arsenal rather than skipping.
    - Pitch return: put high-pitch blues or high-power reds onto deck bottom cleanly.
    """

    def __init__(self, catalog: CardCatalog) -> None:
        self.catalog = catalog

    def _oid_to_meta(self, res: StepResult) -> dict[int, tuple[CardSpec, str, int]]:
        """Map `oid -> (CardSpec, zone_name, minus_d)` across all visible zones."""
        out: dict[int, tuple[CardSpec, str, int]] = {}
        view = res.view or {}
        zones = view.get("zones") or {}
        for zname, zobj in zones.items():
            if not isinstance(zobj, dict):
                continue
            for item in zobj.get("items") or []:
                oid = item.get("oid")
                cid = item.get("card_id")
                if oid is not None and cid:
                    spec = self.catalog.spec_of(cid)
                    if spec is not None:
                        out[int(oid)] = (spec, str(zname), int(item.get("minus_d", 0)))
        for item in view.get("selection_choices") or []:
            oid = item.get("oid")
            cid = item.get("card_id")
            if oid is not None and cid:
                spec = self.catalog.spec_of(cid)
                if spec is not None:
                    out[int(oid)] = (spec, "selection", 0)
        return out

    def _oid_to_spec(self, res: StepResult) -> dict[int, CardSpec]:
        return {oid: meta[0] for oid, meta in self._oid_to_meta(res).items()}

    def _hand_specs(self, res: StepResult) -> list[tuple[int, CardSpec]]:
        view = res.view or {}
        hand = ((view.get("zones") or {}).get("self_hand") or {}).get("items") or []
        out: list[tuple[int, CardSpec]] = []
        for item in hand:
            oid = item.get("oid")
            spec = self.catalog.spec_of(item.get("card_id"))
            if oid is not None and spec is not None:
                out.append((int(oid), spec))
        return out

    def _max_payable_resources(self, res: StepResult, exclude_oid: int | None = None) -> int:
        view = res.view or {}
        floating = int(view.get("self_res", 0))
        pitch_sum = sum(
            spec.pitch or 0
            for oid, spec in self._hand_specs(res)
            if oid != exclude_oid and spec.pitch is not None
        )
        return floating + pitch_sum

    def select_action(
        self, res: StepResult, history: HistoryTracker | None = None
    ) -> int:
        actions = res.legal_actions
        if len(actions) <= 1:
            return 0

        kinds = {str(a.get("kind")) for a in actions}
        oid_meta = self._oid_to_meta(res)
        oid_map = {oid: m[0] for oid, m in oid_meta.items()}
        view = res.view or {}

        # 1. Pitch payment
        if "pitch_card" in kinds:
            best_i = 0
            best_score = -1e9
            for i, a in enumerate(actions):
                if a.get("kind") == "pitch_card":
                    spec = oid_map.get(int(a["obj1"])) if a.get("obj1") is not None else None
                    pitch_v = (spec.pitch or 0) if spec else 0
                    pwr = (spec.power or 0) if spec else 0
                    # Prefer higher pitch (blue=3), break ties by lower attack power
                    score = pitch_v * 10.0 - pwr * 0.5
                    if score > best_score:
                        best_score = score
                        best_i = i
            if best_score > -1e8:
                return best_i
            return 0

        # 2. Defend step (respects minus_d, Dominate lethal survival, and Crush thresholds)
        if "defend_done" in kinds or "defend_card" in kinds:
            combat = view.get("combat") or {}
            atk_p = int(combat.get("attack_power") or 0)
            tot_d = int(combat.get("total_defense") or 0)
            incoming = max(0, atk_p - tot_d)
            has_dom = bool(combat.get("dominate", False))
            has_crush = bool(combat.get("crush", False))
            atk_is_weapon = bool(combat.get("attack_is_weapon", False))
            def_from_hand = int(combat.get("defending_from_hand") or 0)
            self_life = int(view.get("self_life", 20))
            hand_len = len(self._hand_specs(res))
            done_idx = next((i for i, a in enumerate(actions) if a.get("kind") == "defend_done"), 0)

            if incoming <= 0:
                return done_idx

            lethal = incoming >= self_life
            crush_threat = has_crush and incoming >= 4
            best_i = done_idx
            best_score = 0.0  # defending must beat stopping at 0.0

            for i, a in enumerate(actions):
                if a.get("kind") != "defend_card":
                    continue
                oid = int(a["obj1"]) if a.get("obj1") is not None else -1
                meta = oid_meta.get(oid)
                if meta is None:
                    continue
                spec, zname, minus_d = meta
                eff_def = max(0, (spec.defense or 0) - minus_d)
                is_equip = "equipment" in spec.types
                # Guardwell helm (e.g. Blade Beckoner) can gain +1 vs weapon attacks
                if eff_def <= 0 and not (is_equip and atk_is_weapon and "guardwell" in spec.keywords):
                    continue
                if eff_def <= 0:
                    eff_def = 1
                is_block = "block" in spec.types
                from_hand = zname == "self_hand"
                blocked = min(incoming, eff_def)
                overblock = max(0, eff_def - incoming)

                if lethal:
                    survives = (incoming - eff_def) < self_life
                    score = blocked * 10.0 + (25.0 if survives else 0.0) - overblock * 0.2
                    # Under Dominate we only get 1 hand card, so pick the highest-defense card!
                    if has_dom and from_hand and def_from_hand == 0:
                        score += eff_def * 8.0
                    if is_equip:
                        score += 2.0
                else:
                    # Do not waste a full hand card or scarce equipment to block 1 non-Crush damage
                    if incoming <= 1 and not crush_threat and self_life > 5:
                        continue
                    # Save equipment unless facing Dominate/Crush or preventing >=2 damage
                    if is_equip and not has_dom and not crush_threat and blocked < 2 and self_life > 8:
                        continue
                    if not is_equip and not is_block and hand_len <= 1 and incoming < 6 and not crush_threat:
                        continue
                    score = blocked * 2.5 - overblock * 1.8
                    if crush_threat and (incoming - eff_def) < 4:
                        score += 4.5
                    if has_dom and from_hand and def_from_hand == 0:
                        score += eff_def * 2.0
                    if is_block:
                        score += 2.5
                    elif is_equip:
                        score += 1.0 if (has_dom or crush_threat or blocked >= 2) else -2.0
                    else:
                        pwr = spec.power or 0
                        score -= pwr * 0.35
                if score > best_score:
                    best_score = score
                    best_i = i
            return best_i

        # 3. Arsenal decision
        if "arsenal_put" in kinds:
            best_i = next((i for i, a in enumerate(actions) if a.get("kind") == "arsenal_skip"), 0)
            best_score = -1e9
            for i, a in enumerate(actions):
                if a.get("kind") == "arsenal_put":
                    spec = oid_map.get(int(a["obj1"])) if a.get("obj1") is not None else None
                    pwr = (spec.power or 0) if spec else 0
                    is_dr = spec is not None and "defensereaction" in spec.types
                    is_atk = spec is not None and "attack" in spec.subtypes
                    score = (pwr + 4.0 if is_atk else 0.0) + (8.0 if is_dr else 0.0) + 1.0
                    if score > best_score:
                        best_score = score
                        best_i = i
            return best_i

        # 4. Priority window (playCard / attackWeapon / activateAbility / pass)
        if "pass" in kinds:
            pass_idx = next((i for i, a in enumerate(actions) if a.get("kind") == "pass"), 0)
            best_i = pass_idx
            best_score = 0.0  # must be strictly positive to beat passing

            combat = view.get("combat")
            in_reaction = isinstance(combat, dict) and combat.get("step") == "reaction"
            incoming_dmg = 0
            if isinstance(combat, dict):
                incoming_dmg = max(
                    0, int(combat.get("attack_power") or 0) - int(combat.get("total_defense") or 0)
                )
            ae = view.get("active_effects") or {}
            next_atk_dom = bool(ae.get("self_next_atk_dominate", False))
            zones = view.get("zones") or {}
            ars_items = (zones.get("self_arsenal") or {}).get("items") or []
            ars_crush_spec: CardSpec | None = None
            for ait in ars_items:
                if not bool(ait.get("face_down", False)):
                    continue
                aspec = self.catalog.spec_of(ait.get("card_id"))
                if aspec is not None and "crush" in aspec.keywords and "attack" in aspec.subtypes:
                    ars_crush_spec = aspec
                    break

            for i, a in enumerate(actions):
                k = a.get("kind")
                oid = int(a["obj1"]) if a.get("obj1") is not None else None
                meta = oid_meta.get(oid) if oid is not None else None
                spec = meta[0] if meta is not None else None
                zname = meta[1] if meta is not None else ""

                if k == "play_card":
                    if spec is None:
                        continue
                    max_res = self._max_payable_resources(res, exclude_oid=oid)
                    if spec.resource_cost > max_res:
                        continue  # Avoid unpayable play announcements
                    if "defensereaction" in spec.types:
                        if in_reaction and incoming_dmg > 0:
                            def_v = spec.defense or 4
                            score = min(incoming_dmg, def_v) * 3.0 - spec.resource_cost * 0.5
                        else:
                            continue
                    elif "attackreaction" in spec.types:
                        score = 6.0 - spec.resource_cost * 0.5
                    elif "attack" in spec.subtypes:
                        pwr = spec.power or 0
                        go_again_bonus = 2.0 if "goagain" in spec.keywords else 0.0
                        crush_bonus = 1.5 if "crush" in spec.keywords else 0.0
                        # Strongly prioritize playing the Arsenal Crush attack right after Hero Dominate buff!
                        ars_dom_bonus = (
                            14.0
                            if (next_atk_dom and zname == "self_arsenal" and "crush" in spec.keywords)
                            else 0.0
                        )
                        score = pwr * 2.0 + go_again_bonus + crush_bonus + ars_dom_bonus - spec.resource_cost * 0.6
                    else:
                        score = 3.0 - spec.resource_cost * 0.5
                    if score > best_score:
                        best_score = score
                        best_i = i

                elif k == "attack_weapon":
                    # Titan's Fist costs 3 resources for 3-4 power; use when affordable & better than passing
                    max_res = self._max_payable_resources(res)
                    req = spec.resource_cost if (spec and spec.resource_cost > 0) else 3
                    if max_res >= req:
                        pwr = (spec.power or 3) if spec else 3
                        score = pwr * 1.8 - req * 0.4
                        if score > best_score:
                            best_score = score
                            best_i = i

                elif k == "activate_ability":
                    # Hero Dominate/Crush setup (e.g. Bravo): activate when Arsenal Crush + 2 res is payable!
                    max_res = self._max_payable_resources(res)
                    if not in_reaction and spec is not None and "hero" in spec.types:
                        if (
                            not next_atk_dom
                            and ars_crush_spec is not None
                            and max_res >= (2 + ars_crush_spec.resource_cost)
                        ):
                            score = (ars_crush_spec.power or 6) * 2.5 + 10.0
                            if score > best_score:
                                best_score = score
                                best_i = i
                    elif max_res >= 2 and not in_reaction:
                        score = 2.0
                        if score > best_score:
                            best_score = score
                            best_i = i

            return best_i

        # 5. Optional yes/no ("you may") -> generally take positive optional triggers
        if "pick_may" in kinds:
            for i, a in enumerate(actions):
                if a.get("kind") == "pick_may" and a.get("flag_param") is True:
                    return i

        # 6. Opt: keep high-power red or high-pitch blue on top
        if "opt_pick" in kinds:
            for i, a in enumerate(actions):
                if a.get("kind") == "opt_pick":
                    oid = int(a["obj1"]) if a.get("obj1") is not None else -1
                    spec = oid_map.get(oid)
                    want_top = spec is not None and ((spec.power or 0) >= 6 or (spec.pitch or 0) == 3)
                    if a.get("flag_param") is want_top:
                        return i

        # 7. Pitch return order: prefer putting blues first
        if "pitch_return_pick" in kinds:
            best_i = 0
            best_p = -1
            for i, a in enumerate(actions):
                if a.get("kind") == "pitch_return_pick" and a.get("obj1") is not None:
                    spec = oid_map.get(int(a["obj1"]))
                    pv = (spec.pitch or 0) if spec else 0
                    if pv > best_p:
                        best_p = pv
                        best_i = i
            return best_i

        # Fallback: first non-cancel action
        for i, a in enumerate(actions):
            if a.get("kind") != "cancel_play":
                return i
        return 0
