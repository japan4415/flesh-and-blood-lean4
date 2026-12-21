"""Search resource-only pitch sequences in the Bravo mirror."""

from itertools import permutations

from fab_ai.eval.bravo_pitch import REACTION
from fab_ai.eval.bravo_planner import BravoPlanner


def payments(gains, need):
    """Yield each ordered payment once. Payment stops on reaching the cost."""
    if need <= 0:
        yield (), -need
        return
    for oid, gain in gains.items():
        rest = {k: v for k, v in gains.items() if k != oid}
        for tail, surplus in payments(rest, need - gain):
            yield (oid, *tail), surplus


class BravoPayment(BravoPlanner):
    def select(self, s):
        base = super().select(s)
        choices = {a["obj1"]: a["idx"] for a in s.legal_actions if a["kind"] == "pitch_card"}
        if len(choices) < 2 or base not in choices.values():
            return base
        v = s.view
        progress = v.get("decision_progress") or {}
        if progress.get("kind") != "payment" or progress.get("chi"):
            return base
        gains = {oid: progress["gains"][str(oid)]["resources"] for oid in choices}
        need = progress["resources"] - v["self_res"]
        if need <= 0 or sum(gains.values()) < need:
            return base
        z = v["zones"]
        hand = {c["oid"]: c["card_id"] for c in z["self_hand"]["items"]}
        arsenal = {c["oid"]: c["card_id"] for c in z["self_arsenal"]["items"]}
        pitch = tuple(c["card_id"] for c in z["self_pitch"]["items"])
        source = ((v.get("prompt_context") or {}).get("source") or {}).get("card_id")
        defending = s.active_player != s.active_actor
        spec = self.catalog.spec_of
        reserved = {self.plan}
        target = hand.get(self.plan) or arsenal.get(self.plan)
        later = spec(target).resource_cost if target else 0
        if self.follow:
            _, second = self.follow
            reserved.add(second.oid)
            later += second.cost
        if source == "MPG_007" and not target and arsenal:
            later += 2 + spec(next(iter(arsenal.values()))).resource_cost

        exposed = (
            source == "ELE_202"
            and v["opp_life"] == 4
            and not z["opp_hand"]["count"]
            and not z["opp_arsenal"]["count"]
            and not any(
                (spec(c["card_id"]).defense or 0) > (c.get("minus_d") or 0)
                for zone in ("opp_head", "opp_chest", "opp_arms", "opp_legs", "opp_weapon")
                for c in z.get(zone, {}).get("items", [])
                if c.get("card_id")
            )
        )

        def score(payment):
            paid, surplus = payment
            kept = [c for oid, c in hand.items() if oid not in paid]
            available = sum(gains[i] for i in gains if i not in paid and i not in reserved)
            intact = reserved.isdisjoint(paid)
            affordable = available + surplus >= later
            # The opponent's turn ends before we can counterattack.
            attack = 0
            if defending:
                attack = self.counter(kept, 0, False)
                for card in arsenal.values():
                    a = spec(card)
                    if a.power and self.funds(kept) >= a.resource_cost:
                        bonus = (
                            2
                            if "crush" in a.keywords and self.funds(kept) >= a.resource_cost + 2
                            else 0
                        )
                        attack = max(attack, a.power + bonus)
            returned = pitch + tuple(hand[i] for i in paid)
            fist = source == "ELE_202" and any(spec(c).resource_cost >= 3 for c in returned)
            # Spend an extra card for a fourth point only against an exposed hero.
            finish = fist and exposed
            reserve = max(
                (spec(c).power or 0 for c in kept if "crush" in spec(c).keywords), default=0
            )
            waste = surplus if defending else max(0, surplus - later)
            return (
                intact and affordable,
                intact,
                finish,
                attack,
                len(kept),
                fist,
                REACTION in kept,
                reserve,
                -waste,
                max(self.return_score(order) for order in set(permutations(returned))),
                choices[paid[0]] == base,
            )

        options = list(payments(gains, need))
        best = max(options, key=score)[0]
        choice = choices[best[0]]
        self.stats["payment_choices"] += 1
        self.stats["payment_sequences"] += len(options)
        if choice != base:
            self.stats["payment_changes"] += 1
            if defending:
                self.stats["defense_changes"] += 1
            elif source == "ELE_202":
                self.stats["weapon_changes"] += 1
        return choice
