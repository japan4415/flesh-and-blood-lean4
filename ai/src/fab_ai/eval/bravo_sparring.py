"""Bravo mirror sparring partner. The original teacher remains frozen for replays."""

from dataclasses import replace

from fab_ai.eval.bravo_fixed import BravoFixed


class BravoSparring(BravoFixed):
    """Use only the acting player's view. Start a fresh policy for each game."""

    def select(self, s):
        view = s.view
        zones = view["zones"]
        hand = zones["self_hand"]["items"]
        arsenal = zones["self_arsenal"]["items"]
        deck = zones["self_deck"]["count"]
        life = view["self_life"]
        combat = view.get("combat") or {}
        by_kind = {a["kind"]: a for a in s.legal_actions}

        def spec(card):
            return self.catalog.spec_of(card["card_id"])

        def funds(cards):
            return sum(spec(c).pitch or 0 for c in cards)

        # Keep the last blue in circulation when no draw can replace it.
        if "arsenal_skip" in by_kind and not deck and len(hand) == 1 and spec(hand[0]).pitch == 3:
            self.weapon = self.reaction_offered = False
            return by_kind["arsenal_skip"]["idx"]

        # A seven-point reaction can leave the two blues needed for Bravo.
        if "defend_done" in by_kind:
            damage = combat["attack_power"] - combat["total_defense"]
            if (
                not combat["dominate"]
                and 6 <= damage <= 7
                and any(c["card_id"] == "WTR_051_R" for c in hand)
                and any(spec(c).pitch >= 2 for c in hand)
            ):
                self.used = self.weapon = self.reaction_offered = False
                return by_kind["defend_done"]["idx"]

            # Civic Steps grants Quicken to the opponent. Conserve it outside
            # lethal and Crush windows, especially against a single weapon hit.
            if damage < life and (not combat["crush"] or damage < 4):
                legs = {
                    c["oid"] for c in zones["self_legs"]["items"] if c.get("card_id") == "TCC_033"
                }
                s = replace(
                    s,
                    legal_actions=[
                        a
                        for a in s.legal_actions
                        if a["kind"] != "defend_card" or a.get("obj1") not in legs
                    ],
                )

            # With the deck running out, do not trade a second card to block
            # one point. Keep a blue available to cycle through Titan's Fist.
            if (
                deck <= 7
                and life >= damage + 4
                and damage <= 2
                and combat["defending_from_hand"]
                and any(spec(c).pitch == 3 for c in hand)
            ):
                self.used = self.weapon = self.reaction_offered = False
                return by_kind["defend_done"]["idx"]

        if s.active_player == s.active_actor and "attack_weapon" in by_kind and self.plan is None:
            # Use Gauntlet before Bravo when both activations and the attack
            # are affordable. The base policy resumes after the first payment.
            if arsenal and "crush" in spec(arsenal[0]).keywords:
                ready = {
                    a.get("obj1"): a for a in s.legal_actions if a["kind"] == "activate_ability"
                }
                if funds(hand) + view["self_res"] >= 5 + spec(arsenal[0]).resource_cost and any(
                    c["oid"] in ready for c in zones["self_hero"]["items"]
                ):
                    for arm in zones["self_arms"]["items"]:
                        if arm["card_id"] == "MPG_007" and arm["oid"] in ready:
                            self.weapon = self.reaction_offered = False
                            return ready[arm["oid"]]["idx"]

            blue = [c for c in hand if spec(c).pitch == 3]
            if blue and not arsenal:
                # On turn one the opponent replenishes their hand. On later
                # turns compare a plain attack with an attack that sets up Crush.
                def can_reserve(card):
                    return (
                        "crush" in spec(card).keywords
                        and any(c["oid"] != card["oid"] for c in blue)
                        and (spec(card).pitch < 3 or spec(card).resource_cost <= 4)
                    )

                setup = any(can_reserve(c) for c in hand)
                heavy = any(
                    spec(c).power
                    and spec(c).power >= 7
                    and funds(hand) - spec(c).pitch >= spec(c).resource_cost
                    for c in hand
                )
                if (
                    setup
                    and view["opp_life"] > 2
                    and deck >= 3
                    and (s.turn == 1 or not heavy or len(hand) == 2)
                ) or (deck <= 4 and life >= 6 and not heavy):
                    self.weapon = True
                    self.reaction_offered = False
                    self.opening_chosen = True
                    return by_kind["attack_weapon"]["idx"]

        return super().select(s)
