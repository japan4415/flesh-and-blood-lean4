"""Bravo mirror planning with public pitch history and small hand searches."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, permutations

from fab_ai.eval.bravo_pitch import REACTION, UNKNOWN, BravoPitch


@dataclass(frozen=True)
class Attack:
    index: int
    oid: int
    cost: int
    power: int
    dominate: bool = False
    crush: bool = False
    weapon: bool = False
    card: str = ""


def partitions(cards):
    """Every choice of physical cards, including duplicate copies."""
    for n in range(len(cards) + 1):
        for indices in combinations(range(len(cards)), n):
            yield (
                tuple(cards[i] for i in indices),
                tuple(c for i, c in enumerate(cards) if i not in indices),
            )


class BravoPlanner(BravoPitch):
    def __init__(self, catalog):
        super().__init__(catalog)
        self.stats = Counter()
        self.follow = None

    def funds(self, cards):
        return sum(self.catalog.spec_of(c).pitch or 0 for c in cards if c)

    def counter(self, hand, resources, arsenal):
        """Best affordable printed attack, or a weapon/estimated arsenal attack."""
        spec = self.catalog.spec_of
        total = self.funds(hand) + resources
        power = 4 if total >= 3 else 0
        if arsenal and total >= 5:
            power = 8
        for c in hand:
            if c and spec(c).power and total - spec(c).pitch >= spec(c).resource_cost:
                power = max(power, spec(c).power)
        return power

    def responses(self, hand, resources, dominate):
        """Ordinary hand blocks, then at most one paid red Staunch Response."""
        spec = self.catalog.spec_of
        for blocks, kept in partitions(hand):
            if REACTION in blocks or (dominate and len(blocks) > 1):
                continue
            defense = sum(spec(c).defense or 0 for c in blocks)
            yield defense, kept, resources
            if REACTION not in kept or (dominate and blocks):
                continue
            pay = list(kept)
            pay.remove(REACTION)
            for pitched, rest in partitions(pay):
                available = resources + self.funds(pitched)
                for price, bonus in ((2, 7), (6, 10)):
                    if available >= price and all(
                        available - spec(c).pitch < price for c in pitched
                    ):
                        yield defense + bonus, rest, available - price

    def pressure(self, line, hand, resources, life, arsenal=False, penalty=0):
        """Worst response for this hand. Floating resources expire before the counter."""
        if not line:
            power = max(0, self.counter(hand, 0, arsenal) - penalty)
            return -0.65 * power - 0.25 * len(hand)
        attack, *tail = line
        scores = []
        for block, kept, left in self.responses(hand, resources, attack.dominate):
            hit = max(0, attack.power - block)
            if hit >= life:
                scores.append(100 + len(tail))
                continue
            next_hands = [kept]
            next_arsenal = arsenal
            next_penalty = penalty
            bonus = 0
            if attack.crush and hit >= 4:
                if attack.card in ("TCC_039_Y", "TCC_044_B", "APS_008_R") and kept:
                    # The defender chooses which hand card goes on top.
                    next_hands = [kept[:j] + kept[j + 1 :] for j in range(len(kept))]
                elif attack.card in ("WTR_066_R", "WTR_068_B"):
                    next_penalty += 2
                elif attack.card in ("WTR_050_B", "MPG_032_R"):
                    next_arsenal = False
                    bonus = int(arsenal)
                else:
                    bonus = 0.5
            for rest in next_hands:
                scores.append(
                    hit
                    + bonus
                    + self.pressure(tail, rest, left, life - hit, next_arsenal, next_penalty)
                )
        return min(scores)

    def return_score(self, order):
        """Prefer payable Crush hands and blue sources near the next redraw boundary."""
        spec = self.catalog.spec_of
        deck = tuple(self.memory.own) + order
        score = 0
        # Draws vary with retained cards. Include adjacent offsets as well.
        for offset, weight in ((0, 2), (1, 1), (2, 1), (3, 1)):
            start = max(0, len(self.memory.own) - 3)
            for end in range(start + 1, len(deck) + 1):
                if (end + offset) % 4 and end != len(deck):
                    continue
                left = end - ((end + offset - 1) % 4 + 1)
                h = tuple(c for c in deck[max(0, left) : end] if c)
                if not h or end <= len(self.memory.own):
                    continue
                budget = self.funds(h)
                best = max(
                    (
                        spec(c).power + 2 * ("crush" in spec(c).keywords)
                        for c in h
                        if spec(c).power and budget - spec(c).pitch >= spec(c).resource_cost
                    ),
                    default=0,
                )
                score += (
                    weight
                    * (best + 2 * (budget >= 3) + 2 * (REACTION in h and budget >= 3))
                    / (end + 4)
                )
        return score

    def order_pitch(self, s, actions):
        ids = {x["oid"]: x["card_id"] for x in s.view["zones"]["self_pitch"]["items"]}
        best = max(
            permutations(actions),
            key=lambda seq: self.return_score(tuple(ids[a["obj1"]] for a in seq)),
        )
        return best[0]["idx"]

    def lines(self, s, weapon):
        v = s.view
        z = v["zones"]
        cards = {
            x["oid"]: x["card_id"]
            for zone in ("self_hand", "self_arsenal")
            for x in z[zone]["items"]
        }
        hand = {x["oid"]: x["card_id"] for x in z["self_hand"]["items"]}
        attacks = [Attack(weapon["idx"], weapon["obj1"], 3, 3, weapon=True)]
        for a in s.legal_actions:
            oid = a.get("obj1")
            if a["kind"] == "play_card" and oid in cards:
                c = self.catalog.spec_of(cards[oid])
                if c.power:
                    attacks.append(
                        Attack(
                            a["idx"],
                            oid,
                            c.resource_cost,
                            c.power,
                            "dominate" in c.keywords,
                            "crush" in c.keywords,
                            card=cards[oid],
                        )
                    )
        twice = v["self_ap"] >= 2 or any(
            x.get("card_id") == "WTR_225" for x in z["self_permanent"]["items"]
        )
        for n in range(1, 3 if twice else 2):
            for line in permutations(attacks, n):
                used = {a.oid for a in line}
                pay = [c for i, c in hand.items() if i not in used]
                if self.funds(pay) + v["self_res"] < sum(a.cost for a in line):
                    continue
                bonus = any(self.catalog.spec_of(c).resource_cost >= 3 for c in pay)
                yield tuple(
                    Attack(a.index, a.oid, 3, 4, weapon=True) if a.weapon and bonus else a
                    for a in line
                )

    def select(self, s):
        if self.follow and (self.follow[0] != s.turn or s.rolled_back):
            self.follow = None
        actions = s.legal_actions
        returns = [a for a in actions if a["kind"] == "pitch_return_pick"]
        if len(returns) > 1:
            self.stats["return_choices"] += 1
            choice = self.order_pitch(s, returns)
            self.stats["reordered"] += int(choice != returns[0]["idx"])
            return choice
        planned = self.plan
        base = super().select(s)
        if s.active_player != s.active_actor:
            return base
        if self.follow:
            _, second = self.follow
            if actions[base]["kind"] == "pitch_card" and actions[base].get("obj1") == second.oid:
                options = [
                    a for a in actions if a["kind"] == "pitch_card" and a["obj1"] != second.oid
                ]
                if options:
                    hand = {x["oid"]: x["card_id"] for x in s.view["zones"]["self_hand"]["items"]}
                    return max(options, key=lambda a: self.funds([hand[a["obj1"]]]))["idx"]
            kind = "attack_weapon" if second.weapon else "play_card"
            if s.view["self_ap"] and actions[base]["kind"] in (
                "pass",
                "play_card",
                "attack_weapon",
                "activate_ability",
            ):
                for a in actions:
                    if a["kind"] == kind and a.get("obj1") == second.oid:
                        self.follow = self.plan = None
                        self.weapon = second.weapon
                        self.stats["followed"] += 1
                        return a["idx"]
            return base
        weapon = next((a for a in actions if a["kind"] == "attack_weapon"), None)
        if (
            not weapon
            or planned
            or s.turn == 1
            or actions[base]["kind"] not in ("play_card", "attack_weapon")
        ):
            return base
        hands = self.memory.hands
        if not hands:
            return base
        v = s.view
        mana = v["opp_res"]
        lines = list(self.lines(s, weapon))
        if len(lines) < 2:
            return base
        multi = any(len(line) > 1 for line in lines)
        if any(UNKNOWN in h for h in hands):
            if not multi and not any(REACTION in h for h in hands):
                return base
            # For unknown slots, stress-test both a red and a blue 3-block.
            hands = {
                tuple(c or proxy for c in h) for h in hands for proxy in ("WTR_066_R", "WTR_068_B")
            }
            self.stats["estimated"] += 1
        self.stats["evaluated"] += 1
        reaction = any(REACTION in h and mana + self.funds(h) - 1 >= 2 for h in hands)
        self.stats["paid_response_possible"] += int(reaction)
        self.stats["orders"] += int(multi)

        def value(line):
            score = min(
                self.pressure(
                    line, h, mana, v["opp_life"], bool(v["zones"]["opp_arsenal"]["count"])
                )
                for h in hands
            )
            # Preserve a prepared follow-up when the opponent can blank the big hit.
            if (
                reaction
                and line[0].weapon
                and len(line) == 1
                and actions[base]["kind"] == "attack_weapon"
            ):
                score += 1
            return score, int(line[0].crush and len(line) > 1), int(line[0].index == base)

        best = max(lines, key=value)
        if len(best) > 1:
            self.stats["two_attacks"] += 1
            self.follow = (s.turn, best[1])
        first = best[0]
        if first.index != base:
            self.stats["changed"] += 1
            self.stats["changed_vs_response"] += int(reaction)
        self.weapon = first.weapon
        return first.index
