"""Pitch memory for Bravo mirrors. Observe only committed bridge steps."""

from collections import Counter
from itertools import combinations

from fab_ai.eval.bravo_sparring import BravoSparring

UNKNOWN = ""
REACTION = "WTR_051_R"


def remove(cards, card):
    rest = list(cards)
    rest.remove(card)
    return tuple(rest)


class PitchMemory:
    """Unordered opponent returns. Keep partial draws paired with the remaining bag."""

    def __init__(self):
        self.own = []
        self.groups = []
        self.states = {((), ())}
        self.pitch = Counter()
        self.top = 0
        self.boulder = False
        self.chain = set()
        self.turn = None
        self.hand_size = self.deck_size = self.returned = 0

    @property
    def hands(self):
        return {hand for hand, _ in self.states}

    def _draw(self):
        if self.top:
            self.top -= 1
            self.states = {((UNKNOWN,) + h, bag) for h, bag in self.states}
            return
        if not self.groups:
            self.groups.append((UNKNOWN,))
        if not next(iter(self.states))[1]:
            group = self.groups.pop(0)
            self.states = {(h, group) for h, _ in self.states}
        self.states = {
            (tuple(sorted((*h, c))), remove(bag, c)) for h, bag in self.states for c in set(bag)
        }

    def _spend(self, count, visible):
        if not count:
            return
        choices = set()
        for h, bag in self.states:
            for spent in combinations(h, count):
                need = Counter(visible) - Counter(spent)
                if need.total() <= spent.count(UNKNOWN):
                    choices.add((tuple((Counter(h) - Counter(spent)).elements()), bag))
        self.states = choices or {
            ((UNKNOWN,) * (self.hand_size - count), bag) for _, bag in self.states
        }

    def observe(self, s, seat):
        """Use only counts, public pitch and defense cards, and our own bottom events."""
        z = s.view["zones"]
        ours, opp = ("self_", "opp_") if s.active_actor == seat else ("opp_", "self_")
        own_size = z[ours + "deck"]["count"]
        size = z[opp + "deck"]["count"]
        hand = z[opp + "hand"]["count"]
        pitch = Counter(c["card_id"] for c in z[opp + "pitch"]["items"])
        chain = {
            c["oid"]: c["card_id"]
            for c in z["combat_chain"]["items"]
            if c["owner"] != seat and not c.get("face_down") and c.get("card_id")
        }
        if (
            self.turn is None
            or s.rolled_back
            or any(
                e["kind"] in ("deck_shuffled", "deck_prefix_shuffled", "opted") for e in s.events
            )
        ):
            self.own = [UNKNOWN] * own_size
            self.top = 0
            self.groups = [(UNKNOWN,) * size] if size else []
            self.states = {((UNKNOWN,) * hand, ())}
            self.returned = 0
            self.pitch = pitch
        else:
            for e in s.events:
                if e.get("owner") == seat and e["kind"] == "self_deck_bottom":
                    # The bridge uses the same event for Boulder Drop (top).
                    card = e.get("card_id") or UNKNOWN
                    if e.get("detail") == "hand_to_deck":
                        self.own.insert(0, card)
                    else:
                        self.own.append(card)
            self.own = (
                self.own[-own_size:]
                if own_size and own_size <= len(self.own)
                else [UNKNOWN] * own_size
            )

            draws = sum(e["kind"] == "drawn" and e.get("owner") == 1 - seat for e in s.events)
            increase = size - self.deck_size + draws
            # Boulder Drop moves a hidden hand card to the TOP, outside pitch.
            if self.boulder and increase > 0 and self.hand_size + draws > hand:
                self.top += 1
                increase -= 1
            self.returned += increase
            if s.turn != self.turn:
                if self.returned:
                    group = tuple(sorted(self.pitch.elements()))
                    if self.returned > 0:
                        self.groups.append(
                            group if len(group) == self.returned else (UNKNOWN,) * self.returned
                        )
                    else:
                        self.top = 0
                        self.groups = [(UNKNOWN,) * (size + draws)]
                        self.states = {(h, ()) for h in self.hands}
                self.returned = 0
                self.pitch = Counter()
            spent = self.hand_size + draws - hand
            visible = list((pitch - self.pitch).elements())
            if s.active_player == seat:
                visible.extend(chain[k] for k in chain.keys() - self.chain)
            if 0 <= spent <= self.hand_size:
                self._spend(spent, visible if len(visible) <= spent else [])
                for _ in range(draws):
                    self._draw()
            else:
                self.top = 0
                self.groups = [(UNKNOWN,) * size] if size else []
                self.states = {((UNKNOWN,) * hand, ())}
            self.pitch |= pitch
        self.boulder = s.active_player == seat and any(
            x.get("card_id") in ("TCC_039_Y", "TCC_044_B", "APS_008_R") and x.get("owner") == seat
            for x in z["combat_chain"]["items"]
        )
        self.chain = set(chain)
        self.hand_size, self.deck_size, self.turn = hand, size, s.turn


class BravoPitch(BravoSparring):
    def __init__(self, catalog):
        super().__init__(catalog)
        self.memory = PitchMemory()
        self.extra_blocks = 0
        self.inferred = 0

    def select(self, s):
        if self.memory.hand_size and all(UNKNOWN not in h for h in self.memory.hands):
            self.inferred += 1
        i = super().select(s)
        v = s.view
        c = v.get("combat") or {}
        if s.legal_actions[i]["kind"] != "defend_done" or c["dominate"]:
            return i
        damage = c["attack_power"] - c["total_defense"]
        if not (0 < damage <= 2 and c["defending_from_hand"]):
            return i

        spec = self.catalog.spec_of

        # Estimate a possible Bravo activation after the opponent sets arsenal.
        def threat(h):
            return max(
                (spec(x).power + 2 for x in h if x and "crush" in spec(x).keywords), default=0
            )

        power = min(map(threat, self.memory.hands))
        if not power:
            return i
        upcoming = self.memory.own[:4]
        defense = max((spec(x).defense or 0 for x in upcoming if x), default=3)
        if REACTION in upcoming or not (
            v["self_life"] - damage <= power - defense < v["self_life"]
        ):
            return i
        # Keep two blues for the counterattack. Prefer spending a redundant copy.
        hand = v["zones"]["self_hand"]["items"]
        blocks = {a["obj1"]: a["idx"] for a in s.legal_actions if a["kind"] == "defend_card"}
        arsenal = {x["card_id"] for x in v["zones"]["self_arsenal"]["items"]}
        for card in sorted(hand, key=lambda x: x["card_id"] not in arsenal):
            if (
                card["oid"] in blocks
                and (spec(card["card_id"]).defense or 0) >= damage
                and sum(spec(x["card_id"]).pitch == 3 for x in hand if x != card) >= 2
            ):
                self.extra_blocks += 1
                return blocks[card["oid"]]
        return i
