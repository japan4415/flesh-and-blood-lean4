"""Frozen Bravo mirror policy used in games 141–340. Create one instance per game."""

import itertools


class BravoFixed:
    def __init__(self, catalog):
        self.catalog = catalog
        self.opening_chosen = self.weapon = self.reaction_offered = self.used = False
        self.plan = None

    def select(self, s):
        x = self._choose(s)
        v = s.view
        c = v.get("combat") or {}
        h = v["zones"]["self_hand"]["items"]
        kinds = {a["kind"]: a for a in s.legal_actions}
        if "defend_done" in kinds:
            self.used = False
            if (
                s.turn >= 20
                and not c["dominate"]
                and 4 <= c["attack_power"] <= 7
                and c["total_defense"] == 0
                and any(r["card_id"] == "WTR_051_R" for r in h)
                and sum(self.catalog.spec_of(r["card_id"]).pitch == 3 for r in h) >= 2
            ):
                x = kinds["defend_done"]
        reds = {
            r["oid"]
            for z in v["zones"].values()
            for r in z.get("items", [])
            if r.get("card_id") == "WTR_051_R"
        }
        self.reaction_offered = any(
            a["kind"] == "play_card" and a.get("obj1") in reds for a in s.legal_actions
        )
        if s.active_player != s.active_actor and x["kind"] == "play_card" and x.get("obj1") in reds:
            if self.used and "pass" in kinds:
                x = kinds["pass"]
            else:
                self.used = True
        self.weapon = x["kind"] == "attack_weapon"
        return x["idx"]

    def _choose(self, s):
        cat = self.catalog
        v = s.view
        z = v["zones"]
        c = v.get("combat") or {}
        o = {
            x["oid"]: x
            for k, b in z.items()
            if k.startswith("self_")
            for x in b.get("items", [])
            if x.get("card_id")
        }

        def card(i):
            return cat.spec_of(o[i]["card_id"])

        def ids(k):
            return [x["oid"] for x in z["self_" + k]["items"]]

        H = ids("hand")
        A = ids("arsenal")

        def pitch(i):
            return card(i).pitch or 0

        def power(i):
            return card(i).power or 0

        def cost(i):
            return card(i).resource_cost

        def crush(i):
            return "crush" in card(i).keywords

        def budget(h):
            return sum(map(pitch, h)) + v["self_res"]

        def reserve(i):
            return power(i) + crush(i) * 5 - cost(i) * 0.25

        a = s.legal_actions

        def choices(k):
            return [x for x in a if x["kind"] == k]

        def obj(x):
            return x.get("obj1")

        def find(k, i):
            return next((x for x in choices(k) if obj(x) == i), None)

        if b := choices("pitch_card"):
            weapon = self.weapon
            return max(
                b,
                key=lambda x: (
                    obj(x) != self.plan,
                    pitch(obj(x)),
                    weapon and cost(obj(x)) >= 3,
                    -reserve(obj(x)),
                ),
            )
        if b := choices("arsenal_put"):
            best = max(b, key=lambda x: reserve(obj(x)))
            if crush(obj(best)) or (power(obj(best)) >= 7 and cost(obj(best)) <= 4):
                return best
            return (choices("arsenal_skip") or b)[0]
        dmg = (c.get("attack_power") or 0) - (c.get("total_defense") or 0)
        if choices("defend_done"):
            if (
                c.get("dominate")
                and dmg - 7 >= v["self_life"] > dmg - 10
                and any(o[i]["card_id"] == "WTR_051_R" and budget(H) >= 7 for i in H)
            ):
                return choices("defend_done")[0]
            if (
                c.get("dominate")
                and dmg >= 6
                and dmg - 7 >= v["self_life"]
                and any(o[i]["card_id"] == "WTR_051_R" and budget(H) >= 3 for i in H)
            ):
                gear = [
                    x
                    for x in choices("defend_card")
                    if obj(x) not in H
                    and (card(obj(x)).defense or 0) > (o[obj(x)].get("minus_d") or 0)
                ]
                if gear:
                    return gear[0]
            if (
                c.get("dominate")
                and dmg >= 6
                and any(o[i]["card_id"] == "WTR_051_R" and budget(H) >= 3 for i in H)
                and dmg - 7 < v["self_life"]
            ):
                return choices("defend_done")[0]
            opt = choices("defend_card")
            best = (-1e6, None)
            for n in range(len(opt) + 1):
                for b in itertools.combinations(opt, n):
                    used = [obj(x) for x in b]
                    h = [i for i in H if i not in used]
                    if c.get("dominate") and len(H) - len(h) > 1:
                        continue
                    left = max(
                        0,
                        dmg
                        - sum(
                            max(0, (card(i).defense or 0) - (o[i].get("minus_d") or 0))
                            for i in used
                        ),
                    )
                    value = (
                        -left
                        - 100 * (left >= v["self_life"])
                        - 2 * (left >= 4 and c.get("crush", False) is True)
                    )
                    value -= sum(0.65 * (card(i).defense or 1) for i in used if i not in H)
                    if s.turn > 1:
                        attacks = [
                            power(i) + 3 * (i in A and crush(i) and budget(h) >= cost(i) + 2)
                            for i in h + A
                            if power(i) and budget(h) - (pitch(i) if i in h else 0) >= cost(i)
                        ]
                        value += 0.58 * max(attacks + [4 if budget(h) >= 3 else 0]) + 0.36 * len(h)
                        if (
                            v["opp_life"] <= 3
                            and not A
                            and len(h) >= 2
                            and any(crush(i) and budget(h) - pitch(i) >= 3 for i in h)
                        ):
                            value += 2.2
                        if (
                            v["opp_life"] <= 3
                            and v["self_life"] > left
                            and budget(h) >= 3
                            and z["opp_hand"]["count"] <= 1
                            and any(pitch(i) == 3 for i in h)
                        ):
                            value += 4
                        if (
                            v["opp_life"] <= 5
                            and v["self_life"] > left
                            and any(crush(i) and budget(h) >= cost(i) + 2 for i in A)
                        ):
                            value += 3
                    if value > best[0]:
                        best = value, b
            return (best[1] or choices("defend_done"))[0]
        if s.active_player != s.active_actor:
            if (
                choices("pick_may")
                and c.get("dominate")
                and dmg - 7 >= v["self_life"]
                and budget(H) >= 6
                and self.reaction_offered
            ):
                return max(choices("pick_may"), key=lambda x: bool(x.get("flag_param")))
            for x in choices("play_card"):
                if dmg >= 3 and budget(H) - (pitch(obj(x)) if obj(x) in H else 0) >= cost(obj(x)):
                    return x
        elif choices("pass") or choices("attack_weapon") or choices("play_card"):
            if self.plan and (x := find("play_card", self.plan)):
                self.plan = None
                return x
            options = []

            def add(score, x, i):
                if x:
                    options.append((score, x, i))

            for i in A + H:
                funds = budget(H) - (pitch(i) if i in H else 0)
                if not power(i) or funds < cost(i):
                    continue
                add(
                    power(i) + 0.3 * crush(i) - 0.1 * cost(i) + 0.4 * (i in A),
                    find("play_card", i),
                    None,
                )
                for x in choices("activate_ability"):
                    if obj(x) not in o:
                        continue
                    cid = o[obj(x)]["card_id"]
                    if cid == "BDD_001" and i in A and crush(i) and funds >= cost(i) + 2:
                        add(power(i) + 4, x, i)
                    if cid == "MPG_007" and funds >= cost(i) + 3:
                        add(power(i) + 1.8, x, i)
            if budget(H) >= 3 and choices("attack_weapon"):
                add(4, choices("attack_weapon")[0], None)
            if options:
                options.sort(key=lambda t: -t[0])
                j = 0
                if not self.opening_chosen and s.turn >= 3 and len(options) > 1:
                    self.opening_chosen = True
                    if (
                        not A
                        and any(crush(i) and pitch(i) < 3 for i in H)
                        and any(pitch(i) == 3 for i in H)
                    ):
                        j = next(
                            (
                                k
                                for k, (_, x, _) in enumerate(options)
                                if x["kind"] == "attack_weapon"
                            ),
                            0,
                        )
                _, x, self.plan = options[j]
                return x
        for k in ["pass", "pick_may", "arsenal_skip"]:
            if choices(k):
                return min(choices(k), key=lambda x: bool(x.get("flag_param")))
        return a[0]
