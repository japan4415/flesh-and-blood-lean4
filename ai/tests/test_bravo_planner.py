from types import SimpleNamespace

import pytest

from fab_ai.eval.bravo_match import roster
from fab_ai.eval.bravo_planner import REACTION, Attack, BravoPlanner

BLUE = "WTR_068_B"
RED = "WTR_066_R"
BOULDER = "APS_008_R"


def spec(card):
    pitch, cost, power, defense = {
        REACTION: (1, 2, 0, 7),
        BLUE: (3, 4, 6, 3),
        RED: (1, 4, 8, 3),
        BOULDER: (1, 3, 7, 3),
    }[card]
    return SimpleNamespace(
        pitch=pitch,
        resource_cost=cost,
        power=power,
        defense=defense,
        keywords={"crush"} if power else set(),
    )


@pytest.fixture
def policy():
    return BravoPlanner(SimpleNamespace(spec_of=spec))


def test_staunch_needs_separate_payment_and_respects_dominate(policy):
    assert max(x[0] for x in policy.responses((REACTION, RED), 0, True)) == 3
    assert max(x[0] for x in policy.responses((REACTION, RED), 1, True)) == 7
    assert (7, (), 1) in list(policy.responses((REACTION, BLUE), 0, True))
    assert (10, (), 0) in list(policy.responses((REACTION, BLUE, BLUE), 0, True))
    assert max(x[0] for x in policy.responses((REACTION, BLUE, BLUE), 0, False)) == 10
    assert policy.counter((RED, BLUE), 0, False) == 4
    assert policy.counter((RED, BLUE, BLUE), 0, False) == 8


def test_crush_limits_counter_and_arsenal(policy):
    def score(card, arsenal=False, n=3):
        hit = Attack(0, 1, 3, 8, True, True, card=card)
        return policy.pressure([hit], (BLUE,) * n, 0, 20, arsenal)

    assert score(RED) > score("MPG_078_B")
    assert score("WTR_050_B", True) > score("MPG_078_B", True)
    assert score(BOULDER, n=2) > score("MPG_078_B", n=2)


def test_return_order_matches_next_draw(policy):
    actions = [{"idx": i, "obj1": i} for i in (0, 1)]
    pitch = [{"oid": 0, "card_id": RED}, {"oid": 1, "card_id": BLUE}]
    s = SimpleNamespace(view={"zones": {"self_pitch": {"items": pitch}}})
    policy.memory.own = [BLUE] * 3
    assert policy.order_pitch(s, actions) == 0
    policy.memory.own = [RED] * 3
    assert policy.order_pitch(s, actions) == 1


def test_quicken_lines_and_payment(policy):
    hand = [{"oid": i, "card_id": c} for i, c in enumerate([BOULDER, BLUE, BLUE])]
    zones = {
        "self_hand": {"items": hand},
        "self_arsenal": {"items": []},
        "self_permanent": {"items": []},
    }
    weapon = {"idx": 0, "kind": "attack_weapon", "obj1": 5}
    s = SimpleNamespace(
        view={"zones": zones, "self_res": 0, "self_ap": 1},
        legal_actions=[weapon, {"idx": 1, "kind": "play_card", "obj1": 0}],
    )
    assert all(len(line) == 1 for line in policy.lines(s, weapon))
    zones["self_permanent"]["items"] = [{"card_id": "WTR_225"}]
    lines = [line for line in policy.lines(s, weapon) if len(line) == 2]
    assert {tuple(a.index for a in line) for line in lines} == {(1, 0), (0, 1)}
    assert lines[0][1].card == BOULDER
    hand.pop()
    assert all(len(line) == 1 for line in policy.lines(s, weapon))


def test_planner_match_is_separate():
    assert roster(False, planner=True)[1] == (("candidate", "planner"),)
    with pytest.raises(ValueError):
        roster(False, pitch=True, planner=True)


def test_order_changes_when_boulder_forces_card_out_of_hand(policy):
    weapon = Attack(0, 5, 3, 4, weapon=True)
    boulder = Attack(1, 6, 3, 7, crush=True, card=BOULDER)
    # A boosted Boulder forces the second card onto the deck before the weapon.
    boosted = Attack(1, 6, 5, 9, dominate=True, crush=True, card=BOULDER)
    first = policy.pressure([boosted, weapon], (RED, RED), 0, 20)
    last = policy.pressure([weapon, boosted], (RED, RED), 0, 20)
    assert first > last
    assert policy.pressure([boulder], (REACTION, BLUE), 0, 8) == 0
    assert policy.pressure([boulder], (REACTION, RED), 0, 8) > 0


def test_report_aggregates_planner_counters(tmp_path):
    import json

    from fab_ai.eval.bravo_report import report

    (tmp_path / "manifest.json").write_text(json.dumps({"planner": True, "seed": 123, "pairs": 1}))
    pair = [
        {
            "seed": 123,
            "a": "candidate",
            "b": "planner",
            "seat": i,
            "first": not i,
            "opening": "same",
            "result": "loss",
            "margin": -1,
            "turns": 28,
            "rollbacks": 0,
            "planning": {"evaluated": 2, "changed": i},
            "inferred": 1,
            "extra_blocks": 0,
        }
        for i in (0, 1)
    ]
    (tmp_path / "123-candidate-planner.json").write_text(json.dumps(pair))
    result = report(tmp_path)
    assert result["planning"] == {"evaluated": 4, "changed": 1}
    assert result["matches"]["candidate-planner"]["loss"] == 2
