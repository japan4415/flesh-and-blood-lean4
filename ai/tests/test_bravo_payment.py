from types import SimpleNamespace

import pytest

from fab_ai.eval.bravo_match import roster
from fab_ai.eval.bravo_payment import BravoPayment, payments
from fab_ai.eval.bravo_planner import Attack, BravoPlanner

BLUE = "HVY_139_B"
YELLOW = "TCC_039_Y"
RED = "CRU_035_R"
REACTION = "WTR_051_R"


def spec(card):
    pitch, cost, power, defense = {
        BLUE: (3, 2, 4, 3),
        YELLOW: (2, 3, 6, 3),
        RED: (1, 4, 8, 3),
        REACTION: (1, 2, 0, 7),
    }[card]
    return SimpleNamespace(
        pitch=pitch,
        resource_cost=cost,
        power=power,
        defense=defense,
        keywords={"crush"} if card in (YELLOW, RED) else set(),
    )


catalog = SimpleNamespace(spec_of=spec)


def payment(hand, source, cost, arsenal=(), floating=0):
    cards = [{"oid": i + 1, "card_id": card} for i, card in enumerate(hand)]
    zones = {
        "self_hand": {"items": cards},
        "self_deck": {"count": 10},
        "self_pitch": {"items": []},
        "self_arsenal": {"items": [{"oid": 10, "card_id": c} for c in arsenal]},
        "opp_hand": {"count": 2},
        "opp_arsenal": {"count": 0},
    }
    actions = [{"kind": "pitch_card", "obj1": c["oid"], "idx": i} for i, c in enumerate(cards)]
    progress = {
        "kind": "payment",
        "resources": cost,
        "chi": 0,
        "gains": {str(c["oid"]): {"resources": spec(c["card_id"]).pitch} for c in cards},
    }
    return SimpleNamespace(
        view={
            "zones": zones,
            "decision_progress": progress,
            "self_res": floating,
            "opp_life": 4,
            "self_life": 10,
            "prompt_context": {"source": {"card_id": source}},
        },
        active_player=int(source == REACTION),
        active_actor=0,
        turn=18,
        rolled_back=False,
        legal_actions=actions,
    )


def test_enumerate_stops_at_first_covered_cost():
    assert set(payments({1: 3, 2: 2, 3: 1}, 3)) == {
        ((1,), 0),
        ((2, 1), 2),
        ((2, 3), 0),
        ((3, 1), 1),
        ((3, 2), 0),
    }
    assert not list(payments({1: 1, 2: 1}, 3))
    assert list(payments({1: 3}, 0)) == [((), 0)]


def test_defending_does_not_carry_surplus_to_counterattack():
    s = payment([BLUE, BLUE, YELLOW], REACTION, 2, [RED])
    assert BravoPlanner(catalog).select(s) != 2
    p = BravoPayment(catalog)
    assert p.select(s) == 2
    assert p.stats["defense_changes"] == 1


def test_weapon_preserves_arsenal_unless_fourth_point_is_exposed():
    s = payment([RED, BLUE], "ELE_202", 3)
    p = BravoPayment(catalog)
    assert p.select(s) == 1
    s.view["zones"]["opp_hand"]["count"] = 0
    assert p.select(s) == 0
    s.view["zones"]["opp_head"] = {"items": [{"card_id": BLUE}]}
    assert p.select(s) == 1


def test_keep_planned_attack_and_pay_with_float():
    s = payment([BLUE, YELLOW], "BDD_001", 3, floating=1)
    p = BravoPayment(catalog)
    p.plan = 1
    assert p.select(s) == 1
    assert p.stats["payment_sequences"] == 2


def test_follow_up_is_not_pitched():
    s = payment([BLUE, BLUE, YELLOW], "ELE_202", 3)
    p = BravoPayment(catalog)
    p.follow = (s.turn, Attack(0, 1, 2, 4))
    assert p.select(s) == 1


def test_missing_payment_or_chi_delegates():
    s = payment([BLUE, BLUE, YELLOW], REACTION, 2, [RED])
    p = BravoPayment(catalog)
    s.view["decision_progress"]["chi"] = 1
    assert p.select(s) == BravoPlanner(catalog).select(s)
    del s.view["decision_progress"]
    assert p.select(s) == BravoPlanner(catalog).select(s)
    assert not p.stats["payment_choices"]


def test_payment_roster():
    assert roster(False, payment_search=True)[1] == (("candidate", "payment"),)
    with pytest.raises(ValueError):
        roster(False, planner=True, payment_search=True)


def test_control_requires_same_model_and_opening(tmp_path):
    import json

    from fab_ai.eval.bravo_report import payment_comparison

    new, old = tmp_path / "new", tmp_path / "old"
    for folder, mode, policy in [(new, "payment_search", "payment"), (old, "planner", "planner")]:
        folder.mkdir()
        hashes = {"candidate": "same"}
        if folder == new:
            hashes["fab_ai.eval.bravo_payment"] = "extra"
        info = {"seed": 1, "pairs": 1, mode: True, "hashes": hashes}
        (folder / "manifest.json").write_text(json.dumps(info))
        games = [
            {
                "seed": 1,
                "first": i == 0,
                "seat": i,
                "opening": "same",
                "a": "candidate",
                "b": policy,
                "result": "win" if folder == old else "loss",
            }
            for i in (0, 1)
        ]
        path = folder / f"1-candidate-{policy}.json"
        path.write_text(json.dumps(games))
    result = payment_comparison(new, old)
    assert result["loss_to_win"] == 2 and result["win_rate_delta"]["mean"] == 1
    for g in games:
        g["opening"] = "other"
    path.write_text(json.dumps(games))
    with pytest.raises(ValueError, match="Unpaired opening"):
        payment_comparison(new, old)
    info["hashes"]["candidate"] = "wrong"
    (old / "manifest.json").write_text(json.dumps(info))
    with pytest.raises(ValueError, match="Different benchmark inputs"):
        payment_comparison(new, old)
