import json
from types import SimpleNamespace

import pytest

from fab_ai.env.backend import StepResult
from fab_ai.eval.bravo_fixed import BravoFixed
from fab_ai.eval.bravo_match import roster
from fab_ai.eval.bravo_report import report
from fab_ai.eval.bravo_sparring import BravoSparring


def spec(cid):
    power, pitch, cost, defense = {
        "WTR_051_R": (0, 1, 2, 7),
        "CRU_035_R": (8, 1, 4, 3),
        "WTR_068_B": (6, 3, 4, 3),
        "TCC_033": (0, 0, 0, 2),
        "EVR_026_B": (8, 3, 6, 3),
    }[cid]
    return SimpleNamespace(
        power=power,
        pitch=pitch,
        resource_cost=cost,
        defense=defense,
        keywords={"crush"} if cid in ("CRU_035_R", "WTR_068_B") else set(),
    )


catalog = SimpleNamespace(spec_of=spec)


def state(hand, actions, deck=10, damage=0, life=10):
    zones = {
        "self_hand": {"items": [{"oid": i + 1, "card_id": c} for i, c in enumerate(hand)]},
        "self_arsenal": {"items": []},
        "self_deck": {"count": deck},
        "self_legs": {"items": [{"oid": 10, "card_id": "TCC_033"}]},
    }
    combat = {
        "attack_power": damage,
        "total_defense": 0,
        "defending_from_hand": 0,
        "crush": False,
        "dominate": False,
    }
    view = {"self_res": 0, "zones": zones, "self_life": life, "opp_life": 12, "combat": combat}
    legal = [{"idx": i, "kind": kind, "obj1": obj} for i, (kind, obj) in enumerate(actions)]
    return StepResult(
        0,
        False,
        False,
        "ongoing",
        None,
        4,
        "action",
        0,
        int(bool(damage)),
        0,
        len(actions),
        legal_actions=legal,
        view=view,
    )


def test_no_last_blue_arsenal():
    s = state(["WTR_068_B"], [("arsenal_put", 1), ("arsenal_skip", None)], deck=0)
    assert BravoFixed(catalog).select(s) == 0
    assert BravoSparring(catalog).select(s) == 1


def test_civic_steps_only_if_needed_for_survival():
    s = state([], [("defend_card", 10), ("defend_done", None)], damage=2)
    assert BravoSparring(catalog).select(s) == 1
    assert len(s.legal_actions) == 2
    s.view["self_life"] = 2
    assert BravoSparring(catalog).select(s) == 0


def test_reaction_must_be_payable():
    s = state(["WTR_051_R", "EVR_026_B"], [("defend_card", 2), ("defend_done", None)], damage=7)
    assert BravoSparring(catalog).select(s) == 1
    s.view["zones"]["self_hand"]["items"][1]["card_id"] = "CRU_035_R"
    assert BravoSparring(catalog).select(s) == 0


def test_weapon_preserves_crush():
    s = state(["WTR_068_B", "EVR_026_B"], [("attack_weapon", None), ("pass", None)])
    policy = BravoSparring(catalog)
    assert policy.select(s) == 0
    assert policy.weapon
    s.legal_actions = [
        {"idx": 0, "kind": "pitch_card", "obj1": 1},
        {"idx": 1, "kind": "pitch_card", "obj1": 2},
    ]
    assert policy.select(s) == 1


def test_paired_policy_comparison(tmp_path):
    with pytest.raises(ValueError):
        roster(True, compare_fixed=True)
    (tmp_path / "manifest.json").write_text(
        json.dumps({"seed": 5, "pairs": 1, "compare_fixed": True})
    )
    for policy in ("fixed", "sparring"):
        rows = [
            {
                "a": policy,
                "b": "finetune",
                "first": first,
                "seed": 5,
                "seat": int(first),
                "opening": "same",
                "rollbacks": 0,
                "margin": 1,
                "turns": 20,
                "result": "win" if first or policy == "sparring" else "loss",
            }
            for first in (True, False)
        ]
        (tmp_path / f"5-{policy}-finetune.json").write_text(json.dumps(rows))
    delta = report(tmp_path)["sparring_vs_fixed"]
    assert delta["loss_to_win"] == 1 and delta["win_to_loss"] == 0
    assert delta["win_rate_delta"]["mean"] == 0.5


@pytest.mark.parametrize(("blues", "expected"), [(2, 2), (3, 1)])
def test_gauntlet_only_with_full_budget(blues, expected):
    s = state(
        ["EVR_026_B"] * blues,
        [("attack_weapon", 5), ("activate_ability", 6), ("activate_ability", 7), ("play_card", 8)],
    )
    z = s.view["zones"]
    for zone, oid, cid in [
        ("arms", 6, "MPG_007"),
        ("hero", 7, "BDD_001"),
        ("arsenal", 8, "CRU_035_R"),
    ]:
        z["self_" + zone] = {"items": [{"oid": oid, "card_id": cid}]}
    assert BravoSparring(catalog).select(s) == expected


def test_pitch_defends_last_point_without_spending_last_two_blues():
    from fab_ai.eval.bravo_pitch import BravoPitch

    s = state(
        ["EVR_026_B"] * 3,
        [("defend_card", 1), ("defend_card", 2), ("defend_done", None)],
        deck=4,
        damage=4,
        life=6,
    )
    s.view["combat"].update(total_defense=3, defending_from_hand=1)
    p = BravoPitch(catalog)
    assert p.select(s) == 2
    p.memory.states = {(("WTR_051_R", "WTR_068_B"), ())}
    p.memory.own = ["EVR_026_B"] * 4
    assert p.select(s) == 0
    s.view["self_life"] = 2
    assert p.select(s) == 2
    s.view["self_life"] = 6
    p.memory.own[0] = "WTR_051_R"
    assert p.select(s) == 2
