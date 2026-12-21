from types import SimpleNamespace

import pytest

from fab_ai.eval.bravo_match import roster
from fab_ai.eval.bravo_pitch import UNKNOWN, PitchMemory


def frame(turn, deck, hand, pitch=(), chain=(), events=(), actor=0, own=4):
    left, right = ("self_", "opp_") if actor == 0 else ("opp_", "self_")
    z = {
        left + "deck": {"count": own},
        right + "deck": {"count": deck},
        right + "hand": {"count": hand},
        right + "pitch": {"items": [{"card_id": x} for x in pitch]},
        "combat_chain": {
            "items": [
                {"oid": i, "card_id": cid, "owner": owner} for i, (cid, owner) in enumerate(chain)
            ]
        },
    }
    return SimpleNamespace(
        view={"zones": z},
        turn=turn,
        active_player=0,
        active_actor=actor,
        rolled_back=False,
        events=events,
    )


def bottom(card, owner=0):
    return {"kind": "self_deck_bottom", "owner": owner, "card_id": card, "detail": "pitch"}


draw = {"kind": "drawn", "owner": 1}


@pytest.mark.parametrize("private_order", [("A", "B"), ("B", "A")])
def test_unordered_returns_and_partial_draws(private_order):
    m = PitchMemory()
    m.observe(frame(1, 0, 0, ("B", "A")), 0)
    m.observe(frame(2, 1, 1, events=[*(bottom(c, 1) for c in private_order), draw], actor=1), 0)
    assert m.hands == {("A",), ("B",)}
    m.observe(frame(2, 1, 0, ("B",)), 0)
    m.observe(frame(3, 1, 1, events=[draw]), 0)
    assert m.hands == {("A",)}


def test_visible_defense_and_pitch_identify_two_remaining_cards():
    m = PitchMemory()
    m.observe(frame(15, 0, 0, ("reaction", "blue")), 0)
    m.observe(frame(16, 2, 0), 0)
    m.observe(frame(17, 2, 0, ("crush", "block")), 0)
    m.observe(frame(18, 0, 4, events=[draw] * 4), 0)
    m.observe(frame(18, 0, 3, chain=[("block", 1)]), 0)
    m.observe(frame(19, 0, 2, ("blue",)), 0)
    assert m.hands == {("crush", "reaction")}
    m.observe(frame(19, 0, 1, ("blue",)), 0)
    assert m.hands == {("crush",), ("reaction",)}


def test_own_order_and_shuffle():
    m = PitchMemory()
    m.observe(frame(1, 2, 3, own=1), 0)
    m.observe(frame(2, 2, 3, events=[bottom("Z"), bottom("B")], own=2, actor=1), 0)
    assert m.own == ["Z", "B"]
    m.observe(frame(2, 2, 3, events=[{"kind": "deck_shuffled", "owner": 0}], own=2), 0)
    assert m.own == [UNKNOWN, UNKNOWN]


def test_boulder_drop_does_not_shift_pitch_to_top():
    m = PitchMemory()
    m.observe(frame(1, 0, 1, ("B",)), 0)
    m.observe(frame(2, 1, 1, chain=[("TCC_039_Y", 0)]), 0)
    m.observe(frame(2, 2, 0), 0)
    m.observe(frame(3, 1, 1, events=[draw]), 0)
    assert m.hands == {(UNKNOWN,)}
    m.observe(frame(3, 0, 2, events=[draw]), 0)
    assert m.hands == {(UNKNOWN, "B")}


def test_pitch_match_is_separate():
    assert roster(False, pitch=True)[1] == (("candidate", "pitch"),)
    with pytest.raises(ValueError):
        roster(False, compare_fixed=True, pitch=True)


def test_pitch_report_counts_games_and_decisions(tmp_path):
    import json

    from fab_ai.eval.bravo_report import report

    (tmp_path / "manifest.json").write_text(json.dumps({"pitch": True, "seed": 5, "pairs": 1}))
    rows = [
        {
            "seed": 5,
            "a": "candidate",
            "b": "pitch",
            "seat": i,
            "first": i == 0,
            "opening": "X",
            "result": "loss",
            "margin": -2,
            "turns": 25,
            "rollbacks": 0,
            "inferred": 3 * i,
            "extra_blocks": i,
        }
        for i in (0, 1)
    ]
    (tmp_path / "5-candidate-pitch.json").write_text(json.dumps(rows))
    assert report(tmp_path)["pitch_memory"] == {
        "inferred_decisions": 3,
        "games_with_inference": 1,
        "extra_blocks": 1,
        "games_with_extra_blocks": 1,
    }
