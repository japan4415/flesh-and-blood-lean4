"""Replay invariants using only the public practice deck and synthetic changes."""

import json
from dataclasses import replace

import pytest

from fab_ai.env.replay import action_keys, identity, state_key
from fab_ai.train.kifu import KifuRecord, extract_kifu_samples, load_kifu, save_kifu
from fab_ai.ui.inspector import GameInspectorSession


@pytest.fixture
def game(tmp_path):
    session = GameInspectorSession(allow_image_network=False, kifu_dir=tmp_path)
    try:
        session.new_game(seed=1)
        for _ in range(3):
            session.apply_action(0)
        saved = session.save_current_kifu()["saved"]
        yield session, load_kifu(saved["kifu_id"], tmp_path)
    finally:
        session.close()


def test_replay_order_and_privacy(game):
    session, record = game
    assert record.schema_version == 2
    trace = record.replay
    assert len(trace.states) == 4 and len(trace.choices) == 3
    assert set(trace.model_dump()) == {"identity", "states", "choices"}
    initial = session._backend.reset(1, session._matchup_id, 1, include_oracle=True)
    assert initial.num_actions > 1
    actions = [dict(a, idx=i) for i, a in enumerate(reversed(initial.legal_actions))]
    shuffled = replace(initial, slot=3, oracle=None, legal_actions=actions)
    assert state_key(shuffled) == trace.states[0]
    assert not initial.duel_log and not initial.duel_details
    assert state_key(replace(initial, duel_log=["ui-only"], duel_details=["b"])) == trace.states[0]
    assert trace.resolve(shuffled, 0) == initial.num_actions - 1
    assert action_keys(shuffled)[-1] == action_keys(initial)[0]
    actions[0] = dict(actions[-1], idx=0)
    with pytest.raises(ValueError, match="step 1: .*ambiguous"):
        trace.resolve(shuffled, 0)
    assert extract_kifu_samples([record], session.catalog, mode="all", use_oracle=False)


def test_reject_incomplete_or_unknown_contract(game):
    _, record = game
    for version in [True, "2", 0, 3]:
        with pytest.raises(ValueError):
            KifuRecord.model_validate(dict(record.model_dump(), schema_version=version))
    for key in ["api", "rng"]:
        data = record.model_dump()
        data["replay"]["identity"][key] = "future"
        with pytest.raises(ValueError):
            KifuRecord.model_validate(data)
    for field in ["choices", "states"]:
        data = record.model_dump()
        data["replay"][field].pop()
        with pytest.raises(ValueError, match="Incomplete"):
            KifuRecord.model_validate(data)
    with pytest.raises(ValueError, match="seed"):
        KifuRecord.model_validate(dict(record.model_dump(), seed=2))


def test_no_partial_success_or_mutated_live_game(game):
    session, record = game
    session.new_game(seed=12)
    original = session.current_step
    for field in ["engine", "cards", "rules", "decks"]:
        data = record.model_dump()
        data["replay"]["identity"][field] = ["0" * 64] * 2 if field == "decks" else "0" * 64
        save_kifu(KifuRecord.model_validate(data), session.kifu_dir)
        with pytest.raises(ValueError, match="Incompatible"):
            session.load_saved_kifu(record.kifu_id)
    for field, i, step in [("states", 0, 0), ("choices", 1, 2), ("states", 3, 3)]:
        changed = record.model_copy(deep=True)
        getattr(changed.replay, field)[i] = "0" * 64
        save_kifu(changed, session.kifu_dir)
        with pytest.raises(ValueError, match=f"step {step}:"):
            session.load_saved_kifu(record.kifu_id)
        with pytest.raises(ValueError, match=f"step {step}:"):
            extract_kifu_samples([changed], session.catalog)
    assert session.current_step is original and session.seed == 12
    assert session.apply_action(0)["total_frames"] == 2
    record.winner = 1
    with pytest.raises(ValueError, match="result mismatch"):
        extract_kifu_samples([record], session.catalog)


def test_legacy_and_branch(game):
    session, record = game
    legacy = record.model_dump(exclude={"schema_version", "replay"})
    path = session.kifu_dir / f"{record.kifu_id}.json"
    path.write_text(json.dumps(legacy))
    assert session.load_saved_kifu(record.kifu_id)["total_frames"] == 4
    session.branch_to(1)
    session.apply_action(0)
    fresh = session.save_current_kifu()["saved"]
    assert session.load_saved_kifu(fresh["kifu_id"])["total_frames"] == 3
    legacy["actions"][-1] = -1
    path.write_text(json.dumps(legacy))
    with pytest.raises(ValueError, match="step 3"):
        session.load_saved_kifu(record.kifu_id)
    with pytest.raises(ValueError, match="step 3"):
        extract_kifu_samples([load_kifu(path)], session.catalog)


def test_deck_order_and_seed(game):
    session, record = game
    deck = session.deck.model_copy(deep=True)
    deck.name = "cosmetic only"
    assert identity(session.binary, deck, deck, 1) == record.replay.identity
    deck.pool.reverse()
    assert (
        identity(session.binary, deck, session.deck, 1).decks[0] != record.replay.identity.decks[0]
    )
    session.new_game(seed=2**64 - 1)
    with pytest.raises(ValueError, match="UInt64"):
        session.new_game(seed=2**64)
    assert session.seed == 2**64 - 1
