"""Authoritative Silver Age decisions. The private committed record is the source of truth."""

import datetime as dt
import secrets
from pathlib import Path
from typing import Any

from fab_ai.decks.fabrary import load_deck_file
from fab_ai.env.backend import SessionConfig, StepResult, SubprocessFabBackend
from fab_ai.env.replay import ReplayTrace, identity
from fab_ai.train.kifu import KifuRecord
from fab_ai.ui.inspector import DEFAULT_DECK_PATH
from fab_ai.ui.kodachi import actor_board

SLOT = 3
MATCHUP = 101


class MatchEngine:
    """One speculative Lean slot, replaced on cache miss or failed R2 commit."""

    def __init__(self, backend: SubprocessFabBackend, binary: Path):
        self.backend = backend
        self.binary = binary
        self.cached: tuple[str, StepResult] | None = None

    def verify(self, record: KifuRecord) -> StepResult:
        deck = load_deck_file(DEFAULT_DECK_PATH)
        metadata = identity(self.binary, deck, deck, record.seed)
        if not record.replay or record.usage != "private_review":
            raise ValueError("Missing private replay")
        self.backend.register_matchup(MATCHUP, deck, deck, SessionConfig(format=deck.format, duel_log=True))
        steps = record.walk(self.backend, SLOT, MATCHUP, metadata, oracle=False)
        for step, (state, choice) in enumerate(steps):
            if choice is None:
                return state
            if record.actions[step] != choice:
                raise ValueError("Recorded index does not match action")
        raise ValueError("No final state")

    def apply(
        self,
        game: str,
        record: str | None = None,
        seat: int | None = None,
        revision: int | None = None,
        action: int | None = None,
    ) -> dict[str, Any]:
        cached, self.cached = self.cached, None
        if record is None:
            if (seat, revision, action) != (None, None, None):
                raise ValueError("Unexpected move")
            deck = load_deck_file(DEFAULT_DECK_PATH)
            self.backend.register_matchup(MATCHUP, deck, deck, SessionConfig(format=deck.format, duel_log=True))
            seed = secrets.randbits(64)
            state = self.backend.reset(SLOT, MATCHUP, seed)
            trace = ReplayTrace.start(identity(self.binary, deck, deck, seed), state)
            actions = []
            created = dt.datetime.now(dt.UTC).isoformat(timespec="seconds")
        else:
            old = KifuRecord.model_validate_json(record)
            trace = old.replay
            if (
                not trace
                or old.kifu_id != game
                or old.done
                or type(revision) is not int
                or revision != old.decisions
            ):
                raise ValueError("Stale record")
            state = cached[1] if cached and cached[0] == record else self.verify(old)
            if (
                type(seat) is not int
                or seat != state.active_actor
                or type(action) is not int
                or not 0 <= action < state.num_actions
                or state.legal_actions[action]["idx"] != action
            ):
                raise ValueError("Illegal action")
            after = self.backend.step(SLOT, action)
            trace.append(state, action, after)
            state = after
            actions = [*old.actions, action]
            created = old.created_at

        if not state.view or (not state.done and state.active_actor not in (0, 1)):
            raise ValueError("No seat observation")
        life = [state.view["self_life"], state.view["opp_life"]]
        if state.active_actor == 1:
            life.reverse()
        updated = KifuRecord(
            schema_version=2,
            replay=trace,
            usage="private_review",
            kifu_id=game,
            created_at=created,
            seed=trace.identity.seed,
            seat0="human",
            seat1="human",
            human_seats=[0, 1],
            deck0_path="decks/silver_age/sample.json",
            deck1_path="decks/silver_age/sample.json",
            done=state.done,
            truncated=state.truncated,
            result=state.result,
            winner=state.winner,
            turns=state.turn,
            decisions=len(actions),
            final_life=life,
            actions=actions,
        )
        if state.done:
            state = self.verify(updated)
        raw = updated.model_dump_json()
        self.cached = (raw, state)
        return {
            "record": raw,
            "revision": len(actions),
            "actor": None if state.done else state.active_actor,
            "board": None if state.done else actor_board(state),
            "result": state.result,
            "winner": state.winner,
        }
