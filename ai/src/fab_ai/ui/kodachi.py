"""One Silver Age practice game per isolated Kodachi container."""

import datetime as dt
import secrets
from collections.abc import Callable
from dataclasses import replace
from typing import Any

from fab_ai.agents.neural import NeuralAgent
from fab_ai.decks.fabrary import DeckDefinition
from fab_ai.decks.practice import practice_deck
from fab_ai.encoding.state import StateEncoder
from fab_ai.env.backend import SessionConfig, StepResult
from fab_ai.env.replay import ReplayTrace, identity, state_key
from fab_ai.model.network import FabPolicyValueNet
from fab_ai.train.kifu import KifuRecord
from fab_ai.ui.inspector import GameInspectorSession

Specialist = Callable[[str], tuple[FabPolicyValueNet, str] | None]


def _policy(session: GameInspectorSession, hero: str, bravo: str, specialist: Specialist | None):
    if not session.serving:
        raise RuntimeError("No serving model")
    if hero != bravo and specialist is not None:
        selected = specialist(hero)
        if selected is not None:
            return selected
    mirror = session._get_neural_model("active")
    if mirror is None:
        raise RuntimeError("No serving model")
    return mirror, None


def _bravo(session: GameInspectorSession) -> DeckDefinition:
    if session._serving_deck is None:
        raise RuntimeError("Missing serving deck")
    return session._serving_deck


class PracticeGame:
    """Called under the session lock, including prediction and Lean step."""

    def __init__(self, session: GameInspectorSession, game: str, *, sample: bool = False,
                 pool: str | None = None, specialist: Specialist | None = None):
        deck = _bravo(session)
        self.bravo = deck
        self.pool = pool
        self.player = deck if pool is None else practice_deck(pool, session.catalog)
        self.game = game
        self.backend = session._backend
        try:
            self.backend.register_matchup(
                100, self.player, deck, SessionConfig(format=deck.format, duel_log=True)
            )
        except RuntimeError as exc:
            if pool is not None and str(exc).startswith("fab-env-server error:"):
                raise ValueError("Illegal Silver Age deck") from None
            raise
        # Resolve only after Lean accepts the pool. The browser never supplies a model key.
        model, self.version = _policy(session, self.player.hero, deck.hero, specialist)
        self.agent = NeuralAgent(
            model,
            StateEncoder(session.catalog, starting_life=session._deck_starting_life(deck)),
            greedy=not sample,
        )
        self.seed = secrets.randbits(53)
        self.state = self.backend.reset(1, 100, self.seed)
        self.trace = ReplayTrace.start(identity(session.binary, self.player, deck, self.seed), self.state)
        self.frames: list[dict[str, Any]] = []
        self.actions: list[int] = []
        self.record: KifuRecord | None = None

    def advance(self, actor: int, position: str, index: int) -> None:
        before = self.state
        if (
            before.done
            or before.active_actor != actor
            or position != state_key(before)
            or type(index) is not int
            or not 0 <= index < before.num_actions
            or before.legal_actions[index]["idx"] != index
        ):
            raise ValueError("Stale or illegal decision")
        if actor == 0:
            board = self._board()
            try:
                review = self.agent.review(replace(before, oracle=None, events=[]))
            except (RuntimeError, ValueError):
                review = None
        after = self.backend.step(1, index)
        if actor == 0:
            self.frames.append({"board": board, "action": index, "review": review})
        self.trace.append(before, index, after)
        self.actions.append(index)
        self.state = after

    def play(self, request: dict[str, Any]) -> dict[str, Any]:
        if request["game"] != self.game:
            raise ValueError("Different game")
        if request["op"] == "move":
            revision = request["revision"]
            if type(revision) is not int or revision != len(self.actions):
                raise ValueError("Stale revision")
            self.advance(0, self.trace.states[-1], request["action"])
        # A disconnected client resumes from the latest committed step. Bound each batch.
        for _ in range(16):
            if self.state.done or self.state.active_actor != 1:
                break
            position = self.trace.states[-1]
            visible = replace(self.state, oracle=None, events=[])
            self.advance(1, position, self.agent.select_action(visible))
        state = self.state
        result: dict[str, Any] = {"game": self.game, "revision": len(self.actions)}
        if not state.done and state.active_actor == 1:
            return {**result, "thinking": True}
        if not state.done and state.active_actor != 0:
            raise RuntimeError("Missing human turn")
        view = state.view
        if not view or state.active_actor not in (None, 0):
            raise RuntimeError("Missing human view")
        if state.done and self.record is None:
            self.record = KifuRecord(
                schema_version=2,
                usage="private_review",
                replay=self.trace,
                kifu_id=self.game,
                created_at=dt.datetime.now(dt.UTC).isoformat(timespec="seconds"),
                deck0_path=f"decks/silver_age/{self.player.deck_id}.json",
                deck1_path=f"decks/silver_age/{self.bravo.deck_id}.json",
                deck_name=self.player.name,
                seed=self.seed,
                seat0="human",
                seat1="active" if self.agent.greedy else "active-sampled",
                advisor="active",
                human_seats=[0],
                done=True,
                truncated=state.truncated,
                result=state.result,
                winner=state.winner,
                turns=state.turn,
                decisions=len(self.actions),
                final_life=[view["self_life"], view["opp_life"]],
                actions=self.actions,
            )
        if self.record:
            # Private transport only. The service binding persists this before acknowledging.
            result["record"] = self.record.model_dump_json()
            result["frames"] = self.frames
            if self.pool is not None:
                result["pool"] = self.pool
            if self.version:
                result["matchupVersion"] = self.version
        result["specialized"] = self.version is not None
        result["board"] = self._board()
        return result

    def _board(self) -> dict[str, Any]:
        state = self.state
        view = state.view
        if not view or state.active_actor not in (None, 0):
            raise RuntimeError("Missing human view")
        return actor_board(state)


def try_alternative(
    session: GameInspectorSession, request: dict[str, Any], specialist: Specialist | None = None,
) -> dict[str, Any]:
    """Replay a private record in a scratch slot under the session lock."""
    frame, action = request["frame"], request["action"]
    record = KifuRecord.model_validate_json(request["record"])
    trace = record.replay
    if (
        not session.serving or not record.done or record.usage != "private_review"
        or record.kifu_id != request["game"] or record.human_seats != [0]
        or trace is None or type(frame) is not int or not 0 <= frame < record.decisions
        or type(action) is not int or action < 0
    ):
        raise ValueError("Invalid branch")
    deck = _bravo(session)
    player = practice_deck(request["pool"], session.catalog) if "pool" in request else deck
    if trace.identity != identity(session.binary, player, deck, record.seed):
        raise ValueError("Incompatible replay")
    backend = session._backend
    slot, matchup = 2, 101
    backend.register_matchup(matchup, player, deck, SessionConfig(format=deck.format, duel_log=True))
    state = backend.reset(slot, matchup, record.seed)
    # The archive numbers human decisions, while the trace also includes AI decisions.
    for step in range(record.decisions):
        if state.done or state_key(state) != trace.states[step]:
            raise ValueError("Replay diverged")
        original = trace.resolve(state, step)
        if state.active_actor == 0:
            if frame == 0:
                if (
                    state.legal_actions != request["choices"] or action >= state.num_actions
                    or action == original or original != request["played"]
                ):
                    raise ValueError("Invalid alternative")
                break
            frame -= 1
        state = backend.step(slot, original)
    else:
        raise ValueError("Missing decision")

    state = backend.step(slot, action)
    if not state.done and state.active_actor == 1:
        model, _ = _policy(session, player.hero, deck.hero, specialist)
        agent = NeuralAgent(
            model, StateEncoder(session.catalog, starting_life=session._deck_starting_life(deck)),
            greedy=record.seat1 != "active-sampled",
        )
        for _ in range(64):
            if state.done or state.active_actor != 1:
                break
            visible = replace(state, oracle=None, events=[])
            state = backend.step(slot, agent.select_action(visible))
    if state.active_actor not in (None, 0) or (not state.done and state.active_actor != 0):
        raise RuntimeError("No human decision reached")
    return {"board": actor_board(state)}


def _visible_card(item: dict[str, Any], *, arsenal_owner: int | None = None) -> dict[str, Any]:
    card: dict[str, Any] = {"id": str(item["oid"]), "card": None}
    own_arsenal = arsenal_owner is not None and item.get("owner") == arsenal_owner
    if (not item["face_down"] or own_arsenal) and item.get("card_id"):
        card["card"] = item["card_id"]
        if item["face_down"]:
            card["faceDown"] = True
        if item.get("tapped"):
            card["tapped"] = True
        if item.get("minus_d"):
            card["minusDefense"] = item["minus_d"]
    return card


def actor_board(state: StepResult) -> dict[str, Any]:
    """Only for the active seat. Terminal practice views default to seat zero."""
    view = state.view
    if not view:
        raise ValueError("Missing observation")
    observer = 0 if state.done and state.active_actor is None else state.active_actor
    zones = {}
    for name, zone in view["zones"].items():
        hidden = name in {"opp_hand", "opp_arsenal", "opp_deck", "self_deck"}
        arsenal_owner = observer if name == "self_arsenal" else None
        zones[name] = {
            "count": zone["count"],
            "cards": [
                _visible_card(item, arsenal_owner=arsenal_owner)
                for item in ([] if hidden else zone.get("items", []))
            ],
        }
    progress = view.get("decision_progress") if not state.done else None
    if progress and progress["kind"] == "selection":
        # Only identify actionable cards the engine already exposed to this actor.
        available = {
            a["obj1"]
            for a in state.legal_actions
            if a["kind"] in {"pick_shuffle_card", "pick_discard_card"}
        }
        visible = {c["id"] for zone in zones.values() for c in zone["cards"]}
        cards = [
            {"id": str(c["oid"]), "card": c["card_id"]}
            for c in view.get("selection_choices", [])
            if c["oid"] in available and str(c["oid"]) not in visible
        ]
        if cards:
            zones["inspection"] = {"count": len(cards), "cards": cards}
    return {
        "turn": state.turn,
        "phase": state.phase,
        "active": state.active_player,
        "life": view["self_life"],
        "opponentLife": view["opp_life"],
        "resources": view["self_res"],
        "points": view["self_ap"],
        "chi": str(view["self_chi"]),
        "zones": zones,
        "combat": view["combat"],
        **({"duelLog": state.duel_log} if state.duel_log else {}),
        **({"duelDetails": state.duel_details} if state.duel_details else {}),
        **({"progress": progress} if progress else {}),
        "actions": [] if state.done else state.legal_actions,
        "result": state.result,
        "winner": state.winner,
    }
