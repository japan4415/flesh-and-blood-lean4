"""Duplicate Match evaluator and Bradley-Terry / Elo rating utilities."""

from __future__ import annotations

import json
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from fab_ai.agents.base import Agent
from fab_ai.cards.catalog import CardCatalog
from fab_ai.decks.fabrary import DeckDefinition
from fab_ai.encoding.history import HistoryTracker
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig, SubprocessFabBackend


@dataclass(slots=True)
class DuplicateMatchSummary:
    """Results of a paired Duplicate Match evaluation (model A vs model B)."""

    total_games: int
    a_wins: int
    b_wins: int
    draws: int
    truncated: int
    total_decisions: int
    a_win_rate: float
    ci_low: float
    ci_high: float
    elo_diff: float


def wilson_ci(wins: float, total: int, z: float = 1.96) -> tuple[float, float]:
    """95% Wilson score confidence interval for win rate."""
    if total <= 0:
        return (0.0, 1.0)
    p = wins / total
    denom = 1.0 + z * z / total
    center = (p + z * z / (2.0 * total)) / denom
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * total)) / total) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def win_rate_to_elo(wr: float) -> float:
    clamped = min(max(wr, 1e-4), 1.0 - 1e-4)
    return 400.0 * math.log10(clamped / (1.0 - clamped))


def _play_one(
    backend: SubprocessFabBackend,
    slot: int,
    matchup_id: int,
    seed: int,
    seat_agents: tuple[Agent, Agent],
    catalog: CardCatalog | None,
    record_replay: bool = False,
) -> tuple[int | None, str, bool, int, list[dict[str, Any]]]:
    hist = HistoryTracker(catalog)
    for ag in seat_agents:
        if hasattr(ag, "on_game_start"):
            ag.on_game_start()
    res = backend.reset(slot, matchup_id, seed, include_view=True)
    trace: list[dict[str, Any]] = []

    while not res.done:
        view = res.view or {}
        zones = view.get("zones") or {}
        actor = res.active_actor if res.active_actor is not None else 0
        dc_self = int((zones.get("self_deck") or {}).get("count", 0))
        dc_opp = int((zones.get("opp_deck") or {}).get("count", 0))
        deck_counts = (dc_self, dc_opp) if actor == 0 else (dc_opp, dc_self)
        hist.update(res.events, deck_counts=deck_counts)

        agent = seat_agents[actor]
        if hasattr(agent, "select_action_with_backend"):
            act_idx = agent.select_action_with_backend(backend, slot, res, hist)
        else:
            act_idx = agent.select_action(res, hist)
        if record_replay:
            trace.append(
                {
                    "turn": res.turn,
                    "phase": res.phase,
                    "actor": actor,
                    "self_life": view.get("self_life"),
                    "opp_life": view.get("opp_life"),
                    "action": res.legal_actions[act_idx] if act_idx < len(res.legal_actions) else None,
                }
            )
        res = backend.step(slot, act_idx, include_view=True)

    return res.winner, res.result, res.truncated, res.decisions, trace


def evaluate_duplicate_match(
    agent_a: Agent,
    agent_b: Agent,
    deck0: DeckDefinition,
    deck1: DeckDefinition,
    *,
    num_pairs: int = 20,
    base_seed: int = 10_000,
    config: SessionConfig | None = None,
    catalog: CardCatalog | None = None,
    binary: str | Path = DEFAULT_SERVER_BIN,
    replay_path: str | Path | None = None,
) -> DuplicateMatchSummary:
    """Run `num_pairs` Duplicate Match pairs (2 * num_pairs games total).

    Each pair uses identical PRNG seed and fixed `(deck0, deck1)` seat assignments while
    swapping which agent pilots Seat 0 vs Seat 1.
    """
    cfg = config or SessionConfig(format=deck0.format)
    a_wins = b_wins = draws = truncated = total_decisions = 0
    replays: list[dict[str, Any]] = []

    with SubprocessFabBackend(binary) as backend:
        backend.register_matchup(0, deck0, deck1, cfg)
        for pair_idx in range(num_pairs):
            seed = base_seed + pair_idx
            # Game 1: A = Seat 0, B = Seat 1
            w1, r1, t1, d1, tr1 = _play_one(
                backend, 0, 0, seed, (agent_a, agent_b), catalog, record_replay=replay_path is not None
            )
            total_decisions += d1
            if t1:
                truncated += 1
            elif w1 == 0:
                a_wins += 1
            elif w1 == 1:
                b_wins += 1
            else:
                draws += 1

            # Game 2: B = Seat 0, A = Seat 1 (same seed, decks fixed, agents swapped)
            w2, r2, t2, d2, tr2 = _play_one(
                backend, 0, 0, seed, (agent_b, agent_a), catalog, record_replay=replay_path is not None
            )
            total_decisions += d2
            if t2:
                truncated += 1
            elif w2 == 1:
                a_wins += 1
            elif w2 == 0:
                b_wins += 1
            else:
                draws += 1

            if replay_path is not None:
                replays.append({"pair": pair_idx, "seed": seed, "seat0": "A", "winner": w1, "result": r1, "steps": tr1})
                replays.append({"pair": pair_idx, "seed": seed, "seat0": "B", "winner": w2, "result": r2, "steps": tr2})

    total = 2 * num_pairs
    score = a_wins + 0.5 * (draws + truncated)
    wr = score / max(total, 1)
    lo, hi = wilson_ci(score, total)

    if replay_path is not None:
        out = Path(replay_path)
        out.parent.mkdir(parents=True, exist_ok=True)
        with out.open("w", encoding="utf-8") as f:
            for item in replays:
                f.write(json.dumps(item, ensure_ascii=False) + "\n")

    return DuplicateMatchSummary(
        total_games=total,
        a_wins=a_wins,
        b_wins=b_wins,
        draws=draws,
        truncated=truncated,
        total_decisions=total_decisions,
        a_win_rate=round(wr, 4),
        ci_low=round(lo, 4),
        ci_high=round(hi, 4),
        elo_diff=round(win_rate_to_elo(wr), 1),
    )
