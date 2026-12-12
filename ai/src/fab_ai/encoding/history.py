"""Per-seat observable history tracker (Pitch Stack bottom queue + public counters)."""

from __future__ import annotations

from collections import deque
from typing import Any

from fab_ai.cards.catalog import CardCatalog


class HistoryTracker:
    """Tracks owner-observable Pitch Stack bottom queues and public event counters.

    Strictly respects I10 information boundaries:
    - Each seat's `pitch_stack[seat]` is updated ONLY from `self_deck_bottom` events belonging
      to that seat, and reset on `deck_shuffled(seat)` (or invalidated on
      `deck_prefix_shuffled(seat, count)` when `count >= deck_len - len(queue)`).
    - Public counters record only public events (`damage_dealt`, `pitched`, `clashed`, etc.).
    """

    def __init__(self, catalog: CardCatalog | None = None, max_stack: int = 16) -> None:
        self.catalog = catalog
        self.max_stack = max_stack
        self.pitch_stack: list[deque[str]] = [deque(maxlen=max_stack), deque(maxlen=max_stack)]
        self.pitched_count: list[int] = [0, 0]
        self.pitched_resources: list[int] = [0, 0]
        self.damage_taken: list[int] = [0, 0]
        self.clashes_won: list[int] = [0, 0]

    def reset(self) -> None:
        for s in (0, 1):
            self.pitch_stack[s].clear()
            self.pitched_count[s] = 0
            self.pitched_resources[s] = 0
            self.damage_taken[s] = 0
            self.clashes_won[s] = 0

    def update(
        self,
        events: list[dict[str, Any]],
        deck_counts: tuple[int, int] | None = None,
    ) -> None:
        for ev in events:
            kind = ev.get("kind")
            owner = ev.get("owner")
            if kind == "deck_shuffled" and owner in (0, 1):
                self.pitch_stack[owner].clear()
            elif kind == "deck_prefix_shuffled" and owner in (0, 1):
                prefix_cnt = int(ev.get("count") or 0)
                q = self.pitch_stack[owner]
                if deck_counts is None or prefix_cnt >= max(0, deck_counts[owner] - len(q)):
                    q.clear()
            elif kind == "self_deck_bottom" and owner in (0, 1):
                cid = ev.get("card_id")
                if isinstance(cid, str) and cid:
                    self.pitch_stack[owner].append(cid)
            elif kind == "pitched" and owner in (0, 1):
                self.pitched_count[owner] += 1
                self.pitched_resources[owner] += int(ev.get("count") or 0)
            elif kind == "damage_dealt" and owner in (0, 1):
                self.damage_taken[owner] += int(ev.get("count") or 0)
            elif kind == "clashed" and owner in (0, 1):
                self.clashes_won[owner] += 1

    def clone(self) -> HistoryTracker:
        """O(1) shallow clone sharing the immutable `CardCatalog` reference (fast MCTS cloning)."""
        out = HistoryTracker(self.catalog, max_stack=self.max_stack)
        out.pitch_stack = [
            deque(self.pitch_stack[0], maxlen=self.max_stack),
            deque(self.pitch_stack[1], maxlen=self.max_stack),
        ]
        out.pitched_count = list(self.pitched_count)
        out.pitched_resources = list(self.pitched_resources)
        out.damage_taken = list(self.damage_taken)
        out.clashes_won = list(self.clashes_won)
        return out

    def self_pitch_stack(self, seat: int) -> list[str]:
        if seat not in (0, 1):
            return []
        return list(self.pitch_stack[seat])
