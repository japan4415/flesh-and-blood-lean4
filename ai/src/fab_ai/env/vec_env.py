"""Idea 2: High-Throughput Vectorized Batched Environment (`W` Lean workers x `S` slots = `W*S` games).

Keeps `num_workers` native `fab-env-server` processes persistently alive across iterations and
dispatches batched `step_batch` calls in parallel over a thread pool, allowing the main process
to execute ONE batched MPS/CUDA GPU forward pass per tick across all active games (zero per-iter
process spawn and zero state_dict pickling overhead).
"""

from __future__ import annotations

import concurrent.futures
from pathlib import Path
from typing import Self

from fab_ai.decks.fabrary import DeckDefinition
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig, StepResult, SubprocessFabBackend


class VectorizedFabEnv:
    """Manages `num_workers * slots_per_worker` concurrent Lean 4 game sessions."""

    def __init__(
        self,
        deck0: DeckDefinition,
        deck1: DeckDefinition,
        *,
        num_workers: int = 8,
        slots_per_worker: int = 8,
        config: SessionConfig | None = None,
        binary: str | Path = DEFAULT_SERVER_BIN,
    ) -> None:
        self.num_workers = max(1, num_workers)
        self.slots_per_worker = max(1, slots_per_worker)
        self.num_envs = self.num_workers * self.slots_per_worker
        self.config = config or SessionConfig(format=deck0.format)
        self.binary = Path(binary)

        self._backends: list[SubprocessFabBackend] = [
            SubprocessFabBackend(self.binary) for _ in range(self.num_workers)
        ]
        self._pool = concurrent.futures.ThreadPoolExecutor(max_workers=self.num_workers)
        self._matchup_id = 0

        # Register matchup across all workers in parallel
        futs = [
            self._pool.submit(be.register_matchup, self._matchup_id, deck0, deck1, self.config)
            for be in self._backends
        ]
        for fut in futs:
            fut.result()

    def _worker_slot(self, env_idx: int) -> tuple[int, int]:
        return divmod(env_idx, self.slots_per_worker)

    def worker_env_indices(self, worker_idx: int) -> list[int]:
        base = worker_idx * self.slots_per_worker
        return list(range(base, base + self.slots_per_worker))

    def submit_worker_tick(
        self,
        worker_idx: int,
        *,
        step_items: list[tuple[int, int]],
        reset_items: list[tuple[int, int]],
        include_view: bool = True,
        include_oracle: bool = False,
    ) -> concurrent.futures.Future[tuple[int, list[tuple[int, StepResult]]]]:
        """Asynchronously execute one worker's steps (`step_batch`) + resets without blocking other workers."""

        def _run() -> tuple[int, list[tuple[int, StepResult]]]:
            be = self._backends[worker_idx]
            out: list[tuple[int, StepResult]] = []
            if step_items:
                pairs = [(self._worker_slot(e)[1], act) for e, act in step_items]
                res_list = be.step_batch(
                    pairs, include_view=include_view, include_oracle=include_oracle
                )
                for (e_idx, _), sr in zip(step_items, res_list, strict=True):
                    out.append((e_idx, sr))
            for e_idx, seed in reset_items:
                _, slot = self._worker_slot(e_idx)
                sr = be.reset(
                    slot,
                    self._matchup_id,
                    seed,
                    include_view=include_view,
                    include_oracle=include_oracle,
                )
                out.append((e_idx, sr))
            return worker_idx, out

        return self._pool.submit(_run)

    def reset_many(
        self,
        env_seeds: list[tuple[int, int]],
        *,
        include_view: bool = True,
        include_oracle: bool = False,
    ) -> dict[int, StepResult]:
        """Reset a subset (or all) of vectorized env indices in parallel across workers."""
        by_worker: list[list[tuple[int, int, int]]] = [[] for _ in range(self.num_workers)]
        for env_idx, seed in env_seeds:
            w, s = self._worker_slot(env_idx)
            by_worker[w].append((env_idx, s, seed))

        def _run_worker(w_idx: int, items: list[tuple[int, int, int]]) -> list[tuple[int, StepResult]]:
            be = self._backends[w_idx]
            out: list[tuple[int, StepResult]] = []
            for env_idx, slot, seed in items:
                res = be.reset(
                    slot,
                    self._matchup_id,
                    seed,
                    include_view=include_view,
                    include_oracle=include_oracle,
                )
                out.append((env_idx, res))
            return out

        futs = [
            self._pool.submit(_run_worker, w_idx, items)
            for w_idx, items in enumerate(by_worker)
            if items
        ]
        results: dict[int, StepResult] = {}
        for fut in futs:
            for env_idx, res in fut.result():
                results[env_idx] = res
        return results

    def step_many(
        self,
        env_actions: list[tuple[int, int]],
        *,
        include_view: bool = True,
        include_oracle: bool = False,
    ) -> dict[int, StepResult]:
        """Execute batched `step_batch` across all workers in parallel."""
        by_worker: list[list[tuple[int, int, int]]] = [[] for _ in range(self.num_workers)]
        for env_idx, act_idx in env_actions:
            w, s = self._worker_slot(env_idx)
            by_worker[w].append((env_idx, s, act_idx))

        def _run_worker(w_idx: int, items: list[tuple[int, int, int]]) -> list[tuple[int, StepResult]]:
            be = self._backends[w_idx]
            pairs = [(slot, act_idx) for _, slot, act_idx in items]
            step_res_list = be.step_batch(
                pairs, include_view=include_view, include_oracle=include_oracle
            )
            return [
                (env_idx, sr)
                for (env_idx, _, _), sr in zip(items, step_res_list, strict=True)
            ]

        futs = [
            self._pool.submit(_run_worker, w_idx, items)
            for w_idx, items in enumerate(by_worker)
            if items
        ]
        results: dict[int, StepResult] = {}
        for fut in futs:
            for env_idx, res in fut.result():
                results[env_idx] = res
        return results

    def close(self) -> None:
        self._pool.shutdown(wait=True)
        for be in self._backends:
            be.close()

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *args: object) -> None:
        self.close()
