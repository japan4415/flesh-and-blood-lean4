"""Measure warm decisions and recovery before enabling server matches."""

from concurrent.futures import ThreadPoolExecutor
from time import perf_counter

from fab_ai.env.backend import DEFAULT_SERVER_BIN, SubprocessFabBackend
from fab_ai.ui.match import MatchEngine


def play(index: int) -> tuple[list[float], float]:
    with SubprocessFabBackend() as backend:
        engine = MatchEngine(backend, DEFAULT_SERVER_BIN)
        game = str(index)
        state = engine.apply(game)
        samples = []
        for revision in range(40):
            start = perf_counter()
            state = engine.apply(game, state["record"], state["actor"], revision, 0)
            samples.append((perf_counter() - start) * 1000)
        start = perf_counter()
        MatchEngine(backend, DEFAULT_SERVER_BIN).apply(game, state["record"], state["actor"], 40, 0)
        return samples, (perf_counter() - start) * 1000


if __name__ == "__main__":
    for count in (1, 4):
        with ThreadPoolExecutor(count) as pool:
            stats = list(pool.map(play, range(count)))
        ms = sorted(x for samples, _ in stats for x in samples)
        print(
            f"{count} games, ms: median={ms[len(ms) // 2]:.2f}, p95={ms[int(len(ms) * 0.95)]:.2f}, "
            f"max recovery={max(r for _, r in stats):.2f}"
        )
