"""Replay public fixtures through the Linux and Emscripten builds of FabWasm."""

import argparse
import subprocess
from dataclasses import dataclass
from itertools import zip_longest
from pathlib import Path
from tempfile import TemporaryFile


@dataclass(frozen=True)
class Fixture:
    name: str
    fmt: int
    equipment: str  # hero followed by equipment
    cards: str
    copies: int
    extras: str
    moves: str
    result: tuple[str, str]

    def args(self, hidden: bool) -> list[str]:
        cards = self.cards.split() * self.copies

        def pool(order):
            return " ".join([*self.equipment.split(), *order, *self.extras.split()])

        moves = self.moves.split()
        # The first five decisions end at the opening hands, before any card is played.
        return [
            "--duel-trace",
            str(self.fmt),
            "42",
            pool(cards),
            pool(cards[::-1] if hidden else cards),
            *(moves[:5] if hidden else moves),
        ]


FIXTURES = [
    Fixture(
        "silver_age",
        0,
        "BDD_001 WTR_040 WTR_042",
        "WTR_054_R WTR_055_Y WTR_056_B WTR_057_R WTR_058_Y WTR_059_B WTR_060_R "
        "WTR_061_Y WTR_062_B WTR_063_R WTR_064_Y WTR_065_B WTR_066_R WTR_067_Y "
        "WTR_068_B WTR_069_R WTR_070_Y WTR_071_B WTR_072_R WTR_073_Y",
        2,
        "",
        "0:0 0:43 0:2 1:43 1:2 0:1 0:0 0:0 1:0 0:0 0:0 0:0 1:0 0:1 0:0 0:5",
        ("loss", "win"),
    ),
    Fixture(
        "classic_constructed",
        1,
        "WTR_038 WTR_040 WTR_150",
        "WTR_048_R WTR_050_B WTR_051_R WTR_052_Y WTR_053_B WTR_054_R WTR_056_B "
        "WTR_057_R WTR_059_B WTR_060_R WTR_062_B WTR_063_R WTR_064_Y WTR_065_B "
        "WTR_066_R WTR_068_B WTR_167_R WTR_178_B WTR_191_R WTR_208_B",
        3,
        "AOL_006 APS_008_R",
        "0:0 0:65 0:4 1:65 1:4 0:1 0:0 0:0 0:0 1:0 0:0 1:0 1:2 0:0 1:0 0:1",
        ("loss", "win"),
    ),
]


def run(command: list[str], args: list[str], label: str) -> list[str]:
    # Node may exit before a large pipe has drained. Give stdout a regular file.
    with TemporaryFile() as out:
        proc = subprocess.run(command + args, stdout=out, timeout=300, check=False)
        if proc.returncode:
            raise ValueError(f"{label}: process exited {proc.returncode}")
        out.seek(0)
        return out.read().decode().splitlines()


def compare(expected: list[str], actual: list[str], label: str) -> None:
    step, seat = 0, "-"
    for left, right in zip_longest(expected, actual):
        if left and left.startswith("@events "):
            step += 1
            seat = "-"
        if left and left.startswith("@seat "):
            seat = left[-1]
        if left != right:
            kind = (left or right or "<empty>").partition("\t")[0].split(" ")[0]
            raise ValueError(f"{label}: step {step}, seat {seat}, row {kind} differs")


def validate(
    rows: list[str], label: str, case: Fixture, hidden: bool
) -> list[list[list[str]]]:
    frames = []
    events = []
    for line in rows:
        if line.startswith("@events ") and len(frames) == len(events) + 1:
            events.append(line)
        elif line == "@seat 0" and len(frames) == len(events):
            frames.append([[]])
        elif line == "@seat 1" and frames and len(frames[-1]) == 1:
            frames[-1].append([])
        elif frames and line.startswith(("v\t", "a\t", "z\t", "c\t", "d\t", "u\t", "l\t", "b\t", "h\t")):
            frames[-1][-1].append(line)
        else:
            raise ValueError(f"{label}: malformed trace at step {len(events)}")
    moves = case.moves.split()[:5] if hidden else case.moves.split()
    if len(events) != len(moves) or len(frames) != len(moves) + 1:
        raise ValueError(f"{label}: incomplete replay at step {len(events)}")
    for step, frame in enumerate(frames):
        if len(frame) != 2 or not all(v and v[0].startswith("v\t") for v in frame):
            raise ValueError(f"{label}: step {step}: missing observation")
        logs = [[row.split("\t") for row in view if row.startswith("l\t")] for view in frame]
        if logs[0] != logs[1] or any(row[4] == "draw" and row[5] != "-" for row in logs[0]):
            raise ValueError(f"{label}: step {step}: private history exposed")
        details = [[row for row in view if row.startswith("b\t")] for view in frame]
        if details[0] != details[1]:
            raise ValueError(f"{label}: step {step}: public effects differ between seats")
        combat = [[row for row in view if row.startswith("c\t")] for view in frame]
        if combat[0] != combat[1]:
            raise ValueError(f"{label}: step {step}: combat differs between seats")
        for seat, view in enumerate(frame):
            hand_ids = {card.split(":")[0] for row in view if row.startswith("z\tself.hand\t")
                        for card in row.split("\t")[3].split()}
            decisions = [row.split("\t") for row in view if row.startswith("h\t")]
            if decisions and (view[0].split("\t")[4] != str(seat) or
                              {row[1] for row in decisions} != hand_ids):
                raise ValueError(f"{label}: step {step}: wrong hand for private explanations")
            for _, obj, kind, reason in decisions:
                modes = {"play", "instant", "play-right", "meld"} if kind == "play" else {kind}
                allowed = any(row.startswith("a\t") and row.split("\t")[2] in modes
                              and row.split("\t")[3] == obj for row in view)
                if allowed != (reason == "allowed"):
                    raise ValueError(f"{label}: step {step}: explanation disagrees with legal actions")
            progress = [row for row in view if row.startswith("u\t")]
            pitches = {row.split("\t")[3] for row in view if row.startswith("a\t") and row.split("\t")[2] == "pitch"}
            if pitches:
                if len(progress) != 1 or not progress[0].startswith("u\tpayment\t"):
                    raise ValueError(f"{label}: step {step}: missing payment")
                gains = progress[0].split("\t")[4].split()
                if {gain.split(":")[0] for gain in gains} != pitches:
                    raise ValueError(f"{label}: step {step}: unexpected pitch preview")
            if progress and view[0].split("\t")[4] != str(seat):
                raise ValueError(f"{label}: step {step}: private progress exposed")
        result = tuple(v[0].split("\t")[-1] for v in frame)
        if result != (case.result if step == len(moves) and not hidden else ("-", "-")):
            raise ValueError(f"{label}: step {step}: unexpected result {result}")
        if step < len(moves):
            seat, index = moves[step].split(":")
            if not any(row.startswith(f"a\t{index}\t") for row in frame[int(seat)]):
                raise ValueError(f"{label}: step {step + 1}: move not offered")
    if any("z\topponent.hand\t4\t" not in view for view in frames[5]):
        raise ValueError(f"{label}: step 5: expected only the opponent hand count")
    if not hidden and not any("Fab.Event.pitched" in e for e in events):
        raise ValueError(f"{label}: missing pitch event")
    if case.name == "classic_constructed" and not hidden:
        for step, seat, kind in [(5, 0, "play"), (6, 0, "pitch"), (12, 1, "defend")]:
            if not any(row.startswith("h\t") and row.split("\t")[2] == kind for row in frames[step][seat]):
                raise ValueError(f"{label}: step {step}: missing {kind} decision")
        history = [row.split("\t")[4] for row in frames[10][0] if row.startswith("l\t")]
        if history[-5:] != ["play", "pitch", "pitch", "resolve", "attack"]:
            raise ValueError(f"{label}: step 10: incorrect public history")
        for step, stage in [(10, "attack"), (12, "defend"), (15, "reaction")]:
            if "b\tattack\tWTR_057_R\t8\t8\t8" not in frames[step][0]:
                raise ValueError(f"{label}: step {step}: missing attack breakdown")
            if f"c\t8\t0\t{stage}\t8" not in frames[step][0]:
                raise ValueError(f"{label}: step {step}: unexpected combat projection")
    return frames


def hand(trace, case: Fixture) -> list[str]:
    for row in trace[5][1]:
        if row.startswith("z\tself.hand\t4\t"):
            return [card.split(":")[-1] for card in row.split("\t")[3].split()]
    raise ValueError(f"{case.name}: step 5: missing opening hand")


def check(native: Path, wasm: Path | None) -> None:
    for case in FIXTURES:
        traces = []
        for hidden in (False, True):
            label = case.name + (" (hidden)" if hidden else "")
            args = case.args(hidden)
            rows = run([str(native.resolve())], args, label + " Linux")
            if wasm:
                compare(rows, run(["node", str(wasm)], args, label + " WASM"), label)
            traces.append(validate(rows, label, case, hidden))
        baseline, variant = traces
        for step, frame in enumerate(variant):
            if baseline[step][0] != frame[0]:
                raise ValueError(
                    f"{case.name}: step {step}: hidden change visible to seat 0"
                )

        if hand(baseline, case) == hand(variant, case):
            raise ValueError(f"{case.name}: opponent's hand did not change")
        print(
            f"{case.name}: {len(baseline) - 1} moves, result and hidden-hand check OK"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("--wasm", type=Path, help="Emscripten fab.js next to fab.wasm")
    options = parser.parse_args()
    check(options.native, options.wasm)
