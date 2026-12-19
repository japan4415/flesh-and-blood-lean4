import json
from types import SimpleNamespace

import pytest

from fab_ai.eval import bravo_match as match
from fab_ai.eval.bravo_report import estimate, report


def populate(root):
    (root / "manifest.json").write_text(json.dumps({"seed": 7, "pairs": 2}))
    for seed in (7, 8):
        for a, b in match.MATCHES:
            rows = []
            for first in (True, False):
                rows.append(
                    {
                        "a": a,
                        "b": b,
                        "first": first,
                        "seat": int(first),
                        "seed": seed,
                        "result": "win" if (a == "v6") == first else "loss",
                        "turns": 12,
                        "margin": 2 if first else -4,
                        "rollbacks": 0,
                        "opening": str(seed),
                    }
                )
            (root / f"{seed}-{a}-{b}.json").write_text(json.dumps(rows))


def test_report_counts_only_common_seeds(tmp_path):
    populate(tmp_path)
    (tmp_path / "8-v6-m35.json").unlink()
    with pytest.raises(ValueError, match="missing pairs"):
        report(tmp_path)
    data = report(tmp_path, partial=True)
    assert data["common_seeds"] == 1
    assert data["missing_pairs"] == 1
    m = data["matches"]["v6-v5"]
    assert (m["first_wins"], m["second_wins"], m["win_rate"]["mean"]) == (1, 0, 0.5)
    assert m["mean_life_margin"] == -1
    changes = data["against_fixed"]["v6-v5"]
    assert changes["win_to_loss"] == changes["loss_to_win"] == 1
    assert changes["win_rate_delta"]["mean"] == 0


@pytest.mark.parametrize(("key", "value"), [("seat", 0), ("opening", "other"), ("seed", 42)])
def test_bad_pair_is_rejected(tmp_path, key, value):
    populate(tmp_path)
    path = tmp_path / "7-v6-v5.json"
    rows = json.loads(path.read_text())
    rows[0][key] = value
    path.write_text(json.dumps(rows))
    with pytest.raises(ValueError):
        report(tmp_path, partial=True)


def test_truncation_blocks_estimate(tmp_path):
    populate(tmp_path)
    path = tmp_path / "8-v6-fixed.json"
    rows = json.loads(path.read_text())
    rows[0]["result"] = "truncated"
    path.write_text(json.dumps(rows))
    data = report(tmp_path)
    assert data["matches"]["v6-fixed"]["win_rate"] is None
    assert data["against_fixed"]["v6-v5"] is None


def test_bootstrap_resamples_seed_scores():
    assert estimate([0.5] * 500)["ci95"] is None
    scores = [0, 1] * 50
    stats = estimate(scores)
    assert stats == estimate(scores)
    low, high = stats["ci95"]
    assert low < 0.43 < stats["mean"] < 0.57 < high


@pytest.mark.parametrize("first", [True, False])
def test_first_player_is_not_always_seat_zero(first, monkeypatch):
    class Env:
        def reset(self, slot, matchup, seed, *, include_oracle):
            assert not include_oracle
            return SimpleNamespace(active_player=1, active_actor=1, done=False)

        def step(self, slot, index, *, include_oracle):
            assert not include_oracle and index == 1
            return SimpleNamespace(
                done=True,
                winner=1,
                active_actor=None,
                rolled_back=False,
                truncated=False,
                turn=20,
                decisions=150,
                view={"self_life": 0, "opp_life": 5},
            )

    monkeypatch.setattr(match, "state_key", lambda s: "opening")
    monkeypatch.setattr(match, "practice_action", lambda env, agent, s: agent)
    row = match.play(Env(), {"v6": int(first), "v5": int(not first)}, None, 42, "v6", "v5", first)
    assert row["result"] == ("win" if first else "loss")
    assert row["margin"] == (5 if first else -5)


@pytest.mark.parametrize("imitation,a,b", [(False, "v6", "v5"), (True, "finetune", "scratch")])
def test_head_to_head(tmp_path, imitation, a, b):
    populate(tmp_path)
    manifest = {"seed": 7, "pairs": 2, "imitation": imitation, "head_to_head": True}
    (tmp_path / "manifest.json").write_text(json.dumps(manifest))
    for seed in (7, 8):
        source = tmp_path / f"{seed}-v6-v5.json"
        rows = json.loads(source.read_text())
        for row in rows:
            row.update(a=a, b=b)
        (tmp_path / f"{seed}-{a}-{b}.json").write_text(json.dumps(rows))
    data = report(tmp_path)
    assert data["common_seeds"] == 2 and data["missing_pairs"] == 0
    assert list(data["matches"]) == [f"{a}-{b}"]
    assert data["matches"][f"{a}-{b}"]["games"] == 4
    assert data["against_fixed"] == {}
