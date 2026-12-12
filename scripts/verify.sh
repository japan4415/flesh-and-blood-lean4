#!/usr/bin/env bash
# 全体の検証。main へマージする前に通す（docs/lean-guidelines.md §7）。
# 1 つでも失敗したら、そこで止まる。
set -euo pipefail

cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

step() { printf '\n==> %s\n' "$*"; }

step "1/5 build (--wfail)"
lake build Fab FabCards FabDriver FabBridge FabTest --wfail

step "2/5 test"
lake test

step "3/5 axiom audit (lake check)"
# サンドボックスは Linux でしか動かない。自分のコードを自分のマシンで検査するので外す。
# 対象は defaultTargets（検証コア Fab だけ）。
lake check --inadvisably-no-sandbox

step "4/5 generated cards and coverage check"
uv run --no-project scripts/gen_lean.py --check
uv run --no-project scripts/gen_lean.py --check \
  --in data/normalized/arc_cards.json --out FabCards/ARC/Meta.lean
uv run --no-project scripts/gen_lean.py --check \
  --in data/normalized/cru_cards.json --out FabCards/CRU/Meta.lean
uv run --no-project scripts/gen_lean.py --check \
  --in data/normalized/mon_cards.json --out FabCards/MON/Meta.lean
uv run --no-project scripts/gen_lean.py --check \
  --in data/normalized/ele_cards.json --out FabCards/ELE/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/evr_cards.json --out FabCards/EVR/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/rvd_cards.json --out FabCards/RVD/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/upr_cards.json --out FabCards/UPR/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/dyn_cards.json --out FabCards/DYN/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/out_cards.json --out FabCards/OUT/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/dtd_cards.json --out FabCards/DTD/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/tcc_cards.json --out FabCards/TCC/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/evo_cards.json --out FabCards/EVO/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/hvy_cards.json --out FabCards/HVY/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/mst_cards.json --out FabCards/MST/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/fst_cards.json --out FabCards/FST/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/ros_cards.json --out FabCards/ROS/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/hnt_cards.json --out FabCards/HNT/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/sea_cards.json --out FabCards/SEA/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/mpg_cards.json --out FabCards/MPG/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/sup_cards.json --out FabCards/SUP/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/pen_cards.json --out FabCards/PEN/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/omn_cards.json --out FabCards/OMN/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/mpw_cards.json --out FabCards/MPW/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/iar_cards.json --out FabCards/IAR/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/mpa_cards.json --out FabCards/MPA/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/ard_cards.json --out FabCards/ARD/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/spw_cards.json --out FabCards/SPW/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/prm_cards.json --out FabCards/PRM/Meta.lean

uv run --no-project scripts/gen_lean.py --check --in data/normalized/lss_cards.json --out FabCards/LSS/Meta.lean

uv run --no-project scripts/coverage.py --check

step "5/5 rule citations"
uv run --no-project scripts/cr_citations.py

printf '\nverify: OK\n'
