#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
AI_DIR="$(cd "$(dirname "$0")/.." && pwd)"
cd "$AI_DIR/.."
lake build fab-env-server --wfail

BIN="$PWD/.lake/build/bin/fab-env-server"
mkdir -p "$AI_DIR/artifacts"
catalog="$AI_DIR/artifacts/cards_silver_age.json"
tmp=$(mktemp "$catalog.XXXXXX")
trap 'rm -f "$tmp"' EXIT
"$BIN" --export-cards --format silver_age > "$tmp"
mv "$tmp" "$catalog"
ls -lh "$BIN" "$catalog"
