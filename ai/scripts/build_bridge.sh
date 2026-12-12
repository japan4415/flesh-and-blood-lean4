#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"

echo "[1/2] Building lean_bridge/fab-env-server..."
(cd "$ROOT_DIR/lean_bridge" && lake build fab-env-server)

BIN="$ROOT_DIR/lean_bridge/.lake/build/bin/fab-env-server"
mkdir -p "$ROOT_DIR/artifacts"

echo "[2/2] Exporting static card catalog (silver_age)..."
"$BIN" --export-cards --format silver_age > "$ROOT_DIR/artifacts/cards_silver_age.json"

echo "Done: $BIN"
ls -lh "$BIN" "$ROOT_DIR/artifacts/cards_silver_age.json"
