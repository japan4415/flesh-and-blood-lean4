# syntax=docker/dockerfile:1.7
# The verified Linux bridge is staged before Docker runs.
FROM --platform=linux/amd64 python:3.13-slim-bookworm AS runtime

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates \
    libgmp10 \
    libstdc++6 \
    && rm -rf /var/lib/apt/lists/*

COPY --from=ghcr.io/astral-sh/uv:latest /uv /usr/local/bin/uv

WORKDIR /srv/ai

# Install CPU-only PyTorch first to keep the container image compact (~180 MB vs ~2.5 GB CUDA)
RUN uv pip install --system --no-cache \
    --index-url https://download.pytorch.org/whl/cpu \
    "torch==2.15.0"

COPY pyproject.toml README.md ./
COPY src/ ./src/

RUN uv pip install --system --no-cache \
    "boto3==1.44.23" \
    "httpx>=0.28.0" \
    "numpy==2.5.5" \
    "pydantic>=2.10.0" \
    "pyyaml>=6.0.2" \
    && uv pip install --system --no-cache --no-deps .

# Copy deck definitions and compiled Lean 4 bridge binary from the verified staging directory
COPY decks/silver_age/sample.json ./decks/silver_age/
COPY --chmod=755 cloudflare/.bridge/fab-env-server \
    /srv/.lake/build/bin/fab-env-server

# Generate Silver Age card catalog directly from the Lean 4 engine (zero gitignored artifacts needed)
RUN mkdir -p /srv/ai/artifacts /srv/ai/replays/kifu /srv/ai/artifacts/card_images && \
    /srv/.lake/build/bin/fab-env-server --export-cards --format silver_age \
    > /srv/ai/artifacts/cards_silver_age.json

ENV FAB_SERVING=1 PYTHONPATH=/srv/ai/src OMP_NUM_THREADS=1 \
    MKL_NUM_THREADS=1 \
    TORCH_NUM_THREADS=1 \
    PYTHONUNBUFFERED=1

# Exercise the actual AI adapter before a staged binary can reach deployment.
RUN timeout 90 python -B - <<'PYTHON'
from fab_ai.ui.inspector import GameInspectorSession

session = GameInspectorSession(allow_image_network=False)
try:
    if session.step_ai(use_advisor=True)["total_frames"] != 2:
        raise RuntimeError("Incompatible bridge API")
finally:
    session.close()
PYTHON

EXPOSE 8765

CMD ["fab-ui", "--host", "0.0.0.0", "--port", "8765"]
