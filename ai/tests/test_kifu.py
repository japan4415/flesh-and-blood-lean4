"""Tests for kifu persistence, deterministic replay loading, and KL-anchored kifu training."""

from __future__ import annotations

import threading
from pathlib import Path

import httpx
import numpy as np
import torch

from fab_ai.encoding.state import ORACLE_DIM
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.ui.inspector import GameInspectorSession
from fab_ai.ui.server import InspectorHTTPServer


def _make_temp_checkpoint(session: GameInspectorSession, out_path: Path) -> Path:
    cfg = ModelConfig(
        vocab_size=session.catalog.vocab_size,
        d_model=64,
        n_heads=4,
        n_layers=2,
        d_ff=128,
        oracle_dim=ORACLE_DIM,
    )
    with torch.random.fork_rng(devices=[]):
        torch.manual_seed(42)
        model = FabPolicyValueNet(cfg, session.catalog.feature_matrix)
    torch.save(
        {
            "model_config": cfg.to_dict(),
            "model_state_dict": model.state_dict(),
        },
        out_path,
    )
    return out_path


def test_kifu_save_load_and_kl_anchored_training(tmp_path: Path) -> None:
    kifu_dir = tmp_path / "kifu"
    out_dir = tmp_path / "kifu_ft"
    session = GameInspectorSession(
        allow_image_network=False,
        kifu_dir=kifu_dir,
        kifu_out_dir=out_dir,
    )
    base_ckpt = _make_temp_checkpoint(session, tmp_path / "base.pt")
    session.new_game(seed=1, seat0="human", seat1=str(base_ckpt), advisor=str(base_ckpt))

    server = InspectorHTTPServer(("127.0.0.1", 0), session)
    host, port = server.server_address
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()

    try:
        with httpx.Client(base_url=f"http://{host}:{port}", timeout=60.0) as client:
            # 1. Play several moves alternating Human (action 0) and AI step
            st = client.get("/api/state").json()
            for _ in range(6):
                if st["frame"]["done"]:
                    break
                if st["active_is_human"]:
                    st = client.post("/api/action", json={"action_idx": 0}).json()
                else:
                    st = client.post("/api/step_ai", json={"use_advisor": False}).json()

            # 2. Save kifu via REST API
            saved_resp = client.post("/api/kifu/save", json={"note": "pytest kifu"}).json()
            kifu_id = saved_resp["saved"]["kifu_id"]
            assert len(saved_resp["kifus"]) == 1
            assert (kifu_dir / f"{kifu_id}.json").is_file()

            # 3. Verify GET /api/kifus and POST /api/kifu/load
            listed = client.get("/api/kifus").json()["kifus"]
            assert len(listed) == 1
            assert listed[0]["kifu_id"] == kifu_id

            loaded = client.post("/api/kifu/load", json={"kifu_id": kifu_id}).json()
            assert loaded["view_frame_idx"] == 0
            assert loaded["total_frames"] == saved_resp["saved"]["decisions"] + 1

            # 4. Fine-tune from saved kifu via POST /api/kifu/train
            train_resp = client.post(
                "/api/kifu/train",
                json={
                    "base_checkpoint": str(base_ckpt),
                    "mode": "human_and_winner",
                    "epochs": 3,
                    "kl_coef": 0.15,
                    "switch_to_new": True,
                },
            ).json()
            assert "summary" in train_resp, train_resp
            summary = train_resp["summary"]
            assert summary["num_kifus"] == 1
            assert summary["num_samples"] >= 1
            assert np.isfinite(summary["pi_loss"])
            assert np.isfinite(summary["kl"])
            assert Path(summary["saved_checkpoint"]).is_file()
            assert Path(summary["latest_checkpoint"]).is_file()
            # Seat 1 & advisor automatically switched to newly trained checkpoint
            assert train_resp["state"]["settings"]["advisor"] == summary["saved_checkpoint"]
            assert train_resp["state"]["settings"]["seat1"] == summary["saved_checkpoint"]
    finally:
        server.shutdown()
        server.server_close()
        session.close()
        thread.join(timeout=5.0)
