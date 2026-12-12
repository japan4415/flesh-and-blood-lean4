"""Integration tests for the Talishar-style Tabletop & Evaluation Inspector UI backend."""

from __future__ import annotations

import threading

import httpx

from fab_ai.encoding.state import ZONE_TO_IDX
from fab_ai.ui.inspector import GameInspectorSession
from fab_ai.ui.server import create_server


def test_ui_server_endpoints_eval_and_branching() -> None:
    server = create_server(host="127.0.0.1", port=0)
    host, port = server.server_address
    base = f"http://{host}:{port}"
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()

    try:
        with httpx.Client(base_url=base, timeout=30.0) as client:
            # 1. Static HTML / CSS / JS assets served cleanly
            r_html = client.get("/")
            assert r_html.status_code == 200
            assert "FaB AI Arena" in r_html.text
            assert client.get("/static/styles.css").status_code == 200
            assert client.get("/static/app.js").status_code == 200

            # 2. Config discovery
            cfg = client.get("/api/config").json()
            assert "human" in cfg["controllers"]
            assert "heuristic" in cfg["controllers"]
            assert len(cfg["decks"]) >= 1

            # 3. Initial state + ranked legal action evaluations
            st0 = client.get("/api/state").json()
            assert st0["is_live"] is True
            assert st0["total_frames"] == 1
            frame0 = st0["frame"]
            ev0 = frame0["evaluation"]
            assert len(ev0["actions"]) >= 1
            prob_sum = sum(a["prob"] for a in ev0["actions"])
            assert abs(prob_sum - 1.0) < 0.02
            assert 0.0 <= ev0["bottom_win_prob"] <= 1.0
            assert frame0["bottom"]["hand"]["revealed"] is True
            assert frame0["top"]["hand"]["revealed"] is False

            # 4. Step AI a few times, check timeline & historical frame inspection
            for _ in range(4):
                st_next = client.post("/api/step_ai", json={"use_advisor": True}).json()
            assert st_next["total_frames"] == 5
            assert len(st_next["timeline"]) == 5
            assert len(st_next["action_log"]) == 4

            # Inspect past frame #1 without mutating live game
            hist1 = client.get("/api/state?frame=1").json()
            assert hist1["is_live"] is False
            assert hist1["view_frame_idx"] == 1
            assert hist1["total_frames"] == 5

            # 5. Deterministic Undo & What-If Branching back to step 2
            branched = client.post("/api/branch", json={"step": 2}).json()
            assert branched["is_live"] is True
            assert branched["total_frames"] == 3
            assert len(branched["action_log"]) == 2

            undone = client.post("/api/undo", json={"steps": 1}).json()
            assert undone["total_frames"] == 2

            # Undo with `to_human=True` lands cleanly on a human seat decision
            for _ in range(3):
                client.post("/api/step_ai", json={"use_advisor": True})
            undone_human = client.post("/api/undo", json={"steps": 1, "to_human": True}).json()
            assert undone_human["active_is_human"] is True

            # 6. Settings live update (flip perspective + reveal opponent)
            flipped = client.post(
                "/api/settings",
                json={"perspective": 1, "reveal_opponent": True},
            ).json()
            assert flipped["frame"]["bottom"]["seat"] == 1
            assert flipped["frame"]["top"]["seat"] == 0
            assert flipped["frame"]["top"]["hand"]["revealed"] is True

            # 7. Card image endpoint safety & cache check
            bad_img = client.get("/api/card-image/..%2Fetc%2Fpasswd")
            assert bad_img.status_code == 404
            hero_item = frame0["bottom"]["hero"][0]
            assert hero_item["card"]["image_url"] == f"/api/card-image/{hero_item['card']['id']}"
    finally:
        server.shutdown()
        server.server_close()
        server.session.close()
        thread.join(timeout=5.0)


def test_owner_face_down_arsenal_visible_and_encoded_on_both_turns(tmp_path) -> None:
    """Owner's own face-down arsenal must remain visible in UI and encoded in StateEncoder."""
    sess = GameInspectorSession(
        allow_image_network=False,
        kifu_dir=tmp_path / "kifu",
        kifu_out_dir=tmp_path / "kifu_ft",
    )
    try:
        sess.new_game(seed=1)  # Seat 0 starts with the sample deck.
        placed = False
        for _ in range(30):
            st = sess.get_state()
            acts = st["frame"]["evaluation"]["actions"]
            ars = next((a for a in acts if a["kind"] == "arsenal_put"), None)
            if ars is not None and st["frame"]["active_actor"] == 0:
                placed = True
                sess.apply_action(ars["idx"])
                break
            sess.step_ai(use_advisor=True)
        assert placed, "Expected Seat 0 to reach arsenal_put within 30 steps"

        saw_opp_turn = False
        saw_own_turn = False
        ars_zone_idx = ZONE_TO_IDX["self_arsenal"]
        opp_ars_zone_idx = ZONE_TO_IDX["opp_arsenal"]
        for _ in range(15):
            raw = sess.current_step
            assert raw is not None
            fr = sess.get_state()["frame"]
            ars_items = fr["bottom"]["arsenal"]["items"]
            if ars_items:
                assert ars_items[0]["card"] is not None, "Own arsenal card vanished!"
                assert ars_items[0]["card_id"] is not None
                obs = sess.encoder.encode(raw, sess.history)
                if raw.active_actor == 1:
                    saw_opp_turn = True
                    # From Seat 1's view, Seat 0's face-down arsenal must remain hidden (idx 0)
                    opp_mask = obs.entity_mask & (obs.entity_state_feats[:, opp_ars_zone_idx] > 0.5)
                    assert opp_mask.any()
                    assert int(obs.entity_card_ids[opp_mask][0]) == 0
                elif raw.active_actor == 0:
                    saw_own_turn = True
                    # From Seat 0's view, own face-down arsenal MUST keep its card_id (> 0)
                    own_mask = obs.entity_mask & (obs.entity_state_feats[:, ars_zone_idx] > 0.5)
                    assert own_mask.any()
                    assert int(obs.entity_card_ids[own_mask][0]) > 0
            if saw_opp_turn and saw_own_turn:
                break
            sess.step_ai(use_advisor=True)
        assert saw_opp_turn and saw_own_turn
    finally:
        sess.close()


def test_bravo_hero_activation_has_no_duplicates_and_works(tmp_path) -> None:
    """Hero activate_ability must not be duplicated so clicking Bravo on the board activates it."""
    sess = GameInspectorSession(
        allow_image_network=False,
        kifu_dir=tmp_path / "kifu",
        kifu_out_dir=tmp_path / "kifu_ft",
    )
    try:
        st = sess.new_game(seed=1)
        fr = st["frame"]
        hero_oid = fr["bottom"]["hero"][0]["oid"]
        bravo_acts = [
            a
            for a in fr["evaluation"]["actions"]
            if a["kind"] == "activate_ability" and a["obj1"] == hero_oid
        ]
        assert len(bravo_acts) == 1, f"Expected 1 Bravo activation, got {len(bravo_acts)}"

        # Activating Bravo enters pitch payment and taps Bravo cleanly after paying 2 resources
        r1 = sess.apply_action(bravo_acts[0]["idx"])
        pitch_acts = [a for a in r1["frame"]["evaluation"]["actions"] if a["kind"] == "pitch_card"]
        assert pitch_acts, "Expected pitch_card prompt after activating Bravo with 0 floating res"
        r2 = sess.apply_action(pitch_acts[0]["idx"])
        assert r2["frame"]["bottom"]["hero"][0]["tapped"] is True
        assert r2["frame"]["bottom"]["ap"] == 1  # Go again preserved
    finally:
        sess.close()


def test_cloud_r2_sync_endpoints_and_path_safety(tmp_path) -> None:
    """Verify /healthz, kifu raw/import, and removal of HTTP model imports."""
    from fab_ai.ui.server import InspectorHTTPServer

    sess = GameInspectorSession(
        allow_image_network=False,
        kifu_dir=tmp_path / "kifu",
        kifu_out_dir=tmp_path / "kifu_ft",
    )
    server = InspectorHTTPServer(("127.0.0.1", 0), sess)
    port = server.server_address[1]
    base = f"http://127.0.0.1:{port}"
    th = threading.Thread(target=server.serve_forever, daemon=True)
    th.start()
    try:
        with httpx.Client(base_url=base, timeout=30.0) as client:
            health = client.get("/healthz")
            assert health.status_code == 200
            assert health.json()["ok"] is True

            # Save a kifu, read its raw JSON, then re-import it under a new ID
            saved = client.post("/api/kifu/save", json={"note": "r2-sync-test"}).json()
            kifu_id = saved["saved"]["kifu_id"]
            raw_rec = client.get(f"/api/kifu/raw/{kifu_id}").json()
            assert raw_rec["kifu_id"] == kifu_id
            assert raw_rec["note"] == "r2-sync-test"

            raw_rec["kifu_id"] = "test_r2_import_roundtrip"
            imp = client.post("/api/kifu/import", json={"record": raw_rec}).json()
            assert imp == {"ok": True, "imported": ["test_r2_import_roundtrip"]}
            raw_rec2 = client.get("/api/kifu/raw/test_r2_import_roundtrip").json()
            assert raw_rec2["kifu_id"] == "test_r2_import_roundtrip"

            # The old endpoint is gone, including for invalid paths
            bad_ckpt = client.post(
                "/api/checkpoint/import",
                content=b"abc",
                headers={"X-Checkpoint-Path": "../escape.pt"},
            )
            assert bad_ckpt.status_code == 404
    finally:
        server.shutdown()
        server.server_close()
        sess.close()


def test_private_deck_bottom_hidden_on_live_and_historical_frames(tmp_path):
    session = GameInspectorSession(allow_image_network=False, kifu_dir=tmp_path)
    try:
        session.history.update([
            {"kind": "self_deck_bottom", "owner": 0, "card_id": "WTR_057_R"},
            {"kind": "self_deck_bottom", "owner": 1, "card_id": "WTR_058_Y"},
        ])
        live = session.update_settings(reveal_opponent=False)["frame"]
        assert live["bottom"]["pitch_stack"]
        assert live["top"]["pitch_stack"] == []
        session.step_ai(use_advisor=True)
        assert session.get_state(0)["frame"]["top"]["pitch_stack"] == []
        session.update_settings(reveal_opponent=True)
        assert session.get_state(0)["frame"]["top"]["pitch_stack"]
    finally:
        session.close()
