"""Lightweight HTTP server exposing `GameInspectorSession` and static Talishar-style UI."""

from __future__ import annotations

import argparse
import json
import mimetypes
import os
import re
import webbrowser
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import parse_qs, urlparse

from fab_ai.decks.fabrary import DeckDefinition
from fab_ai.model.release import Release, Storage, load_release
from fab_ai.train.kifu import KifuRecord, load_kifu, save_kifu
from fab_ai.ui.inspector import GameInspectorSession
from fab_ai.ui.kodachi import PracticeGame, Specialist, try_alternative

STATIC_DIR = Path(__file__).resolve().parent / "static"


class InspectorHTTPServer(ThreadingHTTPServer):
    """Threading HTTP server holding a shared `GameInspectorSession`."""

    allow_reuse_address = True

    def __init__(self, server_address: tuple[str, int], session: GameInspectorSession) -> None:
        self.session = session
        self.specialist: Specialist | None = None
        self.practice: PracticeGame | None = None
        super().__init__(server_address, InspectorRequestHandler)


class InspectorRequestHandler(BaseHTTPRequestHandler):
    """Serves static UI files and JSON REST API for the game inspector."""

    server: InspectorHTTPServer  # type: ignore[assignment]

    def log_message(self, format: str, *args: object) -> None:
        # Suppress noisy per-request logs during interactive play
        return

    def _send_json(self, payload: dict[str, Any], status: int = HTTPStatus.OK) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _send_static(self, rel_path: str) -> None:
        target = (STATIC_DIR / rel_path).resolve()
        if not str(target).startswith(str(STATIC_DIR.resolve())) or not target.is_file():
            self.send_error(HTTPStatus.NOT_FOUND, "Static file not found")
            return
        data = target.read_bytes()
        ctype, _ = mimetypes.guess_type(str(target))
        if target.suffix == ".js":
            ctype = "application/javascript; charset=utf-8"
        elif target.suffix == ".css":
            ctype = "text/css; charset=utf-8"
        elif target.suffix == ".html":
            ctype = "text/html; charset=utf-8"
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", ctype or "application/octet-stream")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def _read_json_body(self) -> dict[str, Any]:
        length = int(self.headers.get("Content-Length") or "0")
        if length <= 0:
            return {}
        raw = self.rfile.read(length)
        if not raw:
            return {}
        parsed = json.loads(raw.decode("utf-8"))
        if not isinstance(parsed, dict):
            raise TypeError("JSON body must be an object")
        return parsed

    def do_GET(self) -> None:
        parsed = urlparse(self.path)
        path = parsed.path
        try:
            if path == "/healthz":
                self._send_json({"ok": True})
                return
            if path in ("/", "/index.html"):
                self._send_static("index.html")
                return
            if path.startswith("/static/"):
                self._send_static(path.removeprefix("/static/"))
                return
            if path.startswith("/api/card-image/"):
                card_id = path.removeprefix("/api/card-image/").strip("/")
                img = self.server.session.image_cache.get_image_bytes(card_id)
                if img is None:
                    self.send_error(HTTPStatus.NOT_FOUND, f"Card image not found: {card_id}")
                    return
                img_bytes, ctype = img
                self.send_response(HTTPStatus.OK)
                self.send_header("Content-Type", ctype)
                self.send_header("Content-Length", str(len(img_bytes)))
                self.send_header("Cache-Control", "public, max-age=86400")
                self.end_headers()
                self.wfile.write(img_bytes)
                return
            if path.startswith("/api/kifu/raw/"):
                kifu_id = path.removeprefix("/api/kifu/raw/").strip("/")
                rec = load_kifu(kifu_id, kifu_dir=self.server.session.kifu_dir)
                self._send_json(rec.model_dump())
                return
            if path == "/api/kifus":
                self._send_json({"kifus": self.server.session.list_saved_kifus()})
                return
            if path == "/api/config":
                self._send_json(self.server.session.get_config())
                return
            if path == "/api/state":
                qs = parse_qs(parsed.query)
                frame_param = qs.get("frame", [None])[0]
                frame_idx = int(frame_param) if frame_param is not None else None
                self._send_json(self.server.session.get_state(frame_idx=frame_idx))
                return
            self.send_error(HTTPStatus.NOT_FOUND, f"Unknown path: {path}")
        except Exception as exc:  # noqa: BLE001
            self._send_json({"error": str(exc)}, status=HTTPStatus.INTERNAL_SERVER_ERROR)

    def do_POST(self) -> None:
        parsed = urlparse(self.path)
        path = parsed.path
        try:
            sess = self.server.session
            if path.startswith("/api/checkpoint/") or (sess.serving and path == "/api/kifu/train"):
                self.send_error(HTTPStatus.NOT_FOUND)
                return
            body = self._read_json_body()
            if path == "/internal/practice":
                try:
                    game = body.get("game")
                    op = body.get("op")
                    if op == "branch":
                        if set(body) - {"pool"} != {"op", "game", "frame", "action", "record", "choices", "played"}:
                            raise ValueError("Invalid branch request")
                        with sess._lock:
                            reply = try_alternative(sess, body, self.server.specialist)
                        self._send_json(reply)
                        return
                    keys = {"op", "game", "revision", "action"} if op == "move" else {"op", "game"}
                    sample = op == "start" and body.get("opponent") == "sample"
                    if op == "start" and isinstance(body.get("pool"), str):
                        keys.add("pool")
                    if sample:
                        keys.add("opponent")
                    if (not sess.serving or not isinstance(game, str) or not re.fullmatch(r"[a-f0-9-]{36}", game)
                        or op not in ("start", "state", "move") or set(body) != keys):
                        raise ValueError("Invalid request")
                    with sess._lock:
                        if self.server.practice is None:
                            if op != "start":
                                self._send_json({"error": "expired"}, 410)
                                return
                            self.server.practice = PracticeGame(
                                sess, game, sample=sample, pool=body.get("pool"),
                                specialist=self.server.specialist,
                            )
                        elif op == "start" and (
                            sample == self.server.practice.agent.greedy
                            or body.get("pool") != self.server.practice.pool
                        ):
                            raise ValueError("Cannot change opponent during practice")
                        reply = self.server.practice.play(body)
                    self._send_json(reply)
                except ValueError:
                    self._send_json({"error": "invalid_move"}, 409)
                except Exception:  # noqa: BLE001 -- private failures never cross the service boundary
                    self._send_json({"error": "unavailable"}, 503)
                return
            if path == "/api/kifu/import":
                records_raw = body.get("records")
                if records_raw is None and "record" in body:
                    records_raw = [body["record"]]
                if not isinstance(records_raw, list):
                    self._send_json({"error": "Missing record or records list"}, status=HTTPStatus.BAD_REQUEST)
                    return
                imported: list[str] = []
                for item in records_raw:
                    rec = KifuRecord.model_validate(item)
                    save_kifu(rec, kifu_dir=sess.kifu_dir)
                    imported.append(rec.kifu_id)
                self._send_json({"ok": True, "imported": imported})
                return
            if path == "/api/new_game":
                payload = sess.new_game(
                    deck_path=body.get("deck_path"),
                    seat0=body.get("seat0"),
                    seat1=body.get("seat1"),
                    advisor=body.get("advisor"),
                    seed=body.get("seed"),
                    perspective=body.get("perspective"),
                    reveal_opponent=body.get("reveal_opponent"),
                    show_oracle_value=body.get("show_oracle_value"),
                )
                self._send_json(payload)
                return
            if path == "/api/settings":
                payload = sess.update_settings(
                    seat0=body.get("seat0"),
                    seat1=body.get("seat1"),
                    advisor=body.get("advisor"),
                    perspective=body.get("perspective"),
                    reveal_opponent=body.get("reveal_opponent"),
                    show_oracle_value=body.get("show_oracle_value"),
                )
                self._send_json(payload)
                return
            if path == "/api/action":
                if "action_idx" not in body:
                    self._send_json({"error": "Missing action_idx"}, status=HTTPStatus.BAD_REQUEST)
                    return
                payload = sess.apply_action(int(body["action_idx"]))
                self._send_json(payload)
                return
            if path == "/api/step_ai":
                payload = sess.step_ai(use_advisor=bool(body.get("use_advisor", False)))
                self._send_json(payload)
                return
            if path == "/api/undo":
                payload = sess.undo(
                    steps=int(body.get("steps", 1)),
                    to_human=bool(body.get("to_human", False)),
                )
                self._send_json(payload)
                return
            if path == "/api/kifu/save":
                payload = sess.save_current_kifu(note=str(body.get("note") or ""))
                self._send_json(payload)
                return
            if path == "/api/kifu/load":
                if "kifu_id" not in body:
                    self._send_json({"error": "Missing kifu_id"}, status=HTTPStatus.BAD_REQUEST)
                    return
                payload = sess.load_saved_kifu(str(body["kifu_id"]))
                self._send_json(payload)
                return
            if path == "/api/kifu/train":
                payload = sess.train_from_saved_kifus(
                    base_checkpoint=body.get("base_checkpoint"),
                    kifu_ids=body.get("kifu_ids"),
                    mode=str(body.get("mode") or "human_and_winner"),
                    epochs=int(body.get("epochs", 8)),
                    lr=float(body.get("lr", 1e-4)),
                    kl_coef=float(body.get("kl_coef", 0.15)),
                    switch_to_new=bool(body.get("switch_to_new", True)),
                )
                self._send_json(payload)
                return
            if path == "/api/branch":
                if "step" not in body:
                    self._send_json({"error": "Missing step"}, status=HTTPStatus.BAD_REQUEST)
                    return
                payload = sess.branch_to(int(body["step"]))
                self._send_json(payload)
                return
            self.send_error(HTTPStatus.NOT_FOUND, f"Unknown endpoint: {path}")
        except (TypeError, ValueError) as exc:
            self._send_json({"error": str(exc)}, status=HTTPStatus.BAD_REQUEST)
        except Exception as exc:  # noqa: BLE001
            self._send_json({"error": str(exc)}, status=HTTPStatus.INTERNAL_SERVER_ERROR)


def create_server(
    host: str = "127.0.0.1",
    port: int = 8765,
    *,
    deck_path: str | Path | None = None,
    checkpoint: str | None = None,
) -> InspectorHTTPServer:
    kwargs: dict[str, Any] = {}
    if deck_path is not None:
        kwargs["default_deck"] = deck_path
    if checkpoint is not None:
        kwargs["default_checkpoint"] = checkpoint
    matchups = {}
    if os.getenv("FAB_SERVING") == "1":
        try:
            storage = Storage.model_validate_json(os.environ.pop("FAB_MODEL_READER"))
            manifest = json.loads(os.environ.pop("FAB_MODEL_RELEASE"))
            routes = manifest.pop("matchups", {})
            release = Release.model_validate(manifest)
            for hero, raw in routes.items():
                candidate = Release.model_validate(raw)
                if not re.fullmatch(r"[A-Z0-9_]{1,64}", hero) or candidate.engine != release.engine:
                    raise ValueError("Invalid matchup")
                matchups[hero] = candidate
            deck = DeckDefinition.model_validate_json(os.environ.pop("FAB_SERVING_DECK"))
            if deck.format != "silver_age" or not re.fullmatch(r"[a-zA-Z0-9_-]{1,120}", deck.deck_id):
                raise ValueError("Invalid deck")
            kwargs["serving_deck"] = deck
            kwargs["release"] = load_release(storage, release)
            if "opponent_hero" in kwargs["release"]:
                raise ValueError("Expected a mirror model")
        except Exception:  # noqa: BLE001 -- never log credentials or storage details
            raise RuntimeError("Failed to load approved model or deck") from None
    session = GameInspectorSession(**kwargs)
    server = InspectorHTTPServer((host, port), session)
    if matchups:
        def specialist(hero: str):
            if hero not in matchups:
                return None
            try:
                artifact = load_release(storage, matchups[hero])
                if artifact.get("opponent_hero") != hero:
                    raise ValueError("Mismatched hero")
                return session._build_model(artifact), matchups[hero].version
            except Exception:  # noqa: BLE001 -- keep storage failures private
                raise RuntimeError("Failed to load approved matchup") from None

        server.specialist = specialist
    return server


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Launch interactive Talishar-style Flesh and Blood AI tabletop & eval UI."
    )
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument(
        "--deck",
        default="decks/silver_age/sample.json",
        help="Default normalized deck JSON",
    )
    parser.add_argument(
        "--checkpoint",
        default=None,
        help="Default Neural checkpoint (.pt) for advisor & AI seat (auto-detects best.pt if omitted)",
    )
    parser.add_argument("--open", action="store_true", help="Open browser automatically")
    args = parser.parse_args()

    server = create_server(
        host=args.host,
        port=args.port,
        deck_path=args.deck,
        checkpoint=args.checkpoint,
    )
    url = f"http://{args.host}:{args.port}"
    print(f"[FaB AI UI] Serving Talishar-style tabletop & eval inspector at {url}", flush=True)
    print("[FaB AI UI] Press Ctrl+C to stop.", flush=True)
    if args.open:
        webbrowser.open(url)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n[FaB AI UI] Shutting down...", flush=True)
    finally:
        server.server_close()
        server.session.close()
    return 0
