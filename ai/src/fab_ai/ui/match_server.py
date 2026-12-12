"""Private, single-room Lean server. No inspector routes or model credentials."""

import json
from http.server import BaseHTTPRequestHandler, HTTPServer
from typing import Any

from fab_ai.env.backend import DEFAULT_SERVER_BIN, SubprocessFabBackend
from fab_ai.ui.match import MatchEngine


class MatchServer(HTTPServer):
    # Process requests serially because a room has one speculative Lean slot.
    engine: MatchEngine | None = None

    def __init__(self, address: tuple[str, int]):
        super().__init__(address, MatchHandler)

    def discard_engine(self) -> None:
        if self.engine is not None:
            self.engine.backend.close()
            self.engine = None

    def server_close(self) -> None:
        self.discard_engine()
        super().server_close()


class MatchHandler(BaseHTTPRequestHandler):
    server: MatchServer  # type: ignore[assignment]

    def log_message(self, format: str, *args: object) -> None:
        pass

    def respond(self, status: int, data: dict[str, Any]) -> None:
        raw = json.dumps(data, separators=(",", ":")).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(raw)

    def do_POST(self) -> None:
        if self.path != "/internal/match":
            self.respond(404, {"error": "not_found"})
            return
        try:
            size = int(self.headers.get("Content-Length", 0))
            if not 0 < size <= 1024 * 1024:
                raise ValueError("Invalid length")
            data = json.loads(self.rfile.read(size))
            if not isinstance(data, dict) or not isinstance(data.get("game"), str):
                raise TypeError("Invalid match")
            if data["game"] != self.headers.get("X-Match-Game"):
                raise ValueError("Wrong room")
            if self.server.engine is None:
                self.server.engine = MatchEngine(SubprocessFabBackend(), DEFAULT_SERVER_BIN)
            reply = self.server.engine.apply(**data)
        except (ValueError, TypeError):
            self.respond(409, {"error": "invalid_move"})
        except Exception:  # noqa: BLE001 -- never expose process output or private records
            self.server.discard_engine()
            self.respond(503, {"error": "unavailable"})
        else:
            self.respond(200, reply)


if __name__ == "__main__":
    with MatchServer(("0.0.0.0", 8765)) as server:
        server.serve_forever()
