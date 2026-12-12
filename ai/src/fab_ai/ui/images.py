"""Official Flesh and Blood card image resolver with local disk caching."""

from __future__ import annotations

import json
import re
import threading
from pathlib import Path
from typing import Any

import httpx

from fab_ai.env.backend import REPO_ROOT

CUBE_CARD_JSON_URLS = (
    "https://raw.githubusercontent.com/the-fab-cube/flesh-and-blood-cards/refs/heads/develop/json/english/card.json",
    "https://raw.githubusercontent.com/the-fab-cube/flesh-and-blood-cards/refs/heads/main/json/english/card.json",
)
LSS_CARD_CDN_BASE = "https://legendstory-production-s3-public.s3.amazonaws.com/media/cards/large"
SAFE_CARD_ID_RE = re.compile(r"^[A-Za-z0-9_-]{1,64}$")
PRINTING_ID_RE = re.compile(r"^([A-Za-z]{2,5})_(\d{3})(?:_[A-Za-z0-9]+)?$")

DEFAULT_IMAGE_INDEX_PATH = REPO_ROOT / "artifacts" / "card_image_urls.json"
DEFAULT_IMAGE_CACHE_DIR = REPO_ROOT / "artifacts" / "card_images"


def _guess_content_type(url_or_path: str) -> str:
    lower = url_or_path.lower()
    if lower.endswith(".png"):
        return "image/png"
    if lower.endswith((".jpg", ".jpeg")):
        return "image/jpeg"
    return "image/webp"


class CardImageCache:
    """Resolves `card_id` -> official FaB card artwork bytes with local disk caching."""

    def __init__(
        self,
        raw_cards: dict[str, dict[str, Any]],
        *,
        index_path: Path = DEFAULT_IMAGE_INDEX_PATH,
        cache_dir: Path = DEFAULT_IMAGE_CACHE_DIR,
        allow_network: bool = True,
    ) -> None:
        self._raw_cards = raw_cards
        self.index_path = Path(index_path)
        self.cache_dir = Path(cache_dir)
        self.allow_network = allow_network
        self._lock = threading.RLock()
        self._url_map: dict[str, str] = {}
        self._index_attempted = False
        self._load_local_index()

    def _load_local_index(self) -> None:
        if self.index_path.exists():
            try:
                data = json.loads(self.index_path.read_text(encoding="utf-8"))
                if isinstance(data, dict):
                    self._url_map = {str(k): str(v) for k, v in data.items() if isinstance(v, str)}
            except (OSError, ValueError):
                self._url_map = {}

    def build_url_index_from_cube(self) -> int:
        """Download `the-fab-cube/flesh-and-blood-cards` metadata once and index all catalog cards."""
        if not self.allow_network:
            return len(self._url_map)
        with self._lock:
            self._index_attempted = True
            cube_cards: list[dict[str, Any]] | None = None
            for url in CUBE_CARD_JSON_URLS:
                try:
                    resp = httpx.get(url, follow_redirects=True, timeout=30.0)
                    if resp.status_code == 200:
                        parsed = resp.json()
                        if isinstance(parsed, list):
                            cube_cards = parsed
                            break
                except (httpx.HTTPError, ValueError):
                    continue
            if not cube_cards:
                return len(self._url_map)

            by_print: dict[str, str] = {}
            by_name_pitch: dict[tuple[str, str], str] = {}
            by_name_only: dict[str, str] = {}
            for c in cube_cards:
                name = str(c.get("name") or "").strip().lower()
                pitch = str(c.get("pitch") or "").strip()
                first_img: str | None = None
                for pr in c.get("printings") or []:
                    u = pr.get("image_url")
                    pid = str(pr.get("id") or "").strip().upper()
                    if not isinstance(u, str) or not u:
                        continue
                    if pid and pid not in by_print:
                        by_print[pid] = u
                    if first_img is None:
                        first_img = u
                if first_img and name:
                    if (name, pitch) not in by_name_pitch:
                        by_name_pitch[(name, pitch)] = first_img
                    if name not in by_name_only:
                        by_name_only[name] = first_img

            new_map: dict[str, str] = dict(self._url_map)
            for cid, raw in self._raw_cards.items():
                m = PRINTING_ID_RE.match(cid)
                pid = f"{m.group(1).upper()}{m.group(2)}" if m else cid.upper().replace("_", "")
                name = str(raw.get("name") or "").strip().lower()
                pitch_val = raw.get("pitch")
                pitch_str = str(pitch_val) if pitch_val is not None else ""
                matched = (
                    by_print.get(pid)
                    or by_name_pitch.get((name, pitch_str))
                    or by_name_only.get(name)
                )
                if matched:
                    new_map[cid] = matched

            self._url_map = new_map
            self.index_path.parent.mkdir(parents=True, exist_ok=True)
            self.index_path.write_text(
                json.dumps(self._url_map, indent=2, sort_keys=True) + "\n",
                encoding="utf-8",
            )
            return len(self._url_map)

    def resolve_remote_url(self, card_id: str) -> str | None:
        """Resolve remote official image URL for `card_id`."""
        with self._lock:
            if card_id in self._url_map:
                return self._url_map[card_id]
            # Try building full index once if index file does not exist yet
            if not self._url_map and not self._index_attempted and self.allow_network:
                self.build_url_index_from_cube()
                if card_id in self._url_map:
                    return self._url_map[card_id]

        # Direct printing-ID CDN fallback (e.g. WTR_066_R -> WTR066.webp)
        m = PRINTING_ID_RE.match(card_id)
        if m:
            pid = f"{m.group(1).upper()}{m.group(2)}"
            return f"{LSS_CARD_CDN_BASE}/{pid}.webp"
        return None

    def _cached_file(self, card_id: str) -> Path | None:
        for ext in (".webp", ".png", ".jpg"):
            p = self.cache_dir / f"{card_id}{ext}"
            if p.is_file() and p.stat().st_size > 0:
                return p
        return None

    def get_image_bytes(self, card_id: str) -> tuple[bytes, str] | None:
        """Return `(image_bytes, content_type)` from disk cache or download & cache it."""
        if not SAFE_CARD_ID_RE.match(card_id):
            return None

        cached = self._cached_file(card_id)
        if cached is not None:
            return cached.read_bytes(), _guess_content_type(str(cached))

        if not self.allow_network:
            return None

        remote_url = self.resolve_remote_url(card_id)
        if not remote_url:
            return None

        try:
            resp = httpx.get(remote_url, follow_redirects=True, timeout=15.0)
            if resp.status_code != 200 or not resp.content:
                return None
            ctype = resp.headers.get("content-type", "").split(";")[0].strip().lower()
            if not ctype.startswith("image/"):
                ctype = _guess_content_type(remote_url)
            ext = ".png" if "png" in ctype else ".jpg" if "jpeg" in ctype or "jpg" in ctype else ".webp"
            self.cache_dir.mkdir(parents=True, exist_ok=True)
            out_path = self.cache_dir / f"{card_id}{ext}"
            out_path.write_bytes(resp.content)
            return resp.content, ctype
        except httpx.HTTPError:
            return None

    def prewarm_cards(self, card_ids: list[str]) -> None:
        """Asynchronously cache a list of card IDs in a background thread."""
        if not self.allow_network:
            return

        unique_ids = list(dict.fromkeys(cid for cid in card_ids if SAFE_CARD_ID_RE.match(cid)))

        def _worker() -> None:
            for cid in unique_ids:
                if self._cached_file(cid) is None:
                    self.get_image_bytes(cid)

        threading.Thread(target=_worker, daemon=True).start()
