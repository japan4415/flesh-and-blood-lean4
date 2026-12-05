#!/usr/bin/env python3
"""Generate card coverage and the unimplemented-card list from the Lean catalog."""

from __future__ import annotations

import argparse
import html
import json
import pathlib
import re
from collections import Counter


def lean_sources(lean_path: pathlib.Path) -> list[pathlib.Path]:
    """Set module plus the per-product modules in its `<Set>/` directory."""
    paths = [lean_path]
    directory = lean_path.with_suffix("")
    if directory.is_dir():
        paths.extend(sorted(path for path in directory.glob("*.lean") if path.name != "Meta.lean"))
    return paths


def scan_statuses(lean_paths: list[pathlib.Path], card_ids: list[str]) -> tuple[dict[str, str], int]:
    """Read explicit card overrides and their implementation status."""
    statuses = {cid: "todo" for cid in card_ids}
    existing = [path for path in lean_paths if path.exists()]
    if not existing:
        return statuses, 0

    text = "\n".join(path.read_text(encoding="utf-8") for path in existing)
    custom_uses = len(re.findall(r"\.custom\b", text))

    # Explicit card definitions in a set module override generated metadata.
    # default to `drafted` unless explicitly marked `.full`, `.«partial»`, or `.todo`.
    for m in re.finditer(
        r"def\s+([A-Z0-9]+_\d+(?:_[RYB])?)\s*:\s*CardDef\s*:=(.*?)(?=\n(?:/--|def |private |end ))",
        text,
        re.S,
    ):
        cid = m.group(1)
        body = m.group(2)
        if cid not in statuses:
            continue
        if ".full" in body:
            statuses[cid] = "full"
        elif ".«partial»" in body or ".partial" in body:
            statuses[cid] = "partial"
        elif ".todo" in body:
            statuses[cid] = "todo"
        else:
            statuses[cid] = "drafted"

    return statuses, custom_uses


def report(
    sources: list[tuple[pathlib.Path, pathlib.Path]], *, include_backlog: bool = False
) -> tuple[str, str, list[str]]:
    datasets = [(json.loads(data.read_text(encoding="utf-8")), lean) for data, lean in sources]
    source_refs = dict.fromkeys(
        f"{payload.get('source_repo')}@{(payload.get('source_commit') or '')[:12]}"
        for payload, _ in datasets
    )
    reference = ", ".join(f"`{ref}`" for ref in source_refs)
    introduction = [
        "# カード実装カバレッジ（自動生成）",
        "",
        "`scripts/coverage.py` によって自動生成されています。",
        "",
        f"データ源は {reference} です。",
        "",
    ]
    lines = [
        "## セット別サマリ",
        "",
        "| セット | 新規論理カード | ユニーク名 | 再録 | `full` | `partial` | "
        "`drafted` | `todo` | IR 転記率 | `custom` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    seen: set[str] = set()
    classes: list[str] = []
    summaries: list[str] = []
    backlog: list[str] = []
    full_total = 0
    for payload, lean in datasets:
        code = payload["set_code"]
        cards = []
        for card in payload["cards"]:
            identity = card.get("unique_id") or card["card_id"]
            if "reprint_of" not in card and identity not in seen:
                cards.append(card)
                seen.add(identity)
        statuses, custom = scan_statuses(lean_sources(lean), [card["card_id"] for card in cards])
        counts = Counter(statuses.values())
        total = len(cards)
        reprints = len(payload["cards"]) - total
        names = len({card["name"] for card in cards})
        implemented = total - counts["todo"]
        percent = 100.0 * implemented / total if total else 0.0
        lines.append(
            f"| {code} | {total} | {names} | {reprints} | {counts['full']} | {counts['partial']} | "
            f"{counts['drafted']} | {counts['todo']} | {implemented}/{total} ({percent:.1f}%) | {custom} |"
        )
        full_total += counts["full"]
        summaries.append(f"{code} {counts['full']}/{total} full")
        pending = [card for card in cards if statuses[card["card_id"]] != "full"]
        if pending:
            backlog.extend([
                "",
                f"## {code}",
                "",
                "| Lean カードID | 印刷番号 | カード名 | ステータス |",
                "|---|---|---|---|",
            ])
            for card in pending:
                card_id = card["card_id"]
                print_id = card.get("primary_print_id") or "—"
                name = html.escape(" ".join(card["name"].split()), quote=False).replace("|", "&#124;")
                backlog.append(f"| `{card_id}` | {print_id} | {name} | `{statuses[card_id]}` |")
        by_class: dict[str, Counter[str]] = {}
        for card in cards:
            supers = card["supertypes"]
            cls = "None" if not supers else (
                "Generic" if supers[0]["kind"] == "generic" else supers[0]["val"].capitalize()
            )
            by_class.setdefault(cls, Counter())[statuses[card["card_id"]]] += 1
        classes.extend([
            "",
            f"## {code} クラス別内訳",
            "",
            "| クラス | 合計 | `full` | `partial` | `drafted` | `todo` |",
            "|---|---:|---:|---:|---:|---:|",
        ])
        for cls, cc in sorted(by_class.items()):
            classes.append(
                f"| {cls} | {sum(cc.values())} | {cc['full']} | {cc['partial']} | {cc['drafted']} | {cc['todo']} |"
            )
    total = len(seen)
    pending_total = total - full_total
    if include_backlog:
        introduction.extend([
            f"全 {total:,} 枚のうち、実装済み（`full`）は **{full_total:,} 枚**、未実装は **{pending_total:,} 枚**です。",
            "",
            "カードごとのステータスは [未実装カード一覧](unimplemented-cards.md) を参照してください。",
            "",
        ])
    backlog_intro = [
        "# 未実装カード一覧（自動生成）",
        "",
        f"対戦ルールの実装が完了していない **{pending_total:,} 枚**を、初出セットごとに掲載しています。",
        "再録は同一カードにまとめ、同名でもピッチ値が異なるカードは別々に掲載します。",
        "",
        "`todo` はルール実装前、`drafted` は草稿、`partial` は一部実装済みを表します。",
        "Lean カードIDは `FabCards/<セット>.lean` と `data/normalized/` の定義を検索する際に使用できます。",
        "",
        "`uv run --no-project scripts/coverage.py` で再生成し、`--check` で一覧が最新か確認できます。",
        "セットごとの集計は [カード実装カバレッジ](coverage.md) を参照してください。",
    ]
    content = "\n".join([*introduction, *lines, *classes, ""])
    unimplemented = "\n".join([*backlog_intro, *backlog, ""])
    return content, unimplemented, summaries


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=pathlib.Path)
    parser.add_argument("--lean", type=pathlib.Path)
    parser.add_argument("--out", type=pathlib.Path, default=pathlib.Path("docs/coverage.md"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    sources = [
        (pathlib.Path(f"data/normalized/{code.lower()}_cards.json"), pathlib.Path(f"FabCards/{code}.lean"))
        for code in ("WTR", "ARC", "CRU", "MON", "ELE", "EVR", "RVD", "UPR", "DYN", "OUT", "DTD", "TCC", "EVO", "HVY", "MST", "FST", "ROS", "HNT",
                     "SEA", "MPG", "SUP", "PEN", "OMN", "MPW", "IAR", "MPA",
                     "ARD", "SPW", "PRM", "LSS")
    ]
    single_set = args.data is not None or args.lean is not None
    if single_set:
        wtr_data, wtr_lean = sources[0]
        sources = [(args.data or wtr_data, args.lean or wtr_lean)]

    include_backlog = not single_set and args.out.name == "coverage.md"
    content, unimplemented, summaries = report(sources, include_backlog=include_backlog)
    outputs = [(args.out, content)]
    if include_backlog:
        outputs.append((args.out.with_name("unimplemented-cards.md"), unimplemented))
    for output, generated in outputs:
        if args.check:
            if not output.is_file() or output.read_text(encoding="utf-8") != generated:
                print(f"coverage --check: {output} is out of date")
                return 1
        else:
            output.write_text(generated, encoding="utf-8")
    files = ", ".join(str(output) for output, _ in outputs)
    if args.check:
        print(f"coverage --check: OK ({files}; {', '.join(summaries)})")
    else:
        print(f"Wrote {files}: {', '.join(summaries)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
