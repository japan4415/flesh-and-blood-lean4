import { connectionError } from "./duel-controls.js";
import { actionLabels, createDuelBoard } from "./duel.js";

import { filterGames, reviewTimeline, comparisons, drawTimeline } from "./replay.js";
import { playerBoard } from "./actor.js";

const opponent = document.querySelector("#practice-opponent");
const start = document.querySelector("#practice-start");
const resume = document.querySelector("#practice-resume");
const status = document.querySelector("#practice-status");
document.querySelector("#practice").hidden = false;
document.querySelector(".draft-intro").hidden = true;
document.querySelector("#constructed-lobby").hidden = true;
document.querySelector("#enter").closest("section").hidden = true;
const storageSlot = "kodachi-practice-v1";
const opponentSlot = storageSlot + "-opponent";
let game = sessionStorage.getItem(storageSlot);
if (game) opponent.value = sessionStorage.getItem(opponentSlot) === "sample" ? "sample" : "greedy";
let view;
let busy = false;
let loaded = false;
const board = createDuelBoard(({ index }) => {
  if (view && !busy && resume.hidden) void run("move", index);
}, { standalone: true, minDeck: 40, exactDeck: true });

async function post(body) {
  const response = await fetch("/api/practice", {
    method: "POST", headers: { "Content-Type": "application/json" },
    body: JSON.stringify(body), signal: AbortSignal.timeout(45000),
  });
  if (!response.ok) throw new Error(String(response.status));
  return response.json();
}

async function run(op, action) {
  if (busy) return;
  busy = true;
  const sample = op === "start" && opponent.value === "sample";
  status.removeAttribute("data-ready");
  start.hidden = resume.hidden = true;
  resume.textContent = "再接続";
  status.textContent = op === "start" ? "AI を起動しています…" :
    op === "move" ? "操作を送信中…" : "最新の対戦状況を取得中…";
  try {
    historyPanel.open = false;
    historyPanel.hidden = true;
    playback.hidden = true;
    trial = undefined;
    archive = undefined;
    await prepare();
    if (op === "start") {
      game = crypto.randomUUID();
      sessionStorage.setItem(storageSlot, game);
      sessionStorage.setItem(opponentSlot, opponent.value);
      board.show(undefined, false, false);
      view = undefined;
    }
    if (view && op === "move") board.show(view, false, true);
    const body = op === "move" ? { op, game, revision: view.revision, action } : { op, game };
    if (sample) body.opponent = "sample";
    let state = await post(body);
    while (state.thinking && state.game === game) {
      status.textContent = "AI が考えています…";
      if (view && op === "move") board.show(view, false, true, { thinking: true });
      state = await post({ op: "state", game });
    }
    if (state.game !== game || !Number.isSafeInteger(state.revision) ||
        (view && state.revision < view.revision)) throw new Error("stale");
    view = { seat: 1, side: "0", revision: state.revision, board: playerBoard(state.board) };
    board.show(view, false, false, { restored: op === "state" });
    if (state.saved) {
      sessionStorage.removeItem(storageSlot);
      sessionStorage.removeItem(opponentSlot);
      status.textContent = (state.board.result === "truncated" ? "対戦上限に達しました。" : "") +
        "棋譜を保存しました。";
      const previous = opponent.value;
      opponent.onchange = () => {
        start.textContent = opponent.value === previous ? "同じ条件で再戦" : "変更した条件で対戦";
      };
      start.textContent = "同じ条件で再戦";
      historyPanel.hidden = false;
      start.hidden = false;
    } else {
      status.textContent = "あなたの手番です。";
      status.toggleAttribute("data-ready", true);
    }
  } catch (error) {
    const code = error.name === "TimeoutError" ? error.name : error.message;
    const unsupported = sample && ["400", "409"].includes(code);
    const expired = unsupported || ["410", "401", "403", "404"].includes(code);
    // A failed response can follow a committed move. Never resend the move on retry.
    board.show(undefined, false, false);
    if (expired) {
      sessionStorage.removeItem(storageSlot);
      sessionStorage.removeItem(opponentSlot);
      game = undefined;
      loaded = false;
      view = undefined;
      opponent.onchange = null;
      start.textContent = "新しく対戦";
    }
    resume.hidden = !game;
    status.textContent = unsupported ? "抽選方式を開始できません。最も確率が高い手を選ぶ方式でお試しください。"
      : connectionError(code, !resume.hidden);
    start.hidden = !resume.hidden;
    historyPanel.hidden = start.hidden;
  } finally {
    busy = false;
  }
}
start.addEventListener("click", () => run("start"));
resume.addEventListener("click", () => run("state"));

const historyPanel = document.querySelector("#history");
const games = document.querySelector("#games");
const playback = document.querySelector("#playback");
const position = document.querySelector("#position");
const previous = document.querySelector("#prev");
const next = document.querySelector("#next");
const jump = document.querySelector("#jump");
const swings = document.querySelector("#swings");
const chart = document.querySelector(".review-chart");
let catalog, archive, timeline;

function prepareTimeline() {
  timeline = reviewTimeline(archive);
  const { values, changes } = timeline;
  drawTimeline(chart.querySelector("svg"), values);
  jump.replaceChildren(...values.map((_, i) => new Option(`第${i + 1}手 / ${values.length}`, i)),
    new Option("終局", values.length));
  swings.hidden = !changes.length;
  swings.replaceChildren(new Option("評価の変化が大きい区間 · AI の応手も含む", ""),
    ...changes.map(({ i, delta }) => new Option(
      `第${i} → ${i + 1}手　${delta > 0 ? "+" : ""}${delta.toFixed(3)}`, i)));
  document.querySelector("#scale").textContent = `${archive.model} · 自分視点 −1 ～ +1` +
    (values.includes(null) ? " · 灰色は欠測" : "");
}

async function prepare() {
  if (loaded) return;
  const response = await fetch("/silver-age/cards.json");
  catalog = (await response.json()).cards;
  board.setCatalog(catalog);
  await post({ op: "session" });
  loaded = true;
}

const branch = document.querySelector("#branch");
const alternative = document.querySelector("#alternative");
const tryMove = document.querySelector("#try-move");
const restore = document.querySelector("#return-frame");
const branchNote = document.querySelector("#branch-note");
let replayId, trial;

// A late result must never replace a different frame, archive or live game.
tryMove.onclick = async () => {
  if (!archive || trial || branch.hidden) return;
  const frame = position.valueAsNumber;
  const request = { op: "branch", game: replayId, frame, action: Number(alternative.value) };
  trial = request;
  alternative.disabled = true;
  tryMove.hidden = true;
  restore.hidden = false;
  branchNote.textContent = "局面を復元しています…";
  try {
    const result = await post(request);
    if (trial !== request || !historyPanel.open) return;
    const snapshot = playerBoard(result.board);
    snapshot.actions = [];
    board.show({ seat: 1, side: "0", revision: -1, board: snapshot }, false, false, { playback: true });
    playback.dataset.trial = "";
    branchNote.textContent = snapshot.result === "ongoing" ? "分岐 · 次の自分の判断まで進めました。" : "分岐 · 終局しました。";
    status.textContent = `第${frame + 1}手から分岐 · 元の棋譜は変更されません。`;
    restore.focus({ preventScroll: true });
  } catch (error) {
    if (trial !== request) return;
    trial = undefined;
    alternative.disabled = tryMove.hidden = false;
    restore.hidden = true;
    branchNote.textContent = error.message === "409" ? "この局面は復元できません。元の棋譜を表示しています。" :
      "分岐を取得できません。元の棋譜は引き続き再生できます。";
  }
};
restore.onclick = () => {
  const action = alternative.value;
  renderFrame();
  alternative.value = action;
  tryMove.focus({ preventScroll: true });
};

function renderFrame() {
  trial = undefined;
  delete playback.dataset.trial;
  status.textContent = "棋譜再生中 · AI の手番は省略しています。";
  branch.hidden = restore.hidden = true;
  alternative.disabled = tryMove.hidden = false;
  const i = position.valueAsNumber;
  const frame = archive.frames[i];
  const raw = frame?.board ?? archive.final;
  const snapshot = playerBoard(raw);
  const choices = snapshot.actions;
  snapshot.actions = [];
  board.show({ seat: 1, side: "0", revision: i, board: snapshot }, false, false, { playback: true });
  previous.disabled = i === 0;
  next.disabled = !frame;
  jump.value = i;
  chart.style.setProperty("--progress", (100 * i / Math.max(1, archive.frames.length)) + "%");
  const value = timeline.values[i];
  position.setAttribute("aria-valuetext", jump.selectedOptions[0].text + (frame ? " · 評価 " + (value == null ? "欠測" : value.toFixed(3)) : ""));
  document.querySelector("#score").textContent = "局面評価 " + (value == null ? "—" : value.toFixed(3));
  document.querySelector("#played").textContent = frame ? "実際の手と他の候補" : "終局";
  const comparison = document.querySelector("#comparison");
  comparison.replaceChildren();
  const note = document.querySelector("#policy-note");
  note.textContent = "";
  if (!frame) return;
  const cards = Object.values(raw.zones).flatMap(zone => zone.cards);
  const labels = choices.map((choice, j) => {
    const id = cards.find(card => card.id === choice.object)?.card;
    return [actionLabels[choice.action], catalog[id]?.name, choice.detail, "#" + (j + 1)]
      .filter(Boolean).join(" ");
  });
  if (archive.compatible && choices.length > 1) {
    branch.hidden = false;
    alternative.replaceChildren(...labels.flatMap((label, j) => j === frame.action ? [] : [new Option(label, j)]));
    branchNote.textContent = "次の自分の判断か終局まで · 保存なし";
  }
  const rows = archive.compatible ? comparisons(frame) : [];
  if (!archive.compatible) note.textContent = "モデル・エンジンの版の互換性を確認できないため、解析は非表示です。";
  else if (!rows.length) note.textContent = "この手の方策データはありません。";
  else note.textContent = "方策確率 · AI が選ぶ確率（勝率とは異なります）";
  if (!rows.length) rows.push({ j: frame.action });
  for (const { j, p } of rows) {
    const row = document.createElement("div");
    const name = document.createElement("span");
    const probability = document.createElement("strong");
    const actual = j === frame.action;
    name.textContent = (actual ? "実際 " : "候補 ") + labels[j];
    probability.textContent = p == null ? "—" : (100 * p).toFixed(1) + "%";
    row.style.setProperty("--weight", (100 * (p ?? 0)) + "%");
    row.append(name, probability);
    comparison.append(row);
  }
}

const library = document.querySelector("#library");
const filters = document.querySelector("#filters");
const more = document.querySelector("#more-games");
const outcomes = { win: "勝利", loss: "敗北", draw: "引き分け", truncated: "上限到達" };
let records = [];

function showGames() {
  const matches = filterGames(records, Object.fromEntries(new FormData(filters)), catalog);
  document.querySelector("#game-count").textContent =
    `読み込み済み ${records.length} 件中 ${matches.length} 件 · 保存日時の新しい順` +
    (more.hidden ? "" : " · 未読込の棋譜があります");
  games.replaceChildren();
  const heroName = id => catalog[id]?.name ?? id ?? "未登録";
  for (const item of matches) {
    const button = document.createElement("button");
    button.type = "button";
    button.onclick = () => browse("replay", item.game);
    button.dataset.outcome = item.outcome ?? "unknown";
    for (const text of [outcomes[item.outcome] ?? "未登録",
      `${heroName(item.hero)} vs ${heroName(item.opponent)}`,
      item.turns == null ? "ターン未登録" : `${item.turns} ターン`,
      new Date(item.uploaded).toLocaleString("ja-JP")]) {
      const span = document.createElement("span");
      span.textContent = text;
      button.append(span);
    }
    games.append(button);
  }
}
filters.oninput = showGames;
filters.querySelector("button").onclick = () => {
  filters.reset();
  showGames();
};
filters.onsubmit = event => event.preventDefault();
more.onclick = () => browse("list", records.at(-1)?.game);

async function browse(op, id) {
  if (busy) return;
  busy = true;
  status.removeAttribute("data-ready");
  start.disabled = resume.disabled = true;
  status.textContent = "棋譜を読み込んでいます…";
  try {
    await prepare();
    const data = await post({ op, game: id });
    if (!historyPanel.open) return;
    if (op === "list") {
      records = id ? records.concat(data.games) : data.games;
      more.hidden = !data.more;
      library.hidden = false;
      showGames();
      status.textContent = records.length ? "" : "保存された棋譜はありません。";
    } else {
      replayId = id;
      archive = data;
      view = undefined;
      board.show(undefined, false, false);
      position.max = archive.frames.length;
      position.value = 0;
      prepareTimeline();
      library.hidden = true;
      playback.hidden = false;
      renderFrame();
      position.focus({ preventScroll: true });
      historyPanel.scrollIntoView({ block: "nearest" });
    }
  } catch (error) {
    status.textContent = error.message === "409" ? "旧形式の棋譜には再生用の盤面がありません。" :
      "棋譜を取得できませんでした。時間をおいてお試しください。";
  } finally {
    start.disabled = resume.disabled = busy = false;
  }
}

historyPanel.ontoggle = () => {
  const url = new URL(location.href);
  if (!historyPanel.open && url.searchParams.has("history")) {
    url.searchParams.delete("history");
    history.replaceState(history.state, "", url);
  }
  if (historyPanel.open) {
    library.hidden = true;
    records = [];
    games.replaceChildren();
    void browse("list");
  } else if (archive) {
    trial = undefined;
    archive = undefined;
    playback.hidden = true;
    board.show(undefined, false, false);
    status.textContent = "";
  }
};
document.querySelector("#back-games").onclick = () => {
  trial = undefined;
  archive = undefined;
  playback.hidden = true;
  library.hidden = false;
  board.show(undefined, false, false);
  status.textContent = "再生する対戦を選んでください。";
  games.querySelector("button")?.focus();
};
jump.onchange = swings.onchange = event => {
  if (event.target.value === "") return;
  position.value = event.target.value;
  swings.value = "";
  renderFrame();
};
position.oninput = renderFrame;
previous.onclick = () => { position.stepDown(); renderFrame(); };
next.onclick = () => { position.stepUp(); renderFrame(); };
// A history deep link must not resume or replace a game in the same tab.
if (new URL(location.href).searchParams.has("history")) {
  if (game) {
    start.hidden = true;
    resume.hidden = false;
    resume.textContent = "中断した対戦に戻る";
  }
  historyPanel.open = true;
} else if (game) void run("state");
