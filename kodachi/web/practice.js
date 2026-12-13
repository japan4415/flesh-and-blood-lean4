import { connectionError } from "./duel-controls.js";
import { actionLabels, createDuelBoard } from "./duel.js";

import { reviewTimeline, comparisons, drawTimeline } from "./replay.js";
import { playerBoard } from "./actor.js";

const start = document.querySelector("#practice-start");
const resume = document.querySelector("#practice-resume");
const status = document.querySelector("#practice-status");
document.querySelector("#practice").hidden = false;
document.querySelector(".draft-intro").hidden = true;
document.querySelector("#constructed-lobby").hidden = true;
document.querySelector("#enter").closest("section").hidden = true;
const storageSlot = "kodachi-practice-v1";
let game = sessionStorage.getItem(storageSlot);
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
  status.removeAttribute("data-ready");
  start.hidden = resume.hidden = true;
  status.textContent = op === "start" ? "AI を起動しています…" :
    op === "move" ? "操作を送信中…" : "最新の対戦状況を取得中…";
  try {
    historyPanel.open = false;
    historyPanel.hidden = true;
    playback.hidden = true;
    archive = undefined;
    await prepare();
    if (op === "start") {
      game = crypto.randomUUID();
      sessionStorage.setItem(storageSlot, game);
      board.show(undefined, false, false);
      view = undefined;
    }
    if (view && op === "move") board.show(view, false, true);
    const body = op === "move" ? { op, game, revision: view.revision, action } : { op, game };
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
      status.textContent = (state.board.result === "truncated" ? "対戦上限に達しました。" : "") +
        "棋譜を保存しました。";
      start.textContent = "もう一度対戦";
      historyPanel.hidden = false;
      start.hidden = false;
    } else {
      status.textContent = "あなたの手番です。";
      status.toggleAttribute("data-ready", true);
    }
  } catch (error) {
    const code = error.name === "TimeoutError" ? error.name : error.message;
    const expired = ["410", "401", "403", "404"].includes(code);
    // A failed response can follow a committed move. Never resend the move on retry.
    board.show(undefined, false, false);
    if (expired) {
      sessionStorage.removeItem(storageSlot);
      game = undefined;
      loaded = false;
      view = undefined;
      start.textContent = "新しく対戦";
    }
    resume.hidden = !game;
    status.textContent = connectionError(code, !resume.hidden);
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

function renderFrame() {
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
  const rows = archive.compatible ? comparisons(frame) : [];
  if (!archive.compatible) note.textContent = "モデル・エンジンの版の互換性を確認できないため、解析は非表示です。";
  else if (!rows.length) note.textContent = "この手の方策データはありません。";
  else note.textContent = "方策確率 · AI が選ぶ確率（勝率とは異なります）";
  if (!rows.length) rows.push({ j: frame.action });
  for (const { j, p } of rows) {
    const choice = choices[j];
    const id = cards.find(card => card.id === choice.object)?.card;
    const row = document.createElement("div");
    const name = document.createElement("span");
    const probability = document.createElement("strong");
    const actual = j === frame.action;
    name.textContent = [actual ? "実際" : "候補", actionLabels[choice.action], catalog[id]?.name,
      choice.detail, "#" + (j + 1)].filter(Boolean).join(" ");
    probability.textContent = p == null ? "—" : (100 * p).toFixed(1) + "%";
    row.style.setProperty("--weight", (100 * (p ?? 0)) + "%");
    row.append(name, probability);
    comparison.append(row);
  }
}

async function browse(op, id) {
  if (busy) return;
  busy = true;
  status.removeAttribute("data-ready");
  start.disabled = true;
  status.textContent = "棋譜を読み込んでいます…";
  try {
    await prepare();
    const data = await post({ op, game: id });
    if (!historyPanel.open) return;
    if (op === "list") {
      games.replaceChildren();
      const add = (text, callback) => {
        const button = document.createElement("button");
        button.type = "button";
        button.textContent = text;
        button.onclick = callback;
        games.append(button);
      };
      for (const item of data.games) {
        add(new Date(item.uploaded).toLocaleString("ja-JP"), () => browse("replay", item.game));
      }
      if (id) add("先頭へ", () => browse("list"));
      if (data.more) add("次の一覧", () => browse("list", data.games.at(-1).game));
      status.textContent = data.games.length ? "再生する対戦を選んでください。" : "保存された棋譜はありません。";
    } else {
      archive = data;
      view = undefined;
      board.show(undefined, false, false);
      position.max = archive.frames.length;
      position.value = 0;
      prepareTimeline();
      games.hidden = true;
      playback.hidden = false;
      renderFrame();
      status.textContent = "棋譜再生中 · AI の手番は省略しています。";
      position.focus({ preventScroll: true });
      historyPanel.scrollIntoView({ block: "nearest" });
    }
  } catch (error) {
    status.textContent = error.message === "409" ? "旧形式の棋譜には再生用の盤面がありません。" :
      "棋譜を取得できませんでした。時間をおいてお試しください。";
  } finally {
    start.disabled = busy = false;
  }
}

historyPanel.ontoggle = () => {
  if (historyPanel.open) {
    games.hidden = false;
    void browse("list");
  } else if (archive) {
    archive = undefined;
    playback.hidden = true;
    board.show(undefined, false, false);
    status.textContent = "";
  }
};
document.querySelector("#back-games").onclick = () => {
  archive = undefined;
  playback.hidden = true;
  games.hidden = false;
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
if (game) void run("state");
