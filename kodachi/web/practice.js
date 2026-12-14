import { deckLibrary } from "./deck-library.mjs";
import { createFabraryImporter, fabraryDeckId } from "./fabrary.mjs";
import { choiceText } from "./choice-text.js";
import { language, onLanguageChange, t } from "./duel-language.js";
import { setText, uiOption } from "./page-text.js";
import { connectionError } from "./duel-controls.js";
import { actionLabels, createDuelBoard } from "./duel.js";

import { filterGames, replayNotice, reviewTimeline, comparisons, drawTimeline } from "./replay.js";
import { playerBoard } from "./actor.js";

const decks = document.querySelector("#practice-deck");
const input = document.querySelector("#practice-input");
const model = document.querySelector("#practice h2");
try {
  for (const entry of deckLibrary(localStorage, "/silver-age", 55).list()) {
    decks.add(new Option(entry.name, entry.deck), decks.options.length - 1);
  }
} catch { /* Imports and mirror games still work without local storage. */ }
decks.addEventListener("change", () => {
  document.querySelector("#practice-import").hidden = decks.value !== "import";
});

async function readPool() {
  if (decks.value !== "import") return decks.value;
  const text = input.value.trim();
  const importer = createFabraryImporter(catalog, 55);
  const id = fabraryDeckId(text);
  if (!id) return importer.fromText(text);
  const response = await fetch("/silver-age/fabrary/" + id);
  if (!response.ok) throw new Error("import");
  return importer.fromApi(await response.json());
}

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
let lastSetup;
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
  setText(resume, "再接続");
  setText(status, op === "start" ? "AI を起動しています…" :
    op === "move" ? "操作を送信中…" : "最新の対戦状況を取得中…");
  try {
    historyPanel.open = false;
    historyPanel.hidden = true;
    playback.hidden = true;
    trial = undefined;
    archive = undefined;
    await prepare();
    let pool;
    if (op === "start") {
      setText(model, "AI 練習対戦");
      try { pool = await readPool(); } catch { throw new Error("import"); }
      lastSetup = [opponent.value, decks.value, input.value];
      game = crypto.randomUUID();
      sessionStorage.setItem(storageSlot, game);
      sessionStorage.setItem(opponentSlot, opponent.value);
      board.show(undefined, false, false);
      view = undefined;
    }
    if (view && op === "move") board.show(view, false, true);
    const body = op === "move" ? { op, game, revision: view.revision, action } : { op, game };
    if (pool) body.pool = pool;
    if (sample) body.opponent = "sample";
    let state;
    try {
      state = await post(body);
    } catch (error) {
      if (op !== "start" || error.message !== "503") throw error;
      // Start is idempotent for the same game, pool and policy. Never retry a move.
      setText(status, "AI の起動を再試行しています…");
      await new Promise(resolve => setTimeout(resolve, 2000));
      state = await post(body);
    }
    while (state.thinking && state.game === game) {
      setText(status, "AI が考えています…");
      if (view && op === "move") board.show(view, false, true, { thinking: true });
      state = await post({ op: "state", game });
    }
    if (state.game !== game || !Number.isSafeInteger(state.revision) ||
        (view && state.revision < view.revision)) throw new Error("stale");
    setText(model, state.specialized ? "Bravo AI · 対面専用モデル" : "Bravo AI · ミラーモデル");
    view = { seat: 1, side: "0", revision: state.revision, board: playerBoard(state.board) };
    board.show(view, false, false, { restored: op === "state" });
    if (state.saved) {
      sessionStorage.removeItem(storageSlot);
      sessionStorage.removeItem(opponentSlot);
      setText(status, (state.board.result === "truncated" ? "対戦上限に達しました。" : "") +
        "棋譜を保存しました。");
      const rematchLabel = () => {
        const same = lastSetup && [opponent.value, decks.value, input.value]
          .every((value, i) => value === lastSetup[i]);
        setText(start, !lastSetup ? "新しく対戦" : same ? "同じ条件で再戦" : "変更した条件で対戦");
      };
      decks.onchange = input.oninput = opponent.onchange = rematchLabel;
      rematchLabel();
      historyPanel.hidden = false;
      start.hidden = false;
    } else {
      setText(status, "あなたの手番です。");
      status.toggleAttribute("data-ready", true);
    }
  } catch (error) {
    const code = error.name === "TimeoutError" ? error.name : error.message;
    const invalid = op === "start" && decks.value && ["import", "400", "409"].includes(code);
    const unsupported = sample && ["400", "409"].includes(code);
    const unavailable = code === "503" && op === "start";
    const expired = unavailable || invalid || unsupported || ["410", "401", "403", "404"].includes(code);
    // A failed response can follow a committed move. Never resend the move on retry.
    board.show(undefined, false, false);
    if (expired) {
      sessionStorage.removeItem(storageSlot);
      sessionStorage.removeItem(opponentSlot);
      game = undefined;
      loaded = false;
      view = undefined;
      decks.onchange = input.oninput = opponent.onchange = null;
      setText(start, "新しく対戦");
    }
    resume.hidden = !game;
    setText(status, unavailable ? "AI を起動できませんでした。少し待ってからもう一度開始してください。"
      : code === "503" && game ? "AI が一時的に応答できません。少し待ってから「再接続」を押してください。"
      : invalid ? "デッキを確認してください。Silver Age のヒーローとメイン40枚が必要です。"
      : unsupported ? "抽選方式を開始できません。最も確率が高い手を選ぶ方式でお試しください。"
      : connectionError(code, !resume.hidden));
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

const reviewFocus = document.querySelector("#review-focus");
function setCompact(compact) {
  playback.toggleAttribute("data-compact", compact);
  reviewFocus.setAttribute("aria-expanded", String(!compact));
  setText(reviewFocus, compact ? "詳細へ" : "盤面を広げる", compact ? "Details" : "Expand board");
  setText(previous, compact ? "前へ" : "前の手", compact ? "Prev" : undefined);
  setText(next, compact ? "次へ" : "次の手", compact ? "Next" : undefined);
}
reviewFocus.onclick = () => {
  setCompact(!playback.hasAttribute("data-compact"));
  reviewFocus.scrollIntoView({ block: "nearest" });
};

function describePosition() {
  if (!archive || !timeline || !jump.selectedOptions.length) return;
  const index = position.valueAsNumber;
  const value = timeline.values[index];
  const missing = language === "en" ? "Missing" : "欠測";
  const score = value == null ? missing : value.toFixed(3);
  const prefix = language === "en" ? " · Evaluation " : " · 評価 ";
  position.setAttribute("aria-valuetext", jump.selectedOptions[0].text + (archive.compatible && archive.frames[index] ? prefix + score : ""));
}
onLanguageChange(describePosition);

function prepareTimeline() {
  timeline = reviewTimeline(archive);
  const { values, changes } = timeline;
  const notice = document.querySelector("#replay-notice");
  const reason = replayNotice(archive);
  notice.hidden = !reason;
  if (reason) position.setAttribute("aria-describedby", notice.id);
  else position.removeAttribute("aria-describedby");
  setText(notice.querySelector("strong"), reason);
  drawTimeline(chart.querySelector("svg"), archive.compatible ? values : []);
  jump.replaceChildren(...values.map((_, i) => uiOption(`第${i + 1}手 / ${values.length}`, i)),
    uiOption("終局", values.length));
  swings.hidden = !changes.length;
  swings.replaceChildren(uiOption("評価の変化が大きい区間 · AI の応手も含む", ""),
    ...changes.map(({ i, delta }) => uiOption(
      `第${i} → ${i + 1}手　${delta > 0 ? "+" : ""}${delta.toFixed(3)}`, i)));
  if (!archive.compatible) {
    setText(document.querySelector("#scale"), "対戦時のモデル · " + archive.model, "Recorded model · " + archive.model);
    return;
  }
  setText(document.querySelector("#scale"), `${archive.model} · 自分視点 −1 ～ +1` +
    (values.includes(null) ? " · 灰色は欠測" : ""),
    `${archive.model} · Your perspective −1 to +1` + (values.includes(null) ? " · Gray indicates missing data" : ""));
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
  const source = archive;
  const frame = position.valueAsNumber;
  const request = { op: "branch", game: replayId, frame, action: Number(alternative.value) };
  trial = request;
  reviewFocus.disabled = alternative.disabled = true;
  tryMove.hidden = true;
  restore.hidden = false;
  setText(branchNote, "局面を復元しています…");
  try {
    const result = await post(request);
    if (trial !== request || !historyPanel.open) return;
    const snapshot = playerBoard(result.board);
    snapshot.actions = [];
    board.show({ seat: 1, side: "0", revision: -1, board: snapshot }, false, false, { playback: true });
    playback.dataset.trial = "";
    setText(branchNote, snapshot.result === "ongoing" ? "分岐 · 次の自分の判断まで進めました。" : "分岐 · 終局しました。");
    setText(status, `第${frame + 1}手から分岐 · 元の棋譜は変更されません。`);
    restore.focus({ preventScroll: true });
  } catch (error) {
    // Moving to another frame cancels the trial, but not an access denial for this archive.
    if (archive === source && accessLost(error)) return;
    if (trial !== request) return;
    trial = undefined;
    reviewFocus.disabled = alternative.disabled = tryMove.hidden = false;
    restore.hidden = true;
    setText(branchNote, error.message === "409" ? "この局面は復元できません。元の棋譜を表示しています。" :
      "分岐を取得できません。元の棋譜は引き続き再生できます。");
  }
};
restore.onclick = () => {
  const action = alternative.value;
  renderFrame();
  alternative.value = action;
  markAlternative();
  tryMove.focus({ preventScroll: true });
};

function renderFrame() {
  trial = undefined;
  delete playback.dataset.trial;
  setText(status, "棋譜再生中 · AI の手番は省略しています。");
  branch.hidden = restore.hidden = true;
  reviewFocus.disabled = alternative.disabled = tryMove.hidden = false;
  const i = position.valueAsNumber;
  const frame = archive.frames[i];
  const raw = frame?.board ?? archive.final;
  const snapshot = playerBoard(raw);
  const choices = snapshot.actions;
  snapshot.actions = [];
  // Track the exact played copy, not every card with the same name.
  const played = choices[frame?.action]?.object;
  if (played && played !== "-") snapshot.playedObject = played;
  board.show({ seat: 1, side: "0", revision: i, board: snapshot }, false, false, { playback: true });
  previous.disabled = i === 0;
  next.disabled = !frame;
  jump.value = i;
  chart.style.setProperty("--progress", (100 * i / Math.max(1, archive.frames.length)) + "%");
  const value = timeline.values[i];
  describePosition();
  setText(document.querySelector("#score"), archive.compatible
    ? "局面評価 " + (value == null ? "—" : value.toFixed(3)) : "再生のみ");
  setText(document.querySelector("#played"), !frame ? "終局" : archive.compatible ? "実際の手と他の候補" : "実際の手");
  const comparison = document.querySelector("#comparison");
  comparison.replaceChildren();
  const note = document.querySelector("#policy-note");
  setText(note, "");
  if (!frame) return;
  // Only label moves with faces visible to this player, even for older recordings.
  const cards = Object.entries(snapshot.zones)
    .filter(([zone]) => !zone.endsWith(".deck") && !["opponent.hand", "opponent.inventory"].includes(zone))
    .flatMap(([, zone]) => zone.cards);
  const labels = choices.map((choice, j) => {
    const id = choice.object === "-" ? undefined : cards.find(card => card.id === choice.object)?.card;
    const action = actionLabels[choice.action];
    const en = choice.action === "defend" ? "Defend" : t(action, "en");
    const label = (title, locale) => [title, catalog[id]?.name, choiceText(choice.action, choice.detail, locale), "#" + (j + 1)]
      .filter(Boolean).join(" ");
    return { ja: label(action, "ja"), en: label(en, "en") };
  });
  if (archive.compatible && choices.length > 1) {
    branch.hidden = false;
    alternative.replaceChildren(...labels.flatMap((label, j) => j === frame.action ? [] : [uiOption(label.ja, j, label.en)]));
    setText(branchNote, "次の自分の判断か終局まで · 保存なし");
  }
  const rows = archive.compatible ? comparisons(frame) : [];
  if (archive.compatible) setText(note, rows.length
    ? "方策確率 · AI が選ぶ確率（勝率とは異なります）" : "この手の方策データはありません。");
  if (!rows.length) rows.push({ j: frame.action });
  for (const { j, p } of rows) {
    const row = document.createElement("div");
    const name = document.createElement("span");
    const probability = document.createElement("strong");
    const actual = j === frame.action;
    setText(name, (actual ? "実際 " : "候補 ") + labels[j].ja, (actual ? "Played " : "Alternative ") + labels[j].en);
    probability.textContent = p == null ? "—" : (100 * p).toFixed(1) + "%";
    row.style.setProperty("--weight", (100 * (p ?? 0)) + "%");
    if (!actual && !branch.hidden) {
      const choose = document.createElement("button");
      choose.type = "button";
      choose.dataset.choice = j;
      choose.onclick = () => {
        if (trial || branch.hidden) return;
        alternative.value = String(j);
        markAlternative();
        tryMove.focus();
      };
      choose.append(name);
      row.append(choose, probability);
    } else row.append(name, probability);
    comparison.append(row);
  }
  markAlternative();
}

function markAlternative() {
  for (const button of document.querySelectorAll("#comparison button[data-choice]")) {
    button.setAttribute("aria-pressed", String(button.dataset.choice === alternative.value));
  }
}
alternative.onchange = markAlternative;

const library = document.querySelector("#library");
const filters = document.querySelector("#filters");
const more = document.querySelector("#more-games");
const outcomes = { win: "勝利", loss: "敗北", draw: "引き分け", truncated: "上限到達" };
let records = [];

function showGames() {
  const matches = filterGames(records, Object.fromEntries(new FormData(filters)), catalog);
  setText(document.querySelector("#game-count"),
    `読み込み済み ${records.length} 件中 ${matches.length} 件 · 保存日時の新しい順` +
    (more.hidden ? "" : " · 未読込の棋譜があります"),
    `${matches.length} of ${records.length} loaded · Newest first` + (more.hidden ? "" : " · More replays available"));
  games.replaceChildren();
  const heroName = id => catalog[id]?.name ?? id ?? "未登録";
  for (const item of matches) {
    const button = document.createElement("button");
    button.type = "button";
    button.onclick = () => browse("replay", item.game);
    button.dataset.outcome = item.outcome ?? "unknown";
    const date = new Date(item.uploaded);
    const fields = [outcomes[item.outcome] ?? "未登録",
      `${heroName(item.hero)} vs ${heroName(item.opponent)}`,
      item.turns == null ? "ターン未登録" : `${item.turns} ターン`,
      date.toLocaleString("ja-JP")];
    for (const [index, text] of fields.entries()) {
      const span = document.createElement("span");
      if (index === 1) span.textContent = text;
      else setText(span, text, index === 3 ? date.toLocaleString("en-US") : undefined);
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

function clearReplay() {
  trial = archive = timeline = replayId = undefined;
  playback.hidden = true;
  playback.removeAttribute("data-compact");
  delete playback.dataset.trial;
  for (const element of [alternative, jump, swings, chart.querySelector("svg"),
    document.querySelector("#comparison")]) element.replaceChildren();
  for (const id of ["score", "scale", "played", "policy-note", "branch-note"])
    setText(document.getElementById(id), "");
  position.max = position.value = "0";
  chart.style.removeProperty("--progress");
  position.removeAttribute("aria-valuetext");
  board.show(undefined, false, false);
}

// Losing access invalidates the whole loaded library, including an open branch.
function accessLost(error) {
  if (!["401", "403", "404", "410"].includes(error.message)) return false;
  loaded = false;
  view = undefined;
  clearReplay();
  records = [];
  games.replaceChildren();
  filters.reset();
  setText(document.querySelector("#game-count"), "");
  library.hidden = true;
  historyPanel.open = false;
  setText(status, "このブラウザでは棋譜を開けません。対戦時のブラウザで Cookie を確認し、棋譜一覧を開き直してください。");
  historyPanel.querySelector("summary").focus();
  return true;
}

async function browse(op, id) {
  if (busy) return;
  busy = true;
  status.removeAttribute("data-ready");
  start.disabled = resume.disabled = true;
  setText(status, "棋譜を読み込んでいます…");
  try {
    await prepare();
    const data = await post({ op, game: id });
    if (!historyPanel.open) return;
    if (op === "list") {
      records = id ? records.concat(data.games) : data.games;
      more.hidden = !data.more;
      library.hidden = false;
      showGames();
      setText(status, records.length ? "" : "保存された棋譜はありません。");
    } else {
      replayId = id;
      archive = { ...data, compatible: data.compatible === true };
      view = undefined;
      board.show(undefined, false, false);
      position.max = archive.frames.length;
      position.value = 0;
      setCompact(false);
      prepareTimeline();
      library.hidden = true;
      playback.hidden = false;
      renderFrame();
      position.focus({ preventScroll: true });
      historyPanel.scrollIntoView({ block: "nearest" });
    }
  } catch (error) {
    if (accessLost(error)) return;
    setText(status, error.message === "409" ? "旧形式の棋譜には再生用の盤面がありません。" :
      "棋譜を取得できませんでした。時間をおいてお試しください。");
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
    clearReplay();
    setText(status, "");
  }
};
document.querySelector("#back-games").onclick = () => {
  clearReplay();
  library.hidden = false;
  setText(status, "再生する対戦を選んでください。");
  games.querySelector("button")?.focus();
};
jump.onchange = swings.onchange = event => {
  if (event.target.value === "") return;
  position.value = event.target.value;
  swings.value = "";
  renderFrame();
};
position.oninput = renderFrame;
function stepFrame(delta) {
  position.stepUp(delta);
  renderFrame();
  if ((delta < 0 ? previous : next).disabled) jump.focus({ preventScroll: true });
}
previous.onclick = () => stepFrame(-1);
next.onclick = () => stepFrame(1);
// A history deep link must not resume or replace a game in the same tab.
if (new URL(location.href).searchParams.has("history")) {
  if (game) {
    start.hidden = true;
    resume.hidden = false;
    setText(resume, "中断した対戦に戻る");
  }
  historyPanel.open = true;
} else if (game) void run("state");
