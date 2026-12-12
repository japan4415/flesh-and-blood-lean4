import { actionLabels, createDuelBoard } from "./duel.js";

const actions = {
  pass: "pass", play_card: "play", attack_weapon: "attack", activate_ability: "ability",
  defend_card: "defend", defend_done: "defendDone", pitch_card: "pitch", cancel_play: "cancel",
  pick_mode: "mode", pick_hero_target: "heroTarget", pick_weapon_target: "weaponTarget",
  pick_object_target: "objectTarget", pick_variable_resources: "resources",
  hand_to_deck_pick: "handToDeck", pick_discard_card: "discard", pick_shuffle_card: "select",
  pick_hand_cost_card: "handCost", pick_graveyard_cost: "graveCost", arsenal_put: "arsenal",
  arsenal_skip: "skipArsenal", pitch_return_pick: "pitchReturn", pick_first_player: "first",
  pick_trigger_start: "triggerStart", pick_trigger: "trigger", pick_trigger_graveyard: "graveTarget",
  pick_replacement: "replacement", concede: "concede", offer_draw: "offerDraw",
  accept_draw: "acceptDraw", decline_draw: "declineDraw",
};

function move(a) {
  let action = actions[a.kind] ?? "choose";
  if (a.kind === "pick_may") action = a.flag_param ? "yes" : "no";
  if (a.kind === "opt_pick") action = a.flag_param ? "top" : "bottom";
  const detail = a.rel_player ? (a.rel_player === "me" ? "0" : "1") :
    String(a.num_param ?? (action === "choose" ? a.idx + 1 : ""));
  return { index: a.idx, action, object: String(a.obj1 ?? "-"), card: "-", detail };
}

function playerBoard(raw) {
  const zones = {};
  for (const [name, zone] of Object.entries(raw.zones)) {
    const key = name === "combat_chain" ? "chain" :
      name.replace(/^self_/, "self.").replace(/^opp_/, "opponent.");
    zones[key] = zone;
  }
  const result = raw.result === "won" ? (raw.winner === 0 ? "win" : "loss") : raw.result;
  return {
    ...raw, zones, result, acting: raw.result === "ongoing" ? "0" : "-",
    active: String(raw.active ?? "-"), actions: raw.actions.map(move),
    phase: raw.phase.replace(/_p/, "P"),
    combat: raw.combat && { attack: raw.combat.attack_power, defense: raw.combat.total_defense },
  };
}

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
  start.hidden = resume.hidden = true;
  status.textContent = op === "start" ? "AI を起動しています…" : "対戦状況を確認しています…";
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
    if (view) board.show(view, false, true);
    const body = op === "move" ? { op, game, revision: view.revision, action } : { op, game };
    let state = await post(body);
    while (state.thinking && state.game === game) {
      status.textContent = "AI が考えています…";
      state = await post({ op: "state", game });
    }
    if (state.game !== game || !Number.isSafeInteger(state.revision) ||
        (view && state.revision < view.revision)) throw new Error("stale");
    view = { seat: 1, side: "0", revision: state.revision, board: playerBoard(state.board) };
    board.show(view, false, false);
    if (state.saved) {
      sessionStorage.removeItem(storageSlot);
      status.textContent = (state.board.result === "truncated" ? "対戦上限に達しました。" : "") +
        "棋譜を保存しました。";
      start.textContent = "もう一度対戦";
      historyPanel.hidden = false;
      start.hidden = false;
    } else {
      status.textContent = "あなたの手番です。";
    }
  } catch (error) {
    const expired = error.message === "410" || error.message === "401";
    if (expired) {
      sessionStorage.removeItem(storageSlot);
      game = undefined;
      loaded = false;
      view = undefined;
      board.show(undefined, false, false);
      start.textContent = "新しく対戦";
    }
    status.textContent = expired ? "対戦の有効期限が切れました。新しく開始してください。" :
      error.message === "429" ? "利用上限に達しました。1分後にお試しください。" :
      "対戦状況を取得できませんでした。時間をおいてお試しください。";
    resume.hidden = !game || expired;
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
let catalog, archive;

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
  snapshot.actions = [];
  board.show({ seat: 1, side: "0", revision: i, board: snapshot }, false, false);
  previous.disabled = i === 0;
  next.disabled = !frame;
  const cards = Object.values(raw.zones).flatMap(zone => zone.cards);
  function label(index) {
    const choice = move(raw.actions[index]);
    const id = cards.find(card => card.id === choice.object)?.card;
    return [actionLabels[choice.action], catalog[id]?.name, choice.detail, "#" + (index + 1)]
      .filter(Boolean).join(" ");
  }
  document.querySelector("#played").textContent = frame ?
    `自分の手番 ${i + 1} / ${archive.frames.length} · 実際の手　${label(frame.action)}` : "終局";
  const review = frame?.review;
  let evaluation = "";
  if (!archive.compatible) evaluation = "現在のモデルまたはエンジンと版が異なるため解析を表示できません。";
  else if (review) {
    const top = review.policy.map((p, j) => ({ p, j })).sort((a, b) => b.p - a.p).slice(0, 3)
      .map(({ p, j }) => label(j) + " " + (100 * p).toFixed(1) + "%");
    evaluation = `局面評価 ${review.value.toFixed(3)} · 候補（方策確率） ${top.join(" ／ ")}`;
  } else if (frame) evaluation = "この手の評価は取得できませんでした。";
  document.querySelector("#evaluation").textContent = `${archive.model} · 自分視点　${evaluation}`;
}

async function browse(op, id) {
  if (busy) return;
  busy = true;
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
      playback.hidden = false;
      renderFrame();
      status.textContent = "棋譜再生中 · AI の手番は省略しています。";
      position.focus({ preventScroll: true });
    }
  } catch (error) {
    status.textContent = error.message === "409" ? "旧形式の棋譜には再生用の盤面がありません。" :
      "棋譜を取得できませんでした。時間をおいてお試しください。";
  } finally {
    start.disabled = busy = false;
  }
}

historyPanel.ontoggle = () => {
  if (historyPanel.open) void browse("list");
  else if (archive) {
    archive = undefined;
    playback.hidden = true;
    board.show(undefined, false, false);
    status.textContent = "";
  }
};
position.oninput = renderFrame;
previous.onclick = () => { position.stepDown(); renderFrame(); };
next.onclick = () => { position.stepUp(); renderFrame(); };
if (game) void run("state");
