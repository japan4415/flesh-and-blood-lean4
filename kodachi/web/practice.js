import { createDuelBoard } from "./duel.js";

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
    if (!loaded) {
      const response = await fetch("/silver-age/cards.json");
      board.setCatalog((await response.json()).cards);
      await post({ op: "session" });
      loaded = true;
    }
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
  } finally {
    busy = false;
  }
}
start.addEventListener("click", () => run("start"));
resume.addEventListener("click", () => run("state"));
if (game) void run("state");
