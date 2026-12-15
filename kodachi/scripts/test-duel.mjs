import assert from "node:assert/strict";
import test from "node:test";
import { choiceText } from "../web/choice-text.js";
import { decideRematch, finished } from "../web/rematch.mjs";
import { roomState } from "../web/constructed.js";
import { translate } from "../web/page-text.js";
import { setDuelLanguage, t } from "../web/duel-language.js";
import { shortcutAction, importantEvent, connectionError, notificationSound, defaultSettings, duelSettings, saveDuelSettings } from "../web/duel-controls.js";
import { automaticPass, cardStatus, combatDifference, combatStatus, decisionPrompt, decodeDuel, duelHistory, paymentSummary, selectionSummary, statText } from "../web/duel.js";
import { move, playerBoard } from "../web/actor.js";
import { duelDetails, handDecision } from "../web/duel-details.js";

test("practice numbers and WASM text preserve zero, including combat and hand", () => {
  const practice = playerBoard({ phase: "action_phase", actions: [], resources: 0,
    zones: { self_hand: { count: 0, cards: [] } }, combat: { total_defense: 0 } });
  const wasm = decodeDuel({ seat: 1, revision: 0, heroes: [],
    board: "v\tactionPhase\t1\t0\t0\t20\t20\t0\t1\t0\t-\nz\tself.hand\t0\t\nc\t7\t0" }).board;
  for (const board of [practice, wasm]) {
    assert.equal(statText(board.resources), "0");
    assert.equal(statText(board.combat.defense), "0");
    assert.equal(statText(board.zones["self.hand"].count), "0");
  }
});

test("private, pending and invalid statistics have distinct labels", () => {
  assert.equal(statText("?"), "非公開");
  for (const value of [undefined, null, "", "-"]) assert.equal(statText(value), "未確定");
  for (const value of [NaN, "invalid", [0]]) assert.equal(statText(value), "取得失敗");
  assert.equal(statText(-1), "-1");
});

test("card status distinguishes counters from remaining defense and respects visibility", () => {
  const card = "example";
  assert.deepEqual(cardStatus({ card, faceDown: true }), ["裏向き"]);
  assert.deepEqual(cardStatus({ card, tapped: true, minusDefense: 1 }), ["タップ済み", "防御 −1"]);
  assert.deepEqual(cardStatus({ card, used: true, defense: 0 }), ["使用済み", "防御 0"]);
  assert.deepEqual(cardStatus({ card, destroyed: true, defense: 0 }), ["破壊済み"]);
  for (const hidden of [null, "?", "-"]) {
    assert.deepEqual(cardStatus({ card: hidden, faceDown: true, tapped: true, defense: 1 }), []);
  }
});

test("attack minus defense preserves negative values and never guesses hidden damage", () => {
  assert.equal(combatDifference({ attack: "7", defense: 0 }), "+7");
  assert.equal(combatDifference({ attack: 4, defense: "4" }), "0");
  assert.equal(combatDifference({ attack: 2, defense: 5 }), "-3");
  for (const attack of [null, "", "?", "invalid", undefined]) {
    assert.equal(combatDifference({ attack, defense: 1 }), "未確定");
  }
});

test("priority follows the acting player, independently of the active turn", () => {
  for (const side of ["0", "1"]) {
    const other = side === "0" ? "1" : "0";
    const prompt = (...moves) => decisionPrompt({ active: other, acting: side, zones: {},
      combat: {}, actions: moves.map(action => ({ action })) }, side);
    assert.equal(prompt("defend", "defendDone"), "防御を選択・確定");
    assert.equal(prompt("pitch", "cancel"), "ピッチするカードを選択");
    assert.equal(prompt("play", "pass"), "応答またはパス");
    assert.equal(prompt("pass", "concede"), "パスを確認");
    assert.equal(prompt("objectTarget"), "対象を選択");
    assert.equal(prompt("select", "confirm"), "カードを選択・確定");
    assert.equal(decisionPrompt({ active: side, acting: other, actions: [] }, side), "相手が操作中");
  }
});

const pass = { action: "pass", index: 0, object: "-" };
const priority = {
  phase: "actionPhase", acting: "0", active: "1", result: "ongoing",
  zones: { chain: { count: 0 }, stack: { count: 0 } },
  actions: [pass, { action: "concede", index: 1 }, { action: "offerDraw", index: 2 }],
};

test("auto-pass preserves index zero and never skips another decision", () => {
  assert.equal(automaticPass(priority, "0", true), 0);
  assert.equal(automaticPass({ ...priority, acting: "1" }, "1", true), 0);
  assert.equal(automaticPass(priority, "1", false), undefined);
  for (const action of ["pitch", "cancel", "defend", "defendDone", "acceptDraw", "declineDraw",
    "confirm", "heroTarget", "pass", "instant", "ability", "unknown"]) {
    const board = { ...priority, actions: [pass, { action, index: 1 }] };
    assert.equal(automaticPass(board, "0", false), undefined, action);
  }
  for (const change of [{ phase: "setup" }, { result: "draw" }, { actions: [] },
    { zones: { inspection: {} } }, { dice: {} }, { actions: [{ ...pass, index: -1 }] }]) {
    assert.equal(automaticPass({ ...priority, ...change }, "0", false), undefined);
  }
});

test("reaction hold also stops before a combat total is available", () => {
  for (const change of [{ combat: { attack: 0 } }, { zones: {} },
    { zones: { ...priority.zones, stack: { count: 1 } } },
    { zones: { ...priority.zones, chain: { count: 1 } } }]) {
    const board = { ...priority, ...change };
    assert.equal(automaticPass(board, "0", true), undefined);
    assert.equal(automaticPass(board, "0", false), 0);
  }
});

test("WASM frames with an unknown or malformed choice remain manual", () => {
  const decode = extra => decodeDuel({ seat: 1, heroes: [], revision: 4,
    board: "v\tactionPhase\t1\t0\t1\t20\t20\t0\t1\t0\t-\na\t3\tpass\t-\t-\t" + extra }).board;
  assert.equal(automaticPass(decode(""), "1", false), 3);
  assert.equal(automaticPass(decode("\na\t4\tfutureAction\t-\t-"), "1", false), undefined);
  assert.equal(automaticPass(decode("\na\t\tplay\t3\tA"), "1", false), undefined);
});

function progressFrame(row) {
  return decodeDuel({ seat: 1, revision: 7, heroes: [],
    board: "v\tactionPhase\t1\t0\t0\t40\t40\t3\t1\t0\t-\n" + row }).board;
}

test("pitch previews count the live pool, including strict chi, without committing", () => {
  const board = progressFrame("u\tpayment\t4\t0\t251:1:0 250:2:0");
  const expected = { required: 4, covered: 3, missing: 1, surplus: 0, chiMissing: 0 };
  assert.deepEqual(paymentSummary(board), expected);
  assert.deepEqual(paymentSummary(board, "250"), { ...expected, covered: 4, missing: 0, surplus: 1 });
  assert.equal(paymentSummary(board, "251").surplus, 0);
  assert.equal(paymentSummary(board, "unresolved"), undefined);
  assert.deepEqual(paymentSummary(board), expected);
  const strict = progressFrame("u\tpayment\t2\t1\t0:0:1");
  assert.deepEqual(paymentSummary(strict), { required: 3, covered: 2, missing: 1, surplus: 1, chiMissing: 1 });
  assert.equal(paymentSummary(strict, "0").missing, 0);
  assert.equal(paymentSummary(progressFrame("u\tpayment\t?\t1\t")), undefined);
  assert.equal(paymentSummary(progressFrame("")), undefined);
});

test("multi-select confirmation follows legal moves even below the limit", () => {
  const board = progressFrame("u\tselection\t1\t3\tfalse\na\t0\tselect\t5\tA");
  assert.equal(selectionSummary(board), "選択 1 / 3 枚 · 選択を続けてください");
  assert.deepEqual(board.zones.inspection.cards, [{ id: "5", card: "A" }]);
  const action = move({ kind: "pick_shuffle_card", idx: 1, obj1: null });
  assert.equal(action.action, "confirm");
  assert.equal(move({ kind: "pick_shuffle_card", idx: 0, obj1: 0 }).action, "select");
  board.actions.push(action);
  assert.equal(selectionSummary(board), "選択 1 / 3 枚 · 確定できます");
  assert.equal(selectionSummary(progressFrame("u\tselection\t0\t0\tfalse")), undefined);
  assert.equal(selectionSummary(progressFrame("u\tselection\t1\t2\tfalse")), "選択 1 / 2 枚");
  assert.equal(selectionSummary(progressFrame("u\tselection\t0\t2\ttrue\na\t0\tdiscard\t3\tA")), "選択 0 / 2 枚 · 最後の1枚で自動確定");
  assert.equal(selectionSummary(progressFrame("u\tselection\t3\t2\ttrue")), undefined);
});

test("both transports separate projected and dealt damage from the raw difference", () => {
  for (const [step, stage, damage, value] of [
    ["attack", 0, 3, "3"], ["defend", 1, 0, "0"], ["reaction", 2, null, "未確定"],
    ["damage", 3, 0, "0"], ["resolution", 3, 1, "1"], ["close", 3, 1, "1"],
  ]) {
    const practice = playerBoard({ phase: "action_phase", actions: [], zones: {},
      combat: { attack_power: 7, total_defense: 2, step, damage } });
    const wasm = progressFrame(`c\t7\t2\t${step}\t${damage ?? "-"}`);
    for (const board of [practice, wasm]) {
      assert.equal(combatDifference(board.combat), "+5");
      assert.deepEqual(combatStatus(board.combat), {
        stage, known: damage != null, label: stage === 3 ? "実績" : "見込",
        title: stage === 3 ? "ダメージ実績" : "ダメージ見込み", value,
      });
    }
  }
  assert.equal(combatStatus(progressFrame("c\t7\t2").combat).value, "未確定");
});

test("destruction modes preserve legal action indices and allow early confirmation", () => {
  const actions = [1, 0].map((num_param, idx) => ({ idx, kind: "pick_mode", num_param }));
  const raw = { phase: "action_phase", zones: {}, actions };
  const board = playerBoard({ ...raw, progress: { kind: "selection", count: 1, limit: 2, destroyTargets: [42] } });
  assert.equal(selectionSummary(board), "選択 1 / 2 枚 · 確定できます");
  assert.deepEqual(board.actions.map(a => [a.index, a.action, a.object]), [[0, "destroySelect", "42"], [1, "confirm", "-"]]);
  assert.equal(playerBoard(raw).actions[0].action, "mode");
});

test("required destruction starts with a real target at mode zero, even for object zero", () => {
  const actions = [1, 0, 2].map((num_param, idx) => ({ idx: idx + 4, kind: "pick_mode", num_param }));
  const progress = { kind: "selection", count: 1, limit: 2, automatic: true, requiredDestroyTargets: [0, 17] };
  const board = playerBoard({ phase: "action_phase", zones: {}, actions, progress });
  assert.deepEqual(board.actions.map(a => [a.index, a.action, a.object]),
    [[4, "destroySelect", "17"], [5, "destroySelect", "0"], [6, "mode", "-"]]);
  assert.equal(selectionSummary(board), "選択 1 / 2 枚 · 最後の1枚で自動確定");
  assert.equal(automaticPass(board, "0", false), undefined);
});

test("duel log keeps consecutive triggers and uses the server seat, even on reconnect", () => {
  const rows = ["l\t8\t2\t1\ttrigger\tWTR_057_R\t0", "l\t9\t2\t1\ttrigger\tWTR_057_R\t0",
    "l\t10\t2\t0\tdamage\t-\t3"];
  const browser = progressFrame(rows.join("\n"));
  const server = playerBoard({ phase: "action_phase", zones: {}, actions: [], duelLog: rows }, 1);
  const expected = duelHistory(browser, "1");
  assert.deepEqual(duelHistory(server, "0"), expected);
  assert.deepEqual(expected.map(e => [e.id, e.own, e.label]), [[8, true, "誘発"], [9, true, "誘発"], [10, false, "ダメージ 3"]]);
  assert.deepEqual(duelHistory({ duelLog: [...rows, ...rows] }, "1"), expected);
});

test("duel log ignores private faces on draws, malformed rows and absent history", () => {
  const board = progressFrame("l\t1\t0\t1\tdraw\tSECRET\t1\nl\t2\t1\t1\tunknown\tx\t0\nl\t3\t1\t0\tpitch");
  const entries = duelHistory(board, "0");
  assert.equal(entries.length, 1);
  assert.equal(entries[0].card, undefined);
  assert.deepEqual(duelHistory({}, "0"), []);
});

test("combat details distinguish card adjustments, combat adjustments and final totals", () => {
  const rows = ["b\tattack\tA\t5\t7\t8", "b\tsource\tB\t1", "b\tdefend\tD\t3\t2\t2",
    "b\ttotal\t-4\t0", "b\teffect\t0\tB\tcard:A\tpower:2\tlink\tfalse\t1",
    "b\tcounter\t1\t42\tD\tminus-one-defense\t1"];
  const browser = progressFrame(rows.join("\n"));
  const server = playerBoard({ phase: "action_phase", zones: {}, actions: [], duelDetails: rows }, 1);
  const details = duelDetails(browser, "1", id => id);
  assert.deepEqual(duelDetails(server, "0", id => id), details);
  assert.deepEqual(details.combat.map(row => row.value), ["8", "+1", "2", "0"]);
  assert.match(details.combat[0].description, /基本 5.*カード補正 \+2.*戦闘補正 \+1/);
  assert.match(details.combat[2].description, /カード補正 -1/);
  assert.deepEqual(details.effects, [{ title: "攻撃 +2 · A", description: "相手の効果 · B", expiry: "このチェーンリンク中" }]);
  assert.deepEqual(details.badges.get("42"), ["防御 −1"]);
  assert.equal(details.counters[0].description, "自分 · 防御 −1");
});

test("combat context follows the exact copy and distinguishes the floor from a bonus", () => {
  const rows = ["b\tattack\tA\t5\t5\t5", "b\tcontext\tA\teffect\tpower:2\tB",
    "b\tdefend\tD\t1\t1\t1", "b\tdefend\tD\t1\t-2\t0",
    "b\tcontext\tD\tcounter\tminus-one-defense\t3", "b\tcontext\tD\tfloor\t-2",
    "b\tcontext\tD\teffect\tbaseDefense:1\t-", "b\tcontext\tX\teffect\tdefense:2\tX"];
  const browser = progressFrame(rows.join("\n"));
  const server = playerBoard({ phase: "action_phase", zones: {}, actions: [], duelDetails: rows }, 0);
  const details = duelDetails(browser, "0", id => id);
  assert.deepEqual(duelDetails(server, "0", id => id), details);
  assert.deepEqual(details.combat.map(row => row.value), ["5", "1", "0"]);
  assert.deepEqual(details.combat[0].notes, ["効果値 攻撃 +2 · B"]);
  assert.equal(details.combat[1].notes, undefined);
  assert.deepEqual(details.combat[2].notes, ["防御 −1 カウンター ×3", "効果値 基本防御 1 · 発生元不明"]);
  assert.equal(details.combat[2].description, "基本 1　カード補正 -3　防御の下限 -2 → 0");
});

test("new effect descriptions preserve numeric signs, language and unknown operations", () => {
  const board = { duelDetails: ["intellect:-1", "actionsLeft:0", "halfPower", "noDraw", "unknown"]
    .map(op => "b\teffect\t0\t-\tactionBy:0\t" + op + "\tturn\tfalse\t1") };
  const labels = () => duelDetails(board, "0", id => id).effects.map(row => row.title);
  assert.equal(labels()[0], "知性 -1 · 自分の次のアクション");
  try {
    setDuelLanguage("en");
    assert.deepEqual(labels(), ["Intellect -1", "Remaining action limit 0", "Halve base power, rounded up",
      "Cannot draw cards", "Other continuous effect"].map(label => label + " · You · Next action"));
  } finally {
    setDuelLanguage("ja");
  }
});

test("details omit missing numbers and keep pending and anonymous effects separate", () => {
  const board = progressFrame("b\teffect\t1\t-\tnextBy:1\tdefense:-2\tnextAction\ttrue\t2\n" +
    "b\tattack\tA\t-\t-\t0\nb\tcounter\t0\t1\t-\tenergy\t1\nb\ttotal\t0\t-");
  const details = duelDetails(board, "1", id => id);
  assert.equal(details.combat[0].description, "基本値不明");
  assert.equal(details.combat.length, 1);
  assert.equal(details.counters.length, 0);
  assert.equal(details.effects[0].title, "防御 -2 · 自分の次の攻撃");
  assert.match(details.effects[0].expiry, /適用待ち.*次のアクションフェーズ中.*残り2回/);
  assert.match(details.effects[0].description, /発生元不明/);
  assert.equal(duelDetails({}, "0", id => id).combat.length, 0);
});

test("shortcuts require a unique legal move on the active side without editing or modifiers", () => {
  const board = { acting: "1", phase: "action", result: "-", actions: [
    { action: "pass", index: 0 }, { action: "confirm" }, { action: "defendDone" },
  ] };
  const key = (key, flags = {}, changes = {}) => shortcutAction({ key, ...flags }, { ...board, ...changes }, "1");
  assert.equal(key("p"), "pass");
  assert.equal(key("C"), "confirm");
  assert.equal(key("d"), "defendDone");
  assert.equal(key("Escape"), "deselect");
  for (const flag of ["repeat", "isComposing", "defaultPrevented", "altKey", "ctrlKey", "metaKey", "shiftKey"]) {
    assert.equal(key("p", { [flag]: true }), undefined);
  }
  assert.equal(key("p", { keyCode: 229 }), undefined);
  for (const changes of [{ acting: "0" }, { phase: "setup" }, { result: "won" }, { incompleteActions: true },
    { actions: [] }, { actions: [...board.actions, board.actions[0]] }]) {
    assert.equal(key("p", {}, changes), undefined);
  }
});

test("one notification per update prioritizes new damage over triggers and skips historical events", () => {
  const entries = [
    { id: 1, kind: "damage", label: "ダメージ 3", own: true },
    { id: 2, kind: "trigger", label: "誘発", own: false },
    { id: 3, kind: "draw", label: "ドロー", own: false },
  ];
  assert.equal(importantEvent(entries), undefined);
  assert.equal(importantEvent(entries, 0), "自分 · ダメージ 3");
  assert.equal(importantEvent(entries, 1), "相手 · 誘発");
  assert.equal(importantEvent(entries, 2), undefined);
  assert.equal(importantEvent(entries, 3), undefined);
});

test("sound remains optional when Web Audio is unavailable", async () => {
  const toggle = { parentElement: {}, addEventListener(_, cb) { this.change = cb; } };
  const play = notificationSound(toggle);
  play(false);
  assert.equal(toggle.disabled, undefined);
  toggle.checked = true;
  await toggle.change();
  assert.equal(toggle.checked, false);
  assert.equal(toggle.disabled, true);
  play(true);
});

test("connection messages distinguish recovery, stale state and expired sessions", () => {
  assert.match(connectionError("TimeoutError", true), /応答.*再接続/);
  assert.match(connectionError("409", true), /更新.*再接続/);
  assert.match(connectionError("410", false), /有効期限/);
  assert.match(connectionError("401", false), /再読み込み/);
  assert.match(connectionError("network", false), /もう一度開始/);
});

test("private Lean hand decisions distinguish copies and are never public combat details", () => {
  const { board } = decodeDuel({ seat: 1, revision: 2, heroes: [], board: [
    "v\tactionPhase\t1\t0\t0\t20\t20\t0\t0\t0\t-",
    "z\tself.hand\t2\t11:WTR_057_R 12:WTR_057_R",
    "h\t11\tplay\tallowed", "h\t12\tplay\tfrozen", "a\t0\tplay\t11\tWTR_057_R\t",
  ].join("\n") });
  assert.equal(handDecision(board, "0", "11").allowed, true);
  assert.match(handDecision(board, "0", "12").message, /凍結/);
  assert.equal(handDecision(board, "1", "11"), undefined);
  assert.equal(handDecision(board, "0", "13"), undefined);
  assert.deepEqual(duelDetails(board, "0", id => id), { combat: [], effects: [], counters: [], gear: new Map(), badges: new Map() });
});

test("practice and replay display only known reasons on the acting hand, including zero IDs", () => {
  const raw = { phase: "action_phase", result: "ongoing", actions: [],
    zones: { self_hand: { cards: [{ id: "0", card: "WTR_057_R" }, { id: "1", card: null }] } } };
  const check = (row, id = "0") => handDecision(playerBoard({ ...raw, duelDetails: [row] }, 1), "0", id);
  assert.match(check("h\t0\tplay\tpoints").message, /アクションポイント/);
  assert.match(check("h\t0\tdefend\tdominate").message, /Dominate/);
  assert.match(check("h\t0\tpitch\tpayment").message, /支払い/);
  assert.equal(check("h\t1\tpitch\tpayment", "1"), undefined);
  for (const row of [null, "h\t0\tplay\tunknown", "h\t0\tplay\tfrozen\textra",
    "h\t0\tconstructor\tallowed", "h\t0\tdefend\tpoints", "h\t0\tplay\t__proto__"]) {
    assert.equal(check(row), undefined);
  }
  assert.equal(handDecision(playerBoard(raw), "0", "0"), undefined);
});

test("only a connected host with two registered decks can start", () => {
  const ready = { host: true, connected: true, hostReady: true, guestReady: true };
  assert.equal(roomState(ready).canStart, true);
  for (const missing of ["host", "connected", "hostReady", "guestReady"]) {
    assert.equal(roomState({ ...ready, [missing]: false }).canStart, false);
  }
  for (const pending of ["busy", "starting"]) {
    assert.equal(roomState({ ...ready, [pending]: true }).canStart, false);
  }
  const disconnected = roomState({ ...ready, connected: false });
  assert.equal(disconnected.guestLabel, "参加待ち");
  assert.match(disconnected.step, /参加用リンク/);
});

test("guest guidance distinguishes missing sync, registration and waiting for the host", () => {
  const guest = { host: false, connected: true, guestReady: true };
  assert.equal(roomState(guest).hostLabel, "確認中");
  assert.match(roomState({ ...guest, connected: false }).step, /接続/);
  assert.match(roomState({ ...guest, guestReady: false }).step, /自分のデッキ/);
  assert.match(roomState({ ...guest, hostReady: false }).step, /相手のデッキ/);
  assert.match(roomState({ ...guest, hostReady: true }).step, /ホストが対戦を開始/);
});

test("only a finished constructed game can offer a rematch", () => {
  assert.equal(finished(undefined), false);
  for (const result of ["-", "ongoing", "win", "loss", "draw"]) {
    assert.equal(finished({ board: { result } }), ["win", "loss", "draw"].includes(result));
  }
});

test("both seats can propose but only the other seat can agree to the current offer", () => {
  const idle = { revision: 12, serial: 1, from: 0 };
  for (const seat of [1, 2]) {
    const other = 3 - seat;
    const offer = decideRematch(idle, seat, { ...idle, action: "offer" });
    const accept = { ...offer, action: "accept" };
    assert.equal(offer.from, seat);
    assert.equal(decideRematch(offer, seat, accept), undefined);
    assert.equal(decideRematch(offer, other, { ...accept, revision: 11 }), undefined);
    assert.equal(decideRematch(offer, other, { ...idle, action: "offer" }), undefined);
    assert.equal(decideRematch(offer, other, { ...offer, action: "offer" }), undefined);
    assert.equal(decideRematch(offer, other, { ...offer, action: "cancel" }), undefined);
    const starting = decideRematch(offer, other, accept);
    assert.equal(starting.start, true);
    assert.equal(decideRematch(starting, seat, { ...starting, action: "offer" }), undefined);
    for (const [actor, action] of [[seat, "cancel"], [other, "decline"]]) {
      const cleared = decideRematch(offer, actor, { ...offer, action });
      assert.equal(cleared.from, 0);
      const retry = decideRematch(cleared, seat, { ...cleared, action: "offer" });
      assert.equal(decideRematch(retry, other, accept), undefined);
    }
  }
});

test("duel language changes labels without translating private cards or catalog names", () => {
  const board = {
    acting: "0", result: "ongoing", actions: [{ action: "pitch" }],
    zones: { "self.hand": { cards: [{ id: "1", card: "A" }] } },
    duelDetails: ["b\tattack\tA\t5\t7\t7", "h\t1\tplay\tfrozen"],
    duelLog: ["l\t1\t1\t0\tdraw\tSECRET\t0"],
  };
  try {
    setDuelLanguage("en");
    assert.equal(decisionPrompt(board, "0"), "Choose a card to pitch");
    assert.equal(statText("?"), "Hidden");
    assert.equal(duelDetails(board, "0", () => "手札").combat[0].title, "Attack · 手札");
    assert.equal(handDecision(board, "0", "1").message, "Frozen cards cannot be played.");
    assert.equal(duelHistory(board, "0")[0].card, undefined);
    assert.equal(t("constructor"), "constructor");
  } finally {
    setDuelLanguage("ja");
  }
  assert.equal(decisionPrompt(board, "0"), "ピッチするカードを選択");
});

test("deck validation preserves names and connection guidance retains recovery steps", () => {
  try {
    setDuelLanguage("en");
    assert.equal(translate("Silver Ageの禁止カードです（勝利）。"), "勝利 is banned in Silver Age.");
    assert.equal(translate("同じ名前・ピッチのカードは3枚までです。"), "Maximum 3 copies with the same name and pitch.");
    assert.equal(translate(connectionError("429", true)), "Rate limit reached. Wait a minute. Reconnect to get the latest state.");
    assert.equal(translate("unknown message"), "unknown message");
  } finally {
    setDuelLanguage("ja");
  }
});

test("translated WASM details keep names, costs, targets and effect order", () => {
  for (const [action, detail, expected] of [
    ["ability", "Hungry Slaughterbeastを捨てる", "Discard Hungry Slaughterbeast"],
    ["mode", "Bravo · 全員が Gold を作る・1枚引く・ライフを1得る", "Bravo · All heroes — create Gold · draw a card · gain 1 life"],
    ["mode", "Aを 2 個作成（1 個の Crank を適用）・Bを 1 個作成", "Create 2 A (Crank 1) · Create 1 B"],
    ["mode", "赤ではないと思う", "Guess not red"],
    ["mode", "このカードを一番下に置く（Aと一緒に）", "Put this card and A on the bottom of the deck"],
    ["mode", "ライフを3点支払う", "Pay 3 life"],
    ["mode", "Crown（頭）", "Crown (Head)"],
    ["confirm", "宣言する値 0", "Declare 0"],
    ["objectTarget", "2つ目", "Target 2"],
    ["yes", "ゴールド 2枚を破壊", "Destroy 2 × Gold"],
    ["replacement", "プレイヤー 2（Bravo）のトークン置換を先に適用", "Apply token replacement for player 2 (Bravo) first"],
    ["replacement", "ダメージを 3 減らす", "Reduce damage by 3"],
    ["replacement", "Crownのカウンターを取り除いて防ぐ", "Remove a counter from Crown to prevent damage"],
  ]) {
    assert.equal(choiceText(action, detail, "en"), expected);
    assert.equal(choiceText(action, detail, "ja"), detail);
  }
});

test("mode combinations change language as a unit and names are not instructions", () => {
  assert.equal(choiceText("mode", "Equip a Proto / Evos +1 defense", "ja"), "Proto を装備する / Evo の防御 +1");
  for (const detail of ["Draw / Unknown", "Bravo · 全員が 1枚引く・新効果", "0", "constructor"]) {
    for (const lang of ["en", "ja"]) assert.equal(choiceText("mode", detail, lang), detail);
  }
  assert.equal(choiceText("nameCard", "Draw", "ja"), "Draw");
  assert.equal(choiceText("nameCard", "赤", "en"), "赤");
});

test("Meld choices keep the indices supplied by the engine and prevent automatic passing", () => {
  const board = progressFrame("a\t3\tpass\t-\t-\na\t6\tplay-right\t1\tA\na\t7\tmeld\t1\tA");
  assert.deepEqual(board.actions.map(({ action, index }) => [action, index]),
    [["pass", 3], ["play-right", 6], ["meld", 7]]);
  assert.ok(!board.incompleteActions);
  assert.equal(automaticPass(board, "0", false), undefined);
});

test("duel settings only restore supported values and tolerate storage failures", () => {
  const original = Object.getOwnPropertyDescriptor(globalThis, "localStorage");
  let raw = "{";
  try {
    Object.defineProperty(globalThis, "localStorage", { configurable: true, value: {
      getItem: () => raw, setItem: (_, value) => { raw = value; }, removeItem: () => { raw = null; },
    } });
    assert.deepEqual(duelSettings(), defaultSettings());
    raw = '{"scale":900,"auto":"true","hold":0,"volume":-1,"sound":true,"game":"other"}';
    assert.deepEqual(duelSettings(), { ...defaultSettings(), sound: true });
    assert.ok(saveDuelSettings({ scale: 110, volume: 0, auto: true }));
    assert.deepEqual(duelSettings(), { ...defaultSettings(), scale: 110, volume: 0, auto: true });
    assert.ok(saveDuelSettings());
    assert.equal(raw, null);
    Object.defineProperty(globalThis, "localStorage", { get() { throw new Error("blocked"); } });
    assert.deepEqual(duelSettings(), defaultSettings());
    assert.equal(saveDuelSettings(defaultSettings()), false);
  } finally {
    if (original) Object.defineProperty(globalThis, "localStorage", original);
    else delete globalThis.localStorage;
  }
});

test("public equipment uses matching IDs and effective defense in both protocols", () => {
  const rows = [
    "b\tcounter\t1\t0\tWTR_042\tminus-one-defense\t1",
    "b\tgear\t1\t0\tWTR_042\tfalse\tfalse\t0",
    "b\tgear\t0\t2\tWTR_038\ttrue\ttrue\t-",
    "b\tgear\t0\t3\tSECRET\ttrue\ttrue\t9",
    "b\tgear\t1\t0\tOTHER\ttrue\tfalse\t2",
    "b\tgear\t1\t0\tWTR_042\tfalse\tfalse\t-1",
  ];
  const browser = progressFrame(["z\tself.head\t1\t0:WTR_042", "z\topponent.hero\t1\t2:WTR_038",
    "z\topponent.head\t1\t3:?", ...rows].join("\n"));
  const server = playerBoard({ phase: "action_phase", actions: [], duelDetails: rows, zones: {
    self_head: { cards: [{ id: "0", card: "WTR_042" }] },
    opp_hero: { cards: [{ id: "2", card: "WTR_038" }] },
    opp_head: { cards: [{ id: "3", card: null }] },
  } }, 1);
  const result = duelDetails(browser, "1", id => id);
  assert.deepEqual(duelDetails(server, "0", id => id), result);
  assert.equal(result.gear.size, 2);
  assert.equal(result.gear.get("0").description, "自分 · 防御 0");
  assert.match(result.gear.get("2").description, /相手.*タップ済み.*起動済み/);
  assert.equal(result.badges.size, 0);
  assert.equal(result.counters.length, 1);
  const [entry] = duelHistory({ duelLog: ["l\t1\t3\t1\tgearDestroyed\tWTR_042\t0"] }, "1");
  assert.equal(entry.label, "装備破壊");
  assert.equal(entry.card, "WTR_042");
});

test("public multi-card effects retain conditions, expiry and redacted sources in both languages", () => {
  const board = { duelDetails: [
    "b\teffect\t0\t-\tgroup\tfewDefenders:3:2\tlink\tfalse\t1",
    "b\teffect\t0\t-\tmatching\tscalePower:2:3\tchain\tfalse\t1",
    "b\teffect\t0\t-\tplaysBy:1\tarsenalOnly\tturn\tfalse\t1",
    "b\teffect\t1\t-\tgroup\tnoPreventionFrom:4\tlink\tfalse\t1",
  ] };
  const effects = () => duelDetails(board, "0", () => assert.fail("hidden source")).effects;
  assert.match(effects()[0].title, /3枚未満なら攻撃 \+2/);
  assert.match(effects()[1].title, /2\/3/);
  assert.match(effects()[2].title, /アーセナル.*相手/);
  assert.match(effects()[3].title, /4点以上/);
  try {
    setDuelLanguage("en");
    assert.match(effects()[0].title, /Power \+2 with fewer than 3 defenders.*Selected objects/);
    assert.match(effects()[1].title, /Base power ×2\/3/);
    assert.match(effects()[2].title, /Play only from arsenal.*Opponent/);
    assert.match(effects()[3].title, /damage of 4 or more/);
  } finally { setDuelLanguage("ja"); }
});

test("cost skips and forced decisions keep their action and prompt", () => {
  assert.equal(move({ idx: 0, kind: "pick_graveyard_cost", obj1: null }).action, "no");
  assert.equal(move({ idx: 1, kind: "pick_graveyard_cost", obj1: 0 }).action, "graveCost");
  for (const [action, text] of [["discard", "捨てる"], ["graveCost", "コスト"], ["mode", "モード"],
    ["replacement", "置換"], ["copyHeroTarget", "対象"], ["trigger", "誘発"]]) {
    assert.ok(decisionPrompt({ acting: "1", actions: [{ action }] }, "1").includes(text));
  }
});
