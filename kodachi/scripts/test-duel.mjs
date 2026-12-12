import assert from "node:assert/strict";
import test from "node:test";
import { automaticPass, cardStatus, combatDifference, decisionPrompt, decodeDuel, statText } from "../web/duel.js";
import { playerBoard } from "../web/actor.js";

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
  assert.deepEqual(cardStatus({ card, tapped: true, minusDefense: 1 }), ["タップ済み", "防御 −1"]);
  assert.deepEqual(cardStatus({ card, used: true, defense: 0 }), ["使用済み", "防御 0"]);
  assert.deepEqual(cardStatus({ card, destroyed: true, defense: 0 }), ["破壊済み"]);
  for (const hidden of [null, "?", "-"]) {
    assert.deepEqual(cardStatus({ card: hidden, tapped: true, defense: 1 }), []);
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
