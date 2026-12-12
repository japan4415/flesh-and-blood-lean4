import assert from "node:assert/strict";
import test from "node:test";
import { cardStatus, combatDifference, decisionPrompt, decodeDuel, statText } from "../web/duel.js";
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
