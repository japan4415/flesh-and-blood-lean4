import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { createFabraryImporter, fabraryDeckId } from "../web/fabrary.mjs";

const { cards } = JSON.parse(readFileSync(new URL("../data/normalized/silver-age-cards.json", import.meta.url)));
const importer = createFabraryImporter(cards);
const share = "https://fabrary.net/decks/01M8K0MGYM9H8P30T31X8DFMYT";

test("imports the Fabrary card list, aliases, color and inventory", () => {
  const text = `Name: Bravo practice
Hero: Bravo
Format: Silver Age

Arena cards
1x BVO003

Deck cards
2x Snatch (red)
2x Snatch (blue)

Inventory
1x Pummel (yellow)

Made with ❤️ at the FaBrary
See the full deck @ ${share}`;
  assert.equal(fabraryDeckId(text), undefined);
  assert.equal(importer.fromText(text),
    "WTR_039 WTR_040 WTR_167_R WTR_167_R WTR_169_B WTR_169_B WTR_207_Y");
});

test("resolves API card identifiers and keeps the main deck ahead of sideboard cards", () => {
  assert.equal(importer.fromApi({ cards: [
    { identifier: "bravo", total: 1 },
    { identifier: "snatch-red", total: 2, sideboardTotal: 1 },
    { identifier: "pummel-yellow", total: 2 },
  ] }), "WTR_039 WTR_167_R WTR_207_Y WTR_207_Y WTR_167_R");
  assert.equal(importer.fromApi({ cards: [
    { identifier: "aurora", total: 1 },
    { identifier: "burn-up-shock-red", total: 2 },
  ] }), "AUR_001 ROS_012_R ROS_012_R");
});

test("reports ambiguous or unknown cards and invalid URLs", () => {
  assert.equal(fabraryDeckId("Hero: Bravo\n2x Snatch"), undefined);
  assert.throws(() => importer.fromText("Hero: Bravo\n2x Snatch"), /色または収録番号/);
  assert.throws(() => importer.fromText("Hero: Bravo\n2x Unknown Card"), /未対応/);
  assert.throws(() => fabraryDeckId(share.replace("fabrary.net", "fabrary.net.invalid")), /共有URL/);
  assert.equal(fabraryDeckId(`${share}?matchupId=example`), "01M8K0MGYM9H8P30T31X8DFMYT");
});

test("imports the registered Aurora and Ira pools with their original printing numbers", () => {
  function loadPool(name) {
    const location = new URL(`../data/decks/${name}-silver-age.txt`, import.meta.url);
    return importer.fromText(readFileSync(location, "utf8")).split(" ");
  }
  const aurora = loadPool("aurora");
  const ira = loadPool("ira");
  assert.equal(aurora[0], "AUR_001");
  assert.equal(ira[0], "IRA_001");
  assert.equal(aurora.length, 54);
  assert.equal(ira.length, 56);
  assert.equal(aurora.filter((id) => id === "ROS_012_R").length, 2);
  assert.equal(ira.filter((id) => id === "ASR_022_B").length, 2);
  assert.equal(ira.filter((id) => id === "IRA_007_R").length, 2);
  assert.ok(!aurora.includes("OMN_203") && !ira.includes("DYN_065"));
});
