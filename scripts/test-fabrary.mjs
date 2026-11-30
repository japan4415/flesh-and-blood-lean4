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
});

test("reports ambiguous or unimplemented cards and invalid URLs", () => {
  assert.equal(fabraryDeckId("Hero: Bravo\n2x Snatch"), undefined);
  assert.throws(() => importer.fromText("Hero: Bravo\n2x Snatch"), /色または収録番号/);
  assert.throws(() => importer.fromText("Hero: Bravo\n2x Bittering Thorns (red)"), /未対応/);
  assert.throws(() => fabraryDeckId(share.replace("fabrary.net", "fabrary.net.invalid")), /共有URL/);
  assert.equal(fabraryDeckId(`${share}?matchupId=example`), "01M8K0MGYM9H8P30T31X8DFMYT");
});
