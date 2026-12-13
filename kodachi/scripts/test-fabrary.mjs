import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { deckLibrary, poolBreakdown } from "../web/deck-library.mjs";
import { createFabraryImporter, fabraryDeckId } from "../web/fabrary.mjs";

const { cards } = JSON.parse(readFileSync(new URL("../../data/normalized/silver-age-cards.json", import.meta.url)));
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
  assert.throws(() => importer.fromText("Hero: Bravo\n2x Unknown Card (red)"), /未対応/);
  assert.throws(() => fabraryDeckId(share.replace("fabrary.net", "fabrary.net.invalid")), /共有URL/);
  assert.equal(fabraryDeckId(`${share}?matchupId=example`), "01M8K0MGYM9H8P30T31X8DFMYT");
});

test("imports latest-set cards, reprints, and meld aliases in Silver Age", () => {
  const text = `Hero: Dr. Mortimer
Arena cards
1x Prizeworn Pathfinders

Deck cards
2x Free of Burdens (red)
2x Murmur of i'Arathael (red)
1x Burn Up // Shock (red)

Inventory
1x PEN311`;
  assert.equal(importer.fromText(text),
    "MPA_003 AOL_006 MPA_147_R MPA_147_R IAR_230_R IAR_230_R ROS_012_R WTR_150");
  assert.equal(importer.fromText("Hero: Blaze, Firemind\n1x Free of Burdens (red)"),
    "HER_117 MPA_147_R");
});

test("imports a CC pool above the Silver Age cap and resolves reprints", () => {
  const cc = JSON.parse(readFileSync(new URL("../../data/normalized/classic-constructed-cards.json", import.meta.url)));
  assert.deepEqual(Object.keys(cc.cards).sort(), Object.keys(cards).sort());
  const importer = createFabraryImporter(cc.cards, 80);
  assert.equal(importer.fromText("Hero: BVO001\n1x AOL006\n1x APS008"), "WTR_038 AOL_006 APS_008_R");
  const text = "Hero: BVO001\nDeck cards\n79x WTR215\nInventory\n1x PEN311";
  const pool = importer.fromText(text).split(" ");
  assert.equal(pool[0], "WTR_038");
  assert.equal(pool.length, 81);
  assert.ok(pool.slice(1, -1).every((id) => id === "WTR_215_R"));
  assert.equal(pool.at(-1), "WTR_150");
  assert.throws(() => importer.fromText(text.replace("79x", "80x")), /80枚まで/);
});

test("saved decks round-trip in pool order and stay separate by format", () => {
  const data = new Map();
  const storage = { getItem: key => data.get(key), setItem: (key, value) => data.set(key, value) };
  const silver = deckLibrary(storage, "/silver-age", 55);
  const classic = deckLibrary(storage, "/classic-constructed", 80);
  const deck = importer.fromText("Author: Private\nHero: Bravo\n2x Snatch (red)\nInventory\n1x Pummel (blue)");
  silver.save("Bravo", deck);
  assert.deepEqual(classic.list(), []);
  assert.deepEqual(silver.list(), [{ name: "Bravo", deck }]);
  assert.equal(importer.fromText(silver.list()[0].deck.replaceAll(" ", "\n")), deck);
  assert.throws(() => silver.save("Bravo", deck), /同じ名前/);
  assert.throws(() => silver.save("URL", share), /保存内容/);
  silver.save("Second", deck);
  silver.remove("Bravo", deck);
  assert.deepEqual(silver.list(), [{ name: "Second", deck }]);
});

test("invalid stored data is not overwritten or interpreted as a URL", () => {
  const library = deckLibrary({
    getItem: () => JSON.stringify([{ name: "test", deck: share }]),
    setItem: () => assert.fail("unexpected write"),
  }, "/silver-age", 55);
  assert.throws(() => library.list(), /読み込めません/);
  assert.throws(() => library.save("Bravo", "WTR_039 WTR_040"), /読み込めません/);
});

test("pool breakdown counts copies by pitch without rearranging the deck", () => {
  const pool = Object.freeze(["WTR_040", "WTR_060_R", "WTR_060_R", "IAR_000", "WTR_052_Y", "WTR_065_B"]);
  const { copies, pitches } = poolBreakdown(pool, cards);
  assert.deepEqual([...copies.keys()], [...new Set(pool)]);
  assert.equal(copies.get("WTR_060_R"), 2);
  assert.deepEqual([...pitches], [[0, 1], [1, 2], [4, 1], [2, 1], [3, 1]]);
});
