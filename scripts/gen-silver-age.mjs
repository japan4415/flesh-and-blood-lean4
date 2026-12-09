import { execFileSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const [source, date] = process.argv.slice(2);
if (!source || !/^\d{4}-\d{2}-\d{2}$/.test(date ?? "")) {
  throw new Error("Usage: node scripts/gen-silver-age.mjs <flesh-and-blood-cards clone> <YYYY-MM-DD>");
}
const commit = execFileSync("git", ["-C", source, "rev-parse", "HEAD"], { encoding: "utf8" }).trim();
const root = new URL("../", import.meta.url);
const read = (file) => JSON.parse(readFileSync(file, "utf8"));
const upstream = (file) => read(join(source, "json", "english", file + ".json"));
const cards = upstream("card");
const banned = upstream("banned-silver-age");
const setsMeta = upstream("set");
const byId = new Map(cards.map((card) => [card.unique_id, card]));
const byPrinting = new Map(cards.flatMap((card) => card.printings.map(({ id }) => [id, card])));
const releaseDates = new Map(setsMeta.map((set) => [set.id,
  set.printings.map((printing) => printing.initial_release_date?.slice(0, 10)).filter(Boolean).sort()[0],
]));
const effectiveBans = new Map(banned.filter((row) => row.date_in_effect?.slice(0, 10) <= date)
  .sort((a, b) => a.date_in_effect.localeCompare(b.date_in_effect))
  .map((row) => [row.card_unique_id, row.status_active]));
// The official policy unbanned all pitches of Absorb in Aether on 2026-10-26.
if (date >= "2026-10-26") {
  for (const card of cards.filter(({ name }) => name === "Absorb in Aether")) {
    effectiveBans.delete(card.unique_id);
  }
}

// https://fabtcg.com/rules-and-policy-center/special-use-promos/
const specialUse = ["Brutus, Summa Rudis", "Cracker Bauble", "Diamond Hands", "Drinking Buddy",
  "Fabric of Blossoms", "Fabric of Hope", "Fabric of Providence", "Fabric of Scales", "Fabric of Spring",
  "Frankie, Make Ends Meat", "Gavel of Natural Order", "Go Bananas", "Good Deeds Don't Go Unnoticed",
  "Hummingbird, Call of Adventure", "Magrar", "Off Cuts", "Pink Visor", "Proclamation of Abundance",
  "Proclamation of Combat", "Proclamation of Production", "Proclamation of Requisition", "Ruu'di, Gem Keeper",
  "Scarf for a Scarf", "Shitty Xmas Present", "Silversheen Needle", "Squizzy & Floof", "Squizzy and Floof", "Spirit of Christmas",
  "Taipanis, Dracai of Judgement", "Tales of Adventure", "Taylor", "Theryon, Magister of Justice",
  "Venomback Fabric", "Yorick, Weaver of Tales"];

// Follow the cumulative Lean database through the Armory Deck and promo products (`throughArmoryDB`).
const sets = [
  "wtr", "arc", "cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out",
  "dtd", "tcc", "evo", "hvy", "mst", "fst", "ros", "hnt", "sea", "mpg",
  "sup", "pen", "omn", "mpw", "iar", "mpa", "ard", "spw", "prm", "lss",
];
const normalized = sets.flatMap((set) =>
  read(new URL(`data/normalized/${set}_cards.json`, root)).cards
);
const early = {
  IRA001: "IRA_001", IRA002: "IRA_002", IRA003: "IRA_003_Y", IRA004: "IRA_004_Y",
  IRA005: "IRA_005_Y", IRA006: "IRA_006_R", IRA007: "IRA_007_R", IRA010: "IRA_010_B",
  IRA011: "IRA_011_B", IRA012: "IRA_012_Y", LSS002: "LSS_002_Y",
};
for (const [number, id] of Object.entries(early)) {
  const card = byPrinting.get(number);
  if (!card) throw new Error(`Missing ${number}`);
  normalized.push({ card_id: id, unique_id: card.unique_id, primary_print_id: number,
    name: card.name, pitch: Number(card.pitch) || null });
}

const entries = new Map(normalized.map((entry) => [entry.card_id, entry]));
const preferred = new Map();
for (const entry of normalized) {
  if (!entry.reprint_of && !preferred.has(entry.unique_id)) preferred.set(entry.unique_id, entry.card_id);
}

function logicalId(entry) {
  const original = entries.get(entry.reprint_of);
  return original ? logicalId(original) : preferred.get(entry.unique_id) ?? entry.card_id;
}

const eligible = new Set();
const excluded = new Set();
const catalog = new Map();
for (const entry of normalized) {
  const id = logicalId(entry);
  const original = entries.get(id);
  const card = byId.get(original.unique_id) ?? byPrinting.get(original.primary_print_id);
  if (!card) throw new Error(`Unknown source card ${original.unique_id} for ${id}`);
  if (!catalog.has(id)) {
    const printings = card.printings.filter(({ set_id }) =>
      !releaseDates.get(set_id) || releaseDates.get(set_id) <= date
    );
    const key = `(${JSON.stringify(original.name)}, ${original.pitch ? `some ${original.pitch}` : "none"})`;
    if (printings.some(({ rarity }) => ["B", "T", "C", "R"].includes(rarity))) eligible.add(key);
    if (effectiveBans.get(card.unique_id)) excluded.add(key);
    const primary = printings.find(({ id }) => id === original.primary_print_id) ?? printings[0];
    catalog.set(id, {
      name: original.name,
      pitch: original.pitch,
      number: original.primary_print_id,
      printings: new Set([original.primary_print_id, ...printings.map(({ id }) => id)]),
      aliases: card.name === original.name ? [] : [card.name],
      types: card.types,
      image: primary?.image_url ?? printings.find(({ image_url }) => image_url)?.image_url,
    });
  }
  const { printings } = catalog.get(id);
  printings.add(entry.primary_print_id);
  for (const printing of entry.printing_ids ?? []) printings.add(printing);
}

const versions = `the-fab-cube/flesh-and-blood-cards @ ${commit}, effective ${date}`;
const leanList = (entries) => [...entries].sort().join(",\n  ");
const names = (list) => [...new Set(list)].sort().map((name) => JSON.stringify(name)).join(",\n    ");
const eligibleSorted = [...eligible].sort();
const chunkSize = 128;
const chunks = [];
for (let i = 0; i < eligibleSorted.length; i += chunkSize) {
  chunks.push(eligibleSorted.slice(i, i + chunkSize));
}
const chunkDefs = chunks.map((chunk, idx) =>
  `private def silverAgeEligibleChunk${idx} : List (String × Option Nat) := [\n  ${chunk.join(",\n  ")}\n]`
).join("\n\n");
const chunkRefs = chunks.map((_, idx) => `silverAgeEligibleChunk${idx}`).join(",\n  ");
writeFileSync(new URL("FabCards/SilverAge.lean", root), `module

public import Fab.Tournament.DeckLegality

/-! Printing and ban snapshot generated by scripts/gen-silver-age.mjs.
Source: ${versions}. -/

public section

namespace FabCards

open Fab

${chunkDefs}

/-- Implemented card identities with a basic (including the old token rarity), common or rare printing. -/
def silverAgeEligible : List (String × Option Nat) :=
  [
  ${chunkRefs}
  ].flatten

/-- Silver Age bans for implemented card identities, including special-use promos and color-specific bans. -/
def silverAgeBans : FormatBanList := {
  banned := [
    ${names(specialUse)}
  ]
  bannedUnique := [
  ${leanList(excluded)}
  ]
}

end FabCards

end
`);
const rows = [...catalog].sort(([first], [second]) => first.localeCompare(second))
  .map(([id, card]) => `    ${JSON.stringify(id)}: ${JSON.stringify({ ...card, printings: [...card.printings] })}`);
writeFileSync(new URL("data/normalized/silver-age-cards.json", root),
  `{\n  "source_commit": "${commit}",\n  "effective_date": "${date}",\n  "cards": {\n${rows.join(",\n")}\n  }\n}\n`);
