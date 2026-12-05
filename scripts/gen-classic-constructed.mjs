import { execFileSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const [source, date] = process.argv.slice(2);
if (!source || !/^\d{4}-\d{2}-\d{2}$/.test(date ?? "")) {
  throw new Error("Usage: node scripts/gen-classic-constructed.mjs <flesh-and-blood-cards clone> <YYYY-MM-DD>");
}
const root = new URL("../", import.meta.url);
const read = (file) => JSON.parse(readFileSync(file, "utf8"));
const upstream = (file) => read(join(source, "json", "english", `${file}.json`));
const commit = execFileSync("git", ["-C", source, "rev-parse", "HEAD"], { encoding: "utf8" }).trim();
const cards = upstream("card");
const byId = new Map(cards.map((card) => [card.unique_id, card]));
const byPrinting = new Map(cards.flatMap((card) => card.printings.map(({ id }) => [id, card])));

// Follow the cumulative Lean database through Mastery Pack Assassin. The early promo IDs are
// already mapped in the Silver Age snapshot, which contains the same early logical cards.
const sets = ["wtr", "arc", "cru", "mon", "ele", "evr", "rvd", "upr", "dyn", "out", "dtd", "tcc", "evo",
  "hvy", "mst", "fst", "ros", "hnt", "sea", "mpg", "sup", "pen", "omn", "mpw", "iar", "mpa"];
const normalized = sets.flatMap((set) => read(new URL(`data/normalized/${set}_cards.json`, root)).cards);
const early = read(new URL("data/normalized/silver-age-cards.json", root)).cards;
for (const [id, card] of Object.entries(early).filter(([id]) => /^(IRA|LSS)_/.test(id))) {
  normalized.push({ card_id: id, unique_id: byPrinting.get(card.number).unique_id,
    primary_print_id: card.number, name: card.name, pitch: card.pitch });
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

const catalog = new Map();
for (const entry of normalized) {
  const id = logicalId(entry);
  const original = entries.get(id);
  const sourceCard = byId.get(original.unique_id) ?? byPrinting.get(original.primary_print_id);
  if (!catalog.has(id)) {
    const primary = sourceCard?.printings.find(({ id }) => id === original.primary_print_id);
    const aliases = [sourceCard?.name].filter((name) => name && name !== original.name);
    const types = sourceCard?.types ?? original.types.map((type) => type[0].toUpperCase() + type.slice(1));
    catalog.set(id, { name: original.name, pitch: original.pitch, number: original.primary_print_id,
      printings: new Set(sourceCard?.printings.map(({ id }) => id)), aliases, types,
      image: primary?.image_url ?? sourceCard?.printings.find(({ image_url }) => image_url)?.image_url });
  }
  const { printings } = catalog.get(id);
  printings.add(entry.primary_print_id);
  for (const printing of entry.printing_ids ?? []) printings.add(printing);
}

function activeCards(file, corrections = []) {
  const active = new Map([...upstream(file), ...corrections].filter((row) => row.date_in_effect?.slice(0, 10) <= date)
    .sort((a, b) => a.date_in_effect.localeCompare(b.date_in_effect))
    .map((row) => [row.card_unique_id, row.status_active]));
  return [...active].filter(([, status]) => status).map(([id]) => byId.get(id));
}

// https://fabtcg.com/rules-and-policy-center/special-use-promos/
const specialUse = ["Brutus, Summa Rudis", "Cracker Bauble", "Diamond Hands", "Drinking Buddy",
  "Fabric of Blossoms", "Fabric of Hope", "Fabric of Providence", "Fabric of Scales", "Fabric of Spring",
  "Frankie, Make Ends Meat", "Gavel of Natural Order", "Go Bananas", "Good Deeds Don't Go Unnoticed",
  "Hummingbird, Call of Adventure", "Magrar", "Off Cuts", "Pink Visor", "Proclamation of Abundance",
  "Proclamation of Combat", "Proclamation of Production", "Proclamation of Requisition", "Ruu'di, Gem Keeper",
  "Scarf for a Scarf", "Shitty Xmas Present", "Silversheen Needle", "Squizzy and Floof", "Spirit of Christmas",
  "Taipanis, Dracai of Judgement", "Tales of Adventure", "Taylor", "Theryon, Magister of Justice",
  "Venomback Fabric", "Yorick, Weaver of Tales"];
const retired = activeCards("living-legend-cc");
// The source snapshot omits the CC changes effective 2026-10-26.
// https://fabtcg.com/articles/scheduled-banned-and-restricted-announcement-26-10-26/
const octoberChanges = cards.filter(({ name, pitch }) =>
  name === "Entwine Lightning" || (name === "Orb-Weaver Spinneret" && Number(pitch) !== 1) ||
  name === "Traverse the Universe").map(({ unique_id, name }) => ({
  card_unique_id: unique_id, status_active: name === "Traverse the Universe",
  date_in_effect: "2026-10-26T00:00:00.000Z",
}));
const banned = [...activeCards("banned-cc", octoberChanges), ...activeCards("suspended-cc")];
const names = (list) => [...new Set(list)].sort().map((name) => JSON.stringify(name)).join(",\n    ");
const unique = [...new Set(banned.map(({ name, pitch }) =>
  `(${JSON.stringify(name)}, ${Number(pitch) ? `some ${Number(pitch)}` : "none"})`))].sort().join(",\n    ");
writeFileSync(new URL("FabCards/ClassicConstructed.lean", root), `module

public import Fab.Tournament.DeckLegality

/-! Generated by scripts/gen-classic-constructed.mjs.
Source: the-fab-cube/flesh-and-blood-cards @ ${commit}, effective ${date}.
Policy: https://fabtcg.com/rules-and-policy-center/card-legality-policy/#classic -/

public section

namespace FabCards

/-- Classic Constructed bans by card identity, retired signature weapons, and Living Legend heroes. -/
def classicConstructedBans : Fab.FormatBanList := {
  banned := [
    ${names(specialUse.concat(retired.filter((card) => !card.types.includes("Hero")).map(({ name }) => name)))}
  ]
  bannedUnique := [
    ${unique}
  ]
  livingLegendHeroes := [
    ${names(retired.filter((card) => card.types.includes("Hero")).map(({ name }) => name))}
  ]
}

end FabCards

end
`);

const rows = [...catalog].sort(([first], [second]) => first.localeCompare(second))
  .map(([id, card]) => `    ${JSON.stringify(id)}: ${JSON.stringify({ ...card, printings: [...card.printings] })}`);
writeFileSync(new URL("data/normalized/classic-constructed-cards.json", root),
  `{\n  "source_commit": "${commit}",\n  "effective_date": "${date}",\n  "cards": {\n${rows.join(",\n")}\n  }\n}\n`);
