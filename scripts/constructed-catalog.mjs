import { readFileSync } from "node:fs";

const root = new URL("../", import.meta.url);
const read = (file) => JSON.parse(readFileSync(file, "utf8"));

// Both formats resolve reprints to the same logical IDs before applying format policy.
export function* constructedCards(byPrinting) {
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

  for (const entry of normalized) {
    const id = logicalId(entry);
    yield { entry, id, original: entries.get(id) };
  }
}
