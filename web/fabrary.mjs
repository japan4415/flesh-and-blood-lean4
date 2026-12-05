const pitches = new Map([
  ["1", 1], ["red", 1], ["r", 1],
  ["2", 2], ["yellow", 2], ["y", 2],
  ["3", 3], ["blue", 3], ["b", 3],
]);

function key(name) {
  return name.normalize("NFKD").toLowerCase().replace(/[’']/g, "").replace(/[^a-z0-9]+/g, " ").trim();
}

export function fabraryDeckId(input) {
  if (!/^https?:\/\//i.test(input)) return undefined;
  let url;
  try { url = new URL(input); } catch { throw new Error("Fabraryの共有URLを確認してください。"); }
  if (url.origin !== "https://fabrary.net" || url.username || url.password) {
    throw new Error("Fabraryの共有URLを指定してください。");
  }
  const id = /^\/decks\/([0-9A-HJKMNP-TV-Z]{26})\/?$/i.exec(url.pathname)?.[1];
  if (!id) throw new Error("Fabraryのデッキページの共有URLを指定してください。");
  return id.toUpperCase();
}

export function createFabraryImporter(catalog, maxPool = 55) {
  const printings = new Map();
  const cards = new Map();
  function index(map, name, id) {
    const normalized = key(name);
    const entries = map.get(normalized) ?? [];
    if (!entries.includes(id)) map.set(normalized, [...entries, id]);
  }
  for (const [id, card] of Object.entries(catalog)) {
    index(printings, id, id);
    for (const number of card.printings) index(printings, number, id);
    for (const name of [card.name, ...card.aliases]) index(cards, name, id);
  }

  function resolve(input) {
    const direct = printings.get(key(input));
    if (direct?.length === 1) return direct[0];
    const variant = /^(.*?)\s*(?:\(([123rby]|red|yellow|blue)\)|[ _–-]+([123rby]|red|yellow|blue))$/i.exec(input);
    let candidates = cards.get(key(input)) ?? [];
    if (variant && !candidates.length) {
      const pitch = pitches.get((variant[2] ?? variant[3]).toLowerCase());
      candidates = (cards.get(key(variant[1])) ?? []).filter((id) => catalog[id].pitch === pitch);
    }
    if (candidates.length === 1) return candidates[0];
    if (candidates.length > 1 || direct?.length > 1) {
      throw new Error(`カードの色または収録番号を指定してください（${input}）。`);
    }
    throw new Error(`この対戦で未対応のカードです（${input}）。`);
  }

  function encode(rows) {
    const heroes = [];
    const pool = [];
    // The shared board's automatic deck selection takes the main deck before inventory.
    for (const { name, total, sideboard = 0 } of rows) {
      if (!Number.isSafeInteger(total) || total < 1 || total > maxPool ||
          !Number.isSafeInteger(sideboard) || sideboard < 0 || sideboard > total) {
        throw new Error(`カードの枚数を確認してください（${name}）。`);
      }
      const id = resolve(name);
      if (catalog[id].types.includes("Hero")) heroes.push(...Array(total).fill(id));
      else if (!catalog[id].types.includes("Token")) pool.push({ id, total, sideboard });
    }
    if (heroes.length !== 1) throw new Error("デッキにヒーローを1枚指定してください。");
    if (pool.reduce((sum, row) => sum + row.total, 0) > maxPool) {
      throw new Error(`ヒーローとは別に、カードプールは${maxPool}枚までです。`);
    }
    return [
      heroes[0],
      ...pool.flatMap(({ id, total, sideboard }) => Array(total - sideboard).fill(id)),
      ...pool.flatMap(({ id, sideboard }) => Array(sideboard).fill(id)),
    ].join(" ");
  }

  function fromText(input) {
    const rows = [];
    let section = "main";
    for (const raw of input.split(/\r?\n/)) {
      const line = raw.trim();
      if (!line || /^(?:Name|Deck Name|Format|Author|Class|Created by|See the full deck)\s*[:@]/i.test(line) ||
          /^Made with .* at (?:the )?FaBrary$/i.test(line) ||
          /^https:\/\/fabrary\.net\/decks\//i.test(line)) continue;
      const hero = /^Hero(?: card)?\s*:\s*(.+)$/i.exec(line);
      if (hero) {
        rows.push({ name: hero[1], total: 1 });
        continue;
      }
      const heading = /^(?:(?:starting )?(?:main |side)?deck(?: cards)?|(?:arena|inventory|sideboard|equipment|weapons?|tokens?|maybeboard|hero|heroes)(?: cards)?)(?: \(\d+\))?:?$/i.exec(line);
      if (heading) {
        section = /^(tokens?|maybeboard)/i.test(line) ? "ignore"
          : /^(inventory|sideboard|side ?deck)/i.test(line) ? "sideboard" : "main";
        continue;
      }
      if (section === "ignore") continue;
      const row = /^(\d+)\s*[x×]?\s+(.+)$/i.exec(line);
      const total = row ? Number(row[1]) : 1;
      const name = (row?.[2] ?? line).replace(/\s*\[([0-9a-z-]+)\]$/i, " ($1)").trim();
      rows.push({ name, total, sideboard: section === "sideboard" ? total : 0 });
    }
    return encode(rows);
  }

  function fromApi(response) {
    if (!Array.isArray(response?.cards) || response.cards.length > 128) {
      throw new Error("Fabraryのデッキ形式を認識できませんでした。");
    }
    return encode(response.cards.map((card) => {
      if (typeof card.identifier !== "string") throw new Error("FabraryのカードIDが見つかりませんでした。");
      return { name: card.identifier, total: card.total, sideboard: card.sideboardTotal ?? 0 };
    }));
  }

  return { fromText, fromApi };
}
