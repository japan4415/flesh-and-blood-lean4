import assert from "node:assert/strict";
import { readFile, readdir } from "node:fs/promises";
import test from "node:test";

const worker = new URL("../cloudflare/.cloudflare/output/v1/workers/default/", import.meta.url);
const asset = name => readFile(new URL("assets/" + name, worker), "utf8");
const config = JSON.parse(await readFile(new URL("worker.config.json", worker)));

test("Kodachi keeps its public routes, signaling room and WASM bucket", async () => {
  assert.equal(config.name, "kodachi");
  assert.deepEqual(config.domains, ["kodachi.discord.jp"]);
  assert.equal(config.env.WASM_BUCKET.name, "kodachi-wasm");
  assert.equal(config.env.SIGNALING_ROOM.exportName, "SignalingRoom");
  assert.equal(config.env.SIGNALING_ROOM.worker, config.name);
  for (const route of ["/draft", "/wasm/*", "/silver-age/ws", "/classic-constructed/ws"]) {
    assert.ok(config.assets.runWorkerFirst.includes(route), route);
  }
  const files = await readdir(new URL("assets/", worker));
  assert.ok(!files.includes("draft.html") && !files.includes("draft"));
  const headers = await asset("_headers");
  assert.match(headers, /Cross-Origin-Opener-Policy: same-origin/);
  assert.match(headers, /Cross-Origin-Embedder-Policy: credentialless/);
  assert.match(await asset("wasm.js"), /\/wasm\/fab\.js/);
  assert.match(await asset("deck-library.mjs"), /export function deckLibrary/);
  assert.match(await asset("rematch.mjs"), /decideRematch/);
});

test("both constructed pages use signaling and the shared card catalogs", async () => {
  for (const format of ["silver-age", "classic-constructed"]) {
    const page = await asset(format + ".html");
    assert.match(page, /name="fab-signaling" content="ws"/);
    assert.ok(!page.includes("{{format}}"));
    assert.match(page, /id="deck-check"/);
    assert.match(page, /id="deck-saved"/);
    assert.match(page, /data-rematch="accept"/);
    assert.equal(await asset(format + "/cards.json"),
      await readFile(new URL("../../data/normalized/" + format + "-cards.json", import.meta.url), "utf8"));
  }
  assert.ok(Object.keys(JSON.parse(await asset("cards.json"))).length > 0);
});

test("Workers Builds watches the Worker, browser and normalized inputs only", async () => {
  const settings = JSON.parse(await readFile(new URL("../workers-builds.json", import.meta.url)));
  assert.equal(settings.root_directory, "/kodachi/cloudflare");
  assert.deepEqual(settings.path_includes.toSorted(), [
    "kodachi/cloudflare/*", "kodachi/web/*", "data/normalized/wtr_cards.json",
    "data/normalized/silver-age-cards.json", "data/normalized/classic-constructed-cards.json",
  ].sort());
});

test("AI practice requires an explicit Worker binding and leaves human play available", async () => {
  const target = process.env.KODACHI_AI_WORKER || undefined;
  assert.ok(config.assets.runWorkerFirst.includes("/api/practice"));
  assert.equal(config.env.PRACTICE?.worker, target);
  if (target) {
    assert.equal(config.env.PRACTICE.exportName, "KodachiPractice");
    assert.equal(config.env.PRACTICE_LIMIT.simple.limit, 30);
  }
  const html = await asset("silver-age.html");
  assert.equal(html.includes('name="fab-practice"'), Boolean(target));
  assert.match(html, /id="enter"/);
  assert.match(await asset("constructed-entry.js"), /import\("\.\/draft\.js"\)/);
  assert.match(await asset("practice.js"), /createDuelBoard/);
  assert.match(await asset("replay.js"), /reviewTimeline/);
});

test("server match route and lobby follow the opt-in together", async () => {
  const enabled = Boolean(process.env.KODACHI_AI_WORKER) && process.env.KODACHI_MATCHES === "1";
  assert.equal(Boolean(config.env.MATCH_LIMIT), enabled);
  assert.equal((await asset("silver-age.html")).includes('name="fab-matches"'), enabled);
  assert.match(await asset("match.js"), /createDuelBoard/);
  assert.match(await asset("actor.js"), /playerBoard/);
  assert.match(await asset("duel-details.js"), /duelDetails/);
  assert.match(await asset("duel-language.js"), /setDuelLanguage/);
  assert.match(await asset("choice-text.js"), /choiceText/);
  assert.match(await asset("duel-controls.js"), /shortcutAction/);
});

test("home links to public modes without loading WASM and respects the practice binding", async () => {
  const home = await asset("index.html");
  for (const route of ["/silver-age", "/classic-constructed", "/draft", "/packs"]) {
    assert.ok(home.includes(`href="${route}"`), route);
  }
  assert.match(home, /href="\/draft"[^]*?<small>準備中<\/small>/);
  const languageScript = '<script type="module" src="/page-language.js"></script>';
  assert.ok(home.includes(languageScript));
  for (const name of ["page-language.js", "page-text.js", "duel-language.js"]) {
    assert.doesNotMatch(await asset(name), /\/wasm\/|wasm\.js|fetch\(/i);
  }
  assert.doesNotMatch(home.replace(languageScript, ""), /<script|\?match|\/wasm\//);
  assert.ok((await asset("arena.svg")).startsWith("<svg"));
  assert.match(await asset("home.css"), /\.arena/);
  assert.match(await asset("packs.html"), /id="open-pack"/);
  for (const page of ["packs", "silver-age", "classic-constructed"]) {
    assert.match(await asset(page + ".html"), /href="\/">[^]*?Kodachi ホーム[^]*?<\/a>/);
  }
  const enabled = Boolean(process.env.KODACHI_AI_WORKER);
  assert.equal(home.includes('href="/silver-age?practice"'), enabled);
  assert.equal(home.includes('href="/silver-age?practice&amp;history"'), enabled);
  assert.equal((home.match(/aria-disabled="true"/g) ?? []).length, enabled ? 0 : 2);
  assert.equal(home.includes("利用不可"), !enabled);
});
