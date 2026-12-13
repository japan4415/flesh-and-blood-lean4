import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { draftSignal } from "./draft-signaling.mjs";

const root = new URL("../", import.meta.url);
const paths = new Map([
  ["/", ["web/index.html", "text/html; charset=utf-8"]],
  ["/packs", ["web/packs.html", "text/html; charset=utf-8"]],
  ["/home.css", ["web/home.css", "text/css; charset=utf-8"]],
  ["/arena.svg", ["web/arena.svg", "image/svg+xml"]],
  ["/app.js", ["web/app.js", "text/javascript; charset=utf-8"]],
  ["/wasm.js", ["web/wasm.js", "text/javascript; charset=utf-8"]],
  ["/cards.js", ["web/cards.js", "text/javascript; charset=utf-8"]],
  ["/styles.css", ["web/styles.css", "text/css; charset=utf-8"]],
  ["/draft", ["web/draft.html", "text/html; charset=utf-8"]],
  ["/draft.js", ["web/draft.js", "text/javascript; charset=utf-8"]],
  ["/draft-play.js", ["web/draft-play.js", "text/javascript; charset=utf-8"]],
  ["/duel.js", ["web/duel.js", "text/javascript; charset=utf-8"]],
  ["/duel-language.js", ["web/duel-language.js", "text/javascript; charset=utf-8"]],
  ["/choice-text.js", ["web/choice-text.js", "text/javascript; charset=utf-8"]],
  ["/page-text.js", ["web/page-text.js", "text/javascript; charset=utf-8"]],
  ["/page-language.js", ["web/page-language.js", "text/javascript; charset=utf-8"]],
  ["/duel-details.js", ["web/duel-details.js", "text/javascript; charset=utf-8"]],
  ["/duel-controls.js", ["web/duel-controls.js", "text/javascript; charset=utf-8"]],
  ["/swiss.js", ["web/swiss.js", "text/javascript; charset=utf-8"]],
  ["/draft.css", ["web/draft.css", "text/css; charset=utf-8"]],
  ["/constructed-entry.js", ["web/constructed-entry.js", "text/javascript; charset=utf-8"]],
  ["/practice.js", ["web/practice.js", "text/javascript; charset=utf-8"]],
  ["/replay.js", ["web/replay.js", "text/javascript; charset=utf-8"]],
  ["/actor.js", ["web/actor.js", "text/javascript; charset=utf-8"]],
  ["/match.js", ["web/match.js", "text/javascript; charset=utf-8"]],
  ["/constructed.js", ["web/constructed.js", "text/javascript; charset=utf-8"]],
  ["/rematch.mjs", ["web/rematch.mjs", "text/javascript; charset=utf-8"]],
  ["/constructed.css", ["web/constructed.css", "text/css; charset=utf-8"]],
  ["/fabrary.mjs", ["web/fabrary.mjs", "text/javascript; charset=utf-8"]],
  ["/deck-library.mjs", ["web/deck-library.mjs", "text/javascript; charset=utf-8"]],
  ["/silver-age/cards.json", ["../data/normalized/silver-age-cards.json", "application/json"]],
  ["/classic-constructed/cards.json", ["../data/normalized/classic-constructed-cards.json", "application/json"]],
  ["/wasm/fab.js", ["../.lake/wasm/output/fab.js", "text/javascript; charset=utf-8"]],
  ["/wasm/fab.wasm", ["../.lake/wasm/output/fab.wasm", "application/wasm"]],
]);
const constructedPages = new Map([
  ["/silver-age", "Silver Age"],
  ["/classic-constructed", "Classic Constructed"],
]);
const constructedPage = await readFile(new URL("web/constructed.html", root), "utf8");

const [source, images] = await Promise.all(
  ["../data/normalized/wtr_cards.json", "web/card-images.json"].map(async (path) =>
    JSON.parse(await readFile(new URL(path, root), "utf8"))),
);
const cards = JSON.stringify(Object.fromEntries(source.cards.map((card) => [
  card.card_id,
  { name: card.name, number: card.primary_print_id, image: images[card.primary_print_id] },
])));

const port = Number(process.env.PORT ?? 4173);
const host = process.env.FAB_HOST ?? "127.0.0.1";
const iceServers = JSON.parse(process.env.FAB_ICE_SERVERS ?? '[{"urls":"stun:stun.l.google.com:19302"}]');
if (!Array.isArray(iceServers)) throw new Error("FAB_ICE_SERVERS must be a JSON array");
const fabraryApiKey = process.env.FABRARY_API_KEY;

function json(response, status, body) {
  response.writeHead(status, { "Content-Type": "application/json" }).end(JSON.stringify(body));
}

async function fetchFabraryDeck(id, response) {
  if (!fabraryApiKey) {
    json(response, 503, { error: "このサーバーでは共有URLから取り込めません。Fabraryの Copy card list を貼り付けてください。" });
    return;
  }
  try {
    const result = await fetch(`https://atofkpq0x8.execute-api.us-east-2.amazonaws.com/prod/v1/decks/${id}`, {
      headers: { "x-api-key": fabraryApiKey, Accept: "application/json" },
      redirect: "error",
      signal: AbortSignal.timeout(8000),
    });
    if (!result.ok) {
      json(response, result.status === 404 ? 404 : 502, { error: "Fabraryで共有URLと公開設定を確認してください。" });
      return;
    }
    const deck = await result.json();
    if (!Array.isArray(deck.cards)) throw new Error("Invalid Fabrary deck");
    json(response, 200, { cards: deck.cards.map(({ identifier, cardIdentifier, total, sideboardTotal }) =>
      ({ identifier: identifier ?? cardIdentifier, total, sideboardTotal })) });
  } catch {
    json(response, 502, { error: "Fabraryからデッキを取得できませんでした。" });
  }
}

const server = createServer(async (request, response) => {
  response.setHeader("Cross-Origin-Opener-Policy", "same-origin");
  response.setHeader("Cross-Origin-Embedder-Policy", "credentialless");
  response.setHeader("Cache-Control", "no-store");
  const path = request.url.split("?")[0];
  const [, mode, route, deckId, extra] = path.split("/");
  const constructed = constructedPages.get(`/${mode}`);
  if (route === "signal" && deckId === undefined && (mode === "draft" || constructed)) {
    await draftSignal(request, response, mode);
    return;
  }
  if (request.method !== "GET" && request.method !== "HEAD") {
    response.writeHead(405, { Allow: "GET, HEAD" }).end();
    return;
  }
  if (path === "/cards.json") {
    response.writeHead(200, { "Content-Type": "application/json" }).end(cards);
    return;
  }
  const page = constructedPages.get(path);
  if (page) {
    response.writeHead(200, { "Content-Type": "text/html; charset=utf-8" })
      .end(constructedPage.replaceAll("{{format}}", page));
    return;
  }
  if (constructed && route === "ice" && deckId === undefined) {
    json(response, 200, iceServers);
    return;
  }
  if (constructed && route === "fabrary" && extra === undefined &&
      /^[0-9A-HJKMNP-TV-Z]{26}$/i.test(deckId ?? "")) {
    await fetchFabraryDeck(deckId.toUpperCase(), response);
    return;
  }
  const asset = paths.get(path);
  if (!asset) {
    response.writeHead(404).end();
    return;
  }
  const [file, contentType] = asset;
  try {
    const contents = await readFile(new URL(file, root));
    response.writeHead(200, { "Content-Type": contentType }).end(contents);
  } catch (error) {
    if (error.code === "ENOENT") response.writeHead(404).end();
    else response.writeHead(500).end();
  }
});

server.listen(port, host, () => {
  console.log(`Flesh and Blood simulator http://${host}:${server.address().port}/`);
});
