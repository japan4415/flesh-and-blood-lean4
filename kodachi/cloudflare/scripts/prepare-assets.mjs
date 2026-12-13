import { copyFile, mkdir, readFile, rm, writeFile } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";

const scriptDir = path.dirname(fileURLToPath(import.meta.url));
const cfRoot = path.resolve(scriptDir, "..");
const kodachiRoot = path.resolve(cfRoot, "..");
const repoRoot = path.resolve(kodachiRoot, "..");
const publicDir = path.join(cfRoot, "public");

const staticWebFiles = [
	"packs.html",
	"home.css",
	"arena.svg",
	"app.js",
	"wasm.js",
	"cards.js",
	"styles.css",
	"draft.js",
	"draft-play.js",
	"duel.js",
	"duel-language.js",
	"choice-text.js",
	"page-text.js",
	"page-language.js",
	"duel-details.js",
	"duel-controls.js",
	"swiss.js",
	"draft.css",
	"constructed.js",
	"rematch.mjs",
	"constructed-entry.js",
	"practice.js",
	"replay.js",
	"actor.js",
	"match.js",
	"constructed.css",
	"fabrary.mjs",
	"deck-library.mjs",
];

await rm(publicDir, { recursive: true, force: true });
await mkdir(path.join(publicDir, "silver-age"), { recursive: true });
await mkdir(path.join(publicDir, "classic-constructed"), { recursive: true });

for (const file of staticWebFiles) {
	await copyFile(path.join(kodachiRoot, "web", file), path.join(publicDir, file));
}

// Generate /cards.json (same structure as scripts/serve-wasm.mjs)
const [wtrSource, cardImages] = await Promise.all([
	readFile(path.join(repoRoot, "data/normalized/wtr_cards.json"), "utf8").then(JSON.parse),
	readFile(path.join(kodachiRoot, "web/card-images.json"), "utf8").then(JSON.parse),
]);
const cards = Object.fromEntries(
	wtrSource.cards.map((card) => [
		card.card_id,
		{
			name: card.name,
			number: card.primary_print_id,
			image: cardImages[card.primary_print_id],
		},
	]),
);
await writeFile(path.join(publicDir, "cards.json"), JSON.stringify(cards));

await copyFile(
	path.join(repoRoot, "data/normalized/silver-age-cards.json"),
	path.join(publicDir, "silver-age/cards.json"),
);
await copyFile(
	path.join(repoRoot, "data/normalized/classic-constructed-cards.json"),
	path.join(publicDir, "classic-constructed/cards.json"),
);

// Render constructed pages with WebSocket signaling enabled
const constructedTemplate = await readFile(path.join(kodachiRoot, "web/constructed.html"), "utf8");
const practiceTag = process.env.KODACHI_AI_WORKER ? '<meta name="fab-practice" content="enabled">' : "";
// The static local server supports draft but has no practice binding.
let home = await readFile(path.join(kodachiRoot, "web/index.html"), "utf8");
home = home.replace("<!-- draft availability -->", "<small>準備中</small>");
if (practiceTag) {
	home = home
		.replace('data-entry="practice" aria-disabled="true"', 'data-entry="practice" href="/silver-age?practice"')
		.replace('data-entry="history" aria-disabled="true"', 'data-entry="history" href="/silver-age?practice&amp;history"')
		.replaceAll("<small>利用不可</small>", "");
}
await writeFile(path.join(publicDir, "index.html"), home);
const matchTag = practiceTag && process.env.KODACHI_MATCHES === "1" ? '<meta name="fab-matches" content="enabled">' : "";
const wsMetaTag = practiceTag + matchTag + '    <meta name="fab-signaling" content="ws">\n';
const renderConstructed = (formatTitle) =>
	constructedTemplate
		.replace("</head>", `${wsMetaTag}  </head>`)
		.replaceAll("{{format}}", formatTitle);

await writeFile(path.join(publicDir, "silver-age.html"), renderConstructed("Silver Age"));
await writeFile(
	path.join(publicDir, "classic-constructed.html"),
	renderConstructed("Classic Constructed"),
);

// Static Asset custom headers for crossOriginIsolated (SharedArrayBuffer / Emscripten pthreads)
const headersFile = `/*
  Cross-Origin-Opener-Policy: same-origin
  Cross-Origin-Embedder-Policy: credentialless
`;
await writeFile(path.join(publicDir, "_headers"), headersFile);

console.log(`Prepared Cloudflare static assets in ${publicDir}`);
