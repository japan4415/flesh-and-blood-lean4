import assert from "node:assert/strict";
import { mock, test } from "node:test";

class FakeContainer {
	constructor(ctx, env) { this.ctx = ctx; this.env = env; }
	async fetch() { return Response.json({ ok: true }); }
}
mock.module("@cloudflare/containers", { exports: { Container: FakeContainer } });
const { default: worker, practice, FabAiSession } = await import("../src/index.ts");

const release = {
	schema_version: "fab-inference-v1",
	version: "test-1",
	engine: "a".repeat(40),
	sha256: "b".repeat(64),
};
const manifest = JSON.stringify(release);

test("only known routes and methods reach the container", async () => {
	for (const headers of [{}, { Cookie: "fab_ai_sid=" + crypto.randomUUID() }]) {
		for (const path of [
			"checkpoint/raw/test.pt", "checkpoint/import", "kifu/train", "kifu/raw/id",
			"kifu/import", "unknown", "config/extra", "card-image/a%2Fb",
		]) {
			for (const method of ["GET", "POST", "PUT", "DELETE"]) {
				const req = new Request("https://example.org/api/" + path, { method, headers });
				assert.equal((await worker.fetch(req, {}, {})).status, 404);
			}
		}
	}
});

test("public state strips inbound credentials and internal errors", async () => {
	const stub = {
		async fetch(req) {
			assert.equal(req.url, "http://container/api/state?frame=1");
			assert.equal(req.headers.get("Authorization"), null);
			return new Response("private.pt", { status: 500 });
		},
	};
	const env = { FAB_SERVING_DECK: "demo", FAB_MODEL_RELEASE: manifest, FAB_AI_SESSION: { idFromName: String, get: () => stub } };
	const req = new Request("https://example.org/api/state?frame=1&admin=true", {
		headers: { Authorization: "private" },
	});
	const res = await worker.fetch(req, env, {});
	assert.equal(res.status, 500);
	assert.doesNotMatch(await res.text(), /private/);
});

test("kifu listings are isolated by session", async () => {
	const prefixes = new Set();
	const env = {
		STORAGE_BUCKET: { list: async ({ prefix }) => {
			prefixes.add(prefix);
			return { objects: [] };
		} },
	};
	for (let i = 0; i < 2; i++) {
		const req = new Request("https://example.org/api/kifus");
		const res = await worker.fetch(req, env, {});
		assert.equal(res.status, 200);
		assert.match(res.headers.get("Set-Cookie"), /HttpOnly; Secure/);
	}
	assert.equal(prefixes.size, 2);
});

test("old cookies select the approved model without losing saved records", async () => {
	const sid = crypto.randomUUID();
	const names = [];
	const prefixes = [];
	const env = {
		FAB_SERVING_DECK: "demo", FAB_MODEL_RELEASE: manifest,
		FAB_AI_SESSION: {
			idFromName: String,
			get(name) {
				names.push(name);
				return { fetch: async () => Response.json({ ok: true }) };
			},
		},
		STORAGE_BUCKET: { async list({ prefix }) {
			prefixes.push(prefix);
			return { objects: [] };
		} },
	};
	async function visit(path, cookie = sid) {
		const req = new Request("https://example.org/api/" + path, {
			headers: { Cookie: "fab_ai_sid=" + cookie, "X-Fab-Session": "ignored" },
		});
		const res = await worker.fetch(req, env, {});
		assert.equal(res.status, 200);
		assert.equal(res.headers.has("Set-Cookie"), false);
		assert.ok(!(await res.text()).includes(release.sha256));
	}
	await visit("config");
	await visit("kifus");
	env.FAB_MODEL_RELEASE = JSON.stringify(release, null, 2);
	await visit("state");
	assert.match(names[0], /^[a-f0-9]{64}$/);
	assert.ok(!names[0].includes(sid));
	assert.ok(!names[0].includes(release.sha256));
	assert.equal(names[0], names[1]);
	env.FAB_MODEL_RELEASE = JSON.stringify({ ...release, sha256: "c".repeat(64) });
	await visit("state");
	await visit("kifus");
	assert.notEqual(names[0], names[2]);
	await visit("state", crypto.randomUUID());
	assert.notEqual(names[2], names[3]);
	const originalDeck = env.FAB_SERVING_DECK;
	env.FAB_SERVING_DECK = "changed";
	await visit("state");
	assert.notEqual(names[2], names[4]);
	env.FAB_SERVING_DECK = originalDeck;
	env.FAB_MODEL_RELEASE = manifest;
	await visit("state");
	assert.equal(names[5], names[0]);
	assert.equal(names.length, 6);
	assert.deepEqual(prefixes, Array(2).fill(`sessions/${sid}/kifus/`));
});

test("invalid release never falls back to a legacy container", async () => {
	for (const value of [
		undefined, "{", "null", "{}",
		JSON.stringify({ ...release, sha256: "invalid" }),
		JSON.stringify({ ...release, extra: true }),
		JSON.stringify({ ...release, version: "bad/version" }),
		JSON.stringify({ ...release, engine: "bad-engine" }),
		JSON.stringify({ ...release, schema_version: "unknown" }),
	]) {
		const req = new Request("https://example.org/api/state");
		const res = await worker.fetch(req, { FAB_SERVING_DECK: "demo", FAB_MODEL_RELEASE: value }, {});
		assert.equal(res.status, 503);
		assert.deepEqual(await res.json(), { error: "Model unavailable" });
	}
});

test("no live session without a configured deck", async () => {
	const req = new Request("https://example.org/api/state");
	const res = await worker.fetch(req, { FAB_MODEL_RELEASE: manifest }, {});
	assert.equal(res.status, 503);
});

test("loading a replay preserves a full UInt64 seed and checks its id", async () => {
	let raw = '{"kifu_id":"game","seed":18446744073709551615}';
	const calls = [];
	const env = {
		FAB_MODEL_RELEASE: manifest, FAB_SERVING_DECK: "demo",
		STORAGE_BUCKET: { get: async () => new Response(raw) },
		FAB_AI_SESSION: { idFromName: String, get: () => ({
			async fetch(req) {
				calls.push(await req.text());
				return Response.json({});
			},
		}) },
	};
	const load = () => worker.fetch(new Request("https://example.org/api/kifu/load", {
		method: "POST", body: '{"kifu_id":"game"}',
	}), env, {});
	assert.equal((await load()).status, 200);
	assert.deepEqual(calls, [`{"record":${raw}}`, '{"kifu_id":"game"}']);
	raw = '{"kifu_id":"other"}';
	assert.equal((await load()).status, 400);
	assert.equal(calls.length, 2);
});

test("practice uses an isolated session and saves the private record before reporting success", async () => {
	const game = crypto.randomUUID();
	const sid = crypto.randomUUID();
	const record = JSON.stringify({ kifu_id: game, seed: 7 });
	const writes = [];
	const env = {
		FAB_MODEL_RELEASE: manifest, FAB_SERVING_DECK: "original",
		FAB_AI_SESSION: { idFromName: String, get: () => ({
			async fetch(req) {
				assert.equal(req.url, "http://container/internal/practice");
				assert.equal(req.headers.get("X-Practice-Resume"), "1");
				return Response.json({ game, revision: 10, record, board: { result: "won" } });
			},
		}) },
		STORAGE_BUCKET: { async put(...args) { writes.push(args); return {}; } },
	};
	const request = () => new Request("https://practice.internal/", {
		method: "POST", headers: { "X-Practice-Session": sid }, body: JSON.stringify({ game, op: "state" }),
	});
	const res = await practice(request(), env);
	assert.deepEqual(await res.json(), { game, revision: 10, saved: true, board: { result: "won" } });
	assert.equal(writes[0][0], "practice/" + sid + "/" + game + ".json");
	assert.equal(writes[0][1], record);
	assert.equal(writes[0][2].onlyIf.etagDoesNotMatch, "*");
	env.STORAGE_BUCKET.put = async () => null;
	env.STORAGE_BUCKET.get = async () => new Response(writes[0][1]);
	assert.equal((await practice(request(), env)).status, 200);
	env.STORAGE_BUCKET.get = async () => new Response("different record");
	assert.equal((await practice(request(), env)).status, 503);
	env.STORAGE_BUCKET.put = async () => { throw new Error("private"); };
	assert.equal((await practice(request(), env)).status, 503);
	assert.equal((await worker.fetch(new Request("https://example.org/api/practice", { method: "POST" }), {}, {})).status, 404);
});

test("only the owner can replay without inference, version drift hides analysis", async () => {
	const game = crypto.randomUUID();
	const owner = crypto.randomUUID();
	const other = crypto.randomUUID();
	const board = { result: "won", winner: 0, turn: 17, zones: {
		self_hero: { cards: [{ card: "BDD_001" }] }, opp_hero: { cards: [{ card: "BDD_001" }] },
		self_hand: { cards: [{ card: "PRIVATE" }] },
	} };
	let metadata;
	const record = JSON.stringify({ seed: 81, kifu_id: game });
	const frames = [{ board: { result: "ongoing" }, action: 0, review: { value: 0.1, policy: [1] } }];
	const objects = new Map();
	const env = {
		FAB_MODEL_RELEASE: manifest, FAB_SERVING_DECK: "original",
		FAB_AI_SESSION: { idFromName: String, get: () => ({
			fetch: async () => Response.json({ game, revision: 2, board, record, frames }),
		}) },
		STORAGE_BUCKET: {
			async put(key, body, options) { metadata = options.customMetadata; objects.set(key, body); return {}; },
			async get(key) {
				if (!objects.has(key)) return null;
				return Object.assign(new Response(objects.get(key)), { customMetadata: metadata });
			},
			async list({ prefix, startAfter, include }) {
				assert.deepEqual(include, ["customMetadata"]);
				const keys = [...objects.keys()].filter(k => k.startsWith(prefix) && (!startAfter || k > startAfter));
				return { objects: keys.map(key => ({ key, customMetadata: metadata })), truncated: false };
			},
		},
	};
	const send = (sid, body) => practice(new Request("https://practice.internal/", {
		method: "POST", headers: { "X-Practice-Session": sid }, body: JSON.stringify(body),
	}), env);
	assert.deepEqual(await (await send(owner, { game, op: "state" })).json(), {
		game, revision: 2, saved: true, board,
	});
	delete env.FAB_AI_SESSION;
	assert.deepEqual(metadata, { engine: release.engine, outcome: "win", turns: "17", hero: "BDD_001", opponent: "BDD_001" });
	metadata.private = "hidden";
	assert.deepEqual((await (await send(owner, { op: "list" })).json()).games, [
		{ game, outcome: "win", turns: 17, hero: "BDD_001", opponent: "BDD_001" },
	]);
	assert.deepEqual((await (await send(other, { op: "list" })).json()).games, []);
	const savedMetadata = metadata;
	metadata = undefined;
	assert.deepEqual((await (await send(owner, { op: "list" })).json()).games, [{ game }]);
	assert.deepEqual((await (await send(owner, { op: "list", game })).json()).games, []);
	const read = sid => send(sid, { game, op: "replay" });
	assert.equal((await read(other)).status, 404);
	assert.deepEqual(await (await read(owner)).json(), {
		model: release.version, compatible: true, final: board, frames,
	});
	env.FAB_SERVING_DECK = "different";
	const changed = await (await read(owner)).json();
	assert.equal(changed.compatible, false);
	assert.equal(changed.frames[0].review, null);
	env.FAB_SERVING_DECK = "original";
	const drift = async (changes, mismatch) => {
		env.FAB_MODEL_RELEASE = JSON.stringify({ ...release, ...changes });
		assert.deepEqual(await (await read(owner)).json(), {
			model: release.version, compatible: false, mismatch, final: board,
			frames: [{ ...frames[0], review: null }],
		});
		assert.equal((await read(other)).status, 404);
		assert.equal((await send(owner, { game, op: "branch", frame: 0, action: 1 })).status, 409);
	};
	const engine = "c".repeat(40);
	await drift({ engine }, "unknown");
	await drift({ version: "new" }, "model");
	metadata = savedMetadata;
	await drift({ engine }, "engine");
	await drift({ version: "new" }, "model");
	await drift({ engine, version: "new" }, "model-engine");
	await drift({ sha256: "c".repeat(64) }, "release");
	await drift({ engine: "invalid" }, "unavailable");
	metadata = { engine: "invalid" };
	await drift({ engine }, "unknown");
	objects.set("practice/" + owner + "/" + game + ".json", record);
	assert.equal((await read(owner)).status, 409);
});

test("match containers start offline and never receive inference secrets", async () => {
	const game = crypto.randomUUID();
	function context(name) {
		const values = new Map();
		return {
			id: { equals: other => name === other },
			storage: { kv: { get: key => values.get(key), put: (key, value) => values.set(key, value) } },
		};
	}
	const ctx = context("match/v2/" + game);
	const env = {
		FAB_AI_SESSION: { idFromName: String },
		get FAB_MODEL_READER() { throw new Error("must not access model storage"); },
	};
	const room = new FabAiSession(ctx, env);
	const req = new Request("http://container/internal/match", {
		method: "POST", headers: { "X-Match-Game": game },
	});
	const practice = new Request("http://container/internal/practice", { method: "POST" });
	assert.equal((await room.fetch(new Request(req.url))).status, 403);
	assert.equal((await room.fetch(req)).status, 200);
	assert.equal(room.enableInternet, false);
	assert.deepEqual(room.envVars, {});
	assert.deepEqual(room.entrypoint, ["python", "-m", "fab_ai.ui.match_server"]);
	assert.equal((await room.fetch(practice)).status, 403);

	const resumed = new FabAiSession(ctx, env);
	assert.equal((await resumed.fetch(practice)).status, 403);
	assert.equal((await resumed.fetch(req)).status, 200);

	const ai = new FabAiSession(context("inference"), {
		FAB_AI_SESSION: env.FAB_AI_SESSION, FAB_MODEL_READER: "reader",
		FAB_SERVING_DECK: "sample", FAB_MODEL_RELEASE: manifest,
	});
	assert.equal((await ai.fetch(req)).status, 403);
	assert.equal((await ai.fetch(practice)).status, 200);
	assert.equal(ai.enableInternet, true);
	assert.equal(ai.envVars.FAB_MODEL_READER, "reader");
	assert.equal(ai.entrypoint, undefined);
	assert.equal((await ai.fetch(req)).status, 403);
});

test("branch restores only the owner's compatible archive and never writes or returns the record", async () => {
	const game = crypto.randomUUID();
	const owner = crypto.randomUUID();
	const pool = "WTR_114" + " WTR_176_R".repeat(40);
	const choices = [{ idx: 0 }, { idx: 1 }];
	const board = { result: "ongoing", actions: choices };
	const record = '{"seed":18446744073709551615}';
	const frames = [{ board, action: 0 }];
	let stored, writes = 0, calls = 0;
	const env = {
		FAB_MODEL_RELEASE: manifest, FAB_SERVING_DECK: "original",
		FAB_AI_SESSION: { idFromName: String, get: () => ({
			fetch: async req => {
				const input = await req.json();
				if (input.op === "state") {
					return Response.json({ game, revision: 3, board: { result: "draw" }, record, frames, pool, specialized: true, matchupVersion: "special" });
				}
				calls++;
				assert.deepEqual(input, { op: "branch", game, action: 1, frame: 0, choices, played: 0, record, pool });
				return Response.json({ board, record, frames, seed: 123 });
			},
		}) },
		STORAGE_BUCKET: {
			async put(_, body) { writes++; stored = body; return {}; },
			async get(key) { return key === "practice/" + owner + "/" + game + ".json" ? new Response(stored) : null; },
		},
	};
	const send = (sid, body) => practice(new Request("https://practice.internal/", {
		method: "POST", headers: { "X-Practice-Session": sid }, body: JSON.stringify(body),
	}), env);
	const branch = { op: "branch", game, action: 1, frame: 0 };
	assert.equal((await send(owner, { game, op: "state" })).status, 200);
	const original = stored;
	const replay = await (await send(owner, { game, op: "replay" })).json();
	assert.equal(replay.model, "special");
	assert.equal(replay.pool, undefined);
	assert.equal((await send(crypto.randomUUID(), branch)).status, 404);
	for (const change of [{ frame: 1 }, { action: 0 }, { action: 2 }, { record }, { choices }]) {
		assert.equal((await send(owner, { ...branch, ...change })).status, 400);
	}
	assert.deepEqual(await (await send(owner, branch)).json(), { board });
	env.FAB_MODEL_RELEASE = JSON.stringify({ ...release, engine: "c".repeat(40) });
	assert.equal((await send(owner, branch)).status, 409);
	assert.equal(calls, 1);
	assert.equal(writes, 1);
	assert.equal(stored, original);
});

test("expired practice releases the instance and resume never cold-starts it", async () => {
	const ctx = { storage: { kv: { get: () => undefined, put() {} } }, container: { running: true } };
	const session = new FabAiSession(ctx, {});
	let destroyed = 0;
	session.destroy = async () => { destroyed++; ctx.container.running = false; };
	const resume = () => session.fetch(new Request("http://container/internal/practice", {
		method: "POST", headers: { "X-Practice-Resume": "1" },
	}));
	assert.equal((await resume()).status, 200);
	await session.onActivityExpired();
	await session.onActivityExpired();
	assert.equal(destroyed, 1);
	assert.equal((await resume()).status, 410);
	assert.equal((await session.fetch(new Request("http://container/internal/practice"))).status, 200);
});
