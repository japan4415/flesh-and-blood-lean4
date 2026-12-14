import assert from "node:assert/strict";
import test from "node:test";
import { practice } from "../cloudflare/src/practice.ts";
import { comparisons, filterGames, replayNotice, reviewTimeline } from "../web/replay.js";

const origin = "https://test.invalid";
const game = crypto.randomUUID();

function request(command, cookie = "", overrides = {}) {
  const body = JSON.stringify(command);
  return new Request(origin + "/api/practice", {
    method: "POST", body,
    headers: {
      Origin: origin, "Content-Type": "application/json", "Content-Length": String(body.length),
      Cookie: cookie, "X-Practice-Session": "untrusted", ...overrides,
    },
  });
}

test("practice binds the game to the private cookie and forwards only valid commands", async () => {
  const calls = [];
  const env = {
    PRACTICE_LIMIT: { limit: async () => ({ success: true }) },
    PRACTICE: { fetch: async (_, init) => { calls.push(init); return Response.json({ game }); } },
  };
  const start = { op: "start", game };
  const handshake = await practice(request({ op: "session" }), env);
  const header = handshake.headers.get("Set-Cookie");
  assert.match(header, /Secure; HttpOnly; SameSite=Strict; Path=\//);
  const cookie = header.split(";")[0];
  assert.equal((await practice(request(start), env)).status, 401);
  assert.equal((await practice(request(start, cookie, { Origin: "https://other.invalid" }), env)).status, 403);
  assert.equal((await practice(request(start, cookie), {})).status, 503);
  for (const change of [{ op: "train" }, { model: "other" }, { op: "move", revision: 0, action: -1 }]) {
    assert.equal((await practice(request({ ...start, ...change }, cookie), env)).status, 400);
  }
  assert.equal(calls.length, 0);
  assert.equal((await practice(request(start, cookie), env)).status, 200);
  assert.equal(calls[0].headers["X-Practice-Session"], cookie.split("=")[1]);
  assert.deepEqual(JSON.parse(calls[0].body), start);
  env.PRACTICE_LIMIT.limit = async () => ({ success: false });
  assert.equal((await practice(request(start, cookie), env)).status, 429);
  assert.equal(calls.length, 1);
});

test("history cannot select an owner, storage path or training permission", async () => {
  const env = {
    PRACTICE_LIMIT: { limit: async () => ({ success: true }) },
    PRACTICE: { fetch: async () => Response.json({}) },
  };
  const cookie = "__Host-kodachi_practice=" + crypto.randomUUID();
  for (const body of [{ op: "list" }, { op: "list", game }, { op: "replay", game }]) {
    assert.equal((await practice(request(body), env)).status, 401);
    assert.equal((await practice(request(body, cookie), env)).status, 200);
    for (const extra of [{ sid: crypto.randomUUID() }, { game: "../other" }, { training: true }]) {
      assert.equal((await practice(request({ ...body, ...extra }, cookie), env)).status, 400);
    }
  }
});

test("server matches require opt-in and reject client authority over seats or randomness", async () => {
  const env = {
    PRACTICE_LIMIT: { limit: async () => ({ success: true }) },
    PRACTICE: { fetch: async url => {
      assert.equal(new URL(url).pathname, "/match");
      return Response.json({});
    } },
  };
  const cookie = "__Host-kodachi_practice=" + crypto.randomUUID();
  const send = body => practice(request({ game, ...body }, cookie), env, true);
  assert.equal((await send({ op: "create" })).status, 404);
  env.MATCH_LIMIT = env.PRACTICE_LIMIT;
  for (const body of [{ op: "create" }, { op: "join", invite: crypto.randomUUID() },
    { op: "move", action: 0, revision: 0 }, { op: "state" }]) {
    assert.equal((await send(body)).status, 200);
    for (const extra of [{ seat: 1 }, { seed: 42 }, { record: "{}" }]) {
      assert.equal((await send({ ...body, ...extra })).status, 400);
    }
  }
  assert.equal((await send({ op: "join" })).status, 400);
  assert.equal((await send({ op: "replay" })).status, 400);
});

test("replay highlights only adjacent measured decisions and never bridges missing reviews", () => {
  const frames = [0, -.5, null, 1, .75, .75, -1, -.875, 3, NaN]
    .map(value => ({ review: value === null ? null : { value } }));
  const timeline = reviewTimeline({ frames, compatible: true });
  assert.deepEqual(timeline.values, [0, -.5, null, 1, .75, .75, -1, -.875, null, null]);
  assert.deepEqual(timeline.changes, [
    { i: 6, delta: -1.75 }, { i: 1, delta: -.5 }, { i: 4, delta: -.25 },
  ]);
  const hidden = reviewTimeline({ frames, compatible: false });
  assert.ok(hidden.values.every(v => v === null));
  assert.deepEqual(hidden.changes, []);
  assert.deepEqual(reviewTimeline({ frames: [], compatible: true }), { values: [], changes: [] });
});

test("compare the played action with distinct alternatives without changing stored action order", () => {
  const policy = Object.freeze([0, .1, .2, .4, .3]);
  const frame = { action: 0, review: { policy }, board: { actions: Array(5) } };
  assert.deepEqual(comparisons(frame).map(({ j }) => j), [0, 3, 4, 2]);
  assert.equal(comparisons(frame)[0].p, 0);
  assert.deepEqual(comparisons({ ...frame, action: 3 }).map(({ j }) => j), [3, 4, 2, 1]);
  for (const review of [null, { policy: [1] }, { policy: [0, 0, NaN, 1, 0] }]) {
    assert.deepEqual(comparisons({ ...frame, review }), []);
  }
});

test("only practice start may opt into policy sampling", async () => {
  const cookie = "__Host-kodachi_practice=" + crypto.randomUUID();
  const env = {
    PRACTICE_LIMIT: { limit: async () => ({ success: true }) },
    PRACTICE: { fetch: async (_, init) => Response.json(JSON.parse(init.body)) },
  };
  const start = { op: "start", game, opponent: "sample" };
  assert.deepEqual(await (await practice(request(start, cookie), env)).json(), start);
  for (const change of [{ opponent: "unknown" }, { op: "state" }, { op: "list" },
    { op: "move", revision: 1, action: 0 }, { model: "test" }]) {
    assert.equal((await practice(request({ ...start, ...change }, cookie), env)).status, 400);
  }
});

test("history combines local date, either hero, outcome and turn bounds without reordering the cursor", () => {
  const catalog = { BDD_001: { name: "Bravo, Flattering Showman" } };
  const items = [
    { uploaded: new Date(2026, 0, 2, 23, 59), hero: "BDD_001", outcome: "loss", turns: 15 },
    { uploaded: new Date(2026, 0, 3, 0, 0), opponent: "BDD_001", outcome: "win", turns: 12 },
    { uploaded: new Date(2026, 0, 1, 12) },
  ];
  const [loss, win, legacy] = items;
  const filter = options => filterGames(items, { hero: "", ...options }, catalog);
  assert.deepEqual(filter({}), [win, loss, legacy]);
  assert.deepEqual(filter({ hero: " BRAVO ", from: "2026-01-03", until: "2026-01-03" }), [win]);
  assert.deepEqual(filter({ hero: "bdd_001", outcome: "loss", minTurns: "15", maxTurns: "15" }), [loss]);
  assert.deepEqual(filter({ outcome: "unknown" }), [legacy]);
  assert.deepEqual(filter({ maxTurns: "11" }), []);
  assert.deepEqual(filter({ minTurns: "0" }), [win, loss]);
  assert.deepEqual(items, [loss, win, legacy]);
});

test("practice branches accept only a frame and action in an authenticated replay", async () => {
  const cookie = "__Host-kodachi_practice=" + crypto.randomUUID();
  const env = {
    PRACTICE_LIMIT: { limit: async () => ({ success: true }) },
    PRACTICE: { fetch: async (_, init) => Response.json(JSON.parse(init.body)) },
  };
  const branch = { op: "branch", game, frame: 0, action: 1 };
  assert.equal((await practice(request(branch), env)).status, 401);
  assert.deepEqual(await (await practice(request(branch, cookie), env)).json(), branch);
  for (const change of [{ frame: -1 }, { action: true }, { action: 1.1 }, { seed: 12 }, { record: "x" },
    { sid: crypto.randomUUID() }, { revision: 0 }, { choices: [] }]) {
    assert.equal((await practice(request({ ...branch, ...change }, cookie), env)).status, 400);
  }
});

test("replay notices explain verified mismatches without echoing unknown reasons", () => {
  const notice = mismatch => replayNotice({ compatible: false, mismatch });
  assert.match(notice("model"), /モデルの版/);
  assert.match(notice("engine"), /エンジンの版/);
  assert.match(notice("model-engine"), /両方/);
  assert.match(notice("release"), /配信内容/);
  assert.match(notice("unavailable"), /配信設定/);
  assert.match(notice(), /互換性/);
  assert.equal(notice("private"), notice());
  assert.equal(replayNotice({ compatible: true }), "");
  for (const compatible of [undefined, "false", 1]) {
    assert.equal(replayNotice({ compatible }), notice());
    assert.deepEqual(reviewTimeline({ frames: [{ review: { value: .3 } }], compatible }).values, [null]);
  }
});

test("only start accepts an ordered Silver Age pool, never a model selector", async () => {
  const cookie = "__Host-kodachi_practice=" + crypto.randomUUID();
  const env = {
    PRACTICE_LIMIT: { limit: async () => ({ success: true }) },
    PRACTICE: { fetch: async (_, init) => Response.json(JSON.parse(init.body)) },
  };
  const pool = "WTR_114" + " WTR_176_R".repeat(55);
  const start = { op: "start", game, pool, opponent: "sample" };
  assert.deepEqual(await (await practice(request(start, cookie), env)).json(), start);
  for (const change of [{ op: "state" }, { model: "xyz" }, { pool: pool + " WTR_115" },
    { pool: "WTR_114" }, { pool: "../secret" }, { pool: [pool] }]) {
    assert.equal((await practice(request({ ...start, ...change }, cookie), env)).status, 400);
  }
});
