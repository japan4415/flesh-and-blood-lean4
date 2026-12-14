import assert from "node:assert/strict";
import { mock, test } from "node:test";
import { Miniflare, convertV4MiniflareOptions } from "miniflare";
import { practice as gateway } from "../../../kodachi/cloudflare/src/practice.ts";
import { match } from "../src/match.ts";

mock.module("@cloudflare/containers", { exports: { Container: class {} } });
const { practice } = await import("../src/index.ts");

// Exercise both sides of the service binding. Only the engine is simulated.
test("private game, review and match responses respect the browser session", { timeout: 30000 }, async t => {
  const mf = new Miniflare(convertV4MiniflareOptions({
    modules: true, script: "export default {}", r2Buckets: ["STORAGE_BUCKET"],
  }));
  t.after(() => mf.dispose());
  const game = crypto.randomUUID();
  const board = { result: "ongoing", actions: [{ idx: 0 }, { idx: 1 }] };
  const review = { value: .5, policy: [.75, .25] };
  const frames = [{ board, action: 0, review }];
  const final = { result: "draw" };
  const active = new Set();
  let branches = 0;
  const env = {
    STORAGE_BUCKET: await mf.getR2Bucket("STORAGE_BUCKET"),
    FAB_SERVING_DECK: "original",
    FAB_MODEL_RELEASE: JSON.stringify({
      schema_version: "fab-inference-v1", version: "test", engine: "a".repeat(40), sha256: "b".repeat(64),
    }),
    FAB_AI_SESSION: { idFromName: String, get: name => ({
      async fetch(req) {
        const { op } = await req.json();
        const record = "private-record";
        if (new URL(req.url).pathname === "/internal/match")
          return Response.json({ record, revision: 0, actor: 0, board, result: "ongoing", winner: null });
        if (op === "start") {
          active.add(name);
          return Response.json({ game, revision: 0, board });
        }
        if (op === "branch") {
          branches++;
          return Response.json({ board, record, frames });
        }
        if (!active.has(name)) return Response.json({ record }, { status: 404 });
        return Response.json({ game, revision: 1, board: final, record, frames });
      },
    }) },
  };
  const limit = { limit: async () => ({ success: true }) };
  const bindings = {
    PRACTICE_LIMIT: limit, MATCH_LIMIT: limit,
    PRACTICE: { fetch: (url, init) => (url.endsWith("/match") ? match : practice)(new Request(url, init), env) },
  };
  const origin = "https://test.invalid";
  async function send(cookie, command, status = 200, pvp = false) {
    const body = JSON.stringify(command);
    const res = await gateway(new Request(origin + (pvp ? "/api/match" : "/api/practice"), {
      method: "POST", body, headers: {
        Origin: origin, Cookie: cookie, "Content-Type": "application/json", "Content-Length": String(body.length),
      },
    }), bindings, pvp);
    assert.equal(res.status, status);
    assert.equal(res.headers.get("Cache-Control"), "no-store");
    if (command.op === "session") return res.headers.get("Set-Cookie").split(";")[0];
    const result = await res.json();
    if (status !== 200) assert.deepEqual(result, { error: "request_failed" });
    return result;
  }
  const owner = await send("", { op: "session" });
  const guest = await send("", { op: "session" });
  const other = await send("", { op: "session" });
  const replay = { op: "replay", game };
  const branch = { op: "branch", game, frame: 0, action: 1 };
  const state = { op: "state", game };
  const move = { op: "move", game, revision: 0, action: 0 };
  for (const command of [state, move, { op: "list" }, replay, branch]) await send("", command, 401);
  assert.deepEqual((await send(owner, { op: "start", game })).board, board);
  for (const command of [state, move]) await send(other, command, 404);
  assert.deepEqual(await send(owner, move), { game, revision: 1, board: final, saved: true });
  assert.deepEqual((await send(other, { op: "list" })).games, []);
  assert.equal((await send(owner, { op: "list" })).games.length, 1);
  await send(other, replay, 404);
  await send(other, branch, 404);
  assert.deepEqual(await send(owner, replay), { model: "test", compatible: true, final, frames });
  assert.deepEqual(await send(owner, branch), { board });
  assert.equal(branches, 1);

  const { invite } = await send(owner, { op: "create", game }, 200, true);
  await send(guest, { op: "join", game, invite }, 200, true);
  assert.deepEqual((await send(owner, state, 200, true)).board, board);
  assert.equal((await send(guest, state, 200, true)).board, null);
  await send(guest, replay, 404);
  for (const command of [state, move]) {
    await send("", command, 401, true);
    await send(other, command, 403, true);
  }
  for (const command of [replay, branch, { op: "spectate", game }])
    await send(guest, command, 400, true);
  await send(other, { op: "spectate", game }, 400);
});
