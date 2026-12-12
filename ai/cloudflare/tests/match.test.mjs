import assert from "node:assert/strict";
import test from "node:test";
import { Miniflare, convertV4MiniflareOptions } from "miniflare";
import { match } from "../src/match.ts";

test("exclusive seats and conditional commits survive races, disconnects and retries", { timeout: 30000 }, async t => {
  const mf = new Miniflare(convertV4MiniflareOptions({
    modules: true, script: "export default {}", r2Buckets: ["STORAGE_BUCKET"],
  }));
  t.after(() => mf.dispose());
  const bucket = await mf.getR2Bucket("STORAGE_BUCKET");
  let calls = 0;
  const { promise: bothRead, resolve: release } = Promise.withResolvers();
  const game = crypto.randomUUID();
  const host = crypto.randomUUID(), guest = crypto.randomUUID(), other = crypto.randomUUID();
  const env = {
    STORAGE_BUCKET: bucket,
    FAB_AI_SESSION: { idFromName: String, get: () => ({
      async fetch(req) {
        calls++;
        assert.equal(req.headers.get("X-Match-Game"), game);
        const input = await req.json();
        // Make both competing writes use the very same R2 ETag.
        if (input.revision === 0) {
          if (calls === 3) release();
          await bothRead;
        }
        assert.equal(input.game, game);
        const revision = input.record ? input.revision + 1 : 0;
        if (revision) assert.equal(input.record, "private-" + (revision - 1));
        const done = revision === 2;
        return Response.json({
          record: "private-" + revision, revision, actor: done ? null : revision,
          board: done ? null : { hand: revision }, result: done ? "won" : "ongoing", winner: done ? 1 : null,
        });
      },
    }) },
  };
  const send = (sid, op, data = {}) => match(new Request("https://practice.internal/match", {
    method: "POST", headers: { "X-Practice-Session": sid }, body: JSON.stringify({ op, game, ...data }),
  }), env);
  const { invite } = await (await send(host, "create")).json();
  assert.equal((await send(host, "create")).status, 409);
  assert.equal((await send(host, "join", { invite })).status, 403);
  assert.equal((await send(other, "join", { invite: crypto.randomUUID() })).status, 403);
  assert.equal(calls, 0);
  const joined = await send(guest, "join", { invite });
  assert.deepEqual(await joined.json(), { game, seat: 1, board: null, revision: 0, result: "ongoing", winner: null });
  assert.equal((await send(other, "join", { invite })).status, 403);
  assert.equal((await send(other, "state")).status, 403);
  const stored = await (await bucket.get("matches/v1/" + game + ".json")).text();
  assert.ok(!stored.includes(invite) && !stored.includes(host) && !stored.includes(guest));
  const move = (sid, revision) => send(sid, "move", { revision, action: 0 });
  assert.equal((await move(guest, 0)).status, 409);
  assert.equal((await move(host, 1)).status, 409);
  assert.equal(calls, 1);
  const race = await Promise.all([move(host, 0), move(host, 0)]);
  assert.deepEqual(race.map(r => r.status).sort(), [200, 409]);
  assert.equal(calls, 3);
  assert.equal((await move(host, 0)).status, 409);
  assert.equal((await (await send(host, "state")).json()).board, null);
  assert.deepEqual((await (await send(guest, "state")).json()).board, { hand: 1 });
  assert.equal((await (await move(guest, 1)).json()).winner, 1);
  assert.equal((await move(guest, 2)).status, 409);
  delete env.FAB_AI_SESSION;
  assert.deepEqual(await (await send(host, "state")).json(), {
    game, seat: 0, revision: 2, result: "won", winner: 1, board: null,
  });
});
