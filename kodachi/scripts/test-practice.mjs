import assert from "node:assert/strict";
import test from "node:test";
import { practice } from "../cloudflare/src/practice.ts";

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
