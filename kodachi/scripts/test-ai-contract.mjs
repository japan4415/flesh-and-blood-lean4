import assert from "node:assert/strict";
import test from "node:test";
import { handleAdvice, readAdvice } from "../../contracts/ai-v1.ts";

const query = { game: "game1", position: "p7", engine: "a".repeat(64), seat: 1, actions: [0, 1] };
const secret = "https://storage.invalid/weights.pt";
const zone = { count: 1, items: [{ oid: 9, face_down: false, card_id: "HIDDEN" }] };
const snapshot = {
  ...query, subject: "owner", operation: "infer",
  step: {
    active_actor: 1, turn: 2, phase: "action_phase", oracle: secret, events: [secret],
    view: {
      self_life: 10, opp_life: 18, deck_top: "HIDDEN",
      zones: {
        self_deck: zone, opp_deck: zone, opp_hand: zone, opp_arsenal: zone,
        self_hand: { count: 1, items: [{ oid: 1, card_id: "WTR_054_R", face_down: false, extra: secret }] },
        opp_banished: { count: 1, items: [{ oid: 2, face_down: true, card_id: "HIDDEN" }] },
      },
    },
    legal_actions: ["pass", "play_card"].map((kind, idx) =>
      ({ kind, idx, obj1: idx || null, num_param: null, private: secret })),
  },
};
const result = {
  game: query.game, position: query.position, engine: query.engine, model: "test-v1", perspective: 1,
  candidates: [{ action: 1, value: 0.3, url: secret }], weights: secret,
};

function service(changes = {}) {
  return {
    model: result.model,
    authenticate: async token => token === "valid" ? "owner" : null,
    consume: async () => true,
    lookup: async () => snapshot,
    predict: async () => result,
    ...changes,
  };
}

async function call({ path = "infer", method = "POST", token = "valid", body = query,
  api = service(), timeout, status = 200, error } = {}) {
  const headers = { "Content-Type": "application/json" };
  if (token) headers.Authorization = "Bearer " + token;
  const req = new Request("https://test.invalid/api/ai/v1/" + path, {
    method, headers, body: method === "POST" ? JSON.stringify(body) : undefined,
  });
  const response = await handleAdvice(req, api, timeout);
  assert.equal(response.status, status);
  assert.equal(response.headers.get("Cache-Control"), "no-store");
  const text = await response.text();
  assert.doesNotMatch(text, /weights|https:|private|HIDDEN|oracle|\.pt/);
  const data = JSON.parse(text);
  if (error) assert.deepEqual(data, { error });
  return data;
}

test("only player-visible features enter prediction, only advice leaves", async () => {
  let input;
  const advice = await call({ api: service({ predict: async x => { input = x; return result; } }) });
  assert.doesNotMatch(JSON.stringify(input), /HIDDEN|oracle|events|private|https:|deck_top/);
  assert.equal(input.game, query.game);
  assert.deepEqual(input.view.zones.opp_hand, { count: 1 });
  assert.equal(input.view.zones.self_hand.items[0].card_id, "WTR_054_R");
  assert.deepEqual(input.legal_actions.map(a => a.idx), query.actions);
  assert.deepEqual(advice, {
    game: query.game, position: query.position, perspective: 1, engine: query.engine,
    model: "test-v1", candidates: [{ action: 1, value: 0.3 }],
  });
  assert.deepEqual(readAdvice(query, advice), advice);
  for (const changes of [{ position: "p8" }, { seat: 0 }, { actions: [0] }, { game: "other" }])
    assert.throws(() => readAdvice({ ...query, ...changes }, advice));
});

test("analysis is bound to the recorded move and separate permission", async () => {
  const path = "analyze";
  const body = { ...query, played: 0 };
  await call({ path, body, status: 403, error: "forbidden" });
  const api = service({ lookup: async () => ({ ...snapshot, operation: path, played: 0 }) });
  await call({ path, api, body });
  await call({ path, api, body: { ...body, played: 1 }, status: 422, error: "invalid_action" });
});

test("allowlist excludes training, model changes and extra payloads", async () => {
  for (const path of ["model", "model/update", "checkpoint/raw", "train", "infer?admin=1"]) {
    for (const method of ["GET", "POST", "PUT", "DELETE"])
      await call({ path, method, status: 404, error: "not_found" });
  }
  for (const method of ["GET", "PATCH", "DELETE", "OPTIONS"])
    await call({ method, status: 405, error: "method_not_allowed" });
  for (const changes of [{ oracle: secret }, { model: "override" }, { actions: [1, 1] },
    { actions: Array.from({ length: 257 }, (_, i) => i) }, { seat: true }, { played: 1 }])
    await call({ body: { ...query, ...changes }, status: 400, error: "invalid_request" });
  await call({ body: "x".repeat(8192), status: 413, error: "too_large" });
});

test("credentials, seat, game, owner and per-subject limit are mandatory", async () => {
  for (const token of ["", "invalid"]) await call({ token, status: 401, error: "unauthorized" });
  for (const changes of [{ subject: "other" }, { seat: 0 }, { game: "other" },
    { step: { ...snapshot.step, active_actor: 0 } }])
    await call({ api: service({ lookup: async () => ({ ...snapshot, ...changes }) }),
      status: 403, error: "forbidden" });
  let count = 0;
  const api = service({ consume: async (user, limit, seconds) => {
    assert.deepEqual([user, limit, seconds], ["owner", 30, 60]);
    return ++count <= limit;
  } });
  for (let i = 0; i < 30; i++) await call({ api });
  await call({ api, path: "analyze", body: { ...query, played: 0 }, status: 429, error: "rate_limited" });
});

test("mismatched, stale or illegal decisions fail closed", async () => {
  for (const [changes, status, error] of [
    [{ engine: "b".repeat(64) }, 409, "engine_mismatch"],
    [{ position: "old" }, 409, "stale_position"],
    [{ actions: [1, 0] }, 422, "invalid_action"],
  ]) await call({ body: { ...query, ...changes }, status, error });
  let reads = 0;
  await call({ api: service({ lookup: async () => ++reads === 1 ? snapshot : { ...snapshot, position: "p8" } }),
    status: 409, error: "stale_position" });
  for (const [changes, error] of [[{ game: "other" }, "stale_position"],
    [{ position: "p6" }, "stale_position"],
    [{ engine: "b".repeat(64) }, "engine_mismatch"]])
    await call({ api: service({ predict: async () => ({ ...result, ...changes }) }), status: 409, error });
  let revokedReads = 0;
  await call({ api: service({ lookup: async () => ++revokedReads === 1 ? snapshot : null }),
    status: 403, error: "forbidden" });
  for (const changes of [{ perspective: 0 }, { model: secret }, { candidates: [] },
    { candidates: [{ action: 2, value: 0 }] }, { candidates: [{ action: 1, value: NaN }] },
    { candidates: [result.candidates[0], result.candidates[0]] }])
    await call({ api: service({ predict: async () => ({ ...result, ...changes }) }),
      status: 502, error: "invalid_prediction" });
});

test("timeouts abort inference and upstream failures are redacted", async () => {
  let signal;
  await call({ api: service({ predict: (_, s) => { signal = s; return new Promise(() => {}); } }),
    timeout: 20, status: 504, error: "timeout" });
  assert.ok(signal.aborted);
  await call({ api: service({ predict: async () => { throw new Error(secret); } }),
    status: 503, error: "unavailable" });
});
