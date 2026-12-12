// Reference boundary for Kodachi and the private inference service. No public route is installed.
type Seat = 0 | 1;
type Operation = "infer" | "analyze";
export interface Position {
  game: string;
  position: string;
  engine: string;
  seat: Seat;
  actions: number[];
}
type Query = Position & { played?: number };
type Item = { oid: number; card_id?: string | null; face_down: boolean };
type Zone = { count: number; items?: Item[] };
type Action = { idx: number; kind: string; obj1: number | null; num_param: number | null };

// Supplied by the authenticated game/replay store, never by the request body.
export interface Snapshot {
  subject: string;
  operation: Operation;
  game: string;
  position: string;
  engine: string;
  seat: Seat;
  played?: number;
  step: {
    active_actor: Seat;
    turn: number;
    phase: string;
    view: { self_life: number; opp_life: number; zones: Record<string, Zone> };
    legal_actions: Action[];
  };
}

const visible = [
  "self_hand", "self_arsenal", "combat_chain", "stack",
  ...["self", "opp"].flatMap(side => ["hero", "weapon", "head", "chest", "arms", "legs",
    "permanent", "pitch", "graveyard", "banished"].map(zone => side + "_" + zone)),
];
const counts = ["self_deck", "opp_deck", "opp_hand", "opp_arsenal"];
const natural = (n: unknown): n is number => Number.isSafeInteger(n) && Number(n) >= 0;

function integer(n: number) {
  if (!Number.isSafeInteger(n)) throw new Error("Invalid engine field");
  return n;
}

function label(s: string) {
  if (typeof s !== "string" || !/^[a-zA-Z0-9_-]{1,64}$/.test(s)) throw new Error("Invalid label");
  return s;
}

// Copy scalar fields explicitly, including inside arrays. StepResult can also carry
// training-only oracle, events, the result, and extensions unknown to this version.
export function actorInput({ step, seat, position, engine }: Snapshot) {
  if (seat !== step.active_actor) throw new Error("Wrong actor");
  const { view } = step;
  const zones: Record<string, Zone> = {};
  for (const name of counts) zones[name] = { count: integer(view.zones[name].count) };
  for (const name of visible) {
    const zone = view.zones[name];
    if (!zone) continue;
    zones[name] = {
      count: integer(zone.count),
      items: zone.items?.map(item => ({
        oid: integer(item.oid),
        face_down: item.face_down !== false,
        card_id: item.face_down === false && item.card_id != null ? label(item.card_id) : null,
      })),
    };
  }
  return {
    position, engine, seat, turn: integer(step.turn), phase: label(step.phase),
    view: { self_life: integer(view.self_life), opp_life: integer(view.opp_life), zones },
    legal_actions: step.legal_actions.map(a => ({
      idx: integer(a.idx), kind: label(a.kind),
      obj1: a.obj1 === null ? null : integer(a.obj1),
      num_param: a.num_param === null ? null : integer(a.num_param),
    })),
  };
}

type Candidate = { action: number; value: number };
interface Prediction {
  position: string;
  perspective: Seat;
  model: string;
  engine: string;
  candidates: Candidate[];
}
export interface Services {
  // Public identifier from the verified release, independent of prediction output.
  readonly model: string;
  authenticate(token: string): Promise<string | null>;
  // Must atomically charge the authenticated subject across games and operations.
  consume(subject: string, limit: number, seconds: number): Promise<boolean>;
  lookup(subject: string, operation: Operation, game: string, position: string): Promise<Snapshot | null>;
  predict(input: ReturnType<typeof actorInput>, signal: AbortSignal): Promise<Prediction>;
}

const id = (s: unknown) => typeof s === "string" && /^[a-zA-Z0-9_-]{1,80}$/.test(s);
const hash = (s: unknown) => typeof s === "string" && /^[a-f0-9]{64}$/.test(s);
const fields = ["game", "position", "engine", "seat", "actions"];
function valid(q: Query, op: Operation) {
  const keys = op === "infer" ? fields : [...fields, "played"];
  return q && Object.keys(q).length === keys.length && keys.every(k => Object.hasOwn(q, k))
    && id(q.game) && id(q.position) && hash(q.engine) && (q.seat === 0 || q.seat === 1)
    && Array.isArray(q.actions) && q.actions.length > 0 && q.actions.length <= 256
    && q.actions.every(natural) && new Set(q.actions).size === q.actions.length
    && (op === "infer" || (natural(q.played) && q.actions.includes(q.played)));
}

function failure(status: number, error: string) {
  return Response.json({ error }, { status, headers: { "Cache-Control": "no-store" } });
}

function check(s: Snapshot | null, subject: string, op: Operation, q: Query) {
  if (!s || !subject || s.subject !== subject || s.operation !== op || s.game !== q.game ||
      s.seat !== q.seat || s.step.active_actor !== q.seat) return failure(403, "forbidden");
  if (s.engine !== q.engine) return failure(409, "engine_mismatch");
  if (s.position !== q.position) return failure(409, "stale_position");
  if (s.step.legal_actions.length !== q.actions.length ||
      s.step.legal_actions.some((a, i) => a.idx !== q.actions[i]) ||
      (op === "analyze" && s.played !== q.played)) return failure(422, "invalid_action");
}

// The caller can use the same check after asynchronous delivery, before asking Lean to move.
export function readAdvice(current: Position, result: Prediction & { game: string }) {
  if (result.game !== current.game || result.position !== current.position ||
      result.perspective !== current.seat || result.engine !== current.engine ||
      !Array.isArray(result.candidates) || !result.candidates.length || result.candidates.length > 5) {
    throw new Error("Incompatible advice");
  }
  const seen = new Set<number>();
  const candidates = result.candidates.map(({ action, value }) => {
    if (!current.actions.includes(action) || seen.has(action) ||
        !Number.isFinite(value) || Math.abs(value) > 1) throw new Error("Invalid candidate");
    seen.add(action);
    return { action, value };
  });
  return { game: current.game, position: current.position, engine: current.engine,
    perspective: current.seat, model: label(result.model), candidates };
}

async function dispatch(req: Request, services: Services, signal: AbortSignal) {
  const url = new URL(req.url);
  const op = url.pathname === "/api/ai/v1/infer" ? "infer"
    : url.pathname === "/api/ai/v1/analyze" ? "analyze" : null;
  if (!op || url.search) return failure(404, "not_found");
  if (req.method !== "POST") return failure(405, "method_not_allowed");
  const token = /^Bearer ([^\s,]+)$/.exec(req.headers.get("Authorization") ?? "");
  const subject = token && await services.authenticate(token[1]);
  if (!subject) return failure(401, "unauthorized");
  if (await services.consume(subject, 30, 60) !== true) return failure(429, "rate_limited");
  if (req.headers.get("Content-Type")?.split(";")[0].trim() !== "application/json")
    return failure(415, "unsupported_media_type");
  if (!req.body) return failure(400, "invalid_request");
  signal.throwIfAborted();
  const reader = req.body.getReader();
  signal.addEventListener("abort", () => { void reader.cancel().catch(() => {}); }, { once: true });
  const buffer = new Uint8Array(8192);
  let length = 0;
  while (true) {
    const { value, done } = await reader.read();
    if (done) break;
    if (length + value.length > buffer.length) {
      void reader.cancel().catch(() => {});
      return failure(413, "too_large");
    }
    buffer.set(value, length);
    length += value.length;
  }
  let q: Query;
  try {
    q = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(buffer.subarray(0, length)));
    if (!valid(q, op)) return failure(400, "invalid_request");
  } catch {
    return failure(400, "invalid_request");
  }
  const lookup = () => services.lookup(subject, op, q.game, q.position);
  const snapshot = await lookup();
  if (!snapshot) return failure(403, "forbidden");
  const denied = check(snapshot, subject, op, q);
  if (denied) return denied;
  signal.throwIfAborted();
  const result = await services.predict(actorInput(snapshot), signal);
  signal.throwIfAborted();
  if (result.model !== services.model) return failure(502, "invalid_prediction");
  if (result.engine !== q.engine) return failure(409, "engine_mismatch");
  if (result.position !== q.position) return failure(409, "stale_position");
  const changed = check(await lookup(), subject, op, q);
  if (changed) return changed;
  try {
    const advice = readAdvice(q, { game: q.game, position: result.position, perspective: result.perspective,
      engine: result.engine, model: result.model, candidates: result.candidates });
    return Response.json(advice, { headers: { "Cache-Control": "no-store" } });
  } catch {
    return failure(502, "invalid_prediction");
  }
}

export async function handleAdvice(req: Request, services: Services, timeoutMs = 5000) {
  const controller = new AbortController();
  let timer: ReturnType<typeof setTimeout> | undefined;
  const deadline = new Promise<Response>(resolve => {
    timer = setTimeout(() => {
      resolve(failure(504, "timeout"));
      controller.abort();
    }, timeoutMs);
  });
  try {
    return await Promise.race([dispatch(req, services, controller.signal), deadline]);
  } catch {
    return failure(503, "unavailable");
  } finally {
    clearTimeout(timer);
  }
}
