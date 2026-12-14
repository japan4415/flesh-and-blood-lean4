import { matchName } from "./match.ts";
import { Container } from "@cloudflare/containers";

const SESSION_COOKIE = "fab_ai_sid";
const SAFE_ID_RE = /^[A-Za-z0-9_.-]{1,120}$/;
const CARD_IMAGE_PREFIX = "card-images/";
const GET_ROUTES = new Set(["/api/kifus", "/api/state", "/api/config"]);
const POST_ROUTES = new Set([
	"/api/kifu/save", "/api/kifu/load", "/api/action", "/api/step_ai",
	"/api/new_game", "/api/settings", "/api/undo", "/api/branch",
]);

interface KifuSummary {
	kifu_id: string;
	created_at: string;
	deck_name: string;
	seed: number;
	seat0: string;
	seat1: string;
	human_seats: number[];
	done: boolean;
	result: string;
	winner: number | null;
	turns: number;
	decisions: number;
	final_life: number[];
	note: string;
}

interface KifuRecordLike extends KifuSummary {
	actions?: number[];
}

function jsonResponse(body: unknown, status = 200, extraHeaders?: HeadersInit): Response {
	const headers = new Headers(extraHeaders);
	headers.set("Content-Type", "application/json; charset=utf-8");
	headers.set("Cache-Control", "no-store");
	return new Response(JSON.stringify(body), { status, headers });
}

function getOrCreateSessionId(request: Request): { sid: string; isNew: boolean } {
	const cookie = request.headers.get("Cookie") ?? "";
	for (const part of cookie.split(";")) {
		const [rawKey, ...rest] = part.trim().split("=");
		if (rawKey === SESSION_COOKIE) {
			const val = rest.join("=");
			if (/^[0-9a-f-]{36}$/.test(val)) {
				return { sid: val, isNew: false };
			}
		}
	}
	return { sid: crypto.randomUUID(), isNew: true };
}

// A running container retains the model loaded at startup. Keep saved games
// keyed by the cookie, but never reuse a live game across model releases.
type InferenceSession = { name: string; model: string; engine: string };

async function inferenceSession(sid: string, manifest: string, deck: string): Promise<InferenceSession | null> {
	try {
		const { matchups, ...release } = JSON.parse(manifest);
		if (matchups !== undefined) {
			if (!matchups || typeof matchups !== "object" || Array.isArray(matchups)) return null;
			// The container resolves the verified hero after Lean validates the deck.
			deck = JSON.stringify([deck, matchups]);
		}
		const { schema_version, version, engine, sha256 } = release;
		if (
			Object.keys(release).length !== 4 || schema_version !== "fab-inference-v1" ||
			typeof version !== "string" || !/^[a-zA-Z0-9_-]{1,64}$/.test(version) ||
			typeof engine !== "string" || !/^[a-f0-9]{40}$/.test(engine) ||
			typeof sha256 !== "string" || !/^[a-f0-9]{64}$/.test(sha256)
		) return null;
		// Keep both the session cookie and release details out of object names.
		const input = new TextEncoder().encode(JSON.stringify([schema_version, version, engine, sha256, sid, deck]));
		const digest = await crypto.subtle.digest("SHA-256", input);
		const name = Array.from(new Uint8Array(digest), byte => byte.toString(16).padStart(2, "0")).join("");
		return { name, model: version, engine };
	} catch {
		return null;
	}
}

function attachSessionCookie(response: Response, sid: string, isNew: boolean): Response {
	if (!isNew) return response;
	const headers = new Headers(response.headers);
	headers.append(
		"Set-Cookie",
		`${SESSION_COOKIE}=${encodeURIComponent(sid)}; Path=/; HttpOnly; Secure; SameSite=Lax; Max-Age=2592000`,
	);
	return new Response(response.body, {
		status: response.status,
		statusText: response.statusText,
		headers,
	});
}

function kifuSummaryFromRecord(rec: KifuRecordLike): KifuSummary {
	return {
		kifu_id: String(rec.kifu_id ?? ""),
		created_at: String(rec.created_at ?? ""),
		deck_name: String(rec.deck_name ?? ""),
		seed: Number(rec.seed ?? 0),
		seat0: String(rec.seat0 ?? ""),
		seat1: String(rec.seat1 ?? ""),
		human_seats: Array.isArray(rec.human_seats) ? rec.human_seats.map(Number) : [],
		done: Boolean(rec.done),
		result: String(rec.result ?? "ongoing"),
		winner: rec.winner == null ? null : Number(rec.winner),
		turns: Number(rec.turns ?? 1),
		decisions: Number(rec.decisions ?? 0),
		final_life: Array.isArray(rec.final_life) ? rec.final_life.map(Number) : [20, 20],
		note: String(rec.note ?? ""),
	};
}

function summaryToMetadata(summary: KifuSummary): Record<string, string> {
	return {
		kifu_id: summary.kifu_id,
		created_at: summary.created_at,
		deck_name: summary.deck_name,
		seed: String(summary.seed),
		seat0: summary.seat0,
		seat1: summary.seat1,
		human_seats: JSON.stringify(summary.human_seats),
		done: summary.done ? "1" : "0",
		result: summary.result,
		winner: summary.winner === null ? "" : String(summary.winner),
		turns: String(summary.turns),
		decisions: String(summary.decisions),
		final_life: JSON.stringify(summary.final_life),
		note: summary.note.slice(0, 256),
	};
}

function summaryFromMetadata(meta: Record<string, string> | undefined): KifuSummary | null {
	if (!meta || !meta.kifu_id) return null;
	try {
		return {
			kifu_id: meta.kifu_id,
			created_at: meta.created_at ?? "",
			deck_name: meta.deck_name ?? "",
			seed: Number(meta.seed ?? 0),
			seat0: meta.seat0 ?? "",
			seat1: meta.seat1 ?? "",
			human_seats: JSON.parse(meta.human_seats || "[]") as number[],
			done: meta.done === "1",
			result: meta.result ?? "ongoing",
			winner: meta.winner === "" || meta.winner === undefined ? null : Number(meta.winner),
			turns: Number(meta.turns ?? 1),
			decisions: Number(meta.decisions ?? 0),
			final_life: JSON.parse(meta.final_life || "[20,20]") as number[],
			note: meta.note ?? "",
		};
	} catch {
		return null;
	}
}

export class FabAiSession extends Container<Env> {
	defaultPort = 8765;
	sleepAfter = "10m";
	enableInternet = false;
	// A Durable Object may be evicted while its container is still running.
	private role = this.ctx.storage.kv.get<string>("kodachi-container-role");

	// The runtime's default SIGTERM may leave a PID 1 process alive indefinitely.
	// Only the platform's idle timeout may reclaim a running game this way.
	override async onActivityExpired(): Promise<void> {
		if (this.ctx.container?.running) await this.destroy();
	}

	override async fetch(request: Request): Promise<Response> {
		const isMatch = new URL(request.url).pathname === "/internal/match";
		const role = isMatch ? "match" : "inference";
		if (this.role && this.role !== role) return jsonResponse({ error: "invalid" }, 403);
		// Practice positions live only in memory. Never allocate a new container
		// just to discover that a previous game has already expired.
		if (request.headers.has("X-Practice-Resume") && !this.ctx.container?.running)
			return jsonResponse({ error: "expired" }, 410);
		if (isMatch) {
			const game = request.headers.get("X-Match-Game");
			if (!game || !this.ctx.id.equals(this.env.FAB_AI_SESSION.idFromName(matchName(game))))
				return jsonResponse({ error: "invalid" }, 403);
			this.entrypoint = ["python", "-m", "fab_ai.ui.match_server"];
			this.envVars = {};
		} else {
			this.enableInternet = true;
			this.envVars = {
				FAB_MODEL_READER: this.env.FAB_MODEL_READER,
				FAB_SERVING_DECK: this.env.FAB_SERVING_DECK,
				FAB_MODEL_RELEASE: this.env.FAB_MODEL_RELEASE,
			};
		}
		if (!this.role) {
			this.ctx.storage.kv.put("kodachi-container-role", role);
			this.role = role;
		}
		return super.fetch(request);
	}
}

async function syncSavedKifuToR2(
	sessionStub: DurableObjectStub,
	bucket: R2Bucket,
	prefix: string,
	kifuId: string,
): Promise<void> {
	if (!SAFE_ID_RE.test(kifuId)) return;
	const rawRes = await sessionStub.fetch(
		new Request(`http://container/api/kifu/raw/${encodeURIComponent(kifuId)}`),
	);
	if (!rawRes.ok) return;
	const rawText = await rawRes.text();
	const rec = JSON.parse(rawText) as KifuRecordLike;
	const summary = kifuSummaryFromRecord(rec);
	await bucket.put(`${prefix}${kifuId}.json`, rawText, {
		httpMetadata: { contentType: "application/json; charset=utf-8" },
		customMetadata: summaryToMetadata(summary),
	});
}

async function handleListKifusFromR2(bucket: R2Bucket, prefix: string): Promise<Response> {
	const listed = await bucket.list({
		prefix,
		limit: 200,
		include: ["customMetadata"],
	});
	const summaries: KifuSummary[] = [];
	for (const item of listed.objects) {
		if (!item.key.endsWith(".json")) continue;
		const fromMeta = summaryFromMetadata(item.customMetadata);
		if (fromMeta) {
			summaries.push(fromMeta);
			continue;
		}
		const obj = await bucket.get(item.key);
		if (!obj) continue;
		try {
			const rec = (await obj.json()) as KifuRecordLike;
			summaries.push(kifuSummaryFromRecord(rec));
		} catch {
			// Skip malformed object
		}
	}
	summaries.sort((a, b) => b.created_at.localeCompare(a.created_at));
	return jsonResponse({ kifus: summaries });
}

async function handleCardImage(
	request: Request,
	cardId: string,
	sessionStub: DurableObjectStub,
	bucket: R2Bucket,
	ctx: ExecutionContext,
): Promise<Response> {
	if (!SAFE_ID_RE.test(cardId)) {
		return new Response("Invalid card_id", { status: 400 });
	}
	const key = `${CARD_IMAGE_PREFIX}${cardId}`;
	const cached = await bucket.get(key);
	if (cached) {
		const headers = new Headers();
		headers.set("Content-Type", cached.httpMetadata?.contentType ?? "image/webp");
		headers.set("Cache-Control", "public, max-age=86400");
		headers.set("X-Fab-Image-Cache", "r2-hit");
		return new Response(cached.body, { status: 200, headers });
	}

	const originRes = await sessionStub.fetch(request);
	if (!originRes.ok) return originRes;

	const contentType = originRes.headers.get("Content-Type") ?? "image/webp";
	const buf = await originRes.arrayBuffer();
	ctx.waitUntil(
		bucket.put(key, buf, {
			httpMetadata: { contentType },
		}),
	);
	return new Response(buf, {
		status: 200,
		headers: {
			"Content-Type": contentType,
			"Cache-Control": "public, max-age=86400",
			"X-Fab-Image-Cache": "r2-miss",
		},
	});
}

export default {
	async fetch(request: Request, env: Env, ctx: ExecutionContext): Promise<Response> {
		const url = new URL(request.url);
		const path = url.pathname;

		if (path === "/healthz") {
			return jsonResponse({ ok: true, runtime: "cloudflare-workers" });
		}

		if (!path.startsWith("/api/")) {
			return env.ASSETS.fetch(request);
		}

		const allowed = request.method === "GET"
			? GET_ROUTES.has(path) || /^\/api\/card-image\/[A-Za-z0-9_.-]{1,120}$/.test(path)
			: request.method === "POST" && POST_ROUTES.has(path);
		if (!allowed) return jsonResponse({ error: "Not found" }, 404);

		const { sid, isNew } = getOrCreateSessionId(request);
		const prefix = `sessions/${sid}/kifus/`;
		// Saved records survive model changes and do not require a live container.
		if (path === "/api/kifus") {
			const res = await handleListKifusFromR2(env.STORAGE_BUCKET, prefix);
			return attachSessionCookie(res, sid, isNew);
		}

		if (!env.FAB_SERVING_DECK) return jsonResponse({ error: "Deck unavailable" }, 503);
		const name = (await inferenceSession(sid, env.FAB_MODEL_RELEASE, env.FAB_SERVING_DECK))?.name;
		if (!name) return jsonResponse({ error: "Model unavailable" }, 503);
		const sessionStub = env.FAB_AI_SESSION.get(env.FAB_AI_SESSION.idFromName(name));
		// Only forward the canonical route, frame selector and JSON body.
		const target = new URL(path, "http://container");
		const frame = url.searchParams.get("frame");
		if (path === "/api/state" && frame !== null) target.searchParams.set("frame", frame);
		const post = request.method === "POST";
		const body = post ? await request.text() : undefined;
		const internal = new Request(target, {
			method: request.method,
			headers: post ? { "Content-Type": "application/json" } : {},
			body,
		});

		// Card images: R2 edge cache first (no container wakeup on hit!)
		if (request.method === "GET" && path.startsWith("/api/card-image/")) {
			const cardId = decodeURIComponent(path.slice("/api/card-image/".length).replace(/\/+$/, ""));
			const imgRes = await handleCardImage(internal, cardId, sessionStub, env.STORAGE_BUCKET, ctx);
			return attachSessionCookie(imgRes, sid, isNew);
		}

		if (path === "/api/kifu/load") {
			let id: unknown;
			try {
				id = JSON.parse(body ?? "").kifu_id;
			} catch {
				return jsonResponse({ error: "Invalid record" }, 400);
			}
			if (typeof id !== "string" || !/^[A-Za-z0-9_-]{1,120}$/.test(id)) {
				return jsonResponse({ error: "Invalid record" }, 400);
			}
			const obj = await env.STORAGE_BUCKET.get(`${prefix}${id}.json`);
			if (!obj) return jsonResponse({ error: "Not found" }, 404);
			// Preserve UInt64 seeds across the JS boundary. Never stringify parsed numbers.
			const raw = await obj.text();
			try {
				if (JSON.parse(raw)?.kifu_id !== id) throw new Error();
			} catch {
				return jsonResponse({ error: "Invalid record" }, 400);
			}
			const imported = await sessionStub.fetch(new Request("http://container/api/kifu/import", {
				method: "POST",
				headers: { "Content-Type": "application/json" },
				body: `{"record":${raw}}`,
			}));
			if (!imported.ok) return jsonResponse({ error: "Invalid record" }, 400);
		}

		const res = await sessionStub.fetch(internal);
		if (!res.ok) return jsonResponse({ error: "Request failed" }, res.status);
		if (["/api/kifu/save", "/api/action", "/api/step_ai"].includes(path)) {
			const payload = await res.clone().json<{
				saved?: { kifu_id?: string };
				last_saved_kifu?: { kifu_id?: string };
			}>();
			const id = payload.saved?.kifu_id ?? payload.last_saved_kifu?.kifu_id;
			if (id) await syncSavedKifuToR2(sessionStub, env.STORAGE_BUCKET, prefix, id);
		}
		return attachSessionCookie(res, sid, isNew);
	},
} satisfies ExportedHandler<Env>;

type PracticeBoard = {
	result: string; winner?: number; turn?: number;
	zones?: Record<string, { cards: { card?: string }[] }>;
};

// Only terminal, public fields go into the owner-scoped list index.
function practiceMetadata(board: PracticeBoard): Record<string, string> {
	const outcome = board.result === "won" ?
		(board.winner === 0 ? "win" : board.winner === 1 ? "loss" : "") : board.result;
	return {
		outcome, turns: String(board.turn ?? ""),
		hero: board.zones?.self_hero?.cards[0]?.card ?? "",
		opponent: board.zones?.opp_hero?.cards[0]?.card ?? "",
	};
}

function practiceSummary(meta?: Record<string, string>) {
	if (!meta) return {};
	const { outcome, turns, hero, opponent } = meta;
	const card = /^[A-Z0-9_]{1,48}$/;
	return {
		...(["win", "loss", "draw", "truncated"].includes(outcome) && { outcome }),
		...(/^\d{1,8}$/.test(turns) && { turns: Number(turns) }),
		...(card.test(hero) && { hero }),
		...(card.test(opponent) && { opponent }),
	};
}

type Frame = { board: { result: string; actions?: unknown[] }; action: number; review: unknown };
type Archive = {
	record: string; pool?: string; frames?: Frame[]; final: { result: string }; model: string; release: string;
};

// Diagnostic metadata can explain a rejected replay, never authorize it.
// Older saves only have the session digest and model label.
function replayMismatch(archive: Archive, engine: string | undefined, session: InferenceSession | null) {
	if (!session) return "unavailable";
	const modelChanged = archive.model !== session.model;
	if (!engine || !/^[a-f0-9]{40}$/.test(engine)) return modelChanged ? "model" : "unknown";
	if (engine !== session.engine) return modelChanged ? "model-engine" : "engine";
	return modelChanged ? "model" : "release";
}

export async function practice(request: Request, env: Env): Promise<Response> {
	try {
		const sid = request.headers.get("X-Practice-Session");
		const command = await request.json<{ game: string; op: string; frame?: number; action?: number }>();
		const uuid = /^[a-f0-9]{8}-[a-f0-9]{4}-4[a-f0-9]{3}-[89ab][a-f0-9]{3}-[a-f0-9]{12}$/;
		const invalid = () => jsonResponse({ error: "invalid" }, 400);
		if (request.method !== "POST" || !sid || !uuid.test(sid)) return invalid();
		const prefix = "practice/" + sid + "/";
		const bucket = env.STORAGE_BUCKET;
		if (command.op === "list") {
			if (command.game !== undefined && !uuid.test(command.game)) return invalid();
			const page = await bucket.list({
				prefix, limit: 25, include: ["customMetadata"], startAfter: command.game ? prefix + command.game + ".json" : undefined,
			});
			const games = page.objects.map(({ key, uploaded, customMetadata }) => {
				const game = key.slice(prefix.length, -5);
				if (!uuid.test(game) || key !== prefix + game + ".json") throw new Error();
				return { game, uploaded, ...practiceSummary(customMetadata) };
			});
			return jsonResponse({ games, more: page.truncated });
		}
		if (typeof command.game !== "string" || !uuid.test(command.game) ||
			!["start", "move", "state", "replay", "branch"].includes(command.op)) return invalid();
		const key = prefix + command.game + ".json";
		const session = env.FAB_SERVING_DECK ? await inferenceSession("practice:" + sid + ":" + command.game,
			env.FAB_MODEL_RELEASE, env.FAB_SERVING_DECK) : null;
		let payload: unknown = command;
		if (command.op === "replay" || command.op === "branch") {
			const object = await bucket.get(key);
			if (!object) return jsonResponse({ error: "missing" }, 404);
			const archive = await object.json<Archive>();
			if (!archive.frames) return jsonResponse({ error: "legacy" }, 409);
			const compatible = !!session && archive.release === session.name;
			if (command.op === "replay") {
				return jsonResponse({
					model: archive.model, compatible, final: archive.final,
					...(!compatible && { mismatch: replayMismatch(archive, object.customMetadata?.engine, session) }),
					frames: archive.frames.map(({ board, action, review }) =>
						({ board, action, review: compatible ? review : null })),
				});
			}
			if (!compatible) return jsonResponse({ error: "incompatible" }, 409);
			const { frame, action } = command;
			if (Object.keys(command).length !== 4 || typeof frame !== "number" || !Number.isSafeInteger(frame) ||
				typeof action !== "number" || !Number.isSafeInteger(action)) return invalid();
			const source = archive.frames[frame];
			const choices = source?.board.actions;
			if (!choices || action < 0 || action >= choices.length || action === source.action) return invalid();
			// Preserve the private record verbatim. The browser cannot supply a seed or a position.
			payload = { ...command, record: archive.record, choices, played: source.action,
				...(archive.pool ? { pool: archive.pool } : {}) };
		}
		if (!session) return jsonResponse({ error: "unavailable" }, 503);
		const sessions = env.FAB_AI_SESSION;
		const stub = sessions.get(sessions.idFromName(session.name));
		const res = await stub.fetch(new Request("http://container/internal/practice", {
			method: "POST", body: JSON.stringify(payload), headers: {
				"Content-Type": "application/json",
				...(["state", "move"].includes(command.op) ? { "X-Practice-Resume": "1" } : {}),
			},
		}));
		if (!res.ok) return jsonResponse({ error: "request_failed" }, res.status);
		if (command.op === "branch") {
			const { board } = await res.json<{ board?: PracticeBoard }>();
			if (!board) throw new Error();
			return jsonResponse({ board });
		}
		const { game, revision, board, record, frames, thinking, pool, specialized, matchupVersion } = await res.json<{
			game: string; revision: number; board?: PracticeBoard; record?: string; pool?: string; specialized?: boolean; matchupVersion?: string; frames?: Frame[]; thinking?: boolean;
		}>();
		if (game !== command.game || !Number.isSafeInteger(revision) ||
			(!thinking && (!board || (board.result !== "ongoing") !== Boolean(record)))) throw new Error();
		if (record) {
			const archive = !frames ? record : JSON.stringify({
				record, frames, pool, final: board, release: session.name, model: matchupVersion ?? session.model,
			});
			const saved = await bucket.put(key, archive, {
				// Keep the archive body byte-identical for retries of pre-upgrade saves.
				customMetadata: board ? { ...practiceMetadata(board), engine: session.engine } : {},
				onlyIf: { etagDoesNotMatch: "*" }, httpMetadata: { contentType: "application/json" },
			});
			if (!saved && await (await bucket.get(key))?.text() !== archive) throw new Error();
		}
		return jsonResponse({ game, revision, board, thinking, specialized, saved: Boolean(record) });
	} catch {
		return jsonResponse({ error: "unavailable" }, 503);
	}
}
