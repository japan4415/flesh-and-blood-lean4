import { practice } from "./practice.ts";
import { DurableObject } from "cloudflare:workers";

type Mode = "silver-age" | "classic-constructed";

type RuntimeEnv = Env & {
	FABRARY_API_KEY?: string;
};

interface IceServer {
	urls: string | string[];
	username?: string;
	credential?: string;
}

interface MemberState {
	id: string;
	key: string;
	seat: number;
	generation: number;
}

interface RoomState {
	id: string;
	mode: Mode;
	locked: boolean;
	host: MemberState;
	guest?: MemberState;
	pendingHostEvents: Array<Record<string, unknown>>;
	pendingGuestEvents: Array<Record<string, unknown>>;
	hostDisconnectedAt?: number;
	guestDisconnectedAt?: number;
	expiresAt: number;
}

interface SocketAttachment {
	role: "host" | "guest";
	id: string;
	key: string;
	seat: number;
	generation: number;
}

const MODES = new Set<Mode>(["silver-age", "classic-constructed"]);
const UUID_RE = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const ULID_RE = /^[0-9A-HJKMNP-TV-Z]{26}$/i;

const HOST_DISCONNECT_GRACE_MS = 120_000;
const GUEST_DISCONNECT_GRACE_MS = 30_000;
const ROOM_IDLE_TTL_MS = 4 * 60 * 60 * 1000;
const TURN_TTL_SECONDS = 43_200;
const MAX_MESSAGE_BYTES = 64 * 1024;
const MAX_PENDING_EVENTS = 32;

const ISOLATION_HEADERS: Record<string, string> = {
	"Cross-Origin-Opener-Policy": "same-origin",
	"Cross-Origin-Embedder-Policy": "credentialless",
};

const FALLBACK_ICE_SERVERS: IceServer[] = [{ urls: "stun:stun.cloudflare.com:3478" }];

function jsonResponse(body: unknown, status = 200, extraHeaders?: Record<string, string>): Response {
	return new Response(JSON.stringify(body), {
		status,
		headers: {
			"Content-Type": "application/json; charset=utf-8",
			"Cache-Control": "no-store",
			...ISOLATION_HEADERS,
			...extraHeaders,
		},
	});
}

function withIsolationHeaders(response: Response): Response {
	const headers = new Headers(response.headers);
	for (const [key, value] of Object.entries(ISOLATION_HEADERS)) {
		if (!headers.has(key)) headers.set(key, value);
	}
	return new Response(response.body, {
		status: response.status,
		statusText: response.statusText,
		headers,
	});
}

async function fetchIceServers(env: RuntimeEnv): Promise<IceServer[]> {
	if (!env.TURN_KEY_ID || !env.TURN_API_TOKEN) {
		return FALLBACK_ICE_SERVERS;
	}
	try {
		const res = await fetch(
			`https://rtc.live.cloudflare.com/v1/turn/keys/${encodeURIComponent(env.TURN_KEY_ID)}/credentials/generate-ice-servers`,
			{
				method: "POST",
				headers: {
					Authorization: `Bearer ${env.TURN_API_TOKEN}`,
					"Content-Type": "application/json",
				},
				body: JSON.stringify({ ttl: TURN_TTL_SECONDS }),
				signal: AbortSignal.timeout(5000),
			},
		);
		if (!res.ok) {
			console.warn("Cloudflare Realtime TURN API error:", res.status);
			return FALLBACK_ICE_SERVERS;
		}
		const payload = (await res.json()) as { iceServers?: IceServer | IceServer[] };
		if (Array.isArray(payload.iceServers)) {
			if (payload.iceServers.length > 0) return payload.iceServers;
		} else if (payload.iceServers && typeof payload.iceServers === "object") {
			return [payload.iceServers];
		}
	} catch (error) {
		console.warn("Failed to fetch Cloudflare Realtime TURN credentials:", error);
	}
	return FALLBACK_ICE_SERVERS;
}

function rejectWebSocket(status: number, error: string): Response {
	const pair = new WebSocketPair();
	const [client, server] = Object.values(pair);
	server.accept();
	server.send(JSON.stringify({ kind: "error", status, error }));
	server.close(4000 + Math.min(status, 999), error);
	return new Response(null, { status: 101, webSocket: client });
}

async function fetchFabraryDeck(id: string, env: RuntimeEnv): Promise<Response> {
	if (!env.FABRARY_API_KEY) {
		return jsonResponse(
			{
				error:
					"このサーバーでは共有URLから取り込めません。Fabraryの Copy card list を貼り付けてください。",
			},
			503,
		);
	}
	try {
		const result = await fetch(
			`https://atofkpq0x8.execute-api.us-east-2.amazonaws.com/prod/v1/decks/${id}`,
			{
				headers: { "x-api-key": env.FABRARY_API_KEY, Accept: "application/json" },
				redirect: "error",
				signal: AbortSignal.timeout(8000),
			},
		);
		if (!result.ok) {
			return jsonResponse(
				{ error: "Fabraryで共有URLと公開設定を確認してください。" },
				result.status === 404 ? 404 : 502,
			);
		}
		const deck = (await result.json()) as {
			cards?: Array<{
				identifier?: string;
				cardIdentifier?: string;
				total?: number;
				sideboardTotal?: number;
			}>;
		};
		if (!Array.isArray(deck.cards)) throw new Error("Invalid Fabrary deck");
		return jsonResponse({
			cards: deck.cards.map(({ identifier, cardIdentifier, total, sideboardTotal }) => ({
				identifier: identifier ?? cardIdentifier,
				total,
				sideboardTotal,
			})),
		});
	} catch {
		return jsonResponse({ error: "Fabraryからデッキを取得できませんでした。" }, 502);
	}
}

const WASM_ASSETS: Record<string, { key: string; contentType: string }> = {
	"/wasm/fab.wasm": { key: "fab.wasm", contentType: "application/wasm" },
	"/wasm/fab.js": { key: "fab.js", contentType: "text/javascript; charset=utf-8" },
};

async function serveWasmAsset(
	request: Request,
	env: RuntimeEnv,
	asset: { key: string; contentType: string },
): Promise<Response> {
	if (request.method !== "GET" && request.method !== "HEAD") {
		return new Response(null, { status: 405, headers: { Allow: "GET, HEAD" } });
	}
	const head = request.method === "HEAD" ? await env.WASM_BUCKET.head(asset.key) : null;
	const object = request.method === "HEAD" ? head : await env.WASM_BUCKET.get(asset.key);
	if (!object) {
		return new Response("WASM asset not found", {
			status: 404,
			headers: { "Cache-Control": "no-store", ...ISOLATION_HEADERS },
		});
	}

	const headers = new Headers({
		"Content-Type": asset.contentType,
		ETag: object.httpEtag,
		"Cache-Control": "public, max-age=300, stale-while-revalidate=86400",
		"Cross-Origin-Resource-Policy": "same-origin",
		...ISOLATION_HEADERS,
	});
	if (typeof object.size === "number") {
		headers.set("Content-Length", String(object.size));
	}

	const ifNoneMatch = request.headers.get("If-None-Match");
	if (ifNoneMatch && (ifNoneMatch === object.httpEtag || ifNoneMatch === `W/${object.httpEtag}`)) {
		return new Response(null, { status: 304, headers });
	}

	return new Response(request.method === "HEAD" ? null : (object as R2ObjectBody).body, {
		status: 200,
		headers,
	});
}

function serveDraftNotice(): Response {
	const html = `<!doctype html>
<html lang="ja">
  <head>
    <meta charset="utf-8">
    <meta name="viewport" content="width=device-width, initial-scale=1">
    <meta name="color-scheme" content="dark">
    <title>8人ドラフト | 準備中</title>
    <link rel="stylesheet" href="/styles.css">
    <script type="module" src="/page-language.js"></script>
  </head>
  <body>
    <header class="site-header">
      <div class="frame header-inner">
        <a href="/">Kodachi ホーム</a>
        <a href="/silver-age">Silver Age対戦</a>
        <a href="/classic-constructed">Classic Constructed対戦</a>
      </div>
    </header>
    <main class="frame" style="padding-block: 3rem;">
      <h1>8人ドラフトは準備中です</h1>
      <p>現在は構築フォーマットの1対1オンライン対戦をご利用いただけます。</p>
      <p>
        <a href="/silver-age">Silver Age 対戦へ</a> /
        <a href="/classic-constructed">Classic Constructed 対戦へ</a>
      </p>
    </main>
  </body>
</html>`;
	return new Response(html, {
		status: 200,
		headers: {
			"Content-Type": "text/html; charset=utf-8",
			"Cache-Control": "no-store",
			...ISOLATION_HEADERS,
		},
	});
}

export class SignalingRoom extends DurableObject<RuntimeEnv> {
	constructor(ctx: DurableObjectState, env: RuntimeEnv) {
		super(ctx, env);
		// Answer heartbeat pings at the edge without waking the Durable Object from hibernation.
		this.ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair("ping", "pong"));
	}

	private async loadRoom(): Promise<RoomState | undefined> {
		return this.ctx.storage.get<RoomState>("room");
	}

	private async saveRoom(room: RoomState): Promise<void> {
		await this.ctx.storage.put("room", room);
		await this.scheduleNextAlarm(room);
	}

	private async scheduleNextAlarm(room: RoomState): Promise<void> {
		const deadlines: number[] = [room.expiresAt];
		if (room.hostDisconnectedAt !== undefined) {
			deadlines.push(room.hostDisconnectedAt + HOST_DISCONNECT_GRACE_MS);
		}
		if (!room.locked && room.guest && room.guestDisconnectedAt !== undefined) {
			deadlines.push(room.guestDisconnectedAt + GUEST_DISCONNECT_GRACE_MS);
		}
		await this.ctx.storage.setAlarm(Math.min(...deadlines));
	}

	private sendToRole(room: RoomState, role: "host" | "guest", event: Record<string, unknown>): void {
		const sockets = this.ctx.getWebSockets(role);
		let delivered = false;
		const payload = JSON.stringify(event);
		for (const ws of sockets) {
			try {
				ws.send(payload);
				delivered = true;
			} catch {
				// Ignore dead socket; webSocketClose will clean it up.
			}
		}
		if (!delivered) {
			const queue = role === "host" ? room.pendingHostEvents : room.pendingGuestEvents;
			queue.push(event);
			if (queue.length > MAX_PENDING_EVENTS) queue.splice(0, queue.length - MAX_PENDING_EVENTS);
		}
	}

	private closeSocketsByTag(tag: "host" | "guest", code: number, reason: string): void {
		for (const ws of this.ctx.getWebSockets(tag)) {
			try {
				ws.close(code, reason);
			} catch {}
		}
	}

	private async destroyRoom(reason = "ルームが終了しました"): Promise<void> {
		const notice = JSON.stringify({ kind: "closed", error: reason });
		for (const ws of this.ctx.getWebSockets()) {
			try {
				ws.send(notice);
			} catch {}
			try {
				ws.close(4000, reason);
			} catch {}
		}
		await this.ctx.storage.deleteAlarm();
		await this.ctx.storage.deleteAll();
	}

	async fetch(request: Request): Promise<Response> {
		const url = new URL(request.url);
		const action = url.searchParams.get("action");
		const key = url.searchParams.get("key") ?? "";
		const roomId = request.headers.get("X-Fab-Room-Id") ?? "";
		const mode = request.headers.get("X-Fab-Mode") as Mode;

		if (action === "create") {
			const existing = await this.loadRoom();
			if (existing) return rejectWebSocket(409, "ルームIDが重複しました。再試行してください。");

			const host: MemberState = {
				id: crypto.randomUUID(),
				key: crypto.randomUUID(),
				seat: 1,
				generation: 1,
			};
			const room: RoomState = {
				id: roomId,
				mode,
				locked: false,
				host,
				pendingHostEvents: [],
				pendingGuestEvents: [],
				expiresAt: Date.now() + ROOM_IDLE_TTL_MS,
			};
			const iceServers = await fetchIceServers(this.env);
			await this.saveRoom(room);

			const pair = new WebSocketPair();
			const [client, server] = Object.values(pair);
			this.ctx.acceptWebSocket(server, ["host"]);
			server.serializeAttachment({
				role: "host",
				id: host.id,
				key: host.key,
				seat: 1,
				generation: 1,
			} satisfies SocketAttachment);
			server.send(
				JSON.stringify({
					kind: "session",
					roomId: room.id,
					key: host.key,
					seat: 1,
					generation: 1,
					iceServers,
				}),
			);
			return new Response(null, { status: 101, webSocket: client });
		}

		const room = await this.loadRoom();
		if (!room || room.mode !== mode) {
			return rejectWebSocket(404, "ルームが見つかりません");
		}
		room.expiresAt = Date.now() + ROOM_IDLE_TTL_MS;

		if (action === "join") {
			if (room.locked) return rejectWebSocket(409, "ルームは開始済みです");
			if (room.guest) return rejectWebSocket(409, "ルームは満員です");

			const guest: MemberState = {
				id: crypto.randomUUID(),
				key: crypto.randomUUID(),
				seat: 2,
				generation: 1,
			};
			room.guest = guest;
			room.guestDisconnectedAt = undefined;
			room.pendingGuestEvents = [];
			const iceServers = await fetchIceServers(this.env);

			const pair = new WebSocketPair();
			const [client, server] = Object.values(pair);
			this.ctx.acceptWebSocket(server, ["guest"]);
			server.serializeAttachment({
				role: "guest",
				id: guest.id,
				key: guest.key,
				seat: 2,
				generation: 1,
			} satisfies SocketAttachment);
			server.send(
				JSON.stringify({
					kind: "session",
					roomId: room.id,
					key: guest.key,
					seat: 2,
					generation: 1,
					iceServers,
				}),
			);
			this.sendToRole(room, "host", {
				kind: "joined",
				id: guest.id,
				seat: 2,
				generation: guest.generation,
			});
			await this.saveRoom(room);
			return new Response(null, { status: 101, webSocket: client });
		}

		if (action === "reconnect") {
			if (!room.guest || room.guest.key !== key) {
				return rejectWebSocket(403, "接続の有効期限が切れました");
			}
			this.closeSocketsByTag("guest", 4003, "この席は再接続されました");
			room.guest.generation++;
			room.guestDisconnectedAt = undefined;
			room.pendingGuestEvents = [];
			const iceServers = await fetchIceServers(this.env);

			const pair = new WebSocketPair();
			const [client, server] = Object.values(pair);
			this.ctx.acceptWebSocket(server, ["guest"]);
			server.serializeAttachment({
				role: "guest",
				id: room.guest.id,
				key: room.guest.key,
				seat: 2,
				generation: room.guest.generation,
			} satisfies SocketAttachment);
			server.send(
				JSON.stringify({
					kind: "session",
					roomId: room.id,
					key: room.guest.key,
					seat: 2,
					generation: room.guest.generation,
					iceServers,
				}),
			);
			this.sendToRole(room, "host", {
				kind: "joined",
				id: room.guest.id,
				seat: 2,
				generation: room.guest.generation,
			});
			await this.saveRoom(room);
			return new Response(null, { status: 101, webSocket: client });
		}

		if (action === "resume") {
			const isHost = room.host.key === key;
			const isGuest = !isHost && room.guest?.key === key;
			if (!isHost && !isGuest) {
				return rejectWebSocket(403, "接続の有効期限が切れました");
			}
			const role: "host" | "guest" = isHost ? "host" : "guest";
			const member = isHost ? room.host : room.guest!;
			this.closeSocketsByTag(role, 4001, "resumed");
			if (isHost) room.hostDisconnectedAt = undefined;
			else room.guestDisconnectedAt = undefined;

			const events = isHost ? room.pendingHostEvents.splice(0) : room.pendingGuestEvents.splice(0);
			await this.saveRoom(room);

			const pair = new WebSocketPair();
			const [client, server] = Object.values(pair);
			this.ctx.acceptWebSocket(server, [role]);
			server.serializeAttachment({
				role,
				id: member.id,
				key: member.key,
				seat: member.seat,
				generation: member.generation,
			} satisfies SocketAttachment);
			server.send(JSON.stringify({ kind: "resumed", events }));
			return new Response(null, { status: 101, webSocket: client });
		}

		return rejectWebSocket(400, "Invalid signaling action");
	}

	async webSocketMessage(ws: WebSocket, rawMessage: string | ArrayBuffer): Promise<void> {
		if (typeof rawMessage !== "string" || rawMessage.length > MAX_MESSAGE_BYTES) {
			ws.send(JSON.stringify({ kind: "error", status: 400, error: "Invalid signaling message" }));
			return;
		}
		let message: Record<string, unknown>;
		try {
			const parsed = JSON.parse(rawMessage);
			if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) throw new Error();
			message = parsed as Record<string, unknown>;
		} catch {
			ws.send(JSON.stringify({ kind: "error", status: 400, error: "Invalid signaling message" }));
			return;
		}

		const attachment = ws.deserializeAttachment() as SocketAttachment | null;
		if (!attachment) {
			ws.close(4003, "接続の有効期限が切れました");
			return;
		}

		const room = await this.loadRoom();
		if (!room) {
			ws.send(JSON.stringify({ kind: "closed", error: "ルームが終了しました" }));
			ws.close(4004, "ルームが終了しました");
			return;
		}

		const isHost = attachment.role === "host" && room.host.key === attachment.key;
		const isGuest =
			attachment.role === "guest" &&
			room.guest?.key === attachment.key &&
			room.guest.generation === attachment.generation;

		if (!isHost && !isGuest) {
			ws.send(JSON.stringify({ kind: "error", status: 403, error: "この席は再接続されました" }));
			ws.close(4003, "この席は再接続されました");
			return;
		}

		room.expiresAt = Date.now() + ROOM_IDLE_TTL_MS;
		const action = message.action;
		const reqId = message.reqId;

		if (action === "leave") {
			if (isHost) {
				await this.destroyRoom("ホストがルームを終了しました");
				return;
			}
			const guestId = room.guest!.id;
			if (room.locked) {
				room.guest!.generation++;
				room.pendingGuestEvents = [];
			} else {
				delete room.guest;
			}
			room.guestDisconnectedAt = undefined;
			this.sendToRole(room, "host", { kind: "left", id: guestId });
			await this.saveRoom(room);
			try {
				ws.close(1000, "leave");
			} catch {}
			return;
		}

		if (action === "lock") {
			if (!isHost) {
				ws.send(
					JSON.stringify({
						kind: "error",
						reqId,
						status: 403,
						error: "ホストだけがルームを開始できます",
					}),
				);
				return;
			}
			const peers = message.peers;
			if (
				!Array.isArray(peers) ||
				peers.length !== 1 ||
				!room.guest ||
				peers[0] !== room.guest.id
			) {
				ws.send(
					JSON.stringify({
						kind: "error",
						reqId,
						status: 409,
						error: "参加者が変わりました。接続状況を確認してください。",
					}),
				);
				return;
			}
			room.locked = true;
			await this.saveRoom(room);
			ws.send(JSON.stringify({ kind: "ack", reqId }));
			return;
		}

		if (action === "description") {
			const description = message.description as { type?: unknown; sdp?: unknown } | undefined;
			const targetRole: "host" | "guest" = isHost ? "guest" : "host";
			const expectedType = isHost ? "offer" : "answer";
			const expectedGeneration = room.guest?.generation;
			const targetOk = isHost ? Boolean(room.guest && message.target === room.guest.id) : true;

			if (
				!targetOk ||
				message.generation !== expectedGeneration ||
				description?.type !== expectedType ||
				typeof description.sdp !== "string"
			) {
				ws.send(JSON.stringify({ kind: "error", status: 400, error: "Invalid peer description" }));
				return;
			}

			this.sendToRole(room, targetRole, {
				kind: "description",
				id: attachment.id,
				seat: attachment.seat,
				generation: expectedGeneration,
				description: { type: description.type, sdp: description.sdp },
			});
			await this.saveRoom(room);
			return;
		}

		ws.send(JSON.stringify({ kind: "error", reqId, status: 400, error: "Invalid signaling action" }));
	}

	async webSocketClose(ws: WebSocket): Promise<void> {
		await this.handleSocketDisconnect(ws);
	}

	async webSocketError(ws: WebSocket): Promise<void> {
		await this.handleSocketDisconnect(ws);
	}

	private async handleSocketDisconnect(ws: WebSocket): Promise<void> {
		const attachment = ws.deserializeAttachment() as SocketAttachment | null;
		if (!attachment) return;

		const room = await this.loadRoom();
		if (!room) return;

		if (attachment.role === "host") {
			const remainingHost = this.ctx.getWebSockets("host").filter((s) => s !== ws);
			if (remainingHost.length === 0) {
				room.hostDisconnectedAt = Date.now();
				await this.saveRoom(room);
			}
		} else if (attachment.role === "guest" && !room.locked && room.guest?.key === attachment.key) {
			const remainingGuest = this.ctx.getWebSockets("guest").filter((s) => s !== ws);
			if (remainingGuest.length === 0) {
				room.guestDisconnectedAt = Date.now();
				await this.saveRoom(room);
			}
		}
	}

	async alarm(): Promise<void> {
		const room = await this.loadRoom();
		if (!room) return;

		const now = Date.now();
		if (
			now >= room.expiresAt ||
			(room.hostDisconnectedAt !== undefined &&
				now - room.hostDisconnectedAt >= HOST_DISCONNECT_GRACE_MS &&
				this.ctx.getWebSockets("host").length === 0)
		) {
			await this.destroyRoom("ルームの有効期限が切れました");
			return;
		}

		if (
			!room.locked &&
			room.guest &&
			room.guestDisconnectedAt !== undefined &&
			now - room.guestDisconnectedAt >= GUEST_DISCONNECT_GRACE_MS &&
			this.ctx.getWebSockets("guest").length === 0
		) {
			const guestId = room.guest.id;
			delete room.guest;
			room.guestDisconnectedAt = undefined;
			room.pendingGuestEvents = [];
			this.sendToRole(room, "host", { kind: "left", id: guestId });
			await this.saveRoom(room);
			return;
		}

		await this.scheduleNextAlarm(room);
	}
}

export default {
	async fetch(request: Request, env: RuntimeEnv): Promise<Response> {
		const url = new URL(request.url);
		const pathname = url.pathname.replace(/\/+$/, "") || "/";

		if (pathname === "/api/match") return practice(request, env, true);
		if (pathname === "/api/practice") return practice(request, env);

		const wasmAsset = WASM_ASSETS[pathname];
		if (wasmAsset) {
			return serveWasmAsset(request, env, wasmAsset);
		}

		if (pathname === "/draft") {
			return serveDraftNotice();
		}

		const [, mode, route, deckId, extra] = pathname.split("/");
		if (MODES.has(mode as Mode)) {
			if (route === "ws" && deckId === undefined) {
				if (request.headers.get("Upgrade")?.toLowerCase() !== "websocket") {
					return new Response("Expected WebSocket upgrade", { status: 426 });
				}
				const origin = request.headers.get("Origin");
				if (origin && origin !== url.origin) {
					return new Response("Forbidden origin", { status: 403 });
				}
				const action = url.searchParams.get("action");
				let roomId = url.searchParams.get("roomId") ?? "";
				if (action === "create") {
					roomId = crypto.randomUUID();
				} else if (!UUID_RE.test(roomId)) {
					return rejectWebSocket(404, "ルームが見つかりません");
				}
				const id = env.SIGNALING_ROOM.idFromName(roomId);
				const stub = env.SIGNALING_ROOM.get(id);
				const headers = new Headers(request.headers);
				headers.set("X-Fab-Room-Id", roomId);
				headers.set("X-Fab-Mode", mode);
				return stub.fetch(new Request(request.url, { headers }));
			}

			if (route === "fabrary" && extra === undefined && ULID_RE.test(deckId ?? "")) {
				if (request.method !== "GET" && request.method !== "HEAD") {
					return new Response(null, { status: 405, headers: { Allow: "GET, HEAD" } });
				}
				return fetchFabraryDeck(deckId!.toUpperCase(), env);
			}
		}

		const assetResponse = await env.ASSETS.fetch(request);
		return withIsolationHeaders(assetResponse);
	},
} satisfies ExportedHandler<RuntimeEnv>;
