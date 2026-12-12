// Private service binding only. The object ETag is the commit point for both seats.
type Position = {
	record: string; revision: number; actor: number | null; board: unknown;
	result: string; winner: number | null;
};
type Room = {
	host: string; guest?: string; invite?: string; position?: Position; expires: number;
};

const uuid = /^[a-f0-9]{8}-[a-f0-9]{4}-4[a-f0-9]{3}-[89ab][a-f0-9]{3}-[a-f0-9]{12}$/;
const reply = (body: unknown, status = 200) =>
	Response.json(body, { status, headers: { "Cache-Control": "no-store" } });
const fail = (status: number) => reply({ error: "request_failed" }, status);

async function token(game: string, sid: string) {
	const digest = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(game + ":" + sid));
	return Array.from(new Uint8Array(digest), b => b.toString(16).padStart(2, "0")).join("");
}

// Use a fresh container namespace so no inference process is reused after rollout.
export const matchName = (game: string) => "match/v2/" + game;

export async function match(request: Request, env: Env): Promise<Response> {
	try {
		const sid = request.headers.get("X-Practice-Session");
		if (request.method !== "POST" || !sid || !uuid.test(sid)) return fail(401);
		const command = await request.json<{
			op: string; game: string; invite?: string; action?: number; revision?: number;
		}>();
		const { op, game, invite, action, revision } = command;
		if (typeof game !== "string" || !uuid.test(game) || !["create", "join", "state", "move"].includes(op))
			return fail(400);
		const owner = await token(game, sid);
		const bucket = env.STORAGE_BUCKET;
		const key = "matches/v1/" + game + ".json";
		if (op === "create") {
			const secret = crypto.randomUUID();
			const room: Room = { host: owner, invite: secret, expires: Date.now() + 4 * 3600_000 };
			if (!await bucket.put(key, JSON.stringify(room), { onlyIf: { etagDoesNotMatch: "*" } })) return fail(409);
			return reply({ game, seat: 0, invite: secret });
		}
		const stored = await bucket.get(key);
		if (!stored) return fail(404);
		const room = await stored.json<Room>();
		if (room.expires <= Date.now()) return fail(410);
		if (op === "join" && !room.guest) {
			if (owner === room.host || !invite || room.invite !== invite) return fail(403);
			room.guest = owner;
			delete room.invite;
		} else if (op === "join" && owner !== room.guest) return fail(403);
		const seat = owner === room.host ? 0 : owner === room.guest ? 1 : -1;
		if (seat < 0) return fail(403);
		let position = room.position;
		if (op === "move" && (!position || position.actor !== seat || revision !== position.revision ||
			!Number.isSafeInteger(action) || Number(action) < 0)) return fail(409);
		if ((op === "join" && !position) || op === "move") {
			const sessions = env.FAB_AI_SESSION;
			const engine = sessions.get(sessions.idFromName(matchName(game)));
			const response = await engine.fetch(new Request("http://container/internal/match", {
				method: "POST", headers: { "Content-Type": "application/json", "X-Match-Game": game },
				body: JSON.stringify(position ? { game, record: position.record, seat, revision, action } : { game }),
			}));
			if (!response.ok) return fail(response.status === 409 ? 409 : 503);
			const next = await response.json<Position>();
			if (!next.record || next.revision !== (position ? position.revision + 1 : 0) ||
				(next.result === "ongoing" ? !next.board || (next.actor !== 0 && next.actor !== 1) :
					next.actor !== null || next.board !== null)) return fail(503);
			position = room.position = next;
			if (!await bucket.put(key, JSON.stringify(room), { onlyIf: { etagMatches: stored.etag } }))
				return fail(409);
		}
		if (!position) return reply({ game, seat, invite: room.invite });
		return reply({
			game, seat, revision: position.revision, result: position.result, winner: position.winner,
			board: position.actor === seat ? position.board : null,
		});
	} catch {
		return fail(503);
	}
}
