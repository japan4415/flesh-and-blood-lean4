type PracticeEnv = { PRACTICE?: Fetcher; PRACTICE_LIMIT?: RateLimit; MATCH_LIMIT?: RateLimit };
const cookie = "__Host-kodachi_practice";
const uuid = /^[a-f0-9]{8}-[a-f0-9]{4}-4[a-f0-9]{3}-[89ab][a-f0-9]{3}-[a-f0-9]{12}$/;
const fail = (status: number) => Response.json({ error: "request_failed" }, {
	status, headers: { "Cache-Control": "no-store" },
});

export async function practice(request: Request, env: PracticeEnv, match = false): Promise<Response> {
	if (request.method !== "POST") return fail(405);
	if (request.headers.get("Origin") !== new URL(request.url).origin) return fail(403);
	const limit = match ? env.MATCH_LIMIT : env.PRACTICE_LIMIT;
	if (match && !limit) return fail(404);
	if (!env.PRACTICE || !limit) return fail(503);
	const length = Number(request.headers.get("Content-Length"));
	if (request.headers.get("Content-Type") !== "application/json" || !(length > 0 && length <= (match ? 512 : 4096))) return fail(400);
	try {
		const ip = request.headers.get("CF-Connecting-IP") ?? "local";
		if (!(await limit.limit({ key: ip })).success) return fail(429);
		const sid = request.headers.get("Cookie")?.split(";").map(x => x.trim())
			.find(x => x.startsWith(cookie + "="))?.slice(cookie.length + 1);
		const body = await request.json<{ op: string; game: string; invite?: string; opponent?: string; pool?: string; frame?: number; action?: number; revision?: number }>();
		if (body?.op === "session" && Object.keys(body).length === 1) {
			const headers = new Headers({ "Cache-Control": "no-store" });
			if (!sid || !uuid.test(sid)) headers.set("Set-Cookie",
				cookie + "=" + crypto.randomUUID() + "; Secure; HttpOnly; SameSite=Strict; Path=/; Max-Age=2592000");
			return Response.json({ ok: true }, { headers });
		}
		if (!sid || !uuid.test(sid)) return fail(401);
		if (!match && body?.op === "list") {
			if (Object.keys(body).some(key => key !== "op" && key !== "game") ||
				("game" in body && (typeof body.game !== "string" || !uuid.test(body.game)))) return fail(400);
		} else {
			if (!body || typeof body.game !== "string" || !uuid.test(body.game) ||
				!(match ? ["create", "join", "state", "move"] : ["start", "move", "state", "replay", "branch"]).includes(body.op)) return fail(400);
			const move = body.op === "move" || body.op === "branch";
			const position = body.op === "branch" ? body.frame : body.revision;
			const join = body.op === "join";
			const sample = body.op === "start" && body.opponent === "sample";
			const custom = body.op === "start" && typeof body.pool === "string" &&
				/^[A-Z0-9_]{1,64}(?: [A-Z0-9_]{1,64}){40,55}$/.test(body.pool);
			if ((join && (typeof body.invite !== "string" || !uuid.test(body.invite))) ||
				Object.keys(body).length !== (move ? 4 : 2 + Number(join || sample) + Number(custom)) ||
				(move && ![position, body.action].every(n => Number.isSafeInteger(n) && Number(n) >= 0))) return fail(400);
		}
		const response = await env.PRACTICE.fetch(match ? "https://practice.internal/match" : "https://practice.internal/", {
			method: "POST", body: JSON.stringify(body),
			headers: { "Content-Type": "application/json", "X-Practice-Session": sid },
		});
		return response.ok ? response : fail(response.status);
	} catch {
		return fail(503);
	}
}
