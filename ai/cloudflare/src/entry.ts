import { match } from "./match.ts";
import { WorkerEntrypoint } from "cloudflare:workers";
import { practice } from "./index.ts";
export { default, FabAiSession } from "./index.ts";

// Only accessible over the named Worker binding, never via the public inspector.
export class KodachiPractice extends WorkerEntrypoint<Env> {
	fetch(request: Request): Promise<Response> {
		if (new URL(request.url).pathname === "/match") return match(request, this.env);
		return practice(request, this.env);
	}
}
