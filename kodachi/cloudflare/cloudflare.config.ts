import { bindings, defineConfig, exports } from "cf/config";
import * as entrypoint from "./src/index.ts" with { type: "cf-worker" };

declare const process: { env: { KODACHI_AI_WORKER?: string } };
const aiWorker = process.env.KODACHI_AI_WORKER;

export default defineConfig({
	worker: {
		name: "kodachi",
		compatibilityDate: "2026-10-01",
		entrypoint,
		domains: ["kodachi.discord.jp"],
		workersDev: false,
		observability: {
			enabled: true,
		},
		assets: {
			htmlHandling: "drop-trailing-slash",
			notFoundHandling: "none",
			runWorkerFirst: [
				"/wasm/*",
				"/api/practice",
				"/silver-age/ws",
				"/classic-constructed/ws",
				"/silver-age/fabrary/*",
				"/classic-constructed/fabrary/*",
				"/draft",
			],
		},
		exports: {
			SignalingRoom: exports.durableObject({ storage: "sqlite" }),
		},
		env: {
			ASSETS: bindings.assets(),
			...(aiWorker ? {
				PRACTICE: bindings.worker({ worker: aiWorker, exportName: "KodachiPractice" }),
				PRACTICE_LIMIT: bindings.rateLimit({ namespace: "1261", simple: { limit: 30, period: 60 } }),
			} : {}),
			WASM_BUCKET: bindings.r2({ name: "kodachi-wasm" }),
			SIGNALING_ROOM: bindings.durableObject({
				worker: "kodachi",
				exportName: "SignalingRoom",
			}),
			TURN_KEY_ID: bindings.secret(),
			TURN_API_TOKEN: bindings.secret(),
		},
	},
});
