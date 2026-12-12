import { bindings, defineConfig, exports } from "cf/config";
import * as entrypoint from "./src/index.ts" with { type: "cf-worker" };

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
