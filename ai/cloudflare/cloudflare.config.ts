import { bindings, defineConfig, defineContainer, defineWorker, exports } from "cf/config";
import * as entrypoint from "./src/entry.ts" with { type: "cf-worker" };

import { buildTarget } from "./scripts/target.ts";

declare const process: { env: { FAB_VERIFIED_TARGET?: string } };
const target = buildTarget(process.env.FAB_VERIFIED_TARGET);

const aiContainer = defineContainer({
	name: target.container,
	image: {
		dockerfile: "./Dockerfile",
		buildContext: "..",
	},
	instanceType: "standard-1",
	maxInstances: target.maxInstances,
});

const worker = defineWorker({
	name: target.worker,
	compatibilityDate: "2026-10-01",
	entrypoint,
	workersDev: false,
	...(target.domain ? { domains: [target.domain] } : {}),
	observability: {
		enabled: true,
	},
	assets: {
		htmlHandling: "drop-trailing-slash",
		notFoundHandling: "none",
		runWorkerFirst: ["/api/*", "/healthz"],
	},
	exports: {
		KodachiPractice: exports.worker(),
		FabAiSession: exports.durableObject({
			storage: "sqlite",
			container: aiContainer,
		}),
	},
	env: {
		FAB_MODEL_READER: bindings.secret(),
		FAB_SERVING_DECK: bindings.secret(),
		FAB_MODEL_RELEASE: bindings.secret(),
		ASSETS: bindings.assets(),
		STORAGE_BUCKET: bindings.r2({ name: target.bucket }),
		FAB_AI_SESSION: bindings.durableObject({
			worker: target.worker,
			exportName: "FabAiSession",
		}),
	},
});

export default defineConfig({
	worker,
	containers: [aiContainer],
});
