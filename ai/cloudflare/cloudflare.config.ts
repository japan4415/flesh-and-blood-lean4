import { bindings, defineConfig, defineContainer, defineWorker, exports } from "cf/config";
import * as entrypoint from "./src/index.ts" with { type: "cf-worker" };

const aiContainer = defineContainer({
	name: "ai-preview-engine",
	image: {
		dockerfile: "./Dockerfile",
		buildContext: "..",
	},
	instanceType: "standard-1",
	maxInstances: 1,
});

const worker = defineWorker({
	name: "ai-preview",
	compatibilityDate: "2026-10-01",
	entrypoint,
	workersDev: false,
	observability: {
		enabled: true,
	},
	assets: {
		htmlHandling: "drop-trailing-slash",
		notFoundHandling: "none",
		runWorkerFirst: ["/api/*", "/healthz"],
	},
	exports: {
		FabAiSession: exports.durableObject({
			storage: "sqlite",
			container: aiContainer,
		}),
	},
	env: {
		FAB_MODEL_READER: bindings.secret(),
		FAB_MODEL_RELEASE: bindings.secret(),
		ASSETS: bindings.assets(),
		STORAGE_BUCKET: bindings.r2({ name: "ai-preview-records" }),
		FAB_AI_SESSION: bindings.durableObject({
			worker: "ai-preview",
			exportName: "FabAiSession",
		}),
	},
});

export default defineConfig({
	worker,
	containers: [aiContainer],
});
