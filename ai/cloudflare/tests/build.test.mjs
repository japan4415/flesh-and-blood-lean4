import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { prepare, sourceDigest, validate } from "../scripts/build-ci.mjs";
import { buildTarget } from "../scripts/target.ts";

const target = {
	worker: "demo-app", container: "demo-engine", domain: "demo.example.org",
	bucket: "demo-records", maxInstances: 2,
};
const sha = bytes => createHash("sha256").update(bytes).digest("hex");

test("preview is isolated and incomplete production settings fail closed", async () => {
	assert.equal(buildTarget().domain, undefined);
	assert.equal(buildTarget().worker, "ai-preview");
	for (const change of [{ domain: "" }, { maxInstances: 0 }, { worker: "ai-preview" },
		{ bucket: "ai-preview-records" }, { container: null }]) {
		assert.throws(() => buildTarget(JSON.stringify({ ...target, ...change })));
	}
	await assert.rejects(prepare({}), /Missing deployment/);
	await assert.rejects(prepare({ FAB_DEPLOY_TARGET: JSON.stringify(target) }), /Missing deployment/);
	assert.throws(() => buildTarget("sensitive"), /^Error: Invalid deployment target JSON$/);
});

test("even a pinned file must be an x86-64 executable", () => {
	for (const bytes of [Buffer.alloc(1), Buffer.alloc(64)]) {
		assert.throws(() => validate(bytes, sha(bytes)), /executable/);
	}
});

test("only stage a verified binary for the current Lean inputs", async t => {
	const dir = await mkdtemp(join(tmpdir(), "bridge-test-"));
	t.after(() => rm(dir, { recursive: true, force: true }));
	for (const name of ["Fab", "FabBridge", "FabCards", "FabDriver"]) {
		await mkdir(join(dir, name));
		await writeFile(join(dir, name + ".lean"), "");
	}
	for (const name of ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]) {
		await writeFile(join(dir, name), "");
	}
	const binary = Buffer.alloc(64);
	binary.write("7f454c460201", "hex");
	binary.writeUInt16LE(3, 16);
	binary.writeUInt16LE(62, 18);
	const pin = { source: await sourceDigest(dir), sha256: sha(binary) };
	const env = {
		FAB_DEPLOY_TARGET: JSON.stringify(target),
		FAB_BRIDGE_READER: "dummy",
		FAB_BRIDGE_PIN: JSON.stringify(pin),
	};
	const file = join(dir, "ai/cloudflare/.bridge/fab-env-server");
	assert.deepEqual(await prepare(env, async (reader, hash) => {
		assert.equal(reader, "dummy");
		assert.equal(hash, pin.sha256);
		return binary;
	}, dir), target);
	await assert.rejects(prepare(env, async () => Buffer.alloc(64), dir), /SHA-256/);
	assert.deepEqual(await readFile(file), binary);
	await writeFile(join(dir, "FabCards", "New.lean"), "changed");
	await assert.rejects(prepare(env, assert.fail, dir), /stale/);
});
