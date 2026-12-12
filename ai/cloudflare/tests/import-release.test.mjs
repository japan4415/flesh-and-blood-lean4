import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { gunzipSync } from "node:zlib";
import { sourceDigest } from "../scripts/build-ci.mjs";
import { importRelease } from "../scripts/import-release.mjs";

const sha = bytes => createHash("sha256").update(bytes).digest("hex");

test("promote only an independently pinned release with matching server bytes", async t => {
	const dir = await mkdtemp(join(tmpdir(), "import-test-"));
	t.after(() => rm(dir, { recursive: true, force: true }));
	const archive = join(dir, "release.tar.gz");
	const binary = Buffer.alloc(64);
	binary.write("7f454c460201", "hex");
	binary.writeUInt16LE(3, 16);
	binary.writeUInt16LE(62, 18);
	const commit = execFileSync("git", ["rev-parse", "HEAD"], { encoding: "utf8" }).trim();
	const version = { commit, platform: "linux-x86_64", sha256: { "fab-env-server": sha(binary) } };
	await writeFile(join(dir, "version.json"), JSON.stringify(version));
	async function pack(bytes) {
		await writeFile(join(dir, "fab-env-server"), bytes);
		execFileSync("tar", ["-czf", archive, "-C", dir, "version.json", "fab-env-server"]);
		return sha(await readFile(archive));
	}
	const hash = await pack(binary);
	await assert.rejects(importRelease(archive, "0".repeat(64), commit, dir), /Unapproved/);
	await assert.rejects(importRelease(archive, hash, "0".repeat(40), dir), /version/);
	const pin = await importRelease(archive, hash, commit, dir);
	assert.deepEqual(pin, { source: await sourceDigest(), sha256: sha(binary) });
	assert.deepEqual(gunzipSync(await readFile(join(dir, pin.sha256 + ".gz"))), binary);
	await assert.rejects(importRelease(archive, hash, commit, dir), /EEXIST/);
	await assert.rejects(importRelease(archive, await pack(Buffer.alloc(64)), commit, dir), /SHA-256/);
});
