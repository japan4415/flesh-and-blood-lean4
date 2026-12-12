// Offline promotion only. Never pass R2 write access to the application build.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { gzipSync } from "node:zlib";
import { sourceDigest, sourcePaths, validate } from "./build-ci.mjs";

const root = fileURLToPath(new URL("../../../", import.meta.url));
const sha = bytes => createHash("sha256").update(bytes).digest("hex");

export async function importRelease(archive, expected, commit, output) {
	if (!/^[a-f0-9]{40}$/.test(commit) || !/^[a-f0-9]{64}$/.test(expected) || !output) {
		throw new Error("Expected archive, approved SHA-256, full release commit and output directory");
	}
	const input = await readFile(archive);
	if (sha(input) !== expected) throw new Error("Unapproved archive");
	// Read only these two files, never extract the downloaded archive into the checkout.
	const member = name => execFileSync("tar", ["-xzOf", "-", name], {
		input, maxBuffer: 512 << 20,
	});
	const version = JSON.parse(member("version.json"));
	if (version.commit !== commit || version.platform !== "linux-x86_64") {
		throw new Error("Unexpected release version or platform");
	}
	const binary = member("fab-env-server");
	const sha256 = version.sha256?.["fab-env-server"];
	validate(binary, sha256);

	// Bind the pin to the released sources, even when importing from a later checkout.
	const dir = await mkdtemp(join(tmpdir(), "release-inputs-"));
	try {
		const sources = execFileSync("git", ["archive", commit, "--", ...sourcePaths],
			{ cwd: root, maxBuffer: 64 << 20 });
		execFileSync("tar", ["-xf", "-", "-C", dir], { input: sources });
		const source = await sourceDigest(dir);
		if (source !== await sourceDigest()) throw new Error("Stale release inputs");
		await writeFile(join(output, sha256 + ".gz"), gzipSync(binary), { flag: "wx" });
		return { source, sha256 };
	} finally {
		await rm(dir, { recursive: true, force: true });
	}
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
	console.log(JSON.stringify(await importRelease(...process.argv.slice(2))));
}
