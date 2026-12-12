import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdir, readdir, readFile, rename, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { gunzipSync } from "node:zlib";
import { AwsClient } from "aws4fetch";
import { buildTarget } from "./target.ts";

const root = fileURLToPath(new URL("../../../", import.meta.url));
const sha = bytes => createHash("sha256").update(bytes).digest("hex");
const digest = /^[a-f0-9]{64}$/;

const libraries = ["Fab", "FabCards", "FabDriver", "FabBridge"];
const config = ["lean-toolchain", "lake-manifest.json", "lakefile.toml"];
export const sourcePaths = [...config, ...libraries.flatMap(lib => [lib, lib + ".lean"])];

export async function sourceDigest(dir = root) {
	const files = [...config];
	for (const lib of libraries) {
		files.push(lib + ".lean");
		for (const path of await readdir(join(dir, lib), { recursive: true })) {
			if (path.endsWith(".lean")) files.push(join(lib, path));
		}
	}
	const inputs = [];
	for (const path of files.sort()) inputs.push([path, sha(await readFile(join(dir, path)))]);
	return sha(JSON.stringify(inputs));
}

export function validate(binary, expected) {
	if (sha(binary) !== expected) throw new Error("Bridge SHA-256 mismatch");
	if (binary.length < 64 || binary.toString("hex", 0, 6) !== "7f454c460201"
		|| ![2, 3].includes(binary.readUInt16LE(16)) || binary.readUInt16LE(18) !== 62) {
		throw new Error("Expected an x86_64 Linux executable");
	}
}

function parse(raw) {
	try {
		return JSON.parse(raw);
	} catch {
		throw new Error("Missing or malformed bridge configuration");
	}
}

async function download(raw, hash) {
	const { account, bucket, access_key, secret_key, session_token } = parse(raw) ?? {};
	if (![account, bucket, access_key, secret_key].every(item => typeof item === "string" && item)
		|| !/^[a-f0-9]{32}$/.test(account) || !/^[a-z0-9-]{3,63}$/.test(bucket)) throw new Error("Invalid bridge reader");
	const client = new AwsClient({
		accessKeyId: access_key, secretAccessKey: secret_key, sessionToken: session_token,
		service: "s3", region: "auto", retries: 2,
	});
	const url = `https://${account}.r2.cloudflarestorage.com/${bucket}/linux-amd64/${hash}.gz`;
	const response = await client.fetch(url, { redirect: "error" });
	if (!response.ok) throw new Error(`Bridge storage HTTP ${response.status}`);
	return gunzipSync(Buffer.from(await response.arrayBuffer()), { maxOutputLength: 512 << 20 });
}

export async function prepare(env, fetchBinary = download, dir = root) {
	if (!env.FAB_DEPLOY_TARGET || !env.FAB_BRIDGE_READER) throw new Error("Missing deployment settings");
	const target = buildTarget(env.FAB_DEPLOY_TARGET);
	const pin = parse(env.FAB_BRIDGE_PIN);
	if (typeof pin?.sha256 !== "string" || !digest.test(pin.sha256) || pin.source !== await sourceDigest(dir)) {
		throw new Error("Missing or stale bridge pin");
	}
	const binary = await fetchBinary(env.FAB_BRIDGE_READER, pin.sha256);
	validate(binary, pin.sha256);
	const staging = join(dir, "ai/cloudflare/.bridge");
	await mkdir(staging, { recursive: true });
	const temp = join(staging, `bridge-${process.pid}`);
	await writeFile(temp, binary, { flag: "wx", mode: 0o755 });
	await rename(temp, join(staging, "fab-env-server"));
	return target;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
	const target = await prepare(process.env);
	const env = { ...process.env, FAB_VERIFIED_TARGET: JSON.stringify(target) };
	delete env.FAB_BRIDGE_READER;
	execFileSync("npm", ["run", "build"], { env, stdio: "inherit" });
}
