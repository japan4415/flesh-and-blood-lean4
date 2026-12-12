import { copyFile, mkdir, rm } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";

const scriptDir = path.dirname(fileURLToPath(import.meta.url));
const cfRoot = path.resolve(scriptDir, "..");
const repoRoot = path.resolve(cfRoot, "..");
const srcStaticDir = path.join(repoRoot, "src", "fab_ai", "ui", "static");
const publicDir = path.join(cfRoot, "public");
const publicStaticDir = path.join(publicDir, "static");

await rm(publicDir, { recursive: true, force: true });
await mkdir(publicStaticDir, { recursive: true });

await copyFile(path.join(srcStaticDir, "index.html"), path.join(publicDir, "index.html"));
for (const asset of ["app.js", "styles.css"]) {
	await copyFile(path.join(srcStaticDir, asset), path.join(publicStaticDir, asset));
}

console.log(`Prepared Cloudflare Workers static assets in ${publicDir}`);
