type Target = {
	worker: string;
	container: string;
	bucket: string;
	domain?: string;
	maxInstances: number;
};

const preview: Target = {
	worker: "ai-preview",
	container: "ai-preview-engine",
	bucket: "ai-preview-records",
	maxInstances: 1,
};

export function buildTarget(raw?: string): Target {
	if (raw === undefined) return preview;
	let value;
	try {
		value = JSON.parse(raw);
	} catch {
		throw new Error("Invalid deployment target JSON");
	}
	const name = /^[a-z][a-z0-9-]{1,61}[a-z0-9]$/;
	const host = /^(?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z]{2,63}$/;
	if (!value || ![value.worker, value.container, value.bucket].every(
		item => typeof item === "string" && name.test(item) && !item.startsWith("ai-preview")
	) || typeof value.domain !== "string" || !host.test(value.domain)
		|| !Number.isSafeInteger(value.maxInstances) || value.maxInstances < 1) {
		throw new Error("Invalid deployment target");
	}
	const { worker, container, bucket, domain, maxInstances } = value;
	return { worker, container, bucket, domain, maxInstances };
}
