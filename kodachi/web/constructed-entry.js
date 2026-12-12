const url = new URL(location.href);
const enabled = url.pathname.replace(/\/$/, "") === "/silver-age" &&
  document.querySelector('meta[name="fab-practice"]') && !url.searchParams.has("room");
const matches = enabled && document.querySelector('meta[name="fab-matches"]');
if (matches && url.searchParams.has("match")) {
  await import("./match.js");
} else if (enabled && url.searchParams.has("practice")) {
  await import("./practice.js");
} else {
  await import("./draft.js");
  document.querySelector("#match-link").hidden = !matches;
  document.querySelector("#practice-link").hidden = !enabled;
}
