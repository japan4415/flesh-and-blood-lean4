const url = new URL(location.href);
const enabled = url.pathname.replace(/\/$/, "") === "/silver-age" &&
  document.querySelector('meta[name="fab-practice"]') && !url.searchParams.has("room");
if (enabled && url.searchParams.has("practice")) {
  await import("./practice.js");
} else {
  await import("./draft.js");
  document.querySelector("#practice-link").hidden = !enabled;
}
