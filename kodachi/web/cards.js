export async function loadCards() {
  const response = await fetch("/cards.json");
  if (!response.ok) throw new Error("カードカタログの読み込みに失敗しました。");
  return response.json();
}

// Limit automatic retries during a CDN outage. An explicit inspection can retry now.
const retryAfter = new Map();
const retryDelay = 15_000;

function newImage(url, lazy, priority) {
  const image = document.createElement("img");
  image.referrerPolicy = "no-referrer";
  image.decoding = "async";
  image.loading = lazy ? "lazy" : "eager";
  image.fetchPriority = priority;
  image.addEventListener("error", () => {
    if (retryAfter.size >= 128) retryAfter.delete(retryAfter.keys().next().value);
    retryAfter.set(url, performance.now() + retryDelay);
    image.remove();
  }, { once: true });
  image.addEventListener("load", () => retryAfter.delete(url), { once: true });
  image.src = url;
  return image;
}

// Only the previous board's images are reusable. Each copy needs its own node.
// Never retain the parent card, its state badges, or its action handlers.
export function collectImages(...regions) {
  const images = new Map();
  for (const region of regions) {
    for (const image of region.querySelectorAll(".card-media img")) {
      const url = image.getAttribute("src");
      if (!images.has(url)) images.set(url, []);
      images.get(url).push(image);
    }
  }
  return images;
}

export function cardMedia(card, lazy = false, { images, priority = "auto", retry = false } = {}) {
  const media = document.createElement("div");
  media.className = "card-media";
  const fallback = document.createElement("span");
  fallback.className = "card-fallback";
  fallback.textContent = card.number;
  fallback.setAttribute("aria-hidden", "true");
  media.append(fallback);
  const url = card.image;
  if (!url) return media;
  let image = images?.get(url)?.pop();
  if (image) {
    if (!lazy && image.loading === "lazy") image.loading = "eager";
    if (image.fetchPriority !== priority) image.fetchPriority = priority;
  } else {
    if (!retry && retryAfter.get(url) > performance.now()) return media;
    image = newImage(url, lazy, priority);
  }
  image.alt = card.name;
  media.append(image);
  return media;
}
