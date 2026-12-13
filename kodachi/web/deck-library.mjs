import { cardMedia } from "./cards.js";
import { setText, uiOption } from "./page-text.js";
import { language } from "./duel-language.js";
// Keep only an ordered snapshot. Neither the original URL nor the pasted text
// (which may contain author names and comments) belongs in persistent storage.
export function deckLibrary(storage, roomPath, maxPool) {
  const key = "kodachi-decks-v1" + roomPath;
  const pattern = new RegExp(`^[A-Z0-9_]{1,64}(?: [A-Z0-9_]{1,64}){1,${maxPool}}$`);
  function list() {
    const entries = JSON.parse(storage.getItem(key) ?? "[]");
    if (!Array.isArray(entries) || !entries.every(item =>
      typeof item?.name === "string" && item.name.length <= 48 &&
      typeof item.deck === "string" && pattern.test(item.deck))) {
      throw new Error("保存したデッキを読み込めません。");
    }
    return entries;
  }
  function save(name, deck) {
    const entries = list();
    if (!name || name.length > 48 || !pattern.test(deck)) throw new Error("保存内容を確認してください。");
    if (entries.some(item => item.name === name)) throw new Error("同じ名前があります。別の名前を入力してください。");
    storage.setItem(key, JSON.stringify([{ name, deck }, ...entries]));
  }
  function remove(name, deck) {
    storage.setItem(key, JSON.stringify(list().filter(item => item.name !== name || item.deck !== deck)));
  }
  return { list, save, remove };
}

// Count copies in the pool only. Preserve first appearance and the original deck snapshot.
export function poolBreakdown(pool, catalog) {
  const copies = new Map();
  const pitches = new Map();
  for (const id of pool) {
    const pitch = catalog[id].pitch ?? 0;
    copies.set(id, (copies.get(id) ?? 0) + 1);
    pitches.set(pitch, (pitches.get(pitch) ?? 0) + 1);
  }
  return { copies, pitches };
}

function inspectCard(card) {
  const dialog = document.querySelector("#deck-detail");
  document.querySelector("#deck-detail-name").textContent = card.name;
  const art = document.querySelector("#deck-art");
  art.replaceChildren(cardMedia(card, false, { retry: true, priority: "high" }));
  const info = [card.number, ...(card.types ?? [])].filter(Boolean).join(" · ");
  setText(document.querySelector("#deck-detail-info"),
    info + " · " + (card.pitch ? "ピッチ " + card.pitch : "ピッチなし"),
    info + " · " + (card.pitch ? "Pitch " + card.pitch : "No pitch"));
  dialog.onclose = () => art.replaceChildren();
  dialog.showModal();
}

export function showPool(deck, catalog, maxPool) {
  const [hero, ...pool] = deck.split(" ");
  const heroButton = document.querySelector("#deck-hero");
  heroButton.textContent = catalog[hero].name;
  heroButton.onclick = () => inspectCard(catalog[hero]);
  setText(document.querySelector("#deck-count"), `プール ${pool.length} / ${maxPool} 枚`);
  const { copies, pitches } = poolBreakdown(pool, catalog);
  const list = document.querySelector("#deck-cards");
  const filters = document.querySelector("#deck-pitches");
  const colors = ["なし", "赤", "黄", "青"];
  list.replaceChildren();
  filters.replaceChildren();
  for (const [id, count] of copies) {
    const card = catalog[id];
    const row = document.createElement("li");
    const button = document.createElement("button");
    button.type = "button";
    button.setAttribute("aria-haspopup", "dialog");
    button.onclick = () => inspectCard(card);
    const pitch = document.createElement("span");
    row.dataset.pitch = card.pitch ?? 0;
    setText(pitch, card.pitch ? colors[card.pitch] ?? String(card.pitch) : "—");
    const amount = document.createElement("b");
    amount.textContent = "×" + count;
    button.append(pitch, card.name, amount);
    row.append(button);
    list.append(row);
  }
  // Put non-pitch cards last, including weapons and equipment.
  const values = [...pitches.keys()].sort((a, b) => (a || Infinity) - (b || Infinity));
  for (const value of [null, ...values]) {
    const button = document.createElement("button");
    button.type = "button";
    button.dataset.pitch = value ?? "all";
    button.setAttribute("aria-pressed", String(value === null));
    const label = document.createElement("span");
    setText(label, value === null ? "すべて" : colors[value] ?? String(value));
    const count = document.createElement("b");
    count.textContent = value === null ? pool.length : pitches.get(value);
    button.append(label, count);
    button.onclick = () => {
      for (const item of filters.children) item.setAttribute("aria-pressed", String(item === button));
      for (const row of list.children) row.hidden = value !== null && row.dataset.pitch !== String(value);
      list.scrollTop = 0;
    };
    filters.append(button);
  }
  list.scrollTop = 0;
}

export function setupLibrary(roomPath, maxPool, onLoad) {
  const saved = document.querySelector("#deck-saved");
  const remove = document.querySelector("#deck-remove");
  const save = document.querySelector("#deck-save");
  const name = document.querySelector("#deck-name");
  const status = document.querySelector("#deck-storage");
  let library;
  let entries;
  let checked;

  function update() {
    entries = library.list();
    saved.replaceChildren(uiOption(entries.length ? "保存済みから選ぶ" : "保存したデッキはありません", ""));
    for (const item of entries) saved.add(new Option(item.name, item.name));
    saved.disabled = !entries.length;
    remove.disabled = true;
  }
  try {
    library = deckLibrary(localStorage, roomPath, maxPool);
    update();
  } catch {
    saved.disabled = save.disabled = remove.disabled = true;
    setText(status, "保存データを読み込めません。この画面では保存せずに利用できます。");
  }
  document.querySelector("#constructed-deck").addEventListener("input", () => {
    saved.value = "";
    remove.disabled = true;
    name.value = "";
  });
  saved.onchange = () => {
    const item = entries.find(entry => entry.name === saved.value);
    remove.disabled = !item;
    if (!item) return;
    name.value = item.name;
    setText(status, "");
    onLoad(item.deck.split(" ").join("\n"));
  };
  remove.onclick = () => {
    const item = entries.find(entry => entry.name === saved.value);
    if (!item || !confirm(language === "en" ? `Delete “${item.name}” from this browser?` : `「${item.name}」をこのブラウザから削除しますか？`)) return;
    try {
      library.remove(item.name, item.deck);
      update();
      setText(status, "保存したデッキを削除しました。");
    } catch {
      setText(status, "削除できませんでした。ブラウザの設定を確認してください。");
    }
  };
  save.onclick = () => {
    if (!checked) return;
    if (!name.value.trim()) {
      setText(status, "保存名を入力してください。");
      name.focus();
      return;
    }
    try {
      library.save(name.value.trim(), checked);
      update();
      saved.value = name.value.trim();
      remove.disabled = false;
      setText(status, "このブラウザに保存しました。");
    } catch (error) {
      setText(status, error instanceof DOMException ? "保存できませんでした。空き容量と設定を確認してください。" : error.message);
    }
  };
  return (deck) => {
    checked = deck;
    document.querySelector("#deck-save-row").hidden = !deck;
    if (entries) setText(status, "");
  };
}
