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

export function showPool(deck, catalog, maxPool) {
  const [hero, ...pool] = deck.split(" ");
  document.querySelector("#deck-hero").textContent = catalog[hero].name;
  setText(document.querySelector("#deck-count"), `プール ${pool.length} / ${maxPool} 枚`);
  const counts = new Map();
  for (const id of pool) counts.set(id, (counts.get(id) ?? 0) + 1);
  const list = document.querySelector("#deck-cards");
  list.replaceChildren();
  for (const [id, count] of counts) {
    const card = catalog[id];
    const row = document.createElement("li");
    const pitch = document.createElement("span");
    pitch.dataset.pitch = card.pitch ?? "";
    setText(pitch, ["—", "赤", "黄", "青"][card.pitch ?? 0]);
    const copies = document.createElement("b");
    copies.textContent = "×" + count;
    row.append(pitch, card.name, copies);
    list.append(row);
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
