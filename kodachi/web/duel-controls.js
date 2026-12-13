import { t } from "./duel-language.js";

// Only dispatch actions whose corresponding button is currently available.
export const shortcuts = { pass: "P", defendDone: "D", confirm: "C", deselect: "Escape" };

export function shortcutAction(event, board, side) {
  if (!board || board.acting !== side || !["0", "1"].includes(side) ||
      !["-", "ongoing"].includes(board.result) || board.phase === "setup" || board.incompleteActions ||
      event.defaultPrevented || event.repeat || event.isComposing || event.keyCode === 229 ||
      event.ctrlKey || event.metaKey || event.altKey || event.shiftKey) return;
  const action = Object.keys(shortcuts).find(key => shortcuts[key].toLowerCase() === event.key.toLowerCase());
  if (action === "deselect") return action;
  if (action && board.actions.filter(move => move.action === action).length === 1) return action;
}

export function importantEvent(entries, cursor) {
  if (cursor == null) return;
  const fresh = entries.filter(entry => entry.id > cursor);
  const hit = fresh.findLast(entry => ["damage", "loss"].includes(entry.kind));
  const event = hit ?? fresh.findLast(entry => ["trigger", "gearDestroyed", "gain"].includes(entry.kind));
  if (event) return (event.own ? t("自分") : t("相手")) + " · " + event.label;
}

// Audio is initialized only by a user gesture. Gameplay must also work without Web Audio.
const settingsKey = "kodachi.duel.settings.v1";
export function defaultSettings() {
  return { scale: 100, volume: 50, sound: false, auto: false, hold: true, motion: true };
}

export function duelSettings() {
  const values = defaultSettings();
  try {
    const saved = JSON.parse(localStorage.getItem(settingsKey));
    if ([100, 110, 125].includes(saved?.scale)) values.scale = saved.scale;
    if (Number.isInteger(saved?.volume) && saved.volume >= 0 && saved.volume <= 100) values.volume = saved.volume;
    for (const key of ["sound", "auto", "hold", "motion"]) {
      if (typeof saved?.[key] === "boolean") values[key] = saved[key];
    }
  } catch { /* Storage may be blocked or corrupt. */ }
  return values;
}

export function saveDuelSettings(values) {
  try {
    if (values) localStorage.setItem(settingsKey, JSON.stringify(values));
    else localStorage.removeItem(settingsKey);
    return true;
  } catch { return false; }
}

export function notificationSound(toggle, level = () => 50) {
  let context;
  function unavailable() {
    toggle.checked = false;
    toggle.disabled = true;
    toggle.parentElement.title = t("このブラウザでは通知音を使えません");
  }
  function play(important) {
    if (!toggle.checked || !level() || context?.state !== "running") return;
    try {
      const tone = context.createOscillator();
      const volume = context.createGain();
      const now = context.currentTime;
      tone.frequency.value = important ? 440 : 740;
      volume.gain.setValueAtTime(0, now);
      volume.gain.linearRampToValueAtTime(.08 * level() / 50, now + .012);
      volume.gain.exponentialRampToValueAtTime(.0001, now + .21);
      tone.connect(volume).connect(context.destination);
      tone.start(now);
      tone.stop(now + .22);
    } catch { unavailable(); }
  }
  async function enable(preview) {
    if (!toggle.checked) return;
    try {
      context ??= new AudioContext();
      await context.resume();
      if (preview) play(false);
    } catch { unavailable(); }
  }
  toggle.addEventListener("change", () => enable(true));
  // Browsers require a user gesture before playing restored notifications.
  if (toggle.checked) {
    const activate = () => {
      if (context?.state !== "running") enable(false);
    };
    toggle.ownerDocument.addEventListener("click", activate);
    toggle.ownerDocument.addEventListener("keydown", activate);
  }
  return play;
}

export function connectionError(code, retry) {
  if (code === "410") return "対戦の有効期限が切れました。新しく対戦を開始してください。";
  if (code === "401") return "セッションが切れました。ページを再読み込みしてください。";
  if (code === "403") return "この席に接続できません。招待 URL と Cookie を確認してください。";
  if (code === "404") return "対戦が見つかりません。招待 URL を確認してください。";
  const next = retry ? "「再接続」で最新の状態を取得してください。" : "もう一度開始してください。";
  if (code === "429") return "利用上限に達しました。1分後に" + next;
  if (code === "409" || code === "stale") return "対戦状況が更新されました。" + next;
  if (code === "TimeoutError") return "応答がありません。" + next;
  return "通信が途切れました。" + next;
}
