import { choiceText } from "./choice-text.js";
import { language, onLanguageChange, setDuelLanguage, t } from "./duel-language.js";
import { shortcuts, shortcutAction, importantEvent, notificationSound, defaultSettings, duelSettings, saveDuelSettings } from "./duel-controls.js";
import { duelDetails, handDecision } from "./duel-details.js";
import { cardMedia, collectImages } from "./cards.js";

const zones = {
  hero: "ヒーロー", weapon: "武器", head: "頭", chest: "胴", arms: "腕", legs: "脚",
  permanent: "場", deck: "山札", hand: "手札", arsenal: "アーセナル", pitch: "ピッチ",
  graveyard: "墓地", banished: "追放", inventory: "取得カードと支給品", soul: "ソウル",
  chain: "戦闘チェーン", stack: "解決待ち",
  inspection: "確認したカード（自分のみ）",
};

export const actionLabels = {
  "play-right": "右側をプレイ", meld: "両側をプレイ（Meld）",
  first: "先攻", equip: "装備する", deck: "デッキに入れる", ready: "デッキを確定",
  fill: "30枚まで自動で入れる", pass: "パス", play: "プレイ", instant: "インスタントでプレイ",
  attack: "攻撃", ability: "能力", defend: "防御", defendDone: "防御を確定", pitch: "ピッチ",
  cancel: "プレイを取り消す", mode: "モード", nameCard: "カード名を宣言", heroTarget: "ヒーローを対象にする",
  copyHeroTarget: "コピー先",
  weaponTarget: "武器を対象にする", objectTarget: "対象にする",
  yes: "実行する", no: "見送る", resources: "追加リソース",
  handToDeck: "デッキに戻す", discard: "捨てる", select: "選ぶ", confirm: "選択を確定",
  destroySelect: "破壊するカードに選ぶ",
  returnDefender: "手札に戻す",
  handCost: "コストに使う", graveCost: "コストで追放する", top: "山札の上へ", bottom: "山札の下へ",
  arsenal: "アーセナルに置く", skipArsenal: "アーセナルに置かない", pitchReturn: "山札の下へ戻す",
  concede: "投了", triggerStart: "誘発の開始席", trigger: "誘発効果", graveTarget: "墓地から選ぶ",
  offerDraw: "引き分けを提案", acceptDraw: "引き分けを承諾", declineDraw: "引き分けを断る",
  triggerLivingTarget: "秘術ダメージの対象にする", triggerNoTarget: "対象を選ばない",
  arcaneFirst: "この対象から処理する", replacement: "置換効果", choose: "選ぶ",
  variableArcaneBarrier: "Arcane Barrier X を使う", arcaneBarrierAmount: "Arcane Barrier の支払い",
  rerollStart: "振り直しの開始席", reroll: "破壊して振り直す", keepDice: "振り直さない",
};

const phases = { startPhase: "開始フェーズ", actionPhase: "アクション", endPhase: "終了フェーズ" };
const results = { win: "勝利", loss: "敗北", draw: "引き分け", truncated: "対戦上限に到達" };
const equipment = ["head", "chest", "arms", "legs", "weapon"];
const battlefield = ["hero", "permanent", "arsenal"];
const piles = ["deck", "graveyard", "pitch", "banished", "soul"];
const primaryActions = ["ready", "pass", "defendDone", "confirm", "skipArsenal"];

export function decodeDuel(data) {
  if (!data || !Number.isSafeInteger(data.seat) || data.seat < 1 || data.seat > 8 ||
      !Number.isSafeInteger(data.revision) || data.revision < 0 || typeof data.board !== "string" ||
      !Array.isArray(data.heroes) || !data.heroes.every((hero) => typeof hero === "string") ||
      (data.selected !== undefined && typeof data.selected !== "string")) return undefined;
  if (!data.board) return data;
  const [header, ...rows] = data.board.split("\n");
  const [kind, phase, turn, active, acting, life, opponentLife, resources, points, chi, result] = header.split("\t");
  if (kind !== "v" || !phase) return undefined;
  const board = { phase: phase.split(".").at(-1), turn, active, acting, life, opponentLife,
    resources, points, chi, result, zones: {}, actions: [] };
  for (const row of rows) {
    const [type, ...fields] = row.split("\t");
    if (type === "z") {
      const [name, count, cards] = fields;
      if (!Object.hasOwn(zones, name.split(".").at(-1)) || !Number.isSafeInteger(Number(count)) ||
          typeof cards !== "string") continue;
      board.zones[name] = { count: Number(count), cards: cards ? cards.split(" ").map((token) => {
        const [id, card] = token.split(":");
        return { id, card };
      }) : [] };
    } else if (type === "b" || type === "h") {
      (board.duelDetails ??= []).push(row);
    } else if (type === "l") {
      (board.duelLog ??= []).push(row);
    } else if (type === "u") {
      const [kind, first, second, extra = ""] = fields;
      if (![first, second].every(value => /^\d+$/.test(value) && Number.isSafeInteger(Number(value)))) continue;
      if (kind === "selection" && Number(first) <= Number(second) && ["true", "false"].includes(extra)) {
        board.progress = { kind, count: Number(first), limit: Number(second), automatic: extra === "true" };
      } else if (kind === "payment") {
        const gains = {};
        for (const token of extra.split(" ")) {
          if (!/^\d+:\d+:\d+$/.test(token)) continue;
          const [id, resources, chi] = token.split(":");
          gains[id] = { resources: Number(resources), chi: Number(chi) };
        }
        board.progress = { kind, resources: Number(first), chi: Number(second), gains };
      }
    } else if (type === "c") {
      const [attack, defense, step, damage] = fields;
      board.combat = { attack, defense, step, damage };
    } else if (type === "d") {
      const [roller, faces = ""] = fields;
      const rolls = faces.split(" ");
      if (/^[0-7]$/.test(roller) && rolls.every((face) => /^[1-6]$/.test(face))) {
        board.dice = { roller, rolls };
      }
    } else if (type === "a") {
      const [index, action, object, card, detail = ""] = fields;
      if (Object.hasOwn(actionLabels, action) && object && card &&
          /^\d+$/.test(index) && Number.isSafeInteger(Number(index))) {
        board.actions.push({ index: Number(index), action, object, card, detail });
      } else {
        // An older client may not understand every choice in a newer WASM frame.
        board.incompleteActions = true;
      }
    }
  }
  // A search may expose eligible cards only on the acting seat's legal moves.
  if (board.progress?.kind === "selection" && !board.zones.inspection) {
    const visible = new Set(Object.entries(board.zones)
      .filter(([name]) => !name.endsWith(".deck"))
      .flatMap(([, zone]) => zone.cards.map(item => item.id)));
    const cards = board.actions.filter(move => ["select", "discard"].includes(move.action) &&
      move.card !== "-" && !visible.has(move.object)).map(move => ({ id: move.object, card: move.card }));
    if (cards.length) board.zones.inspection = { count: cards.length, cards };
  }
  return { ...data, board };
}

// Both the WASM text protocol and the numeric practice API feed this view.
export function statText(value) {
  if (value === "?") return t("非公開");
  if (value == null || value === "" || value === "-") return t("未確定");
  if (typeof value !== "number" && typeof value !== "string") return t("取得失敗");
  return /^-?\d+$/.test(String(value)) ? String(value) : t("取得失敗");
}

// Chi covers strict chi first. Generic resources cannot cover a strict chi deficit.
export function paymentSummary(board, id) {
  const cost = board.progress;
  if (cost?.kind !== "payment") return;
  const gain = id == null ? { resources: 0, chi: 0 } : cost.gains?.[id];
  if (!gain || ![board.resources, board.chi, cost.resources, cost.chi, gain.resources, gain.chi]
    .every(value => /^\d+$/.test(statText(value)) && Number.isSafeInteger(Number(value)))) return;
  const chi = Number(board.chi) + gain.chi;
  const energy = Number(board.resources) + gain.resources + chi;
  const required = cost.resources + cost.chi;
  const chiMissing = Math.max(0, cost.chi - chi);
  const missing = Math.max(chiMissing, required - energy);
  const covered = required - missing;
  return { required, covered, missing, surplus: energy - covered, chiMissing };
}

export function selectionSummary(board) {
  const progress = board.progress;
  if (progress?.kind !== "selection" || !progress.limit) return;
  const count = (language === "en" ? `Selected ${progress.count} / ${progress.limit}` : `選択 ${progress.count} / ${progress.limit} 枚`);
  if (!board.actions.length) return count;
  const canConfirm = board.actions.some(move => move.action === "confirm");
  const condition = progress.automatic ? t("最後の1枚で自動確定") : canConfirm ? t("確定できます") : t("選択を続けてください");
  return `${count} · ${condition}`;
}

export function combatDifference({ attack, defense }) {
  if (![attack, defense].every(value => /^-?\d+$/.test(statText(value)) && Number.isSafeInteger(Number(value)))) {
    return t("未確定");
  }
  const difference = Number(attack) - Number(defense);
  return difference > 0 ? "+" + difference : String(difference);
}

const combatSteps = ["攻撃", "防御", "リアクション", "解決待ち"];

export function combatStatus({ step, damage }) {
  const stage = [["layer", "attack"], ["defend"], ["reaction"], ["damage", "resolution", "close"]]
    .findIndex(group => group.includes(step));
  const value = statText(damage);
  const known = stage >= 0 && /^\d+$/.test(value) && Number.isSafeInteger(Number(value));
  return {
    stage, known, label: t(stage === 3 ? "実績" : "見込"),
    title: t(stage === 3 ? "ダメージ実績" : "ダメージ見込み"),
    value: known ? value : t("未確定"),
  };
}

const autoPassDelay = 1800;
const isMatchOption = move => move.action === "concede" || move.action === "offerDraw";

export function automaticPass(board, side, holdReactions) {
  if (!board || board.acting !== side || !["0", "1"].includes(side) ||
      !Object.hasOwn(phases, board.phase) || !["-", "ongoing"].includes(board.result) ||
      board.incompleteActions || board.zones.inspection || board.dice) return;
  if (holdReactions && (board.combat || board.zones.chain?.count !== 0 || board.zones.stack?.count !== 0)) return;
  const moves = board.actions.filter(move => !isMatchOption(move));
  const [pass] = moves;
  if (moves.length === 1 && pass.action === "pass" && pass.object === "-" &&
      Number.isSafeInteger(pass.index) && pass.index >= 0) return pass.index;
}

// Only name a decision when the legal actions identify it.
const choicePrompts = {
  discard: "捨てるカードを選択", handToDeck: "山札に戻すカードを選択",
  handCost: "コストに使うカードを選択", graveCost: "コストに使うカードを選択",
  mode: "モードを選択", replacement: "置換効果を選択", trigger: "誘発効果を選択",
  resources: "追加リソースを選択", top: "カードの順序を選択", yes: "実行するか選択",
  nameCard: "宣言するカード名", copyHeroTarget: "対象を選択", triggerLivingTarget: "対象を選択",
};

export function decisionPrompt(board, side) {
  if (board.acting === "-") return board.zones.stack?.count ? t("解決待ち") : t("操作待ち");
  if (board.acting !== side) return t("相手が操作中");
  const actions = new Set(board.actions.map(move => move.action));
  if (!actions.size) return t("操作なし");
  if (actions.has("pitch")) return t("ピッチするカードを選択");
  if (actions.has("defendDone")) return t("防御を選択・確定");
  if (actions.has("arsenal")) return t("アーセナルを選択");
  if (actions.has("pitchReturn")) return t("戻す順番を選択");
  if (["heroTarget", "objectTarget", "weaponTarget", "graveTarget"].some(key => actions.has(key))) {
    return t("対象を選択");
  }
  if (actions.has("select") || actions.has("destroySelect")) {
    return actions.has("confirm") ? t("カードを選択・確定") : t("カードを選択");
  }
  for (const action of actions) {
    if (Object.hasOwn(choicePrompts, action)) return t(choicePrompts[action]);
  }
  if (actions.has("pass")) {
    if ([...actions].every(key => ["pass", "concede", "offerDraw"].includes(key))) return t("パスを確認");
    if (board.combat || board.zones.stack?.count) return t("応答またはパス");
  }
  return t("行動を選択");
}

const logLabels = {
  gearDestroyed: "装備破壊", play: "使用宣言", cancel: "宣言取消", activate: "能力起動", trigger: "誘発", resolve: "解決",
  draw: "ドロー", pitch: "ピッチ", attack: "攻撃", defend: "防御",
  damage: "ダメージ", gain: "ライフ回復", loss: "ライフ喪失", token: "トークン生成",
};

// Replace the window on every observation. Never infer events from hidden zone changes.
export function duelHistory(board, side) {
  const entries = [];
  if (!Array.isArray(board?.duelLog)) return entries;
  for (const row of board.duelLog.slice(-48)) {
    if (typeof row !== "string") continue;
    const [tag, id, turn, player, kind, card, amount, extra] = row.split("\t");
    if (tag !== "l" || extra !== undefined || !Object.hasOwn(logLabels, kind) || !/^[01]$/.test(player) ||
        ![id, turn, amount].every(n => /^\d+$/.test(n) && Number.isSafeInteger(+n)) ||
        +id <= (entries.at(-1)?.id ?? 0)) continue;
    const own = player === (board.logSide ?? side);
    const label = t(logLabels[kind]) + (["damage", "loss", "gain"].includes(kind) ? " " + amount : "");
    const face = ["draw", "damage", "gain", "loss"].includes(kind) || card === "-" ? undefined : card;
    entries.push({ id: +id, turn: +turn, own, kind, label, card: face });
  }
  return entries;
}

export function cardStatus(item) {
  if (!item.card || item.card === "?" || item.card === "-") return [];
  if (item.destroyed === true) return [t("破壊済み")];
  const labels = [];
  if (item.faceDown === true) labels.push(t("裏向き"));
  if (item.tapped) labels.push(t("タップ済み"));
  if (item.used) labels.push(t("使用済み"));
  if (item.defense != null) labels.push(t("防御 ") + statText(item.defense));
  else if (item.minusDefense > 0) labels.push(t("防御 −") + statText(item.minusDefense));
  return labels;
}

function node(tag, label, className) {
  const element = document.createElement(tag);
  if (label != null) element.textContent = label;
  if (className) element.className = className;
  return element;
}

export function createDuelBoard(submit, { standalone = false, minDeck = 30, exactDeck = false } = {}) {
  const panel = document.querySelector("#duel");
  const status = document.querySelector("#duel-status");
  const seats = document.querySelector("#duel-seats");
  const notice = document.querySelector("#duel-feedback");
  const controls = document.querySelector("#duel-controls");
  const grid = document.querySelector("#duel-board");
  const hand = document.querySelector("#duel-hand");
  // Persistent controls keep their listeners and checked state across language changes.
  const bindings = [];
  function bind(element, label, attribute) {
    bindings.push(() => {
      if (attribute) element.setAttribute(attribute, t(label));
      else element.textContent = t(label);
    });
    return element;
  }
  const jumps = node("nav", "", "duel-jumps");
  bind(jumps, "対戦中の移動", "aria-label");
  status.after(jumps);
  for (const [label, region] of [["手札へ", hand], ["操作へ", controls], ["盤面へ", grid]]) {
    const jump = bind(node("button"), label);
    jump.type = "button";
    jump.addEventListener("click", () => {
      cancelPass();
      const target = [...region.querySelectorAll("button:enabled, input:enabled, summary")]
        .find(item => item.getClientRects().length);
      if (target) target.focus();
      else if (region.getClientRects().length) {
        region.tabIndex = -1;
        region.focus();
      } else status.focus();
    });
    jumps.append(jump);
  }
  const previewTitle = document.querySelector("#duel-preview-title");
  const previewImage = document.querySelector("#duel-preview-image");
  const inspect = document.querySelector("#duel-inspect");
  const inspectTitle = document.querySelector("#duel-inspect-title");
  const inspectImage = document.querySelector("#duel-inspect-image");
  let catalog = {};
  let current;
  let paused = false;
  let pending = false;
  let submitted = false;
  let confirming;
  let selectedCard;
  let previewedId;
  let replayCard;
  let passTimer;
  let aiThinking;
  let lastEvent;
  let replay = false;

  let settings = duelSettings();
  const soundLabel = node("label", "", "duel-sound");
  const sound = node("input");
  sound.type = "checkbox";
  soundLabel.append(sound, bind(node("span"), "通知音"));
  sound.checked = settings.sound;
  soundLabel.addEventListener("pointerdown", cancelPass);
  const chime = notificationSound(sound, () => settings.volume);

  let feedback;
  function showFeedback(message) {
    feedback = message;
    notice.textContent = message?.() ?? "";
  }

  function notify(previous, restored) {
    const board = current.board;
    if (!board || paused || pending || replay) return;
    const entries = duelHistory(board, side());
    const cursor = restored ? undefined : lastEvent;
    const event = importantEvent(entries, cursor);
    lastEvent = entries.at(-1)?.id ?? 0;
    const own = board.acting === side() && board.actions.length > 0;
    const returned = own && (previous?.board?.acting !== side() || current.revision > previous.revision + 1);
    if (restored) showFeedback(() => t("再接続しました。最新の盤面を表示しています。"));
    else if (event) showFeedback(() => importantEvent(duelHistory(current.board, side()), cursor));
    if (event || returned) chime(Boolean(event));
  }

  const preferences = node("div", "", "duel-pass-settings");
  preferences.style.setProperty("--pass-delay", autoPassDelay + "ms");
  function preference(text, checked) {
    const label = node("label");
    const input = node("input");
    input.type = "checkbox";
    input.checked = checked;

    label.append(input, bind(node("span"), text));
    preferences.append(label);
    return input;
  }
  const auto = preference("自動パス", settings.auto);
  const hold = preference("戦闘・解決待ちで停止", settings.hold);
  const autoLabel = auto.nextElementSibling;
  autoLabel.setAttribute("role", "status");

  const log = node("section", "", "duel-log");
  const list = node("ol");
  const motion = node("input");
  motion.type = "checkbox";
  const reducedMotion = matchMedia("(prefers-reduced-motion: reduce)");
  const dialog = bind(node("dialog", "", "duel-settings"), "対戦設定", "aria-label");
  const openSettings = bind(button("", "inspect", () => dialog.showModal()), "設定");
  openSettings.className = "duel-settings-open";
  openSettings.setAttribute("aria-haspopup", "dialog");
  openSettings.addEventListener("pointerdown", cancelPass);
  seats.after(openSettings);
  const header = node("header");
  header.append(bind(node("h3"), "対戦設定"), bind(button("", "inspect", () => dialog.close()), "閉じる"));
  const scale = node("select");
  for (const value of [100, 110, 125]) scale.append(new Option(value + "%", value));
  const scaleLabel = node("label");
  scaleLabel.append(bind(node("span"), "表示倍率"), scale);
  const volume = node("input");
  volume.type = "range";
  const level = node("span");
  const volumeLabel = node("label");
  volumeLabel.append(bind(node("span"), "音量"), volume, level);
  const saved = node("div");
  saved.setAttribute("role", "status");
  const reset = bind(button("", "inspect", () => {
    cancelPass();
    settings = defaultSettings();
    applySettings();
    persist(true);
  }), "初期状態に戻す");
  dialog.append(header, scaleLabel, soundLabel, volumeLabel,
    bind(node("small"), "自動パス・停止条件・移動演出も初期化します。"), reset, saved);
  panel.append(dialog);

  // Restoring a preference never authorizes a move on a fresh or resumed board.
  let manualFirst = true;
  function updateAutoLabel() {
    autoLabel.textContent = t(auto.checked && manualFirst ? "自動パス（初回は手動）" : "自動パス");
  }
  function applySettings() {
    scale.value = String(settings.scale);
    panel.dataset.scale = scale.value;
    volume.value = String(settings.volume);
    level.textContent = volume.value + "%";
    sound.checked = settings.sound && !sound.disabled;
    motion.checked = settings.motion && !reducedMotion.matches;
    auto.checked = settings.auto;
    hold.checked = settings.hold;
    updateAutoLabel();
  }
  function persist(clear = false) {
    const ok = saveDuelSettings(clear ? undefined : settings);
    saved.textContent = ok ? (clear ? t("対戦設定を初期化しました") : "") : t("設定を保存できません");
  }
  applySettings();
  reducedMotion.addEventListener("change", () => {
    motion.checked = settings.motion && !reducedMotion.matches;
  });
  for (const [key, input] of Object.entries({ sound, motion, auto, hold })) {
    input.addEventListener("change", () => {
      settings[key] = input.checked;
      persist();
      if (input === auto) {
        manualFirst = false;
        updateAutoLabel();
      }
      if (input === auto || input === hold) schedulePass();
    });
  }
  scale.addEventListener("change", () => {
    settings.scale = Number(scale.value);
    panel.dataset.scale = scale.value;
    persist();
  });
  volume.addEventListener("input", () => {
    settings.volume = volume.valueAsNumber;
    level.textContent = volume.value + "%";
    persist();
  });
  volume.addEventListener("change", () => chime(false));
  const setting = node("label");
  setting.append(motion, bind(node("span"), "移動演出"));
  const heading = node("div");
  heading.append(bind(node("strong"), "対戦ログ"), setting);
  log.append(heading, list);
  controls.after(log);
  log.addEventListener("focusin", cancelPass);
  log.addEventListener("pointerdown", cancelPass);
  const drawer = node("dialog", "", "duel-log-drawer");
  bind(drawer, "対戦ログ", "aria-label");
  drawer.append(bind(button("", "inspect", () => drawer.close()), "閉じる"));
  panel.append(drawer);
  const openLog = button("", "inspect", () => {
    drawer.append(log);
    drawer.showModal();
    list.scrollTop = list.scrollHeight;
  });
  bind(openLog, "ログ");
  openLog.className = "duel-log-open";
  log.hidden = openLog.hidden = true;
  seats.after(openLog);
  drawer.addEventListener("close", () => {
    controls.after(log);
    list.scrollTop = list.scrollHeight;
  });

  const details = node("dialog", "", "duel-details");
  bind(details, "効果と攻防の内訳", "aria-label");
  const headingBar = node("header");
  headingBar.append(bind(node("h3"), "効果と攻防の内訳"), bind(button("", "inspect", () => details.close()), "閉じる"));
  const contents = node("div");
  details.append(headingBar, contents);
  panel.append(details);
  function showDetails() {
    details.showModal();
    details.scrollTop = 0;
  }
  const openDetails = button("", "inspect", showDetails);
  openDetails.hidden = true;
  openDetails.className = "duel-details-open";
  openDetails.setAttribute("aria-haspopup", "dialog");
  seats.after(openDetails);
  let badges = new Map();
  let gear = new Map();
  const toggle = node("button", "", "duel-language");
  toggle.type = "button";
  seats.before(toggle);
  bind(inspect.querySelector("button"), "閉じる");
  bind(controls, "対戦操作", "aria-label");
  bind(panel.querySelector(".duel-dock"), "カードと対戦操作", "aria-label");
  const title = panel.querySelector("#duel-title");
  if (title.textContent === "対戦") bind(title, "対戦");

  function refreshLanguage() {
    panel.lang = language;
    toggle.lang = language === "en" ? "ja" : "en";
    toggle.textContent = language === "en" ? "日本語" : "EN";
    toggle.setAttribute("aria-label", language === "en" ? "日本語に切り替える" : "Switch to English");
    for (const update of bindings) update();
    updateAutoLabel();
  }
  refreshLanguage();
  toggle.addEventListener("click", () => setDuelLanguage(toggle.lang));
  onLanguageChange(() => {
    cancelPass();
    const menuOpen = controls.querySelector(".duel-match-menu")?.open;
    const query = controls.querySelector(".duel-name-search")?.value;
    refreshLanguage();
    if (!current) return;
    previewedId = null;
    draw();
    if (current.board) renderLog();
    showFeedback(feedback);
    if (menuOpen) controls.querySelector(".duel-match-menu")?.setAttribute("open", "");
    updateStatus();
    const search = controls.querySelector(".duel-name-search");
    if (query && search) {
      search.value = query;
      search.dispatchEvent(new Event("input"));
    }
  });

  function renderDetails(board) {
    const data = duelDetails(board, side(), id => cardInfo(id).name);
    if (board?.combat) {
      const { attack, defense } = board.combat;
      const { stage, known, title, value } = combatStatus(board.combat);
      const description = !known ? t("ダメージは未確定です。攻防差だけでは判断できません。")
        : stage === 3 ? t("この攻撃で実際に与えたダメージです。")
        : t("今の状態で軽減などを反映した見込みです。防御やリアクションで変わります。");
      data.combat.unshift({
        title: t("攻防差"), value: combatDifference(board.combat),
        description: `${t("攻撃")} ${statText(attack)} − ${t("防御")} ${statText(defense)}`,
      }, { title, description, value });
    }
    badges = data.badges;
    gear = data.gear;
    // A destroyed object may already have left play. Use the public event, never an empty slot.
    const destroyed = duelHistory(board, side()).filter(entry => entry.kind === "gearDestroyed" && entry.card)
      .reverse().map(entry => ({
        title: cardInfo(entry.card).name, value: t("破壊済み"),
        description: (entry.own ? t("自分") : t("相手")) + " · T" + entry.turn,
      }));
    const count = data.effects.length + data.counters.length + gear.size + destroyed.length;
    openDetails.hidden = !count && !data.combat.length;
    openDetails.textContent = count ? t("効果・内訳 ") + count : t("攻防内訳");
    contents.replaceChildren();
    if (openDetails.hidden && details.open) details.close();
    for (const [label, rows] of [[t("攻防の内訳"), data.combat], [t("ヒーローと装備"), [...gear.values()]],
      [t("直近の装備・武器の破壊"), destroyed], [t("継続効果"), data.effects], [t("カウンター"), data.counters]]) {
      if (!rows.length) continue;
      const section = node("section");
      section.append(node("h4", label));
      for (const { title, description, value, expiry, notes } of rows) {
        const line = node("div", "", "duel-detail-row");
        line.append(node("strong", title), node("span", description));
        if (value != null) line.append(node("b", value));
        for (const note of notes ?? []) line.append(node("small", note));
        if (expiry) line.append(node("small", expiry));
        section.append(line);
      }
      contents.append(section);
    }
  }

  function renderLog(previous) {
    const entries = duelHistory(current.board, side());
    log.hidden = openLog.hidden = !entries.length;
    if (log.hidden && drawer.open) drawer.close();
    list.replaceChildren();
    const continuing = !replay && previous?.board && previous.seat === current.seat &&
      previous.round === current.round && previous.revision < current.revision;
    const last = continuing ? (duelHistory(previous.board, previous.side).at(-1)?.id ?? 0) : undefined;
    const changed = new Set();
    for (const { id, turn, own, kind, label, card } of entries) {
      const item = node("li");
      item.dataset.kind = kind;
      const who = own ? t("自分") : t("相手");
      const actor = node("span", who);
      actor.dataset.own = String(own);
      item.append(node("small", turn ? "T" + turn : t("準備")), actor, node("span", label));
      if (card) item.append(button(cardInfo(card).name, "inspect", () => openInspector(card)));
      list.append(item);
      if (last == null || id <= last || !motion.checked) continue;
      const player = own ? "self" : "opponent";
      if (kind === "pitch") changed.add(player + ".pitch");
      if (kind === "draw") changed.add(player + ".hand");
      if (kind === "attack" || kind === "defend") changed.add("chain");
    }
    list.scrollTop = list.scrollHeight;
    for (const key of changed) {
      panel.querySelector(`[data-zone="${key}"]`)?.classList.add("duel-arrival");
    }
  }

  function cancelPass() {
    if (passTimer === undefined) return;
    clearTimeout(passTimer);
    passTimer = undefined;
    autoLabel.textContent = t("自動パス");
    preferences.removeAttribute("data-scheduled");
  }

  function passCandidate() {
    if (manualFirst || replay || dialog.open || !current || !auto.checked || !preferences.isConnected || document.hidden ||
        paused || pending || submitted || selectedCard || confirming !== undefined ||
        inspect.open || drawer.open || details.open || panel.querySelector("details[open]")) return;
    return automaticPass(current.board, side(), hold.checked);
  }

  function schedulePass() {
    cancelPass();
    const index = passCandidate();
    if (index === undefined) return;
    const revision = current.revision;
    autoLabel.textContent = t("自動パス予定");
    preferences.toggleAttribute("data-scheduled", true);
    passTimer = setTimeout(() => {
      cancelPass();
      if (current?.revision === revision && passCandidate() === index) send({ index });
    }, autoPassDelay);
  }

  // Opening a card, pile or match menu defers this decision to the player.
  preferences.addEventListener("pointerdown", cancelPass);
  panel.addEventListener("click", event => {
    if (event.target.closest("summary, [data-action=inspect]")) cancelPass();
  }, true);
  document.addEventListener("visibilitychange", cancelPass);

  function cardInfo(id) {
    return Object.hasOwn(catalog, id) ? catalog[id] : { name: id, number: id };
  }

  function button(label, action, click) {
    const item = node("button", label);
    item.type = "button";
    item.dataset.action = action;
    if (Object.hasOwn(shortcuts, action) && current?.board?.phase !== "setup" &&
        (action === "deselect" || current?.board?.actions.filter(move => move.action === action).length === 1)) {
      const key = shortcuts[action];
      item.setAttribute("aria-keyshortcuts", key);
      const hint = node("kbd", key === "Escape" ? "Esc" : key);
      hint.setAttribute("aria-hidden", "true");
      item.append(hint);
    }
    item.addEventListener("click", event => {
      // A previous revision may still have a queued click with a reused move index.
      if (!current || !panel.contains(item) || item.disabled) return;
      if (event.detail > 1 && (action === "pass" || action === "confirmConcede")) return;
      click(event);
    });
    return item;
  }

  function send(choice) {
    if (paused || pending || submitted) return;
    cancelPass();
    submitted = true;
    manualFirst = false;
    updateAutoLabel();
    showFeedback();
    submit(choice);
    // A local host may already have rendered the next revision synchronously.
    if (submitted) setDisabled();
  }

  function showPreview(id = selectedCard?.card ?? replayCard ?? current?.board?.zones["self.hero"]?.cards[0]?.card) {
    if (id === previewedId) return;
    previewedId = id;
    const card = id && id !== "?" ? cardInfo(id) : undefined;
    previewTitle.textContent = card?.name ?? t("カード詳細");
    previewImage.replaceChildren(...(card ? [cardMedia(card)] : []));
  }

  const explanation = node("div", "", "duel-explanation");
  explanation.hidden = true;
  inspectImage.before(explanation);
  function openInspector(id, decision) {
    explanation.hidden = !decision;
    explanation.replaceChildren();
    if (decision) {
      explanation.toggleAttribute("data-allowed", decision.allowed);
      explanation.append(node("strong", decision.label), node("span", decision.message));
    }
    const card = cardInfo(id);
    inspectTitle.textContent = card.name;
    inspectImage.replaceChildren(cardMedia(card, false, { retry: true, priority: "high" }));
    inspect.showModal();
  }

  // Keep tap for selection. A hold only inspects the original, still visible face.
  function allowHold(face, card, decision) {
    face.addEventListener("contextmenu", event => {
      if (event.pointerType === "touch") event.preventDefault();
    });
    face.addEventListener("pointerdown", start => {
      if (start.pointerType !== "touch" || !start.isPrimary) return;
      cancelPass();
      const gesture = new AbortController();
      const options = { signal: gesture.signal, capture: true };
      const stop = () => gesture.abort();
      const timer = setTimeout(() => {
        stop();
        if (document.hidden || !face.getClientRects().length || !panel.contains(face) ||
            panel.querySelector("dialog[open]")) return;
        openInspector(card, decision);
      }, 450);
      gesture.signal.addEventListener("abort", () => clearTimeout(timer));
      for (const type of ["pointerup", "pointercancel", "pointerdown", "scroll", "visibilitychange"]) {
        document.addEventListener(type, stop, options);
      }
      document.addEventListener("pointermove", event => {
        if (event.pointerId === start.pointerId &&
            Math.hypot(event.clientX - start.clientX, event.clientY - start.clientY) > 10) stop();
      }, options);
    });
  }

  const side = () => current.side;
  const person = (id) => id === side() ? t("自分") : t("相手");

  function actionButton(move, withCard = false) {
    let label = move.action === "defend" && language === "en" ? "Defend" : t(actionLabels[move.action]);
    if (["play", "instant"].includes(move.action) && movesByObject.get(move.object)?.some(other =>
      ["play-right", "meld"].includes(other.action))) {
      label = move.action === "instant" ? t("左側をインスタントでプレイ") : t("左側をプレイ");
    }
    if (move.action === "fill" && minDeck !== 30) label = (language === "en" ? `Fill to ${minDeck} cards` : `${minDeck}枚まで自動で入れる`);
    if (move.action === "confirm" && current.board.zones.inspection && !current.board.progress?.limit) label = t("確認しました");
    let detail = move.detail === "-" ? "" : choiceText(move.action, move.detail, language);
    if (move.action === "nameCard") {
      label = detail;
      detail = "";
    }
    if (move.action === "triggerLivingTarget" && detail) label = t("2体を対象にする");
    if (move.action === "arcaneBarrierAmount") {
      label = (language === "en" ? `Pay ${detail} resources` : `${detail}リソースを支払う`);
      detail = "";
    }
    if (["first", "heroTarget", "triggerStart", "rerollStart"].includes(move.action)) detail = person(detail);
    if (move.action === "copyHeroTarget") {
      const [seat, ...name] = detail.split(" ");
      detail = [person(seat), name.join(" ")].join(" · ");
    }
    if (withCard && move.card !== "-") detail = [cardInfo(move.card).name, detail].filter(Boolean).join(" · ");
    const result = button([label, detail].filter(Boolean).join(" · "), move.action, () => {
      if (move.action === "concede") {
        confirming = move.index;
        renderControls();
        controls.querySelector('[data-action="back"]').focus();
      } else {
        send({ index: move.index });
      }
    });
    result.dataset.index = move.index;
    return result;
  }

  function cardNameChoices(moves) {
    const group = node("div", "", "duel-name-choices");
    const label = node("label", t("宣言するカード名"), "duel-action-title");
    const search = node("input", "", "duel-name-search");
    search.type = "search";
    search.placeholder = t("カード名で検索");
    search.autocomplete = "off";
    label.append(search);

    const hint = node("p", "", "duel-action-hint");
    hint.setAttribute("role", "status");
    const choices = node("div", "", "duel-action-row");
    const names = [...moves].sort((a, b) => a.detail.localeCompare(b.detail));
    const limit = 20;
    function filterChoices() {
      const query = search.value.trim().toLocaleLowerCase();
      const matching = names.filter((move) => move.detail.toLocaleLowerCase().includes(query));
      hint.textContent = matching.length === 0 ? t("一致するカードがありません。")
        : matching.length > limit ? (language === "en" ? `${matching.length} matches. Refine your search.` : `候補 ${matching.length} 件。検索で絞り込めます。`) : "";
      hint.hidden = !hint.textContent;
      choices.replaceChildren(...matching.slice(0, limit).map((move) => actionButton(move)));
      for (const choice of choices.children) choice.disabled = paused || pending || submitted;
    }
    search.addEventListener("input", filterChoices);
    filterChoices();
    group.append(label, hint, choices);
    return group;
  }

  function progressDisplay(board) {
    const selection = selectionSummary(board);
    if (selection) return node("p", selection, "duel-progress");
    if (board.progress?.kind !== "payment") return;
    const preview = selectedCard?.id;
    const summary = paymentSummary(board, preview);
    if (!summary) return node("p", t("支払い見込みは未確定"), "duel-progress");
    const row = node("div", "", "duel-progress");
    if (preview != null) row.append(node("span", t("見込")));
    for (const [label, value] of [[t("必要"), summary.required], [t("確保"), summary.covered],
      [t("不足"), summary.missing], [t("余剰"), summary.surplus]]) {
      const cell = node("span", label);
      cell.append(node("strong", value));
      if (label === t("不足") && value) cell.className = "duel-shortfall";
      row.append(cell);
    }
    if (summary.chiMissing) row.append(node("span", (language === "en" ? `Chi shortfall ${summary.chiMissing}` : `うち気不足 ${summary.chiMissing}`)));
    return row;
  }

  function actionObject(move) {
    if (!["heroTarget", "copyHeroTarget"].includes(move.action)) return move.object;
    const seat = move.detail.split(" ")[0];
    if (!["0", "1"].includes(seat)) return move.object;
    const player = seat === side() ? "self" : "opponent";
    return current.board.zones[player + ".hero"]?.cards[0]?.id ?? move.object;
  }

  // Keep the engine's ordering and indices while avoiding a full scan per card.
  const movesByObject = new Map();
  function indexMoves(board) {
    movesByObject.clear();
    for (const move of board?.actions ?? []) {
      const id = actionObject(move);
      if (id === "-") continue;
      if (!movesByObject.has(id)) movesByObject.set(id, []);
      movesByObject.get(id).push(move);
    }
  }

  function cardDecision(id) {
    const board = current.board;
    const reason = handDecision(board, side(), id);
    if (replay || board.phase === "setup" || board.acting !== side() ||
        !board.actions.length || board.incompleteActions || !["ongoing", "-"].includes(board.result)) return reason;
    const moves = movesByObject.get(id) ?? [];
    // Some cards have multiple legal uses even when ordinary play is blocked.
    const labels = [...new Set(moves.map(move => move.action === "defend" && language === "en"
      ? "Defend" : t(actionLabels[move.action])))];
    if (labels.length) {
      const message = labels.join(" · ");
      if (reason && !reason.allowed) return { ...reason, message: reason.message + " " + t("この局面で選べる操作") + " · " + message };
      return { label: t("この局面で選べる操作"), allowed: true, message };
    }
    return reason ?? { label: t("操作対象外"), allowed: false, message: t("このカードを選ぶ操作はありません。") };
  }

  function renderControls() {
    const board = current.board;
    if (confirming !== undefined) {
      const back = button(t("戻る"), "back", () => {
        confirming = undefined;
        renderControls();
        controls.querySelector(".duel-match-menu summary")?.focus();
      });
      const actions = node("div", "", "duel-action-row");
      actions.append(back, button(t("投了を確定"), "confirmConcede", () => send({ index: confirming })));
      controls.replaceChildren(node("p", t("この対戦を投了しますか？"), "duel-action-title"), actions);
    } else {
      const present = new Set(Object.entries(board.zones).flatMap(([name, value]) => {
        if (name.endsWith(".deck") || name === "opponent.inventory" ||
            (name === "self.inventory" && board.phase !== "setup")) return [];
        return value.cards.map(({ id }) => id);
      }));
      present.delete("-");
      const names = board.actions.filter(({ action }) => action === "nameCard");
      const general = board.actions.filter((move) => move.action !== "nameCard" && !present.has(actionObject(move)));
      const options = movesByObject.get(selectedCard?.id) ?? [];
      const groups = [];
      const progress = progressDisplay(board);
      if (progress && !selectedCard) groups.push(progress);
      const inspection = zone("inspection", {});
      if (inspection) groups.push(inspection);
      if (board.dice) {
        const { roller, rolls } = board.dice;
        const status = node("p", (language === "en" ? `${person(roller)} rolled ${rolls.join(", ")}` : `${person(roller)}の出目 ${rolls.join("・")}`), "duel-action-title");
        status.setAttribute("role", "status");
        groups.push(status);
      }
      if (selectedCard) {
        const { card } = selectedCard;
        const visible = card && card !== "?" && card !== "-";
        const selection = node("div", "", "duel-selection");
        const title = node("p", visible ? cardInfo(card).name : t("選択中の効果"), "duel-action-title");
        const actions = node("div", "", "duel-action-row");
        actions.append(...options.map((move) => actionButton(move)));
        if (visible) {
          const media = cardMedia(cardInfo(card));
          media.setAttribute("aria-hidden", "true");
          selection.append(media);
          const decision = cardDecision(selectedCard.id);
          actions.append(button(t("拡大"), "inspect", () => openInspector(card, decision)));
        }
        actions.append(button(t("解除"), "deselect", clearSelection));
        selection.append(title);
        if (progress) selection.append(progress);
        selection.append(actions);
        groups.push(selection);
      } else if (!progress && board.phase !== "setup" && general.length + names.length < board.actions.length) {
        const hint = matchMedia("(any-pointer: coarse)").matches
          ? "◆ をタップで選択・長押しで拡大" : "◆ のあるカードを選択してください。";
        groups.push(node("p", t(hint), "duel-action-hint"));
      }
      if (!selectedCard && names.length) groups.push(cardNameChoices(names));

      if (general.length && !selectedCard) {
        const actions = node("div", "", "duel-action-row duel-general");
        for (const move of general.filter((move) => !isMatchOption(move))) {
          const control = actionButton(move, true);
          control.toggleAttribute("data-primary", primaryActions.includes(move.action));
          actions.append(control);
        }
        const matchOptions = general.filter(isMatchOption);
        if (matchOptions.length) {
          const menu = node("details", "", "duel-match-menu");
          const items = node("div", "", "duel-action-row");
          items.append(...matchOptions.map((move) => actionButton(move)));
          menu.append(node("summary", t("対戦メニュー")), items);
          menu.open = Boolean(controls.querySelector(".duel-match-menu[open]"));
          actions.append(menu);
        }
        groups.push(actions);
      }
      if (!progress && !selectedCard && board.phase !== "setup" && ["-", "ongoing"].includes(board.result) &&
          (board.actions.length || board.acting !== side())) groups.push(preferences);
      controls.replaceChildren(...groups);
    }
    setDisabled();
  }

  function setDisabled() {
    // Disabling a focused control would otherwise restart Tab at the page header.
    const active = document.activeElement;
    const disabled = paused || pending || submitted;
    if (disabled && panel.contains(active) && active.matches(":focus-visible") &&
        (active === auto || active === hold || active.matches("button[data-action]:not([data-action='inspect'])"))) {
      status.focus();
    }
    for (const item of panel.querySelectorAll("button[data-action]:not([data-action='inspect'])")) {
      if (item.disabled !== disabled) item.disabled = disabled;
    }
    auto.disabled = hold.disabled = disabled;
    panel.toggleAttribute("data-paused", paused);
  }

  function selectCard(id, card, opener, keyboard) {
    const previous = panel.querySelector(".duel-card[aria-pressed='true']");
    confirming = undefined;
    if (selectedCard?.id === id) {
      clearSelection();
      return;
    }
    previous?.setAttribute("aria-pressed", "false");
    selectedCard = { id, card, opener };
    opener.setAttribute("aria-pressed", "true");
    renderControls();
    controls.scrollTop = 0;
    showPreview();
    if (keyboard) controls.querySelector(".duel-selection button:not(:disabled)")?.focus();
  }

  function clearSelection() {
    const { opener, id } = selectedCard;
    selectedCard = undefined;
    renderControls();
    showPreview();
    const target = opener.isConnected ? opener : panel.querySelector(`[data-object="${CSS.escape(id)}"]`);
    target?.setAttribute("aria-pressed", "false");
    (target ?? status).focus();
  }

  panel.addEventListener("keydown", event => {
    if (event.repeat && event.key === "Enter" && event.target.closest("button[data-action]")) {
      event.preventDefault();
      return;
    }
    if (!current || panel.hidden || document.hidden || paused || pending || submitted || replay ||
        confirming !== undefined || event.target.isContentEditable ||
        event.target.closest("input, textarea, select, [role=textbox], dialog, summary") ||
        panel.querySelector("dialog[open], .duel-match-menu[open]")) return;
    const action = shortcutAction(event, current.board, side());
    if (!action || Boolean(selectedCard) !== (action === "deselect")) return;
    const target = controls.querySelector(`button[data-action="${action}"][aria-keyshortcuts]:enabled`);
    if (!target) return;
    event.preventDefault();
    target.click();
  });

  function zone(key, { expanded, images }, fold = false) {
    const board = current.board;
    const area = board.zones[key];
    if (!area) return null;
    const name = key.split(".").at(-1);
    const hasCards = Boolean(area.cards.length) && name !== "deck";
    const section = node(fold && hasCards ? "details" : "div", "", "duel-zone");
    section.dataset.zone = key;
    section.toggleAttribute("data-empty", area.count === 0);
    const label = node(section.tagName === "DETAILS" ? "summary" : "div", "", "duel-zone-label");
    const zoneName = standalone && name === "inventory" ? t("登録カード")
      : name === "stack" && language === "en" ? "Stack" : t(zones[name]);
    label.append(node("span", zoneName));
    if (fold || name === "hand" || name === "inventory" || area.count > 1 || (area.count && !hasCards)) {
      label.append(node("span", statText(area.count), "duel-count"));
    }
    section.append(label);
    if (section.tagName === "DETAILS") {
      section.open = expanded.has(key) ||
        area.cards.some(({ id }) => id !== "-" && movesByObject.has(id));
    }
    if (key === "opponent.hand") {
      const backs = node("div", "", "duel-backs");
      backs.setAttribute("aria-hidden", "true");
      for (let i = 0; i < area.count; i++) backs.append(node("span"));
      section.append(backs);
      return section;
    }
    if (!hasCards) return section;
    const cards = node("ul", "", "duel-cards");
    for (const item of area.cards) {
      const { id, card } = item;
      const entry = node("li");
      const visible = card && card !== "?" && card !== "-";
      // Start fetching revealed hand and combat cards while building the detached board.
      const urgent = key === "self.hand" || key === "chain" || key === "stack";
      const media = visible ? cardMedia(cardInfo(card), !urgent && name !== "hero", {
        images, priority: urgent ? "high" : "auto",
      })
        : node("div", card === "?" ? t("効果") : "", card === "?" ? "card-media" : "card-media duel-back");
      media.setAttribute("aria-hidden", "true");
      const available = movesByObject.get(id) ?? [];
      const selectable = available.length > 0 && board.phase !== "setup";
      const cardName = visible ? cardInfo(card).name : card === "?" ? t("効果") : t("裏向き");
      const decision = visible && cardDecision(id);
      const face = selectable || visible
        ? button("", selectable ? "selectCard" : "inspect", (event) => {
            if (inspect.open) return;
            if (selectable) selectCard(id, card, face, event.detail === 0);
            else openInspector(card, decision);
          })
        : node("div");
      face.className = "duel-card";
      if (selectable) {
        face.dataset.object = id;
        face.setAttribute("aria-pressed", String(selectedCard?.id === id));
      }
      if (replay && visible && id === board.playedObject && id != null) {
        replayCard = card;
        face.dataset.played = t("実際の手");
      }
      const pitch = visible && cardInfo(card).pitch;
      const counters = visible && badges.get(id);
      const state = visible && gear.get(id);
      const statusItem = counters ? { ...item, minusDefense: undefined } : item;
      const labels = cardStatus(state ? { ...statusItem, ...state } : statusItem);
      if (counters) labels.push(...counters);
      if ([1, 2, 3].includes(pitch)) {
        const badge = node("span", pitch, "duel-pitch");
        badge.dataset.pitch = pitch;
        badge.setAttribute("aria-hidden", "true");
        media.append(badge);
      }
      if (labels.length) {
        media.append(node("span", labels.join(" · "), "duel-condition"));
        face.toggleAttribute("data-spent", Boolean(state?.tapped || state?.used || item.tapped || item.used || item.destroyed));
      }
      face.append(media);
      if (visible) face.append(node("span", cardName, "duel-card-name"));
      if (!visible && !selectable) face.append(node("span", cardName, "duel-visually-hidden"));
      if (face.tagName === "BUTTON") {
        face.title = [face.dataset.played, cardName, pitch && t("ピッチ ") + pitch, ...labels, decision?.label, decision?.message].filter(Boolean).join(" · ");
        face.setAttribute("aria-label", face.title + (selectable ? t("の操作を選ぶ") : ""));
      }
      if (visible && board.phase !== "setup") {
        if (selectable) allowHold(face, card, decision);
        face.addEventListener("pointerenter", (event) => {
          if (event.pointerType === "mouse") showPreview(card);
        });
        face.addEventListener("pointerleave", () => showPreview());
        face.addEventListener("focus", () => showPreview(card));
        face.addEventListener("blur", () => showPreview());
      }
      entry.append(face);
      if (available.length && board.phase === "setup") {
        const choices = node("div", "", "duel-card-actions draft-actions");
        choices.append(...available.map((move) => actionButton(move)));
        entry.append(choices);
      }
      cards.append(entry);
    }
    section.append(cards);
    return section;
  }

  function playerStats(life, pool) {
    const stats = node("div", "", "duel-player-stats");
    const score = node("div", "", "duel-life");
    score.append(node("span", t("ライフ")), node("strong", statText(life)));
    stats.append(score);
    if (pool) {
      const assets = node("dl", "", "duel-assets");
      const values = [[t("リソース"), pool.resources], [t("アクション点"), pool.points]];
      if (pool.chi != null && String(pool.chi) !== "0") values.push([t("気"), pool.chi]);
      for (const [label, value] of values) {
        const asset = node("div");
        asset.append(node("dt", label), node("dd", statText(value)));
        assets.append(asset);
      }
      stats.append(assets);
    }
    return stats;
  }

  function playerField(who, frame) {
    const board = current.board;
    const own = who === "self";
    const name = own ? t("自分") : t("相手");
    const hero = board.zones[`${who}.hero`]?.cards[0]?.card;
    const section = node("section", "", "duel-side");
    section.dataset.player = who;
    const header = node("div", "", "duel-player");
    const identity = node("div");
    identity.append(node("h3", name), node("span", t("操作中"), "duel-acting"),
      node("p", hero ? cardInfo(hero).name : "", "duel-player-hero"));
    header.append(identity, playerStats(own ? board.life : board.opponentLife, own && board.phase !== "setup" ? board : undefined));
    if (own && board.phase !== "setup") {
      const count = node("div", "", "duel-hand-count");
      count.append(node("span", t("手札")), node("strong", statText(board.zones["self.hand"]?.count)));
      header.append(count);
    }
    const opponentHand = !own && zone("opponent.hand", frame);
    if (opponentHand) header.append(opponentHand);
    const field = node("div", "", "duel-player-field");
    const gear = node("div", "", "duel-gear");
    const center = node("div", "", "duel-battlefield");
    const storage = node("div", "", "duel-piles");
    gear.append(...equipment.map((key) => zone(`${who}.${key}`, frame)).filter(Boolean));
    center.append(...battlefield.map((key) => zone(`${who}.${key}`, frame)).filter(Boolean));
    storage.append(...piles.map((key) => zone(`${who}.${key}`, frame, true)).filter(Boolean));
    field.append(gear, center, storage);
    section.append(header);
    section.append(field);
    return section;
  }

  function arenaField(frame) {
    const board = current.board;
    const arena = node("section", "", "duel-arena");
    const slots = node("div", "", "duel-arena-slots");
    if (board.combat) {
      const { attack, defense } = board.combat;
      const header = button("", "inspect", showDetails);
      header.className = "duel-arena-header";
      header.setAttribute("aria-haspopup", "dialog");
      header.title = t("攻防内訳");
      const total = node("span", "", "duel-combat-total");
      for (const [label, value] of [[t("攻撃"), attack], [t("防御"), defense]]) {
        const stat = node("span");
        stat.append(node("span", label), node("strong", statText(value)));
        total.append(stat);
      }
      const margin = node("span", "", "duel-margin");
      margin.append(node("span", t("攻防差")), node("strong", combatDifference(board.combat)));
      const { stage, label, title, value } = combatStatus(board.combat);
      const damage = node("span", "", "duel-damage");
      damage.append(node("span", label), node("strong", value));
      header.setAttribute("aria-label", [
        header.title, t("攻撃") + " " + statText(attack), t("防御") + " " + statText(defense),
        t("攻防差") + " " + combatDifference(board.combat),
        title + " " + value,
      ].join(" · "));
      header.append(total, margin, damage);
      arena.append(header);
      if (stage >= 0) {
        const trail = node("ol", "", "duel-steps");
        trail.setAttribute("aria-label", t("戦闘の進行"));
        combatSteps.forEach((name, index) => {
          const item = node("li", t(name));
          if (index === stage) item.setAttribute("aria-current", "step");
          trail.append(item);
        });
        slots.append(trail);
      }
    }
    slots.append(...["chain", "stack"].map((key) => zone(key, frame)).filter(Boolean));
    arena.append(slots);
    return arena;
  }

  function draw() {
    if (!current) return;
    const board = current.board;
    replayCard = undefined;
    indexMoves(board);
    renderDetails(board);
    panel.toggleAttribute("data-standalone", standalone);
    jumps.hidden = !board || board.phase === "setup";
    panel.dataset.stage = !board ? "hero" : board.phase === "setup" ? "setup" : "play";
    seats.textContent = standalone ? t("1対1 · 1ゲーム先取")
      : (language === "en" ? `Round ${current.round} / ${current.rounds} · Your seat ${current.seat} / Opponent seat ${current.opponent}` : `第${current.round} / ${current.rounds}ラウンド · 自分 席 ${current.seat} ／ 相手 席 ${current.opponent}`);
    if (!board) {
      const cards = node("ul", "", "duel-cards duel-heroes");
      for (const id of current.heroes) {
        const card = cardInfo(id);
        const item = node("li");
        const select = button(card.name, "hero", () => send({ hero: id }));
        select.dataset.hero = id;
        item.append(cardMedia(card, true), select);
        cards.append(item);
      }
      controls.replaceChildren();
      hand.replaceChildren();
      grid.replaceChildren(...(current.selected ? [] : [cards]));
      setDisabled();
    } else {
      const expanded = new Set([...grid.querySelectorAll("details[open]")].map((item) => item.dataset.zone));
      const frame = { expanded, images: collectImages(grid, hand) };
      const opponent = playerField("opponent", frame);
      const self = playerField("self", frame);
      const inventory = board.phase === "setup" && zone("self.inventory", frame);
      const ownHand = board.phase !== "setup" && zone("self.hand", frame);
      grid.replaceChildren(opponent, arenaField(frame), self, ...(inventory ? [inventory] : []));
      hand.replaceChildren(...(ownHand ? [ownHand] : []));
      renderControls();
    }
    showPreview();
  }

  function updateStatus() {
    if (!current) return;
    const board = current.board;
    let summary;
    let decision;
    let actor;
    if (current.status === "final") summary = (language === "en" ? `${current.rounds} rounds complete · Your rank ${current.rank}` : `${current.rounds}ラウンド完了 · 自分の最終順位 ${current.rank}位`);
    else if (standalone && board && Object.hasOwn(results, board.result)) summary = t(results[board.result]);
    else if (paused) summary = standalone ? t("一時停止中 · 相手の再接続を待っています。")
      : t("一時停止中 · 全員の再接続を待っています。");
    else if (board && Object.hasOwn(results, board.result)) {
      const waiting = current.status === "review" ? t("次のラウンドの開始を待っています。") : t("ほかの卓の終了を待っています。");
      summary = `${t(results[board.result])} · ${waiting}`;
    }
    else if (pending) summary = aiThinking ? t("AI が考えています…") : t("操作を送信中…");
    else if (!board) {
      summary = current.selected ? (language === "en" ? `${cardInfo(current.selected).name} selected · Waiting for opponent.` : `${cardInfo(current.selected).name}を選択済み · 相手の準備を待っています。`)
        : (language === "en" ? `Choose a hero for ${current.rounds} rounds.` : `${current.rounds}ラウンドで使うヒーローを選んでください。`);
    } else if (board.phase === "setup") {
      summary = board.acting !== side() ? t("相手の準備を待っています。")
        : board.actions.some(({ action }) => action === "first") ? t("先攻を選んでください。")
        : (language === "en" ? `Equip and confirm a deck of ${exactDeck ? "" : "at least "}${minDeck} cards.` : `装備を選び、${minDeck}枚${exactDeck ? "" : "以上"}のデッキを確定してください。`);
    } else {
      const turn = language === "en"
        ? `Turn ${board.turn}` + (board.active === "-" ? "" : " · " + person(board.active))
        : (board.active === "-" ? "" : person(board.active) + "の") + `ターン ${board.turn}`;
      summary = `${turn} · ${t(phases[board.phase]) ?? t("対戦中")}`;
      const own = board.acting === side() && board.actions.length > 0;
      if (!replay) {
        if (own) actor = "self";
        else if (board.acting === String(1 - Number(side()))) actor = "opponent";
      }
      const prompt = replay ? t("棋譜再生") : (own ? t("自分 · ") : "") + decisionPrompt(board, side());
      decision = node("span", prompt, "duel-priority");
      decision.toggleAttribute("data-own", own);
    }
    // Pausing or submitting can change the prompt without redrawing the board.
    for (const field of grid.querySelectorAll(".duel-side")) {
      field.toggleAttribute("data-acting", field.dataset.player === actor);
    }
    if (decision) {
      if (status.textContent !== summary + " " + decision.textContent) status.replaceChildren(summary + " ", decision);
    } else if (status.textContent !== summary) status.textContent = summary;
  }

  return {
    show(data, stopped, waiting, { betweenTurns = false, restored = false, thinking = false, playback = false } = {}) {
      const resumed = restored || (paused && !stopped && Boolean(current));
      aiThinking = thinking;
      replay = playback;

      if ((!data && !betweenTurns) || current?.round !== data?.round ||
          (current && data && current.seat !== data.seat)) lastEvent = undefined;
      const opened = Boolean(data && !current);
      const changed = data?.seat !== current?.seat || data?.revision !== current?.revision ||
        data?.selected !== current?.selected || data?.round !== current?.round;
      const advanceFocus = changed && !inspect.open &&
        [grid, hand, controls].some((region) => region.contains(document.activeElement));
      const privateViewEnded = current?.board?.zones?.inspection &&
        (current.seat !== data?.seat || !data?.board?.zones?.inspection);
      if (changed || stopped || waiting) cancelPass();
      // Server matches hide the board while the other seat acts.
      if ((!data && !betweenTurns) || stopped || resumed || replay ||
          (current && data && (current.round !== data.round || current.seat !== data.seat)) ||
          Object.hasOwn(results, data?.board?.result)) {
        cancelPass();
        manualFirst = true;
        auto.checked = settings.auto;
        updateAutoLabel();
      }
      if (changed) {
        confirming = undefined;
        selectedCard = undefined;
        showFeedback();
      }
      if (changed || (pending && !waiting) || stopped) submitted = false;
      const previous = current;
      current = data;
      paused = stopped;
      pending = waiting;
      panel.hidden = !data;
      panel.toggleAttribute("data-event-finished", data?.status === "final");
      if ((!data || privateViewEnded || (changed && !explanation.hidden)) && inspect.open) inspect.close();
      if (!data) {
        if (dialog.open) dialog.close();
        movesByObject.clear();
        if (details.open) details.close();
        if (drawer.open) drawer.close();
        // A hidden panel can outlive the seat or replay it was showing.
        for (const region of [grid, hand, controls, status, list, contents, inspectTitle,
          inspectImage, explanation, previewTitle, previewImage]) region.replaceChildren();
        previewedId = replayCard = undefined;
        badges.clear();
        gear.clear();
        log.hidden = openLog.hidden = true;
      }
      if (changed && data) {
        draw();
        renderLog(previous);
      } else setDisabled();
      updateStatus();
      if (data && (changed || resumed)) notify(previous, resumed);
      if (changed && data && !replay) schedulePass();
      if (opened) status.focus();
      else if (advanceFocus && data) {
        (controls.querySelector(".duel-name-search") ?? status).focus();
      }
    },
    setCatalog(data) {
      catalog = data;
      previewedId = undefined;
      draw();
      updateStatus();
    },
    reject() {
      cancelPass();
      auto.checked = false;
      updateAutoLabel();
      submitted = false;
      setDisabled();
      showFeedback(() => t("その操作は受け付けられませんでした。"));
    },
  };
}
