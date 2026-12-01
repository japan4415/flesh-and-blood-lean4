import { cardMedia } from "./cards.js";

const zones = {
  hero: "ヒーロー", weapon: "武器", head: "頭", chest: "胴", arms: "腕", legs: "脚",
  permanent: "場", deck: "山札", hand: "手札", arsenal: "アーセナル", pitch: "ピッチ",
  graveyard: "墓地", banished: "追放", inventory: "取得カードと支給品", soul: "ソウル",
  chain: "戦闘チェーン", stack: "解決待ち",
};

const actionLabels = {
  first: "先攻", equip: "装備する", deck: "デッキに入れる", ready: "デッキを確定",
  fill: "30枚まで自動で入れる", pass: "パス", play: "プレイ", instant: "インスタントでプレイ",
  "play-left": "左面をプレイ", "play-right": "右面をプレイ", meld: "両面をプレイ",
  attack: "攻撃", ability: "能力", defend: "防御", defendDone: "防御を確定", pitch: "ピッチ",
  cancel: "プレイを取り消す", mode: "モード", heroTarget: "ヒーローを対象にする",
  weaponTarget: "武器を対象にする", objectTarget: "対象にする",
  returnToHand: "持ち主の手札に戻す", takeItem: "このフェイズ中は自分がコントロールする",
  yes: "実行する", no: "見送る", resources: "追加リソース",
  handToDeck: "デッキに戻す", discard: "捨てる", select: "選ぶ", confirm: "選択を確定",
  handCost: "コストに使う", graveCost: "コストで追放する", top: "山札の上へ", bottom: "山札の下へ",
  arsenal: "アーセナルに置く", skipArsenal: "アーセナルに置かない", pitchReturn: "山札の下へ戻す",
  concede: "投了", triggerStart: "誘発の開始席", trigger: "誘発効果", graveTarget: "墓地から選ぶ",
  offerDraw: "引き分けを提案", acceptDraw: "引き分けを承諾", declineDraw: "引き分けを断る",
  replacement: "置換効果", choose: "選ぶ",
};

const phases = { startPhase: "開始フェーズ", actionPhase: "アクション", endPhase: "終了フェーズ" };
const combatSteps = {
  layer: "レイヤー・ステップ", attack: "攻撃ステップ", defend: "防御ステップ",
  reaction: "リアクション・ステップ", damage: "ダメージ・ステップ",
  resolution: "解決ステップ", close: "クローズ・ステップ",
};
const combatMilestones = { layer: 0, attack: 0, defend: 1, reaction: 2, damage: 3, resolution: 4, close: 4 };
const decisionLabels = {
  first: "先攻の選択", loadout: "装備とデッキの準備", priority: "優先権",
  respond: "解決前の対応", reaction: "リアクション", defend: "防御の宣言",
  pitch: "コストの支払い", preventionPitch: "ダメージ軽減のコスト支払い",
  effectPitch: "効果のコスト支払い", effectPayment: "リソースを支払うか選択",
  mode: "モードの選択", may: "効果を使うか選択", attackTarget: "攻撃対象の選択",
  target: "対象の選択", optionalCost: "追加・代替コストの選択",
  variableCost: "支払うリソースの選択", graveCost: "墓地からのコスト支払い",
  handCost: "手札からのコスト支払い", permanentCost: "場からのコスト支払い",
  handToDeck: "手札を山札に戻す", handToTop: "手札を山札の上に戻す",
  handToBottom: "手札を山札の下に戻す", discard: "捨てるカードの選択",
  selection: "カードの選択・確認", opt: "オプト", arsenal: "格納庫に置くカードの選択",
  pitchOrder: "ピッチのカードを山札の下に戻す", triggerStart: "誘発効果の開始プレイヤー選択",
  triggerOrder: "誘発効果の順番を選択", triggerTarget: "誘発効果の対象を選択",
  prevention: "ダメージ軽減効果の選択", replacement: "置換効果の選択",
  damageOrder: "ダメージ処理の順番を選択", other: "操作を選択",
};
const decisionInstructions = {
  priority: "カードや能力を使うか、優先権を渡してください。",
  respond: "対応するカードや能力を使うか、パスしてください。",
  reaction: "リアクションやインスタントを使うか、パスしてください。",
  defend: "手札や装備から防御に使うカードを選び、防御を確定してください。",
  pitch: "手札からピッチするカードを選んでください。",
  attackTarget: "攻撃するヒーローやパーマネントを選んでください。",
  target: "効果の対象を選んでください。",
  graveCost: "コストに使う墓地のカードを選んでください。",
  handCost: "コストに使う手札を選んでください。",
  permanentCost: "コストに使う場のカードを選んでください。",
  discard: "手札から捨てるカードを選んでください。",
  opt: "見たカードを山札の上か下に置いてください。",
  arsenal: "手札から格納庫に置くカードを選ぶか、スキップしてください。",
  pitchOrder: "ピッチから、次に山札の下へ戻すカードを選んでください。",
  triggerTarget: "墓地から誘発効果の対象を選んでください。",
};
const compatibleDecisions = {
  first: "first", equip: "loadout", deck: "loadout", ready: "loadout",
  defendDone: "defend", pitch: "pitch", mode: "mode", heroTarget: "target",
  objectTarget: "target", weaponTarget: "target", resources: "variableCost",
  discard: "discard", handCost: "handCost", select: "selection", confirm: "selection", top: "opt",
  bottom: "opt", arsenal: "arsenal", skipArsenal: "arsenal", pitchReturn: "pitchOrder",
  triggerStart: "triggerStart", trigger: "triggerOrder", graveTarget: "triggerTarget",
  replacement: "replacement",
};
const results = { win: "勝利", loss: "敗北", draw: "引き分け" };
const equipment = ["head", "chest", "arms", "legs", "weapon"];
const battlefield = ["hero", "permanent", "arsenal"];
const piles = ["deck", "graveyard", "pitch", "banished", "soul"];
const primaryActions = ["ready", "pass", "defendDone", "confirm", "skipArsenal"];
const tablePriorityActions = new Set(["pass", "defendDone"]);
const tableActionLabels = { fill: "40枚まで自動で入れる", arsenal: "格納庫に置く", skipArsenal: "格納庫に置かない" };
const directCardActions = new Set(["play", "instant", "play-left", "play-right", "meld", "attack", "defend",
  "pitch", "arsenal", "pitchReturn", "objectTarget", "weaponTarget", "graveTarget"]);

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
    resources, points, chi, result, zones: {}, actions: [], links: [] };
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
    } else if (type === "c") {
      const [attack, defense, step] = fields;
      board.combat = { attack, defense, step };
    } else if (type === "l") {
      const [id, attacker, defender, attack, source, blocks] = fields;
      if (/^[0-9]+$/.test(id) && typeof blocks === "string") {
        board.links.push({ id, attacker, defender, attack, source, blocks: blocks ? blocks.split(" ") : [] });
      }
    } else if (type === "q") {
      const [name, object, card, amount] = fields;
      if (Object.hasOwn(decisionLabels, name)) {
        board.decision = { name, object: object === "-" ? undefined : object,
          card: card === "-" ? undefined : card, amount: /^[0-9]+$/.test(amount) ? Number(amount) : undefined };
      }
    } else if (type === "a") {
      const [index, action, object, card, detail = ""] = fields;
      if (Object.hasOwn(actionLabels, action) && Number.isSafeInteger(Number(index))) {
        board.actions.push({ index: Number(index), action, object, card, detail });
      }
    }
  }
  return { ...data, board };
}

function node(tag, label, className) {
  const element = document.createElement(tag);
  if (label) element.textContent = label;
  if (className) element.className = className;
  return element;
}

export function createDuelBoard(submit, { standalone = false } = {}) {
  const panel = document.querySelector("#duel");
  const status = document.querySelector("#duel-status");
  const turnStatus = standalone && document.querySelector("#duel-turn");
  const stepDescription = standalone && document.querySelector("#duel-step-description");
  const phaseTrack = standalone && document.querySelector("#duel-phase-track");
  const combatTrack = standalone && document.querySelector("#duel-combat-track");
  const seats = document.querySelector("#duel-seats");
  const notice = document.querySelector("#duel-feedback");
  const controls = document.querySelector("#duel-controls");
  const grid = document.querySelector("#duel-board");
  const hand = document.querySelector("#duel-hand");
  const previewTitle = document.querySelector("#duel-preview-title");
  const previewImage = document.querySelector("#duel-preview-image");
  const inspect = document.querySelector("#duel-inspect");
  const inspectTitle = document.querySelector("#duel-inspect-title");
  const inspectImage = document.querySelector("#duel-inspect-image");
  let catalog = {};
  let current;
  let paused = false;
  let pending = false;
  let confirming;
  let selectedCard;
  let previewedId;
  let loadoutPane = "equipment";

  function cardInfo(id) {
    return Object.hasOwn(catalog, id) ? catalog[id] : { name: id, number: id };
  }

  function button(label, action, click) {
    const item = node("button", label);
    item.type = "button";
    item.dataset.action = action;
    item.addEventListener("click", click);
    return item;
  }

  function send(choice) {
    if (paused || pending) return;
    notice.textContent = "";
    submit(choice);
  }

  function showPreview(id = selectedCard?.card ?? (standalone
    ? current?.board?.decision?.card ??
      (current?.board?.zones?.stack?.cards[0] ?? current?.board?.zones?.chain?.cards[0])?.card
    : undefined)) {
    if (id === previewedId) return;
    previewedId = id;
    const card = id && id !== "?" ? cardInfo(id) : undefined;
    previewTitle.textContent = card?.name ?? "カード詳細";
    previewImage.replaceChildren(...(card ? [cardMedia(card)] : []));
  }

  function openInspector(id, opener) {
    if (!id || id === "?" || inspect.open) return;
    const card = cardInfo(id);
    inspectTitle.textContent = card.name;
    inspectImage.replaceChildren(cardMedia(card));
    opener?.focus({ preventScroll: true });
    inspect.showModal();
  }

  function bindCardInspection(target, id, opener = target) {
    target.addEventListener("contextmenu", (event) => {
      event.preventDefault();
      openInspector(id, opener);
    });
    opener.setAttribute("aria-keyshortcuts", "Shift+F10");
    opener.addEventListener("keydown", (event) => {
      if (event.key !== "ContextMenu" && !(event.shiftKey && event.key === "F10")) return;
      event.preventDefault();
      openInspector(id, opener);
    });
  }

  if (standalone) {
    previewImage.addEventListener("contextmenu", (event) => {
      if (!previewedId || previewedId === "?") return;
      event.preventDefault();
      openInspector(previewedId);
    });
  }

  const side = () => current.side;
  const person = (id) => id === side() ? "自分" : "相手";
  const actionName = (action) => standalone && Object.hasOwn(tableActionLabels, action)
    ? tableActionLabels[action] : actionLabels[action];

  function tableDecision(board) {
    if (board.actions.some(({ action }) => action === "acceptDraw")) return { name: "drawOffer" };
    if (board.decision) return board.decision;
    if (board.phase === "setup" && board.acting !== side()) return { name: "loadout" };
    const fallback = board.actions.find(({ action }) => Object.hasOwn(compatibleDecisions, action));
    if (fallback) return { name: compatibleDecisions[fallback.action] };
    const stack = board.zones.stack?.cards[0];
    if (stack && board.actions.some(({ action }) => action === "pass")) {
      return { name: "respond", object: stack.id, card: stack.card === "?" ? undefined : stack.card };
    }
    return { name: board.actions.some(({ action }) => action === "pass") ? "priority" : "other" };
  }

  function tablePrompt(board, decision) {
    const { name, card, amount } = decision;
    if (name === "drawOffer") return "自分が操作 · 相手の引き分け提案に回答してください。";
    if (board.acting === "-") return "次の処理を待っています。";
    const own = board.acting === side();
    const subject = card ? `《${cardInfo(card).name}》` : "";
    const cost = amount > 0 ? `あと ${amount} リソース` : "";
    const pitch = ["pitch", "preventionPitch", "effectPitch"].includes(name);
    const count = amount > 0 && ["permanentCost", "discard", "triggerTarget"].includes(name)
      ? `残り ${amount} 枚` : "";
    const detail = pitch ? cost
      : name === "effectPayment" && amount !== undefined ? `${amount} リソース`
      : name === "prevention" && amount !== undefined ? `${amount} ダメージ` : count;
    let instruction = "";
    if (own) {
      if (name === "first") instruction = "先攻のプレイヤーを選んでください。";
      else if (name === "loadout") instruction = "装備と40枚の開始デッキを確定してください。";
      else if (pitch) instruction = decisionInstructions.pitch;
      else instruction = Object.hasOwn(decisionInstructions, name) ? decisionInstructions[name] : "";
    }
    const action = [subject, decisionLabels[name]].filter(Boolean).join(" ");
    return [own ? "自分が操作" : "相手の操作待ち", action, own ? detail : "", instruction].filter(Boolean).join(" · ");
  }

  function actionButton(move, withCard = false) {
    let label = actionName(move.action);
    let detail = move.detail === "-" ? "" : move.detail;
    if (standalone && current.board.decision?.name === "effectPayment") {
      if (move.action === "yes") label = "リソースを支払う";
      if (move.action === "no") label = "支払わない";
    }
    if (standalone && move.action === "replacement" && !detail) label = "効果を適用しない";
    if (["first", "heroTarget", "triggerStart"].includes(move.action)) detail = person(detail);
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

  function renderControls() {
    const board = current.board;
    const priority = grid.querySelector(".duel-priority");
    const priorityMoves = priority && confirming === undefined
      ? board.actions.filter(({ action }) => tablePriorityActions.has(action)) : [];
    if (priority) {
      priority.replaceChildren(...priorityMoves.map((move, index) => {
        const control = actionButton(move);
        control.dataset.primary = "";
        if (index === 0) {
          control.setAttribute("aria-keyshortcuts", "Space");
          control.setAttribute("aria-label", control.textContent);
        }
        return control;
      }));
    }
    if (confirming !== undefined) {
      const back = button("戻る", "back", () => {
        confirming = undefined;
        renderControls();
        controls.querySelector(".duel-match-menu summary")?.focus();
      });
      const actions = node("div", "", "duel-action-row");
      actions.append(back, button("投了を確定", "confirmConcede", () => send({ index: confirming })));
      controls.replaceChildren(node("p", "この対戦を投了しますか？", "duel-action-title"), actions);
    } else {
      const present = new Set(Object.entries(board.zones).flatMap(([name, value]) => {
        if (name.endsWith(".deck") || name === "opponent.inventory" ||
            (name === "self.inventory" && board.phase !== "setup")) return [];
        return value.cards.map(({ id }) => id);
      }));
      present.delete("-");
      const general = board.actions.filter((move) => !present.has(move.object) &&
        !(priority && tablePriorityActions.has(move.action)));
      const options = selectedCard ? board.actions.filter((move) => move.object === selectedCard.id) : [];
      const groups = [];
      if (selectedCard) {
        const { card } = selectedCard;
        const visible = card && card !== "?";
        const selection = node("div", "", "duel-selection");
        const title = node("p", visible ? cardInfo(card).name : "選択中の効果", "duel-action-title");
        const actions = node("div", "", "duel-action-row");
        actions.append(...options.map((move) => actionButton(move)));
        if (visible) actions.append(button("カード詳細", "inspect", () => openInspector(card)));
        selection.append(title, actions);
        groups.push(selection);
      } else if (!standalone && board.phase !== "setup" && general.length < board.actions.length) {
        groups.push(node("p", "金色の枠が付いたカードを選んで操作します。", "duel-action-hint"));
      }
      const isMatchOption = (move) => move.action === "concede" || move.action === "offerDraw";
      if (general.length) {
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
          menu.append(node("summary", "対戦メニュー"), items);
          menu.open = Boolean(controls.querySelector(".duel-match-menu[open]"));
          actions.append(menu);
        }
        groups.push(actions);
      }
      controls.replaceChildren(...groups);
    }
    setDisabled();
  }

  function setDisabled() {
    for (const item of panel.querySelectorAll("button[data-action]:not([data-action='inspect'])")) {
      item.disabled = paused || pending;
    }
    panel.toggleAttribute("data-paused", paused);
  }

  function selectCard(id, card, opener, keyboard) {
    const previous = panel.querySelector(".duel-card[aria-pressed='true']");
    confirming = undefined;
    if (previous === opener) {
      selectedCard = undefined;
      opener.setAttribute("aria-pressed", "false");
      showPreview(card);
      renderControls();
      return;
    }
    previous?.setAttribute("aria-pressed", "false");
    selectedCard = { id, card, opener };
    opener.setAttribute("aria-pressed", "true");
    renderControls();
    controls.scrollTop = 0;
    showPreview();
    if (keyboard) controls.querySelector(".duel-selection button:not(:disabled)")?.focus({ preventScroll: true });
  }

  (standalone ? panel : controls).addEventListener("keydown", (event) => {
    if (event.key !== "Escape" || !selectedCard || inspect.open) return;
    const { opener } = selectedCard;
    selectCard(selectedCard.id, selectedCard.card, opener, false);
    opener.focus({ preventScroll: true });
  });

  if (standalone) {
    document.addEventListener("keydown", (event) => {
      if (event.key !== " " || event.repeat || event.defaultPrevented || event.altKey ||
          event.ctrlKey || event.metaKey || event.shiftKey || panel.hidden || inspect.open ||
          confirming !== undefined ||
          event.target.closest?.("button, a, summary, input, textarea, select, [contenteditable]")) return;
      const priority = grid.querySelector(".duel-priority button:not(:disabled)");
      if (!priority) return;
      event.preventDefault();
      priority.click();
    });
  }

  function zone(key, expanded, fold = false, weaponSlot) {
    const board = current.board;
    const area = board.zones[key];
    if (!area) return null;
    const name = key.split(".").at(-1);
    const entries = weaponSlot === "left" ? area.cards.slice(0, 1)
      : weaponSlot === "right" ? area.cards.slice(1) : area.cards;
    const count = weaponSlot ? entries.length : area.count;
    const table = standalone && board.phase !== "setup";
    const hasCards = Boolean(entries.length) && name !== "deck";
    const section = node(fold && hasCards ? "details" : "div", "", "duel-zone");
    section.dataset.zone = key;
    if (weaponSlot) section.dataset.weaponSlot = weaponSlot;
    section.toggleAttribute("data-empty", count === 0);
    const label = node(section.tagName === "DETAILS" ? "summary" : "div", "", "duel-zone-label");
    const title = table && name === "arsenal" ? "格納庫"
      : standalone && name === "inventory" ? "登録カード" : zones[name];
    label.append(node("span", title));
    if (fold || name === "hand" || name === "inventory" || count > 1 || (count && !hasCards)) {
      label.append(node("span", String(count), "duel-count"));
    }
    section.append(label);
    if (table && fold && hasCards) {
      const topCard = entries[0].card;
      const visible = topCard && topCard !== "?";
      const top = node("span", "", visible ? "card-media duel-pile-top" : "card-media duel-pile-top duel-back");
      if (visible) top.append(...cardMedia(cardInfo(topCard)).childNodes);
      top.setAttribute("aria-hidden", "true");
      label.append(top);
      if (visible) bindCardInspection(label, topCard);
    }
    if (section.tagName === "DETAILS") {
      section.open = expanded.has(key) ||
        area.cards.some(({ id }) => id !== "-" && board.actions.some((move) => move.object === id));
    }
    if (key === "opponent.hand") {
      const backs = node("div", "", "duel-backs");
      backs.setAttribute("aria-hidden", "true");
      for (let i = 0; i < area.count; i++) backs.append(node("span"));
      section.append(backs);
      return section;
    }
    if (table && name === "deck" && count) {
      const back = node("div", "", "duel-deck-back");
      back.setAttribute("aria-hidden", "true");
      section.append(back);
    }
    if (!hasCards) return section;
    const cards = renderCards(key, entries, section);
    if (standalone && key === "self.inventory") {
      const modes = node("div", "", "silver-loadout-tabs");
      modes.setAttribute("role", "group");
      modes.setAttribute("aria-label", "登録カードの表示");
      for (const [pane, name] of [["equipment", "装備"], ["deck", "開始デッキ"]]) {
        const tab = button(name, "loadoutTab", () => {
          loadoutPane = pane;
          for (const child of modes.children) child.setAttribute("aria-pressed", String(child === tab));
          cards.dataset.cards = pane;
        });
        tab.setAttribute("aria-pressed", String(loadoutPane === pane));
        modes.append(tab);
      }
      cards.dataset.cards = loadoutPane;
      section.append(modes);
    }
    section.append(cards);
    return section;
  }

  function renderCards(key, entries, section) {
    const board = current.board;
    const table = standalone && board.phase !== "setup";
    const name = key.split(".").at(-1);
    const stacked = table && name === "stack";
    const cards = node(stacked ? "ol" : "ul", "", "duel-cards");
    if (stacked) cards.setAttribute("aria-label", "スタック（上から解決）");
    for (const [index, { id, card }] of entries.entries()) {
      const entry = node("li");
      if (stacked) {
        entry.style.setProperty("--stack-depth", entries.length - index);
        if (index === 0) entry.setAttribute("aria-current", "true");
      }
      if (standalone && key === "self.hand") {
        entry.style.setProperty("--hand-angle", `${Math.max(-3, Math.min(3, index - (entries.length - 1) / 2)) * 2}deg`);
      }
      const visible = card && card !== "?";
      const media = visible ? cardMedia(cardInfo(card), !standalone && name !== "hand" && name !== "hero")
        : node("div", card === "?" ? "効果" : "", card === "?" ? "card-media" : "card-media duel-back");
      media.setAttribute("aria-hidden", "true");
      const available = id === "-" ? [] : board.actions.filter((move) => move.object === id);
      const selectable = available.length > 0 && board.phase !== "setup";
      const source = table && id !== "-" && board.decision?.object === id;
      const direct = standalone && selectable && available.length === 1 && directCardActions.has(available[0].action)
        ? available[0] : undefined;
      const cardName = visible ? cardInfo(card).name : card === "?" ? "効果" : "裏向き";
      const face = selectable || visible
        ? button("", selectable ? "selectCard" : "inspect", (event) => {
            if (direct) send({ index: direct.index });
            else if (selectable) selectCard(id, card, face, event.detail === 0);
            else if (!standalone || event.detail === 0 || event.pointerType === "touch" ||
                event.pointerType === "pen" || event.sourceCapabilities?.firesTouchEvents) openInspector(card);
          })
        : node("div");
      face.className = "duel-card";
      if (selectable) face.dataset.playable = "";
      if (source) {
        face.dataset.decisionSource = "";
        section.dataset.decisionSource = "";
      }
      if (selectable && !direct) face.setAttribute("aria-pressed", String(selectedCard?.id === id));
      face.append(media);
      if (visible) face.append(node("span", cardName, "duel-card-name"));
      if (!visible && !selectable) face.append(node("span", cardName, "duel-visually-hidden"));
      if (face.tagName === "BUTTON") face.title = direct ? `${cardName} · ${actionName(direct.action)}` : cardName;
      if (direct) face.setAttribute("aria-label", face.title);
      else if (selectable) face.setAttribute("aria-label", `${cardName}の操作を選ぶ`);
      if (standalone && visible) bindCardInspection(entry, card, face);
      if (visible && board.phase !== "setup") {
        face.addEventListener("pointerenter", (event) => {
          if (event.pointerType === "mouse") showPreview(card);
        });
        face.addEventListener("pointerleave", () => showPreview());
        face.addEventListener("focus", () => showPreview(card));
        face.addEventListener("blur", () => showPreview());
      }
      entry.append(face);
      if (standalone && selectable && visible) {
        const detail = button("詳細", "inspect", () => openInspector(card));
        detail.className = "duel-card-detail";
        detail.setAttribute("aria-label", `${cardName}の詳細`);
        entry.append(detail);
      }
      if (available.length && board.phase === "setup") {
        const choices = node("div", "", "duel-card-actions draft-actions");
        choices.append(...available.map((move) => actionButton(move)));
        entry.append(choices);
      }
      if (standalone && key === "self.inventory") {
        const types = cardInfo(card).types ?? [];
        const equipmentCard = types.includes("Equipment") || types.includes("Weapon");
        entry.toggleAttribute("data-equip-card", equipmentCard || available.some((move) => move.action === "equip"));
        entry.toggleAttribute("data-deck-card", !equipmentCard || available.some((move) => move.action === "deck"));
      }
      cards.append(entry);
    }
    return cards;
  }

  function playerStats(life, pool) {
    const stats = node("div", "", "duel-player-stats");
    const score = node("div", "", "duel-life");
    score.append(node("span", "ライフ"), node("strong", life));
    stats.append(score);
    if (pool) {
      const assets = node("dl", "", "duel-assets");
      const values = [["リソース", pool.resources], ["アクション点", pool.points]];
      if (pool.chi !== "0") values.push(["気", pool.chi]);
      for (const [label, value] of values) {
        const asset = node("div");
        asset.append(node("dt", label), node("dd", value));
        assets.append(asset);
      }
      stats.append(assets);
    }
    return stats;
  }

  function playerField(who, expanded) {
    const board = current.board;
    const own = who === "self";
    const name = own ? "自分" : "相手";
    const hero = board.zones[`${who}.hero`]?.cards[0]?.card;
    const section = node("section", "", "duel-side");
    section.dataset.player = who;
    section.toggleAttribute("data-active", board.active === (own ? side() : String(1 - Number(side()))));
    const header = node("div", "", "duel-player");
    const identity = node("div");
    identity.append(node("h3", name), node("p", hero ? cardInfo(hero).name : "", "duel-player-hero"));
    header.append(identity, playerStats(own ? board.life : board.opponentLife, own && board.phase !== "setup" ? board : undefined));
    const opponentHand = !own && zone("opponent.hand", expanded);
    if (opponentHand) header.append(opponentHand);
    const field = node("div", "", "duel-player-field");
    section.append(header, field);
    if (standalone && board.phase !== "setup") {
      field.classList.add("duel-playmat");
      const at = (key, fold, slot) => zone(`${who}.${key}`, expanded, fold, slot);
      const weapons = at("weapon", false, "left");
      const otherWeapon = at("weapon", false, "right");
      const soul = board.zones[`${who}.soul`]?.count ? at("soul", true) : null;
      field.append(...[
        at("permanent"), at("head"), at("arms"), at("chest"), at("legs"),
        weapons, at("hero"), otherWeapon, at("arsenal"), soul,
        at("graveyard", true), at("pitch", true), at("deck", true), at("banished", true),
      ].filter(Boolean));
      return section;
    }
    const gear = node("div", "", "duel-gear");
    const center = node("div", "", "duel-battlefield");
    const storage = node("div", "", "duel-piles");
    gear.append(...equipment.map((key) => zone(`${who}.${key}`, expanded)).filter(Boolean));
    center.append(...battlefield.map((key) => zone(`${who}.${key}`, expanded)).filter(Boolean));
    storage.append(...piles.map((key) => zone(`${who}.${key}`, expanded, true)).filter(Boolean));
    field.append(gear, center, storage);
    return section;
  }

  function combatLane(role, player, entries, value) {
    const lane = node("section", "", "duel-combat-lane");
    lane.dataset.combatRole = role;
    const heading = node("h4", "", "duel-combat-label");
    heading.append(node("span", role === "attack" ? "攻撃" : "ブロック"));
    if (value !== undefined && value !== "-") heading.append(node("strong", value));
    heading.append(node("span", person(player), "duel-combat-player"));
    lane.append(heading);
    if (entries.length) lane.append(renderCards("chain", entries, lane));
    return lane;
  }

  function combatChain(expanded) {
    const board = current.board;
    const area = board.zones.chain;
    if (!area || !board.links.length) return null;
    const chain = node("div", "", "duel-zone duel-grouped-chain");
    chain.dataset.zone = "chain";
    const history = node("details", "", "duel-chain-history");
    history.dataset.zone = "chain-history";
    history.append(node("summary", "以前のリンク・関連カード"));
    history.open = expanded.has("chain-history");
    const byId = new Map(area.cards.filter(({ id }) => id !== "-").map((entry) => [entry.id, entry]));
    const actionable = new Set(board.actions.map(({ object }) => object));
    const take = (id) => {
      const entry = byId.get(id);
      byId.delete(id);
      return entry;
    };
    for (const [index, link] of board.links.entries()) {
      const proxy = take(link.attack);
      const source = take(link.source);
      const attacks = [proxy, source].filter(Boolean);
      // An attack proxy and its source describe one attack. Keep each distinct legal target.
      if (proxy && source) {
        const canChooseProxy = actionable.has(proxy.id);
        const canChooseSource = actionable.has(source.id);
        if (!canChooseProxy && (canChooseSource || proxy.card === "?")) attacks.shift();
        else if (!canChooseSource) attacks.pop();
      }
      const blocks = link.blocks.map(take).filter(Boolean);
      const active = index === 0;
      if (!active && !attacks.length && !blocks.length) continue;
      const group = node("div", "", "duel-combat-link");
      group.setAttribute("role", "group");
      group.setAttribute("aria-label", active ? "現在の攻撃とブロック" : `チェーンリンク ${link.id}`);
      group.append(combatLane("attack", link.attacker, attacks, active ? board.combat?.attack : undefined),
        combatLane("block", link.defender, blocks, active ? board.combat?.defense : undefined));
      if (active) chain.append(group);
      else {
        history.append(group);
        if ([...attacks, ...blocks].some(({ id }) => actionable.has(id))) history.open = true;
      }
    }
    const other = area.cards.filter(({ id }) => id === "-" || byId.has(id));
    if (other.length) {
      history.append(renderCards("chain", other, history));
      if (other.some(({ id }) => actionable.has(id))) history.open = true;
    }
    if (history.childElementCount > 1) chain.append(history);
    return chain;
  }

  function arenaField(expanded, stackEntry) {
    const board = current.board;
    const arena = node("section", "", "duel-arena");
    const header = node("div", "", "duel-arena-header");
    const table = standalone && board.phase !== "setup";
    const groupedChain = table ? combatChain(expanded) : null;
    if (!groupedChain && board.combat && board.combat.attack !== "-") {
      const { attack, defense } = board.combat;
      const total = node("div", "", "duel-combat-total");
      for (const [label, value] of [["攻撃", attack], ["防御", defense]]) {
        const stat = node("span");
        stat.append(node("span", label), node("strong", value));
        total.append(stat);
      }
      header.append(total);
    }
    const slots = node("div", "", "duel-arena-slots");
    const chain = groupedChain ?? zone("chain", expanded);
    const stack = zone("stack", expanded);
    if (table) {
      if (stackEntry) stack?.querySelector('li[aria-current="true"]')?.setAttribute("data-entering", "");
      slots.append(...[stack, chain].filter(Boolean));
    } else {
      slots.append(...[chain, stack].filter(Boolean));
    }
    if (header.childElementCount) arena.append(header);
    arena.append(slots);
    if (table) arena.append(node("div", "", "duel-priority"));
    return arena;
  }

  function draw(stackEntry = false) {
    if (!current) return;
    const board = current.board;
    panel.dataset.stage = !board ? "hero" : board.phase === "setup" ? "setup" : "play";
    seats.textContent = standalone ? "1対1 · 1ゲーム先取"
      : `第${current.round} / ${current.rounds}ラウンド · 自分 席 ${current.seat} ／ 相手 席 ${current.opponent}`;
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
    } else {
      const expanded = new Set([...grid.querySelectorAll("details[open]")].map((item) => item.dataset.zone));
      const opponent = playerField("opponent", expanded);
      const self = playerField("self", expanded);
      const inventory = board.phase === "setup" && zone("self.inventory", expanded);
      const ownHand = board.phase !== "setup" && zone("self.hand", expanded);
      grid.replaceChildren(opponent, arenaField(expanded, stackEntry), self, ...(inventory ? [inventory] : []));
      hand.replaceChildren(...(ownHand ? [ownHand] : []));
      renderControls();
    }
    showPreview();
    setDisabled();
  }

  function updateTrack(track, index) {
    const next = track.children[index];
    track.hidden = !next;
    const previous = track.querySelector('[aria-current="step"]');
    if (next === previous) return;
    previous?.removeAttribute("aria-current");
    if (!next) return;
    next.setAttribute("aria-current", "step");
    const priorIndex = Number(track.style.getPropertyValue("--step-index"));
    track.toggleAttribute("data-reset", !previous || index < priorIndex);
    track.style.setProperty("--step-index", index);
  }

  function updateStatus() {
    if (!current) return;
    const board = current.board;
    const decision = standalone && board ? tableDecision(board) : undefined;
    if (turnStatus) {
      const turn = board ? `第${board.turn}ターン${board.active === "-" ? "" : `（${person(board.active)}）`}` : "";
      const step = combatSteps[board?.combat?.step];
      const phase = board?.phase === "actionPhase" ? "アクションフェイズ" : phases[board?.phase];
      const visibleTurn = board?.phase === "setup" ? "対戦準備" : turn;
      const description = phase ? ` · ${[phase, step].filter(Boolean).join(" · ")}` : "";
      if (turnStatus.textContent !== visibleTurn) turnStatus.textContent = visibleTurn;
      if (stepDescription.textContent !== description) stepDescription.textContent = description;
      updateTrack(phaseTrack, Object.keys(phases).indexOf(board?.phase));
      updateTrack(combatTrack, combatMilestones[board?.combat?.step]);
      const playing = board && !paused && !pending && !Object.hasOwn(results, board.result);
      const actor = decision?.name === "drawOffer" ? side() : board?.acting;
      status.parentElement.dataset.promptActor = playing && actor !== "-" ? (actor === side() ? "self" : "opponent") : "";
    }
    let summary;
    if (current.status === "final") summary = `${current.rounds}ラウンド完了 · 自分の最終順位 ${current.rank}位`;
    else if (standalone && board && Object.hasOwn(results, board.result)) summary = results[board.result];
    else if (paused) summary = standalone ? "一時停止中 · 相手の再接続を待っています。"
      : "一時停止中 · 全員の再接続を待っています。";
    else if (board && Object.hasOwn(results, board.result)) {
      const waiting = current.status === "review" ? "次のラウンドの開始を待っています。" : "ほかの卓の終了を待っています。";
      summary = `${results[board.result]} · ${waiting}`;
    }
    else if (pending) summary = "ホストの確認を待っています…";
    else if (!board) {
      summary = current.selected ? `${cardInfo(current.selected).name}を選択済み · 相手の準備を待っています。`
        : `${current.rounds}ラウンドで使うヒーローを選んでください。`;
    } else if (standalone) {
      summary = tablePrompt(board, decision);
    } else if (board.phase === "setup") {
      summary = board.acting !== side() ? "相手の準備を待っています。"
        : board.actions.some(({ action }) => action === "first") ? "先攻を選んでください。"
        : "装備を選び、30枚以上のデッキを確定してください。";
    } else {
      const turn = board.active === "-" ? `ターン ${board.turn}` : `${person(board.active)}のターン ${board.turn}`;
      const decision = board.acting === "-" ? "" : ` · ${person(board.acting)}が操作`;
      summary = `${turn} · ${phases[board.phase] ?? "対戦中"}${decision}`;
    }
    if (status.textContent !== summary) status.textContent = summary;
  }

  return {
    show(data, stopped, waiting) {
      const opened = Boolean(data && !current);
      const enteredTable = standalone && data?.board?.phase && data.board.phase !== "setup" &&
        (!current?.board?.phase || current.board.phase === "setup");
      if (opened) loadoutPane = "equipment";
      const changed = data?.seat !== current?.seat || data?.revision !== current?.revision ||
        data?.selected !== current?.selected || data?.round !== current?.round;
      const advanceFocus = changed && !inspect.open &&
        [grid, hand, controls].some((region) => region.contains(document.activeElement));
      const stackTop = standalone && data?.board?.zones.stack?.cards[0]?.id;
      const stackEntry = Boolean(stackTop && stackTop !== "-" &&
        !current?.board?.zones.stack?.cards.some(({ id }) => id === stackTop));
      if (changed) {
        confirming = undefined;
        selectedCard = undefined;
        notice.textContent = "";
      }
      current = data;
      paused = stopped;
      pending = waiting;
      panel.hidden = !data;
      panel.toggleAttribute("data-event-finished", data?.status === "final");
      if (!data && inspect.open) inspect.close();
      if (changed && data) draw(stackEntry);
      setDisabled();
      updateStatus();
      if (enteredTable) {
        panel.scrollIntoView({ block: "start" });
        status.focus({ preventScroll: true });
      } else if (opened) status.focus();
      else if (advanceFocus && data) status.focus({ preventScroll: true });
    },
    setCatalog(data) {
      catalog = data;
      previewedId = undefined;
      draw();
      updateStatus();
    },
    reject() { notice.textContent = "その操作は受け付けられませんでした。"; },
  };
}
