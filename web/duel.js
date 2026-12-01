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
const results = { win: "勝利", loss: "敗北", draw: "引き分け" };
const equipment = ["head", "chest", "arms", "legs", "weapon"];
const battlefield = ["hero", "permanent", "arsenal"];
const piles = ["deck", "graveyard", "pitch", "banished", "soul"];
const primaryActions = ["ready", "pass", "defendDone", "confirm", "skipArsenal"];
const tablePriorityActions = new Set(["pass", "defendDone"]);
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
    } else if (type === "c") {
      const [attack, defense] = fields;
      board.combat = { attack, defense };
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
    ? (current?.board?.zones?.stack?.cards[0] ?? current?.board?.zones?.chain?.cards[0])?.card
    : undefined)) {
    if (id === previewedId) return;
    previewedId = id;
    const card = id && id !== "?" ? cardInfo(id) : undefined;
    previewTitle.textContent = card?.name ?? "カード詳細";
    previewImage.replaceChildren(...(card ? [cardMedia(card)] : []));
  }

  function openInspector(id) {
    const card = cardInfo(id);
    inspectTitle.textContent = card.name;
    inspectImage.replaceChildren(cardMedia(card));
    inspect.showModal();
  }

  const side = () => current.side;
  const person = (id) => id === side() ? "自分" : "相手";

  function actionButton(move, withCard = false) {
    const label = standalone && move.action === "fill" ? "40枚まで自動で入れる" : actionLabels[move.action];
    let detail = move.detail === "-" ? "" : move.detail;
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
      if (!priorityMoves.length && board.acting !== "-" && confirming === undefined) {
        priority.append(node("span", board.acting === side() ? "選択待ち" : "相手が操作中", "duel-priority-label"));
      }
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
    const cards = node("ul", "", "duel-cards");
    for (const [index, { id, card }] of entries.entries()) {
      const entry = node("li");
      if (standalone && key === "self.hand") {
        entry.style.setProperty("--hand-angle", `${Math.max(-3, Math.min(3, index - (entries.length - 1) / 2)) * 2}deg`);
      }
      const visible = card && card !== "?";
      const media = visible ? cardMedia(cardInfo(card), !standalone && name !== "hand" && name !== "hero")
        : node("div", card === "?" ? "効果" : "", card === "?" ? "card-media" : "card-media duel-back");
      media.setAttribute("aria-hidden", "true");
      const available = id === "-" ? [] : board.actions.filter((move) => move.object === id);
      const selectable = available.length > 0 && board.phase !== "setup";
      const direct = standalone && selectable && available.length === 1 && directCardActions.has(available[0].action)
        ? available[0] : undefined;
      const cardName = visible ? cardInfo(card).name : card === "?" ? "効果" : "裏向き";
      const face = selectable || visible
        ? button("", selectable ? "selectCard" : "inspect", (event) => {
            if (direct) send({ index: direct.index });
            else if (selectable) selectCard(id, card, face, event.detail === 0);
            else openInspector(card);
          })
        : node("div");
      face.className = "duel-card";
      if (selectable) face.dataset.playable = "";
      if (selectable && !direct) face.setAttribute("aria-pressed", String(selectedCard?.id === id));
      face.append(media);
      if (visible) face.append(node("span", cardName, "duel-card-name"));
      if (!visible && !selectable) face.append(node("span", cardName, "duel-visually-hidden"));
      if (face.tagName === "BUTTON") face.title = direct ? `${cardName} · ${actionLabels[direct.action]}` : cardName;
      if (direct) face.setAttribute("aria-label", face.title);
      else if (selectable) face.setAttribute("aria-label", `${cardName}の操作を選ぶ`);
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

  function arenaField(expanded) {
    const board = current.board;
    const arena = node("section", "", "duel-arena");
    const header = node("div", "", "duel-arena-header");
    if (board.combat) {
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
    slots.append(...["chain", "stack"].map((key) => zone(key, expanded)).filter(Boolean));
    if (header.childElementCount) arena.append(header);
    arena.append(slots);
    if (standalone && board.phase !== "setup") arena.append(node("div", "", "duel-priority"));
    return arena;
  }

  function draw() {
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
      grid.replaceChildren(opponent, arenaField(expanded), self, ...(inventory ? [inventory] : []));
      hand.replaceChildren(...(ownHand ? [ownHand] : []));
      renderControls();
    }
    showPreview();
    setDisabled();
  }

  function updateStatus() {
    if (!current) return;
    const board = current.board;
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
    } else if (board.phase === "setup") {
      summary = board.acting !== side() ? "相手の準備を待っています。"
        : board.actions.some(({ action }) => action === "first") ? "先攻を選んでください。"
        : standalone ? "装備を選び、40枚のデッキを確定してください。"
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
      if (changed && data) draw();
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
