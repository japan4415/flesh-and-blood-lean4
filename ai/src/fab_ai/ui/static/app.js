(() => {
  "use strict";

  const COMBAT_STEPS = ["layer", "attack", "defend", "reaction", "damage", "resolution", "close"];

  const state = {
    config: null,
    payload: null,
    busy: false,
    autoPlaying: false,
    autoTimer: null,
    speedMs: 700,
    inspectedCard: null,
  };

  // --- DOM refs ---
  const $ = (id) => document.getElementById(id);
  const els = {
    deckSubtitle: $("deck-subtitle"),
    turnPill: $("turn-pill"),
    selSeat0: $("sel-seat0"),
    selSeat1: $("sel-seat1"),
    selAdvisor: $("sel-advisor"),
    inpSeed: $("inp-seed"),
    btnRandSeed: $("btn-rand-seed"),
    btnNewGame: $("btn-new-game"),
    btnFlip: $("btn-flip"),
    chkReveal: $("chk-reveal"),
    chkOracle: $("chk-oracle"),

    tugBottom: $("tug-bottom"),
    tugTop: $("tug-top"),
    tugBottomLabel: $("tug-bottom-label"),
    tugTopLabel: $("tug-top-label"),

    historyBanner: $("history-banner"),
    historyBannerText: $("history-banner-text"),
    btnBranchHere: $("btn-branch-here"),
    btnBackLive: $("btn-back-live"),

    topRow: $("top-row"),
    topEquip: $("top-equip"),
    topWeapon: $("top-weapon"),
    topHero: $("top-hero"),
    topPlayerTag: $("top-player-tag"),
    topResources: $("top-resources"),
    topHand: $("top-hand"),
    topArsenal: $("top-arsenal"),
    topPiles: $("top-piles"),

    bottomRow: $("bottom-row"),
    bottomEquip: $("bottom-equip"),
    bottomWeapon: $("bottom-weapon"),
    bottomHero: $("bottom-hero"),
    bottomPlayerTag: $("bottom-player-tag"),
    bottomResources: $("bottom-resources"),
    bottomHand: $("bottom-hand"),
    bottomArsenal: $("bottom-arsenal"),
    bottomPiles: $("bottom-piles"),

    combatStage: $("combat-stage"),
    combatStepper: $("combat-stepper"),
    combatClash: $("combat-clash"),
    combatAttacking: $("combat-attacking"),
    combatDefending: $("combat-defending"),
    auxArenaStrip: $("aux-arena-strip"),

    promptBar: $("prompt-bar"),
    promptTitle: $("prompt-title"),
    promptCause: $("prompt-cause"),
    promptDetail: $("prompt-detail"),
    quickActions: $("quick-actions"),

    btnAutoplay: $("btn-autoplay"),
    btnStepAi: $("btn-step-ai"),
    btnPlayTop: $("btn-play-top"),
    btnUndo: $("btn-undo"),
    rngSpeed: $("rng-speed"),
    lblSpeed: $("lbl-speed"),
    btnSaveKifu: $("btn-save-kifu"),
    kifuStatusBar: $("kifu-status-bar"),

    selKifuMode: $("sel-kifu-mode"),
    inpKifuEpochs: $("inp-kifu-epochs"),
    inpKifuKl: $("inp-kifu-kl"),
    chkKifuSwitch: $("chk-kifu-switch"),
    btnTrainKifu: $("btn-train-kifu"),
    kifuTrainResult: $("kifu-train-result"),
    kifuList: $("kifu-list"),

    evalEntropyBadge: $("eval-entropy-badge"),
    valWinprob: $("val-winprob"),
    valPubRaw: $("val-pub-raw"),
    boxOracleMetric: $("box-oracle-metric"),
    valOracleProb: $("val-oracle-prob"),
    valOracleRaw: $("val-oracle-raw"),
    valLifeDiff: $("val-life-diff"),
    valRemTurns: $("val-rem-turns"),
    evalChart: $("eval-chart"),

    actionsCountBadge: $("actions-count-badge"),
    actionsList: $("actions-list"),

    tabLog: $("tab-log"),
    tabPitch: $("tab-pitch"),
    tabCard: $("tab-card"),

    pileModal: $("pile-modal"),
    pileModalTitle: $("pile-modal-title"),
    pileModalCards: $("pile-modal-cards"),
    pileModalClose: $("pile-modal-close"),
    pileModalX: $("pile-modal-x"),

    cardZoomPreview: $("card-zoom-preview"),
    cardZoomImg: $("card-zoom-img"),
    cardZoomMeta: $("card-zoom-meta"),
  };

  // --- API Helpers ---
  async function apiGet(url) {
    const res = await fetch(url, { cache: "no-store" });
    const data = await res.json();
    if (!res.ok) throw new Error(data.error || `HTTP ${res.status}`);
    return data;
  }

  async function apiPost(url, body = {}) {
    const res = await fetch(url, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(body),
    });
    const data = await res.json();
    if (!res.ok) throw new Error(data.error || `HTTP ${res.status}`);
    return data;
  }

  function shortControllerName(spec) {
    if (spec === "human") return "Human (自分)";
    if (spec === "heuristic") return "HeuristicBot";
    if (spec === "random") return "RandomBot";
    if (spec.startsWith("cycle:")) {
      const base = spec.slice(6);
      return `⚡ 1サイクル先読み: ${shortControllerName(base)}`;
    }
    if (spec.startsWith("mcts") && spec.includes(":")) {
      const base = spec.slice(spec.indexOf(":") + 1);
      return `🔍 M3探索: ${shortControllerName(base)}`;
    }
    if (spec.includes("kifu_ft/")) {
      const name = spec.split("/").pop().replace(".pt", "");
      if (name === "best") return "棋譜AI (最新)";
      const m = name.match(/(\d{2})(\d{2})\d{2}$/);
      return m ? `棋譜AI (${m[1]}:${m[2]})` : `棋譜AI (${name})`;
    }
    const parts = spec.split("/");
    return parts.length >= 2 ? parts.slice(-2).join("/") : spec;
  }

  function formatSigned(val, digits = 1) {
    const n = Number(val || 0);
    return `${n >= 0 ? "+" : ""}${n.toFixed(digits)}`;
  }

  function escapeHtml(str) {
    return String(str ?? "")
      .replaceAll("&", "&amp;")
      .replaceAll("<", "&lt;")
      .replaceAll(">", "&gt;")
      .replaceAll('"', "&quot;");
  }

  // --- Card Rendering ---
  function isHumanVsAi(payload) {
    if (!payload || !payload.settings) return false;
    return (payload.settings.seat0 === "human") !== (payload.settings.seat1 === "human");
  }

  function canUserAct(payload) {
    if (!payload || !payload.is_live || payload.frame.done) return false;
    if (isHumanVsAi(payload)) {
      return Boolean(payload.active_is_human);
    }
    return Boolean(payload.active_is_human) || !state.autoPlaying;
  }

  function pitchBarClass(card, isHero = false) {
    if (isHero) return "pitch-hero";
    if (!card) return "pitch-equip";
    if (card.color === "red") return "pitch-red";
    if (card.color === "yellow") return "pitch-yellow";
    if (card.color === "blue") return "pitch-blue";
    return "pitch-equip";
  }

  function buildCardElement(item, opts = {}) {
    const { size = "normal", isHero = false, isWeapon = false, life = null, oidActions = null } = opts;
    const div = document.createElement("div");

    if (!item) {
      div.className = `fab-card card-empty ${size === "sm" ? "card-sm" : ""}`;
      div.textContent = opts.emptyLabel || "—";
      return div;
    }

    if (!item.card) {
      div.className = `fab-card card-back ${size === "sm" ? "card-sm" : ""}`;
      return div;
    }

    const card = item.card;
    const classes = ["fab-card"];
    if (size === "sm") classes.push("card-sm");
    if (size === "combat") classes.push("card-combat");
    if (isHero) classes.push("card-hero");
    if (isWeapon) classes.push("card-weapon");
    if (item.tapped) classes.push("tapped");

    const legalActs = item.oid != null && oidActions ? oidActions.get(item.oid) || [] : [];
    const canInteract = canUserAct(state.payload) && legalActs.length > 0;
    if (canInteract) {
      const topAct = legalActs[0];
      classes.push(topAct.is_top ? "ai-top-pick" : "playable");
    }

    div.className = classes.join(" ");
    if (item.oid != null) {
      div.dataset.oid = String(item.oid);
    }

    // Inline AI probability pill on playable cards
    let evalPillHtml = "";
    if (canInteract) {
      const topAct = legalActs[0];
      const totalProb = legalActs.reduce((acc, a) => acc + (a.prob || 0), 0);
      const pct = Math.round(totalProb * 100);
      const star = topAct.is_top ? "★ " : "";
      evalPillHtml = `<div class="card-eval-pill ${topAct.is_top ? "top" : "alt"}">${star}${pct}%</div>`;
    }

    // Pitch pips
    let pipsHtml = "";
    if (card.pitch && card.color) {
      pipsHtml = `<div class="pitch-pips">${`<span class="pip ${escapeHtml(card.color)}"></span>`.repeat(card.pitch)}</div>`;
    } else if (isHero) {
      pipsHtml = `<span class="hero-intellect">INT ${card.intellect ?? 4}</span>`;
    } else {
      pipsHtml = `<span></span>`;
    }

    // Cost orb
    const costHtml = card.cost != null ? `<div class="cost-orb">${card.cost}</div>` : "";

    // Center body
    let bodyHtml = "";
    if (isHero) {
      bodyHtml = `
        <div class="hero-life-orb">${life ?? card.life ?? 20}</div>
        <div class="card-name">${escapeHtml(card.name)}</div>
      `;
    } else {
      const kwHtml =
        size !== "sm" && card.keywords && card.keywords.length > 0
          ? `<div class="card-keywords">${card.keywords
              .slice(0, 2)
              .map((k) => `<span class="kw-chip">${escapeHtml(k)}</span>`)
              .join("")}</div>`
          : "";
      const shortType = (card.types || []).join(" ");
      bodyHtml = `
        <div class="card-name">${escapeHtml(card.name)}</div>
        ${size !== "sm" ? `<div class="card-type">${escapeHtml(shortType)}</div>` : ""}
        ${kwHtml}
      `;
    }

    // Bottom stats (Power / Defense + Counters)
    const pwrHtml =
      card.power != null
        ? `<span class="stat-badge stat-power">⚔${card.power}${
            item.plus_p ? `<span class="counter-chip">+${item.plus_p}</span>` : ""
          }</span>`
        : item.plus_p
        ? `<span class="counter-chip">+${item.plus_p}P</span>`
        : "<span></span>";
    const defHtml =
      card.defense != null
        ? `<span class="stat-badge stat-defense">🛡${card.defense}${
            item.minus_d ? `<span class="counter-chip neg">-${item.minus_d}</span>` : ""
          }</span>`
        : item.minus_d
        ? `<span class="counter-chip neg">-${item.minus_d}D</span>`
        : "<span></span>";

    const faceDownChip = item.face_down
      ? `<span class="facedown-chip" title="裏向き（自分のみ閲覧可）">裏</span>`
      : "";

    const liveOverlayHtml = isHero
      ? `<div class="hero-live-orb" title="現在ライフ">${life ?? card.life ?? 20}</div>`
      : size === "sm"
      ? `<div class="card-live-overlay"><div class="card-sm-scrim">
           <span class="card-sm-title">${escapeHtml(card.name)}</span>
           ${
             card.defense != null
               ? `<span class="stat-badge stat-defense">🛡${Math.max(0, card.defense - (item.minus_d || 0))}</span>`
               : ""
           }
         </div></div>`
      : item.plus_p || item.minus_d || item.face_down
      ? `<div class="card-live-overlay"><div class="card-counters-row">
           ${item.plus_p ? `<span class="counter-chip">+${item.plus_p}⚔</span>` : faceDownChip || "<span></span>"}
           ${item.minus_d ? `<span class="counter-chip neg">-${item.minus_d}🛡</span>` : "<span></span>"}
         </div></div>`
      : "";

    const artLayerHtml = card.image_url
      ? `<div class="card-art-frame"><img class="card-art-img" src="${escapeHtml(card.image_url)}" alt="${escapeHtml(card.name)}" loading="lazy" /></div>`
      : "";

    div.innerHTML = `
      ${evalPillHtml}
      ${artLayerHtml}
      ${liveOverlayHtml}
      <div class="card-fallback-layer">
        <div class="pitch-bar ${pitchBarClass(card, isHero)}"></div>
        <div class="card-top-row">${pipsHtml}${costHtml}</div>
        <div class="card-body">${bodyHtml}</div>
        ${!isHero ? `<div class="card-bottom-row">${pwrHtml}${defHtml}</div>` : ""}
      </div>
    `;

    const imgEl = div.querySelector(".card-art-img");
    if (imgEl) {
      imgEl.addEventListener("load", () => div.classList.add("has-art"));
      imgEl.addEventListener("error", () => {
        imgEl.remove();
        div.classList.remove("has-art");
      });
      if (imgEl.complete && imgEl.naturalWidth > 0) {
        div.classList.add("has-art");
      }
    }

    // Hover -> Card Inspector detail + Talishar floating card zoom preview
    div.addEventListener("mouseenter", () => {
      renderCardDetail(card, item);
      showCardZoom(card);
    });
    div.addEventListener("mouseleave", () => {
      hideCardZoom();
    });

    // Direct Click -> Play/Defend/Pitch/Activate card!
    if (canInteract) {
      div.title = legalActs.map((a) => `${a.title} (${(a.prob * 100).toFixed(1)}%)`).join("\n");
      div.addEventListener("click", (ev) => {
        ev.stopPropagation();
        if (legalActs.length === 1) {
          executeAction(legalActs[0].idx);
        } else {
          // Multiple actions for this card (e.g. Opt Top/Bottom or multiple modes): focus them in Ranked Actions
          highlightActionsForOid(item.oid);
        }
      });
    }

    return div;
  }

  function highlightCardsByOids(oids, on) {
    document.querySelectorAll(".fab-card.hover-highlight").forEach((el) => el.classList.remove("hover-highlight"));
    if (!on || !oids) return;
    for (const oid of oids) {
      if (oid == null) continue;
      document.querySelectorAll(`.fab-card[data-oid="${oid}"]`).forEach((el) => {
        el.classList.add("hover-highlight");
      });
    }
  }

  function highlightActionsForOid(oid) {
    const rows = els.actionsList.querySelectorAll(`.action-row[data-oid1="${oid}"]`);
    if (rows.length > 0) {
      rows[0].scrollIntoView({ behavior: "smooth", block: "nearest" });
      rows.forEach((r) => {
        r.style.outline = "2px solid #facc15";
        setTimeout(() => {
          r.style.outline = "";
        }, 1200);
      });
    }
  }

  // --- Player Side Rendering ---
  function renderPlayerRow(side, isBottom, oidActions) {
    const rowEl = isBottom ? els.bottomRow : els.topRow;
    const equipEl = isBottom ? els.bottomEquip : els.topEquip;
    const weaponEl = isBottom ? els.bottomWeapon : els.topWeapon;
    const heroEl = isBottom ? els.bottomHero : els.topHero;
    const tagEl = isBottom ? els.bottomPlayerTag : els.topPlayerTag;
    const resEl = isBottom ? els.bottomResources : els.topResources;
    const handEl = isBottom ? els.bottomHand : els.topHand;
    const arsEl = isBottom ? els.bottomArsenal : els.topArsenal;
    const pilesEl = isBottom ? els.bottomPiles : els.topPiles;

    rowEl.classList.toggle("has-priority", Boolean(side.has_priority));

    // Player tag & resources
    tagEl.innerHTML = `
      ${side.has_priority ? '<span class="priority-dot" title="優先権あり"></span>' : ""}
      <span>Seat ${side.seat} · ${escapeHtml(shortControllerName(side.controller))}</span>
      ${side.is_active_player ? '<span class="turn-crown">Turn Player</span>' : ""}
    `;
    resEl.innerHTML = `
      <span class="res-badge res-energy" title="浮いているリソース">⚡ ${side.resources}</span>
      <span class="res-badge res-ap" title="アクションポイント">▶ ${side.ap} AP</span>
      ${side.chi > 0 ? `<span class="res-badge">☯ ${side.chi}</span>` : ""}
    `;

    // Equipment (Head / Chest / Arms / Legs)
    equipEl.innerHTML = "";
    for (const [slotKey, label] of [
      ["head", "HEAD"],
      ["chest", "CHEST"],
      ["arms", "ARMS"],
      ["legs", "LEGS"],
    ]) {
      const item = (side.equipment[slotKey] || [])[0] || null;
      equipEl.appendChild(
        buildCardElement(item, { size: "sm", emptyLabel: label, oidActions })
      );
    }

    // Weapon
    weaponEl.innerHTML = "";
    const wItem = (side.weapon || [])[0] || null;
    weaponEl.appendChild(
      buildCardElement(wItem, { isWeapon: true, emptyLabel: "WEAPON", oidActions })
    );

    // Hero
    heroEl.innerHTML = "";
    const hItem = (side.hero || [])[0] || null;
    heroEl.appendChild(
      buildCardElement(hItem, { isHero: true, life: side.life, emptyLabel: "HERO", oidActions })
    );

    // Hand
    handEl.innerHTML = "";
    if (!side.hand.items || side.hand.items.length === 0) {
      handEl.innerHTML = `<div class="muted pad-sm">手札なし (0枚)</div>`;
    } else {
      for (const item of side.hand.items) {
        handEl.appendChild(buildCardElement(item, { oidActions }));
      }
    }

    // Arsenal
    arsEl.innerHTML = "";
    const arsItem = (side.arsenal.items || [])[0] || null;
    arsEl.appendChild(
      buildCardElement(arsItem, { emptyLabel: "EMPTY", oidActions })
    );

    // Piles (Pitch, GY, Deck, Banish)
    pilesEl.innerHTML = "";
    const pileDefs = [
      {
        label: "Pitch",
        count: side.pitch.count,
        sub: side.pitch.items.length ? side.pitch.items[0].card?.name || "" : "",
        items: side.pitch.items,
        modalTitle: `Seat ${side.seat} Pitch Zone (${side.pitch.count})`,
      },
      {
        label: "Graveyard",
        count: side.graveyard.count,
        sub: side.graveyard.items.length ? side.graveyard.items[0].card?.name || "" : "",
        items: side.graveyard.items,
        modalTitle: `Seat ${side.seat} Graveyard (${side.graveyard.count})`,
      },
      {
        label: "Deck",
        count: side.deck.count,
        sub: side.pitch_stack.length ? `底判明 ${side.pitch_stack.length}枚` : "",
        items: null,
        pitchStack: side.pitch_stack,
        modalTitle: `Seat ${side.seat} Known Pitch Stack (FIFO Bottom Order)`,
      },
      {
        label: "Banished",
        count: side.banished.count,
        sub: side.banished.items.length ? side.banished.items[0].card?.name || "" : "",
        items: side.banished.items,
        modalTitle: `Seat ${side.seat} Banished (${side.banished.count})`,
      },
    ];

    for (const p of pileDefs) {
      const tile = document.createElement("div");
      tile.className = "pile-tile";
      tile.innerHTML = `
        <div class="pile-label">${p.label}</div>
        <div class="pile-count">${p.count}</div>
        <div class="pile-sub">${escapeHtml(p.sub || "—")}</div>
      `;
      tile.addEventListener("click", () => {
        if (p.items) {
          openPileModal(p.modalTitle, p.items);
        } else if (p.pitchStack) {
          const fakeItems = p.pitchStack.map((c) => ({ card: c, face_down: false }));
          openPileModal(p.modalTitle, fakeItems);
        }
      });
      pilesEl.appendChild(tile);
    }
  }

  function openPileModal(title, items) {
    els.pileModalTitle.textContent = title;
    els.pileModalCards.innerHTML = "";
    if (!items || items.length === 0) {
      els.pileModalCards.innerHTML = `<div class="muted pad-sm">カードがありません。</div>`;
    } else {
      for (const it of items) {
        els.pileModalCards.appendChild(buildCardElement(it));
      }
    }
    els.pileModal.classList.remove("hidden");
  }

  // --- Center Arena (Combat Chain, Stack, Selection, Prompt) ---
  function renderCenterArena(frame, oidActions) {
    // 1. Combat Chain
    if (frame.combat) {
      els.combatStage.classList.remove("hidden");
      const curStep = frame.combat.step || "";
      els.combatStepper.innerHTML = COMBAT_STEPS.map(
        (s) => `<span class="step-pill ${s === curStep ? "active" : ""}">${s.toUpperCase()}</span>`
      ).join("");

      const atk = frame.combat.attack_power ?? "—";
      const def = frame.combat.total_defense ?? 0;
      const leak = frame.combat.leaking;
      const leakHtml =
        leak == null
          ? ""
          : leak === 0
          ? `<span class="clash-leak blocked">完全防御 🛡</span>`
          : `<span class="clash-leak">貫通 ${leak} dmg</span>`;

      const domUsed = frame.combat.defending_from_hand ?? 0;
      const kwChips = [
        frame.combat.dominate
          ? `<span class="badge-chip kw-dominate" title="手札からの防御（Defense Reaction 含む）は合計 1 枚まで">DOMINATE (手札 ${domUsed}/1)</span>`
          : "",
        frame.combat.overpower ? `<span class="badge-chip kw-dominate">OVERPOWER</span>` : "",
        frame.combat.crush ? `<span class="badge-chip kw-crush">CRUSH</span>` : "",
        frame.combat.go_again ? `<span class="badge-chip kw-goagain">GO AGAIN</span>` : "",
      ].join("");

      els.combatClash.innerHTML = `
        <span class="clash-atk">⚔ ${atk}</span>
        <span class="muted">vs</span>
        <span class="clash-def">🛡 ${def}</span>
        ${leakHtml}
        ${kwChips}
        <span class="badge-chip">Link ${frame.combat.links}</span>
      `;

      els.combatAttacking.innerHTML = "";
      for (const it of frame.combat.attacking || []) {
        els.combatAttacking.appendChild(buildCardElement(it, { size: "combat", oidActions }));
      }
      els.combatDefending.innerHTML = "";
      if (!frame.combat.defending || frame.combat.defending.length === 0) {
        els.combatDefending.innerHTML = `<div class="muted pad-sm">防御カードなし</div>`;
      } else {
        for (const it of frame.combat.defending) {
          els.combatDefending.appendChild(buildCardElement(it, { size: "combat", oidActions }));
        }
      }
    } else {
      els.combatStage.classList.add("hidden");
    }

    // 2. Aux strip: Stack / Interactive Card Picker (Arsenal, Pitch Return, Heave/Reveal) / Selection Choices / Visible Deck Top
    const hasStack = frame.stack && frame.stack.length > 0;
    const hasSel = frame.selection_choices && frame.selection_choices.length > 0;
    const hasTop = Boolean(frame.deck_top);

    // Build interactive card picker items whenever the user must choose cards in End Phase or Trigger prompts
    const pickerActions = canUserAct(state.payload)
      ? (frame.evaluation.actions || []).filter(
          (a) =>
            a.obj1 != null &&
            a.card &&
            (a.kind === "pitch_return_pick" ||
              a.kind === "arsenal_put" ||
              a.kind === "pick_shuffle_card" ||
              a.kind === "pick_discard_card" ||
              a.kind === "pick_hand_cost_card" ||
              a.kind === "hand_to_deck_pick" ||
              a.kind === "pick_object_target")
        )
      : [];
    const hasPicker = pickerActions.length > 0;

    if (hasStack || hasSel || hasTop || hasPicker) {
      els.auxArenaStrip.classList.remove("hidden");
      els.auxArenaStrip.innerHTML = "";
      if (hasPicker) {
        const firstKind = pickerActions[0].kind;
        let pickerTitle = `カード選択 (${pickerActions.length}枚)`;
        if (firstKind === "pitch_return_pick") {
          pickerTitle = `山札の底へ戻すカードを選択 (${pickerActions.length}枚 · 先に選ぶほど下)`;
        } else if (firstKind === "arsenal_put") {
          pickerTitle = `アーセナルに伏せるカードを選択 (${pickerActions.length}枚)`;
        } else if (firstKind === "pick_shuffle_card") {
          pickerTitle =
            frame.phase === "end_phase"
              ? `Heave 対象カードを選択 (${pickerActions.length}枚)`
              : `公開するカードを選択 (${pickerActions.length}枚)`;
        } else if (firstKind === "pick_object_target") {
          pickerTitle = `対象カードを選択 (${pickerActions.length}枚)`;
        }
        const wrap = document.createElement("div");
        wrap.className = "choice-picker-group";
        const lbl = document.createElement("span");
        lbl.className = "aux-strip-label";
        lbl.textContent = pickerTitle;
        wrap.appendChild(lbl);
        const cardsRow = document.createElement("div");
        cardsRow.className = "choice-picker-cards";
        const pickerCardSize = frame.combat ? "sm" : "combat";
        for (const act of pickerActions) {
          const fakeItem = {
            oid: act.obj1,
            card_id: act.card.id,
            card: act.card,
            face_down: false,
            zone: "selection",
          };
          cardsRow.appendChild(buildCardElement(fakeItem, { size: pickerCardSize, oidActions }));
        }
        wrap.appendChild(cardsRow);
        els.auxArenaStrip.appendChild(wrap);
      }
      if (hasStack) {
        const lbl = document.createElement("span");
        lbl.className = "aux-strip-label";
        lbl.textContent = `STACK (${frame.stack.length})`;
        els.auxArenaStrip.appendChild(lbl);
        for (const it of frame.stack) {
          els.auxArenaStrip.appendChild(buildCardElement(it, { size: "combat", oidActions }));
        }
      }
      if (hasSel && !hasPicker) {
        const lbl = document.createElement("span");
        lbl.className = "aux-strip-label";
        lbl.textContent = `選択候補 (${frame.selection_choices.length})`;
        els.auxArenaStrip.appendChild(lbl);
        for (const it of frame.selection_choices) {
          els.auxArenaStrip.appendChild(buildCardElement(it, { size: "combat", oidActions }));
        }
      }
      if (hasTop) {
        const lbl = document.createElement("span");
        lbl.className = "aux-strip-label";
        lbl.textContent = "山札トップ";
        els.auxArenaStrip.appendChild(lbl);
        els.auxArenaStrip.appendChild(buildCardElement(frame.deck_top, { size: "combat", oidActions }));
      }
    } else {
      els.auxArenaStrip.classList.add("hidden");
    }

    // 3. Prompt bar & Cause Card chips & Quick Buttons
    els.promptBar.className = `prompt-bar kind-${frame.prompt.kind || "priority"}`;
    els.promptTitle.textContent = frame.prompt.title;
    els.promptDetail.textContent = frame.prompt.detail;

    // Render Lean-verified source card / pending triggers causing the current decision
    els.promptCause.innerHTML = "";
    const causeChips = [];
    if (frame.prompt.source_card) {
      causeChips.push({
        prefix: "発生源",
        label: frame.prompt.source_label || frame.prompt.source_card.name,
        card: frame.prompt.source_card,
      });
    } else if (Array.isArray(frame.prompt.pending_triggers) && frame.prompt.pending_triggers.length > 0) {
      for (const tr of frame.prompt.pending_triggers) {
        if (!tr || !tr.card) continue;
        const col = tr.card.color ? ` (${tr.card.color[0].toUpperCase()})` : "";
        const own = tr.owner_label ? `[${tr.owner_label}] ` : "";
        causeChips.push({
          prefix: "誘発元",
          label: `${own}${tr.card.name}${col}`,
          card: tr.card,
        });
      }
    }
    if (causeChips.length > 0) {
      els.promptCause.classList.remove("hidden");
      for (const ch of causeChips) {
        const chip = document.createElement("div");
        const colCls = ch.card.color ? `p-${ch.card.color}` : "p-equip";
        chip.className = `cause-chip ${colCls}`;
        chip.innerHTML = `
          ${ch.card.image_url ? `<img class="cause-thumb" src="${escapeHtml(ch.card.image_url)}" alt="${escapeHtml(ch.card.name)}" />` : ""}
          <span class="cause-prefix">${escapeHtml(ch.prefix)}</span>
          <span class="cause-name">${escapeHtml(ch.label)}</span>
        `;
        chip.addEventListener("mouseenter", () => {
          renderCardDetail(ch.card, null);
          showCardZoom(ch.card);
        });
        chip.addEventListener("mouseleave", () => hideCardZoom());
        els.promptCause.appendChild(chip);
      }
    } else {
      els.promptCause.classList.add("hidden");
    }

    els.quickActions.innerHTML = "";
    if (canUserAct(state.payload)) {
      const quickKinds = new Set([
        "pass",
        "defend_done",
        "arsenal_skip",
        "pick_may",
        "opt_pick",
        "pick_trigger_start",
        "pick_mode",
        "cancel_play",
      ]);
      const quickList = frame.evaluation.actions
        .filter((a) => quickKinds.has(a.kind) || (a.kind === "pick_shuffle_card" && a.obj1 == null))
        .slice(0, 4);
      for (const act of quickList) {
        const btn = document.createElement("button");
        btn.className = `quick-btn ${act.is_top ? "is-top" : ""}`;
        btn.innerHTML = `
          <span>${act.is_top ? "★ " : ""}${escapeHtml(act.title)}</span>
          <span class="quick-prob">${(act.prob * 100).toFixed(0)}%</span>
        `;
        btn.addEventListener("click", () => executeAction(act.idx));
        els.quickActions.appendChild(btn);
      }
    } else if (state.payload.is_live && !frame.done && isHumanVsAi(state.payload) && !state.payload.active_is_human) {
      const pill = document.createElement("span");
      pill.className = "ai-thinking-pill";
      pill.textContent = state.autoPlaying ? "🤖 AI 応答中..." : "⏸ AI 一時停止中（▶ Auto で再開）";
      els.quickActions.appendChild(pill);
    }
  }

  // --- Right Inspector: Evaluation, Chart, Ranked Actions, Tabs ---
  function renderEvaluation(payload) {
    const frame = payload.frame;
    const ev = frame.evaluation;
    const bPct = ev.bottom_win_prob * 100;
    const tPct = 100 - bPct;

    // Tug-of-war bar
    els.tugBottom.style.width = `${Math.max(4, Math.min(96, bPct))}%`;
    els.tugTop.style.width = `${Math.max(4, Math.min(96, tPct))}%`;
    els.tugBottomLabel.textContent = `Seat ${frame.bottom.seat}: ${bPct.toFixed(1)}%`;
    els.tugTopLabel.textContent = `${tPct.toFixed(1)}% :Seat ${frame.top.seat}`;

    // Numeric metrics
    els.valWinprob.textContent = `${bPct.toFixed(1)}%`;
    els.valPubRaw.textContent = `V_pub = ${formatSigned(ev.bottom_pub_value ?? ev.pub_value, 3)}`;

    const showOra = payload.settings.show_oracle_value;
    els.boxOracleMetric.classList.toggle("hidden", !showOra);
    els.valOracleProb.textContent = `${(ev.bottom_oracle_win_prob * 100).toFixed(1)}%`;
    els.valOracleRaw.textContent = `V_oracle = ${formatSigned(ev.bottom_oracle_value ?? ev.oracle_value, 3)}`;

    els.valLifeDiff.textContent = `${formatSigned(ev.expected_life_diff, 1)} life`;
    els.valRemTurns.textContent = `${Number(ev.remaining_turns || 0).toFixed(1)} T`;

    const entRatio = ev.max_entropy > 0 ? ev.entropy / ev.max_entropy : 0;
    const entMood = entRatio < 0.25 ? "確信" : entRatio < 0.6 ? "検討" : "拮抗";
    els.evalEntropyBadge.textContent = `H=${ev.entropy.toFixed(2)} (${entMood})`;

    renderEvalChart(payload.timeline, payload.view_frame_idx, showOra);
    renderRankedActions(frame, payload.is_live);
    renderLogsAndPitch(payload);
  }

  function renderEvalChart(timeline, currentIdx, showOracle) {
    const svg = els.evalChart;
    const W = 360;
    const H = 88;
    const padX = 6;
    const padY = 6;
    const n = timeline.length;
    if (n === 0) {
      svg.innerHTML = "";
      return;
    }

    const xOf = (i) => (n === 1 ? W / 2 : padX + (i / (n - 1)) * (W - 2 * padX));
    const yOf = (p) => padY + (1 - Math.max(0, Math.min(1, p))) * (H - 2 * padY);

    const pubPts = timeline.map((pt, i) => `${xOf(i).toFixed(1)},${yOf(pt.bottom_win_prob).toFixed(1)}`).join(" ");
    const oraPts = timeline
      .map((pt, i) => `${xOf(i).toFixed(1)},${yOf(pt.bottom_oracle_win_prob).toFixed(1)}`)
      .join(" ");

    const areaPts = `${xOf(0).toFixed(1)},${H - padY} ${pubPts} ${xOf(n - 1).toFixed(1)},${H - padY}`;
    const curX = xOf(currentIdx);
    const curY = yOf(timeline[currentIdx]?.bottom_win_prob ?? 0.5);

    svg.innerHTML = `
      <defs>
        <linearGradient id="pubGrad" x1="0" y1="0" x2="0" y2="1">
          <stop offset="0%" stop-color="#38bdf8" stop-opacity="0.34"/>
          <stop offset="100%" stop-color="#38bdf8" stop-opacity="0.02"/>
        </linearGradient>
      </defs>
      <line x1="0" y1="${yOf(0.75)}" x2="${W}" y2="${yOf(0.75)}" stroke="rgba(148,163,184,0.12)" stroke-dasharray="3 3"/>
      <line x1="0" y1="${yOf(0.5)}" x2="${W}" y2="${yOf(0.5)}" stroke="rgba(255,255,255,0.28)" stroke-dasharray="4 3"/>
      <line x1="0" y1="${yOf(0.25)}" x2="${W}" y2="${yOf(0.25)}" stroke="rgba(148,163,184,0.12)" stroke-dasharray="3 3"/>
      <polygon points="${areaPts}" fill="url(#pubGrad)" />
      ${showOracle ? `<polyline fill="none" stroke="#a78bfa" stroke-width="1.4" stroke-dasharray="3 2" points="${oraPts}" />` : ""}
      <polyline fill="none" stroke="#38bdf8" stroke-width="2" points="${pubPts}" />
      <line x1="${curX}" y1="0" x2="${curX}" y2="${H}" stroke="#facc15" stroke-width="1.5" />
      <circle cx="${curX}" cy="${curY}" r="4" fill="#facc15" stroke="#0b111c" stroke-width="1.5" />
    `;
  }

  function renderRankedActions(frame, isLive) {
    const actions = frame.evaluation.actions || [];
    els.actionsCountBadge.textContent = `${actions.length} 択`;
    els.actionsList.innerHTML = "";

    if (actions.length === 0) {
      els.actionsList.innerHTML = `<div class="muted pad-sm">実行可能な選択肢はありません（対局終了）。</div>`;
      return;
    }

    for (const act of actions) {
      const row = document.createElement("div");
      const colorCls = act.card && act.card.color ? `p-${act.card.color}` : act.card ? "p-equip" : "";
      const wasChosen = frame.chosen_action_idx === act.idx;
      const interactiveRow = canUserAct(state.payload);
      row.className = `action-row ${act.is_top ? "is-top" : ""} ${wasChosen ? "was-chosen" : ""} ${interactiveRow ? "" : "readonly"} ${colorCls}`;
      if (act.obj1 != null) row.dataset.oid1 = String(act.obj1);

      const pct = (act.prob * 100).toFixed(1);
      const deltaStr = act.delta_logit === 0 ? "BEST" : `Δ${act.delta_logit.toFixed(2)}`;
      const searchTag =
        act.search_visits != null
          ? `<span class="search-tag" title="M3 先読み探索の訪問回数と推定勝率 (Prior=${((act.prior_prob || 0) * 100).toFixed(0)}%)">🔍 N=${act.search_visits} · Q=${((act.search_win_prob || 0) * 100).toFixed(0)}%</span>`
          : "";
      const badges = [
        searchTag,
        act.is_heuristic_pick ? `<span class="heur-tag" title="GreedyHeuristicBot の選択">🤖 Heuristic</span>` : "",
        wasChosen ? `<span class="chosen-tag">実行済</span>` : "",
      ].join("");

      const thumbHtml =
        act.card && act.card.image_url
          ? `<img class="action-thumb" src="${escapeHtml(act.card.image_url)}" alt="" loading="lazy" onerror="this.remove()" />`
          : "";

      row.innerHTML = `
        <div class="action-top-line">
          <div class="action-title-wrap">
            ${thumbHtml}
            <span class="rank-tag ${act.is_top ? "top" : ""}">#${act.rank}</span>
            <span class="action-title" title="${escapeHtml(act.title)}">${escapeHtml(act.title)}</span>
          </div>
          <span class="action-prob-num">${pct}%</span>
        </div>
        <div class="action-meta-line">
          <span>${escapeHtml(act.subtitle || act.kind)}</span>
          <span class="action-badges">
            ${badges}
            <span class="logit-tag" title="Raw Logit / Topとの差">L=${act.logit.toFixed(2)} (${deltaStr})</span>
          </span>
        </div>
        <div class="prob-bar-track">
          <div class="prob-bar-fill" style="width: ${Math.max(1.5, Math.min(100, act.prob * 100))}%"></div>
        </div>
      `;

      row.addEventListener("mouseenter", () => {
        highlightCardsByOids([act.obj1, act.obj2, act.obj3], true);
        if (act.card) {
          renderCardDetail(act.card, null);
          showCardZoom(act.card);
        }
      });
      row.addEventListener("mouseleave", () => {
        highlightCardsByOids(null, false);
        hideCardZoom();
      });
      row.addEventListener("click", () => {
        if (!canUserAct(state.payload)) return;
        executeAction(act.idx);
      });
      els.actionsList.appendChild(row);
    }
  }

  function renderLogsAndPitch(payload) {
    // Action Log (newest first)
    const log = payload.action_log || [];
    if (log.length === 0) {
      els.tabLog.innerHTML = `<div class="muted pad-sm">まだ行動ログがありません。</div>`;
    } else {
      els.tabLog.innerHTML = "";
      for (const item of [...log].reverse()) {
        const div = document.createElement("div");
        div.className = "log-row";
        const probStr = item.prob != null ? `${(item.prob * 100).toFixed(0)}%` : "—";
        div.innerHTML = `
          <div>
            <span class="log-step">#${item.step} T${item.turn}</span>
            <span class="log-actor-${item.actor}">S${item.actor}</span>
            <span>${escapeHtml(item.title)}</span>
          </div>
          <span class="mono-sm">${probStr} (#${item.rank ?? "-"})</span>
        `;
        div.addEventListener("click", () => inspectFrame(item.step));
        els.tabLog.appendChild(div);
      }
    }

    // Bottom seat Pitch Stack (FIFO)
    const pstack = payload.frame.bottom.pitch_stack || [];
    if (pstack.length === 0) {
      els.tabPitch.innerHTML = `<div class="muted pad-sm">Seat ${payload.frame.bottom.seat} の確定ピッチ底はまだありません（シャッフル後はリセットされます）。</div>`;
    } else {
      els.tabPitch.innerHTML = `<div class="pitch-stack-list">${pstack
        .map(
          (c, i) =>
            `<span class="pitch-pill ${escapeHtml(c?.color || "")}">${i + 1}. ${escapeHtml(c?.name || "?")}</span>`
        )
        .join("")}</div>`;
    }
  }

  function showCardZoom(card) {
    if (!card || !card.image_url) return;
    els.cardZoomImg.src = card.image_url;
    els.cardZoomImg.alt = card.name || "";
    const parts = [];
    if (card.cost != null) parts.push(`Cost ${card.cost}`);
    if (card.pitch != null) parts.push(`Pitch ${card.pitch}`);
    if (card.power != null) parts.push(`⚔${card.power}`);
    if (card.defense != null) parts.push(`🛡${card.defense}`);
    els.cardZoomMeta.innerHTML = `<strong>${escapeHtml(card.name)}</strong><span class="mono-sm">${escapeHtml(parts.join(" · "))}</span>`;
    els.cardZoomPreview.classList.remove("hidden");
  }

  function hideCardZoom() {
    els.cardZoomPreview.classList.add("hidden");
  }

  function renderCardDetail(card, item) {
    if (!card) return;
    state.inspectedCard = card;
    const stats = [];
    if (card.pitch != null) stats.push(`<span class="badge-chip">Pitch: ${card.pitch} (${card.color || ""})</span>`);
    if (card.cost != null) stats.push(`<span class="badge-chip">Cost: ${card.cost}⚡</span>`);
    if (card.power != null) stats.push(`<span class="stat-badge stat-power">⚔ ${card.power}</span>`);
    if (card.defense != null) stats.push(`<span class="stat-badge stat-defense">🛡 ${card.defense}</span>`);
    if (card.life != null) stats.push(`<span class="badge-chip">Life: ${card.life}</span>`);
    if (card.intellect != null) stats.push(`<span class="badge-chip">Intellect: ${card.intellect}</span>`);
    if (item && item.oid != null) stats.push(`<span class="badge-chip">ObjId #${item.oid}</span>`);

    const kws = (card.keywords || []).length
      ? `<div class="card-keywords" style="justify-content:flex-start;margin-top:4px">${card.keywords
          .map((k) => `<span class="kw-chip">${escapeHtml(k)}</span>`)
          .join("")}</div>`
      : "";

    const imgHtml = card.image_url
      ? `<img class="card-detail-img" src="${escapeHtml(card.image_url)}" alt="${escapeHtml(card.name)}" onerror="this.remove()" />`
      : "";

    els.tabCard.innerHTML = `
      <div class="card-detail-layout">
        ${imgHtml}
        <div class="card-detail-box">
          <div class="card-detail-name">${escapeHtml(card.name)} <span class="mono-sm">(${escapeHtml(card.id)})</span></div>
          <div class="muted">${escapeHtml(card.type_line || "")}</div>
          <div class="card-detail-stats">${stats.join("")}</div>
          ${kws}
        </div>
      </div>
    `;
  }

  // --- Master Render ---
  function render(payload) {
    state.payload = payload;
    const frame = payload.frame;
    const settings = payload.settings;

    // Header
    els.deckSubtitle.textContent = `${settings.deck_name}`;
    const shortPhase = frame.phase.replace("_phase", "").replace("_", " ");
    const cstepStr = frame.combat ? ` · ${frame.combat.step}` : "";
    els.turnPill.textContent = `T${frame.turn} · ${shortPhase}${cstepStr}`;

    // Sync controls
    els.selSeat0.value = settings.seat0;
    els.selSeat1.value = settings.seat1;
    els.selAdvisor.value = settings.advisor;
    els.inpSeed.value = String(settings.seed);
    els.chkReveal.checked = Boolean(settings.reveal_opponent);
    els.chkOracle.checked = Boolean(settings.show_oracle_value);

    // History banner
    if (!payload.is_live) {
      els.historyBanner.classList.remove("hidden");
      els.historyBannerText.textContent = `過去局面を閲覧中: Step #${payload.view_frame_idx} / ${payload.total_frames - 1} (Turn ${frame.turn})`;
    } else {
      els.historyBanner.classList.add("hidden");
    }

    // Build ObjId -> legal actions map for interactive cards
    const oidActions = new Map();
    for (const act of frame.evaluation.actions || []) {
      if (act.obj1 != null) {
        if (!oidActions.has(act.obj1)) oidActions.set(act.obj1, []);
        oidActions.get(act.obj1).push(act);
      }
    }

    renderPlayerRow(frame.top, false, oidActions);
    renderPlayerRow(frame.bottom, true, oidActions);
    renderCenterArena(frame, oidActions);
    renderEvaluation(payload);

    // Playback button states
    const canStep = payload.is_live && !frame.done;
    els.btnStepAi.disabled = !canStep;
    els.btnPlayTop.disabled = !canStep;
    els.btnUndo.disabled = payload.total_frames <= 1;
    els.btnAutoplay.textContent = state.autoPlaying ? "⏸ Pause" : "▶ Auto";

    if (payload.last_saved_kifu && payload.last_saved_kifu.kifu_id) {
      els.kifuStatusBar.classList.remove("hidden");
      els.kifuStatusBar.textContent = `💾 棋譜保存済: ${payload.last_saved_kifu.kifu_id} (${payload.last_saved_kifu.decisions}手)`;
      if (state.lastSeenKifuId !== payload.last_saved_kifu.kifu_id) {
        state.lastSeenKifuId = payload.last_saved_kifu.kifu_id;
        refreshKifus();
      }
    } else {
      els.kifuStatusBar.classList.add("hidden");
    }

    if (payload.last_train_summary) {
      renderTrainSummary(payload.last_train_summary);
    }

    scheduleNextAutoStep();
  }

  function renderTrainSummary(s) {
    els.kifuTrainResult.classList.remove("hidden");
    const b = (s.acc_before * 100).toFixed(1);
    const a = (s.acc_after * 100).toFixed(1);
    els.kifuTrainResult.innerHTML = `
      <strong>学習完了</strong> (${s.num_kifus}局 / ${s.num_samples}手 · ${s.wall_sec}s)<br/>
      一致率: <strong>${b}% → ${a}%</strong> · KL=${s.kl} · V=${s.v_loss}<br/>
      <span class="mono-sm">新モデル: ${escapeHtml(s.saved_checkpoint)}</span>
    `;
  }

  function renderKifuList(kifus) {
    if (!kifus || kifus.length === 0) {
      els.kifuList.innerHTML = `<div class="muted pad-sm">保存済みの棋譜はまだありません。終局時に自動保存されるか、「💾 棋譜保存」で保存できます。</div>`;
      return;
    }
    els.kifuList.innerHTML = "";
    for (const k of kifus) {
      const div = document.createElement("div");
      div.className = "kifu-item";
      const resLabel = k.done
        ? k.winner != null
          ? `Seat ${k.winner} 勝`
          : k.result
        : "途中保存";
      const lifeStr = Array.isArray(k.final_life) ? `HP ${k.final_life[0]}-${k.final_life[1]}` : "";
      div.innerHTML = `
        <div class="kifu-item-main">
          <div class="kifu-item-title" title="${escapeHtml(k.kifu_id)}">${escapeHtml(k.kifu_id)}</div>
          <div class="kifu-item-sub">${escapeHtml(resLabel)} · T${k.turns} (${k.decisions}手) · ${escapeHtml(lifeStr)}</div>
        </div>
        <button class="btn btn-secondary btn-sm">▶ 再生</button>
      `;
      div.querySelector("button").addEventListener("click", async () => {
        stopAutoPlay();
        if (state.busy) return;
        state.busy = true;
        try {
          const payload = await apiPost("/api/kifu/load", { kifu_id: k.kifu_id });
          render(payload);
        } catch (err) {
          alert(`棋譜読込エラー: ${err.message}`);
        } finally {
          state.busy = false;
        }
      });
      els.kifuList.appendChild(div);
    }
  }

  async function refreshKifus() {
    try {
      const data = await apiGet("/api/kifus");
      renderKifuList(data.kifus || []);
    } catch (err) {
      console.error("Failed to fetch kifus:", err);
    }
  }

  async function saveCurrentKifu() {
    if (state.busy) return;
    state.busy = true;
    try {
      const res = await apiPost("/api/kifu/save", { note: "manual save from UI" });
      renderKifuList(res.kifus || []);
      if (res.state) render(res.state);
    } catch (err) {
      alert(`棋譜保存エラー: ${err.message}`);
    } finally {
      state.busy = false;
    }
  }

  async function trainFromKifus() {
    stopAutoPlay();
    if (state.busy) return;
    state.busy = true;
    const origText = els.btnTrainKifu.textContent;
    els.btnTrainKifu.disabled = true;
    els.btnTrainKifu.textContent = "学習中...";
    try {
      const res = await apiPost("/api/kifu/train", {
        base_checkpoint: els.selAdvisor.value,
        mode: els.selKifuMode.value,
        epochs: Number(els.inpKifuEpochs.value || 8),
        kl_coef: Number(els.inpKifuKl.value || 0.15),
        switch_to_new: els.chkKifuSwitch.checked,
      });
      if (res.config) {
        state.config = res.config;
        populateSelect(els.selSeat0, res.config.controllers, true);
        populateSelect(els.selSeat1, res.config.controllers, true);
        populateSelect(els.selAdvisor, res.config.controllers, false);
      }
      if (res.summary) renderTrainSummary(res.summary);
      if (res.state) render(res.state);
    } catch (err) {
      alert(`棋譜学習エラー: ${err.message}`);
    } finally {
      els.btnTrainKifu.disabled = false;
      els.btnTrainKifu.textContent = origText;
      state.busy = false;
      scheduleNextAutoStep();
    }
  }

  // --- Actions & Playback ---
  function stopAutoPlay() {
    state.autoPlaying = false;
    if (state.autoTimer) {
      clearTimeout(state.autoTimer);
      state.autoTimer = null;
    }
    els.btnAutoplay.textContent = "▶ Auto";
  }

  function scheduleNextAutoStep() {
    if (state.autoTimer) {
      clearTimeout(state.autoTimer);
      state.autoTimer = null;
    }
    if (!state.autoPlaying || state.busy || !state.payload) return;
    const p = state.payload;
    if (!p.is_live || p.frame.done) {
      stopAutoPlay();
      return;
    }
    // Pause automatically when it's a human seat's turn
    if (p.active_is_human) return;

    state.autoTimer = setTimeout(async () => {
      await stepAi(false);
    }, state.speedMs);
  }

  async function executeAction(actionIdx) {
    if (state.busy) return;
    state.busy = true;
    try {
      const payload = await apiPost("/api/action", { action_idx: actionIdx });
      render(payload);
    } catch (err) {
      console.error(err);
      alert(`エラー: ${err.message}`);
    } finally {
      state.busy = false;
      scheduleNextAutoStep();
    }
  }

  async function stepAi(useAdvisor = false) {
    if (state.busy) return;
    state.busy = true;
    try {
      const payload = await apiPost("/api/step_ai", { use_advisor: useAdvisor });
      render(payload);
    } catch (err) {
      console.error(err);
      stopAutoPlay();
    } finally {
      state.busy = false;
      scheduleNextAutoStep();
    }
  }

  async function inspectFrame(frameIdx) {
    stopAutoPlay();
    if (state.busy) return;
    state.busy = true;
    try {
      const payload = await apiGet(`/api/state?frame=${frameIdx}`);
      render(payload);
    } finally {
      state.busy = false;
    }
  }

  async function applySettings(patch) {
    if (state.busy) return;
    state.busy = true;
    try {
      const payload = await apiPost("/api/settings", patch);
      render(payload);
    } finally {
      state.busy = false;
      scheduleNextAutoStep();
    }
  }

  async function startNewGame() {
    stopAutoPlay();
    if (state.busy) return;
    state.busy = true;
    try {
      const s0 = els.selSeat0.value;
      const s1 = els.selSeat1.value;
      const isHumanVsAi = (s0 === "human") !== (s1 === "human");
      // In Human vs AI, turn Auto ON so AI seat replies smoothly after human acts
      state.autoPlaying = isHumanVsAi;
      const payload = await apiPost("/api/new_game", {
        seat0: s0,
        seat1: s1,
        advisor: els.selAdvisor.value,
        seed: Number(els.inpSeed.value || 123456),
        reveal_opponent: els.chkReveal.checked,
        show_oracle_value: els.chkOracle.checked,
      });
      render(payload);
    } finally {
      state.busy = false;
      scheduleNextAutoStep();
    }
  }

  // --- Populate Selects & Bind Events ---
  function populateSelect(selectEl, options, includeHuman) {
    selectEl.innerHTML = "";
    for (const opt of options) {
      if (!includeHuman && opt === "human") continue;
      const o = document.createElement("option");
      o.value = opt;
      o.textContent = shortControllerName(opt);
      selectEl.appendChild(o);
    }
  }

  function bindEvents() {
    els.btnNewGame.addEventListener("click", startNewGame);
    els.btnRandSeed.addEventListener("click", () => {
      els.inpSeed.value = String(Math.floor(100000 + Math.random() * 899999));
      startNewGame();
    });
    els.btnSaveKifu.addEventListener("click", saveCurrentKifu);
    els.btnTrainKifu.addEventListener("click", trainFromKifus);
    els.btnFlip.addEventListener("click", () => {
      const nextP = state.payload ? 1 - state.payload.settings.perspective : 0;
      applySettings({ perspective: nextP });
    });
    els.selSeat0.addEventListener("change", () => {
      const hva = (els.selSeat0.value === "human") !== (els.selSeat1.value === "human");
      if (hva) state.autoPlaying = true;
      applySettings({ seat0: els.selSeat0.value });
    });
    els.selSeat1.addEventListener("change", () => {
      const hva = (els.selSeat0.value === "human") !== (els.selSeat1.value === "human");
      if (hva) state.autoPlaying = true;
      applySettings({ seat1: els.selSeat1.value });
    });
    els.selAdvisor.addEventListener("change", () => applySettings({ advisor: els.selAdvisor.value }));
    els.chkReveal.addEventListener("change", () =>
      applySettings({ reveal_opponent: els.chkReveal.checked })
    );
    els.chkOracle.addEventListener("change", () =>
      applySettings({ show_oracle_value: els.chkOracle.checked })
    );

    els.btnAutoplay.addEventListener("click", () => {
      if (state.autoPlaying) {
        stopAutoPlay();
        if (state.payload) render(state.payload);
      } else {
        state.autoPlaying = true;
        els.btnAutoplay.textContent = "⏸ Pause";
        if (state.payload) render(state.payload);
      }
    });
    els.btnStepAi.addEventListener("click", () => {
      if (!isHumanVsAi(state.payload)) stopAutoPlay();
      stepAi(false);
    });
    els.btnPlayTop.addEventListener("click", () => {
      if (!isHumanVsAi(state.payload)) stopAutoPlay();
      stepAi(true);
    });
    els.btnUndo.addEventListener("click", async () => {
      const hva = isHumanVsAi(state.payload);
      if (!hva) stopAutoPlay();
      if (state.busy) return;
      state.busy = true;
      try {
        const payload = await apiPost("/api/undo", { steps: 1, to_human: hva });
        if (hva) state.autoPlaying = true;
        render(payload);
      } finally {
        state.busy = false;
        scheduleNextAutoStep();
      }
    });

    els.rngSpeed.addEventListener("input", () => {
      state.speedMs = Number(els.rngSpeed.value);
      els.lblSpeed.textContent = `${(state.speedMs / 1000).toFixed(1)}s`;
    });

    // Eval chart click -> scrub to historical frame
    els.evalChart.addEventListener("click", (ev) => {
      if (!state.payload || state.payload.timeline.length <= 1) return;
      const rect = els.evalChart.getBoundingClientRect();
      const frac = Math.max(0, Math.min(1, (ev.clientX - rect.left) / rect.width));
      const idx = Math.round(frac * (state.payload.timeline.length - 1));
      inspectFrame(idx);
    });

    els.btnBackLive.addEventListener("click", async () => {
      if (state.busy) return;
      state.busy = true;
      try {
        const payload = await apiGet("/api/state");
        if (isHumanVsAi(payload)) state.autoPlaying = true;
        render(payload);
      } finally {
        state.busy = false;
        scheduleNextAutoStep();
      }
    });

    els.btnBranchHere.addEventListener("click", async () => {
      const hva = isHumanVsAi(state.payload);
      if (!hva) stopAutoPlay();
      if (state.busy || !state.payload) return;
      state.busy = true;
      try {
        const payload = await apiPost("/api/branch", { step: state.payload.view_frame_idx });
        if (hva) state.autoPlaying = true;
        render(payload);
      } finally {
        state.busy = false;
        scheduleNextAutoStep();
      }
    });

    // Sidebar tabs
    document.querySelectorAll(".tab-btn").forEach((btn) => {
      btn.addEventListener("click", () => {
        const tab = btn.dataset.tab;
        document.querySelectorAll(".tab-btn").forEach((b) => b.classList.toggle("active", b === btn));
        document.querySelectorAll(".tab-content").forEach((c) => {
          c.classList.toggle("active", c.id === `tab-${tab}`);
        });
      });
    });

    // Pile Modal close
    const closeModal = () => els.pileModal.classList.add("hidden");
    els.pileModalClose.addEventListener("click", closeModal);
    els.pileModalX.addEventListener("click", closeModal);
  }

  async function init() {
    bindEvents();
    const cfg = await apiGet("/api/config");
    if (!cfg.can_train) document.querySelector(".kifu-train-box").style.display = "none";
    state.config = cfg;
    populateSelect(els.selSeat0, cfg.controllers, true);
    populateSelect(els.selSeat1, cfg.controllers, true);
    populateSelect(els.selAdvisor, cfg.controllers, false);

    const payload = await apiGet("/api/state");
    // Enable smooth auto-reply when Human vs AI
    const s0 = payload.settings.seat0;
    const s1 = payload.settings.seat1;
    state.autoPlaying = (s0 === "human") !== (s1 === "human");
    render(payload);
    await refreshKifus();
  }

  init().catch((err) => {
    console.error("Failed to initialize FaB AI Arena UI:", err);
    els.promptTitle.textContent = `初期化エラー: ${err.message}`;
  });
})();
