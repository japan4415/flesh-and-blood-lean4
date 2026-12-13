import { setText } from "./page-text.js";
import { decideRematch, finished, rematchPanel } from "./rematch.mjs";
import { setupLibrary, showPool } from "./deck-library.mjs";
import { createDuelBoard, decodeDuel } from "./duel.js";
import { createFabraryImporter, fabraryDeckId } from "./fabrary.mjs";
import { loadWasm } from "./wasm.js";

// Only the host can start a match. A missing readiness flag from an older
// host is unknown, so the guest must not infer it from the connection alone.
export function roomState({ host, connected, hostReady, guestReady, starting, busy }) {
  const canStart = Boolean(host && connected && hostReady && guestReady && !busy && !starting);
  const label = (ready) => ready == null ? "確認中" : ready ? "登録済み" : "未登録";
  const hostLabel = !host && !connected ? "接続待ち" : label(hostReady);
  const guestLabel = host && !connected ? "参加待ち" : label(guestReady);
  let step;
  if (starting) step = "対戦を開始しています…";
  else if (!connected) step = host ? "参加用リンクを相手に送ってください。"
    : "ホストとの接続を待っています。";
  else if (busy) step = "デッキを確認しています…";
  else if (!(host ? hostReady : guestReady)) step = "自分のデッキを登録してください。";
  else if (hostReady == null) step = "登録しました。ホストの操作をお待ちください。";
  else if (!hostReady || !guestReady) step = "相手のデッキ登録を待っています。";
  else step = host ? "両者の登録が完了しました。対戦を開始できます。"
    : "両者の登録が完了しました。ホストが対戦を開始します。";
  return { canStart, hostLabel, guestLabel, step };
}

export function createConstructedPlay({
  session, connected, lock, send, roomPath, format, minDeck, maxPool, exactDeck,
}) {
  const lobby = document.querySelector("#constructed-lobby");
  const input = document.querySelector("#constructed-deck");
  const register = document.querySelector("#constructed-register");
  const start = document.querySelector("#constructed-start");
  const feedback = document.querySelector("#constructed-feedback");
  const ready = document.querySelector("#constructed-ready");
  const seats = document.querySelector("#room-seats");
  const hostRole = document.querySelector("#host-role");
  const guestRole = document.querySelector("#guest-role");
  const hostSeat = document.querySelector("#host-ready");
  const guestSeat = document.querySelector("#guest-ready");
  const next = document.querySelector("#room-next");
  const step = document.querySelector("#room-step");
  const startError = document.querySelector("#room-error");
  const help = document.querySelector("#room-help");
  const toDeck = document.querySelector("#to-deck");
  let hostReady;
  let catalog;
  let wasm;
  let ownDeck;
  let registeredHero;
  let guestDeck;
  let pendingDeck;
  let view;
  let started = false;
  let starting = false;
  let registering = false;
  let waiting = false;
  let revision = 0;
  let gameNumber = 1;
  let registration = 0;
  let link;

  const host = () => session()?.seat === 1;
  const peer = () => connected()[0];
  const call = (name, result, types = [], args = []) =>
    wasm.ccall(`fab_web_constructed_${name}`, result, types, args);

  const board = createDuelBoard(({ index }) => {
    if (!view || !peer() || waiting) return;
    const message = { kind: "constructed-move", revision: view.revision, index };
    if (host()) {
      if (!move(0, message)) board.reject();
    } else {
      waiting = send(peer(), message);
      if (!waiting) board.reject();
      refresh();
    }
  }, { standalone: true, minDeck, exactDeck });

  // Keep the two end screens separate, including when the WASM state has
  // already been released for a restart that failed.
  let finalGuest;
  let offer;
  let supportsRematch = false;
  const showRematch = rematchPanel((request) => {
    const other = peer();
    if (!other || !finished(view)) return;
    if (host()) respond(1, request);
    else send(other, request);
  });

  function clearOffer() {
    offer = { revision, serial: (offer?.serial ?? 0) + 1, from: 0 };
  }

  function startGame() {
    const seed = crypto.getRandomValues(new Uint32Array(1))[0];
    return call("start", "number", ["number", "string", "string", "number"],
      [format, ownDeck, guestDeck.deck, seed]);
  }

  function respond(seat, request) {
    const other = peer();
    if (!other || other.id !== guestDeck?.id || !supportsRematch || !finalGuest || !finished(view)) return;
    const next = decideRematch(offer, seat, request);
    if (!next) return;
    offer = next;
    publish();
    refresh();
    if (!next.start) return;

    // Let both clients show the acknowledgement before synchronous WASM work.
    // A disconnect, room reset or new link invalidates this exact agreement.
    setTimeout(() => {
      if (offer !== next || peer() !== other || !host()) return;
      call("reset", null);
      if (startGame()) {
        // Keep the room locked and revisions increasing across games. An old
        // move must never apply to a new game with a reused action index.
        revision++;
        gameNumber++;
        finalGuest = offer = undefined;
      } else {
        offer = { revision, serial: next.serial, from: 0, notice: "failed" };
      }
      publish();
      refresh();
    }, 50);
  }

  let loadingCatalog;
  function getCatalog() {
    loadingCatalog ??= fetch(`${roomPath}/cards.json`).then(async (response) => {
      if (!response.ok) throw new Error("カードカタログの読み込みに失敗しました。");
      catalog = (await response.json()).cards;
      board.setCatalog(catalog);
      refresh();
      return catalog;
    }).catch((error) => {
      loadingCatalog = undefined;
      throw error;
    });
    return loadingCatalog;
  }

  function ownStatus() {
    if (!registeredHero) return "自分のデッキは未登録";
    const name = catalog?.[registeredHero]?.name;
    return name ? `${name}を登録済み` : "自分のデッキを登録済み";
  }

  function refresh() {
    const other = peer();
    if (link !== other) {
      setText(startError, "");
      link = other;
      supportsRematch = false;
      if (host() && finalGuest) clearOffer();
      else offer = undefined;
      hostReady = undefined;
      waiting = false;
      if (!other && !host() && registering && pendingDeck) {
        registering = false;
        pendingDeck = undefined;
        setText(feedback, "接続が切れました。再接続後にデッキを登録してください。");
      }
      if (other) {
        if (host()) sync(other);
        else {
          send(other, { kind: "constructed-sync", rematch: true });
          void getCatalog().catch(() => {});
        }
      }
    }
    lobby.hidden = started;
    register.disabled = !session() || registering || starting || (!host() && !other);
    document.querySelector("#deck-editor").disabled = registering || starting;
    document.querySelector("#deck-saved").closest("fieldset").disabled = registering || starting;
    const inRoom = Boolean(session()) && !started;
    const hostRegistered = host() ? Boolean(ownDeck) : hostReady;
    const guestRegistered = host() ? Boolean(other && guestDeck?.id === other.id) : Boolean(registeredHero);
    const state = roomState({
      host: host(), connected: Boolean(other),
      hostReady: hostRegistered, guestReady: guestRegistered,
      starting, busy: registering,
    });
    seats.hidden = next.hidden = !inRoom;
    help.hidden = !session() || (started && Boolean(other));
    if (inRoom) {
      setText(hostRole, host() ? "ホスト · 自分" : "ホスト");
      setText(guestRole, host() ? "ゲスト" : "ゲスト · 自分");
      setText(hostSeat, state.hostLabel);
      setText(guestSeat, state.guestLabel);
      hostSeat.dataset.ready = String(Boolean(hostRegistered));
      guestSeat.dataset.ready = String(guestRegistered);
      if (step.textContent !== state.step) setText(step, state.step);
      toDeck.hidden = Boolean(registeredHero) || (!host() && !other);
    }
    if (!help.hidden) {
      setText(help, host()
        ? "このタブを閉じたり更新したりするとルームが終了します。切断時はこのまま相手の再接続をお待ちください。"
        : "切断時は自動で再接続します。戻れない場合はこのタブで「同じ席に再接続」を押してください。");
    }
    start.hidden = !inRoom || !host();
    start.disabled = !state.canStart;
    const status = !session() ? "ルームに接続すると登録できます。"
      : !host() && !other ? "ホストに接続すると登録できます。" : ownStatus();
    if (ready.textContent !== status) setText(ready, status);
    board.show(view, !other, waiting);
    showRematch(view, supportsRematch ? offer : undefined, Boolean(other));
  }

  function packet(seat) {
    const state = call("view", "string", ["number"], [seat - 1]);
    return { kind: "constructed-view", revision, seat, side: String(seat - 1), opponent: 3 - seat,
      round: gameNumber, rounds: gameNumber, heroes: [], board: state };
  }

  function publish() {
    if (!started) return;
    if (!finalGuest) {
      view = decodeDuel(packet(1));
      if (finished(view)) {
        finalGuest = packet(2);
        clearOffer();
      }
    }
    if (peer()) send(peer(), finalGuest ? { ...finalGuest, rematch: offer } : packet(2));
  }

  function sync(other) {
    if (started) publish();
    else send(other, { kind: "constructed-lobby", hostReady: Boolean(ownDeck), hero: guestDeck?.id === other.id
      ? guestDeck.deck.split(" ")[0] : null });
  }

  function move(seat, message) {
    if (!started || finalGuest || !peer() || message.revision !== revision ||
        !Number.isSafeInteger(message.index) || message.index < 0 || message.index > 100000) return false;
    if (!call("move", "number", ["number", "number"], [seat, message.index])) return false;
    revision++;
    publish();
    refresh();
    return true;
  }

  const encoding = new RegExp(`^(?:[A-Z0-9_]+ ){${minDeck},${maxPool}}[A-Z0-9_]+$`);
  const validEncoding = (deck) => typeof deck === "string" &&
    encoding.test(deck);
  const validate = (deck) => call("validate", "string", ["number", "string"], [format, deck]);

  const check = document.querySelector("#deck-check");
  const result = document.querySelector("#deck-result");
  const hint = document.querySelector("#deck-hint");
  setText(document.querySelector("#deck-rules"),
    `${exactDeck ? "若者" : "成人"}ヒーロー · 山札 ${minDeck}枚${exactDeck ? "" : "以上"} · プール上限 ${maxPool}枚`,
    `${exactDeck ? "Young" : "Adult"} hero · Deck ${minDeck}${exactDeck ? "" : "+"} cards · Pool limit ${maxPool}`);
  let checked;
  const setSavedDeck = setupLibrary(roomPath, maxPool, (text) => {
    input.value = text;
    void inspect(false);
  });

  function clearPreview() {
    checked = undefined;
    result.hidden = true;
    hint.hidden = false;
    setSavedDeck(undefined);
    setText(feedback, "");
    delete feedback.dataset.error;
  }
  input.addEventListener("input", clearPreview);
  check.onclick = () => inspect(false);
  register.onclick = () => inspect(true);

  async function readDeck() {
    const text = input.value.trim();
    if (!text) throw new Error("Fabrary のカードリストまたは共有 URL を入力してください。");
    const id = fabraryDeckId(text);
    const importer = createFabraryImporter(await getCatalog(), maxPool);
    if (!id) return importer.fromText(text);
    const response = await fetch(`${roomPath}/fabrary/${id}`);
    const payload = await response.json();
    if (!response.ok) throw new Error(payload.error);
    return importer.fromApi(payload);
  }

  async function inspect(submit) {
    const current = session();
    if ((submit && !current) || registering || starting || started) return;
    setText(startError, "");
    const attempt = ++registration;
    const active = () => attempt === registration && (!submit || session() === current) && !started;
    registering = true;
    // Register the exact snapshot shown, even if the remote URL has since changed.
    const snapshot = submit && checked?.text === input.value ? checked.deck : undefined;
    if (!snapshot) clearPreview();
    delete feedback.dataset.error;
    setText(feedback, "デッキを確認中…");
    refresh();
    try {
      const deck = snapshot ?? await readDeck();
      if (!active()) return;
      showPool(deck, catalog, maxPool);
      result.hidden = false;
      hint.hidden = true;
      if (!submit || host()) {
        setText(feedback, "対戦エンジンで使用可否を確認中…");
        wasm = await loadWasm();
        if (!active()) return;
        const reason = validate(deck);
        if (reason) throw new Error(reason);
        checked = { text: input.value, deck };
        setSavedDeck(deck);
        if (submit) {
          ownDeck = deck;
          if (peer()) sync(peer());
          registeredHero = deck.split(" ")[0];
          setText(feedback, "デッキを登録しました。");
        } else {
          setText(feedback, "使用できます。確認だけではルームの登録内容は変わりません。");
        }
      } else if (peer() && send(peer(), { kind: "constructed-register", attempt, deck })) {
        pendingDeck = deck;
        return;
      } else {
        throw new Error("ホストに接続してから登録してください。");
      }
    } catch (error) {
      if (active()) {
        feedback.dataset.error = "true";
        setText(feedback, error.message);
      }
    }
    if (active()) {
      registering = false;
      refresh();
    }
  }

  start.addEventListener("click", async () => {
    const current = session();
    const opponent = peer();
    if (!host() || registering || starting || started || !ownDeck || !opponent || guestDeck?.id !== opponent.id) return;
    starting = true;
    setText(startError, "");
    refresh();
    try {
      if (!startGame()) {
        throw new Error("対戦を開始できませんでした。デッキの登録を確認してください。");
      }
      await lock(current, [opponent]);
      if (session() !== current) return;
      started = true;
      publish();
    } catch (error) {
      if (session() === current) {
        call("reset", null);
        setText(startError, error.message);
      }
    } finally {
      if (session() === current) {
        starting = false;
        refresh();
      }
    }
  });

  return {
    refresh,
    reset() {
      if (wasm) call("reset", null);
      setText(startError, "");
      registration++;
      ownDeck = undefined;
      registeredHero = undefined;
      guestDeck = undefined;
      pendingDeck = undefined;
      view = undefined;
      started = false;
      starting = false;
      registering = false;
      waiting = false;
      revision = 0;
      gameNumber = 1;
      finalGuest = offer = undefined;
      supportsRematch = false;
      link = undefined;
      setText(feedback, "");
      refresh();
    },
    async receive(other, message) {
      if (peer() !== other) return;
      if (host()) {
        if (message.kind === "constructed-sync") {
          supportsRematch = message.rematch === true;
          sync(other);
          refresh();
          return;
        }
        if (message.kind === "constructed-rematch") {
          respond(2, message);
          return;
        }
        if (message.kind === "constructed-move" && !move(1, message)) {
          send(other, { kind: "constructed-rejected", revision: message.revision });
        }
        if (message.kind !== "constructed-register" || started || starting ||
            !Number.isSafeInteger(message.attempt)) return;
        const verdict = (reason) => send(other, { kind: "constructed-registered", attempt: message.attempt, reason });
        if (!validEncoding(message.deck)) {
          verdict(`デッキに入れられるカードを${minDeck}枚以上登録してください。`);
          return;
        }
        try {
          wasm = await loadWasm();
          if (peer() !== other || !host() || started || starting) return;
          const reason = validate(message.deck);
          if (!reason) guestDeck = { id: other.id, deck: message.deck };
          verdict(reason);
        } catch (error) {
          verdict(error.message);
        }
        refresh();
      } else if (other.seat === 1) {
        if (message.kind === "constructed-view" && message.seat === 2 &&
            (!view || message.revision >= view.revision)) {
          const next = decodeDuel(message);
          if (!next?.board) return;
          view = next;
          const proposal = next.rematch;
          supportsRematch = finished(next) && proposal?.revision === next.revision &&
            Number.isSafeInteger(proposal.serial) && [0, 1, 2].includes(proposal.from);
          offer = supportsRematch ? proposal : undefined;
          started = true;
          waiting = false;
          registering = false;
        } else if (message.kind === "constructed-registered" && registering && pendingDeck &&
            message.attempt === registration && typeof message.reason === "string") {
          registering = false;
          setText(feedback, message.reason || "デッキを登録しました。");
          if (!message.reason) {
            registeredHero = pendingDeck.split(" ")[0];
            checked = { text: input.value, deck: pendingDeck };
            setSavedDeck(pendingDeck);
          }
          pendingDeck = undefined;
        } else if (message.kind === "constructed-lobby" && !started &&
            (message.hero === null || typeof message.hero === "string")) {
          hostReady = typeof message.hostReady === "boolean" ? message.hostReady : undefined;
          registeredHero = message.hero;
        } else if (message.kind === "constructed-rejected" && waiting && message.revision === view?.revision) {
          waiting = false;
          board.reject();
        }
        refresh();
      }
    },
  };
}
