import { createDuelBoard, decodeDuel } from "./duel.js";
import { createFabraryImporter, fabraryDeckId } from "./fabrary.mjs";
import { loadWasm } from "./wasm.js";

export function createConstructedPlay({
  session, connected, lock, send, roomPath, format, minDeck, maxPool, exactDeck,
}) {
  const lobby = document.querySelector("#constructed-lobby");
  const input = document.querySelector("#constructed-deck");
  const register = document.querySelector("#constructed-register");
  const start = document.querySelector("#constructed-start");
  const feedback = document.querySelector("#constructed-feedback");
  const ready = document.querySelector("#constructed-ready");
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
      link = other;
      waiting = false;
      if (!other && !host() && registering) {
        registering = false;
        pendingDeck = undefined;
        feedback.textContent = "接続が切れました。再接続後にデッキを登録してください。";
      }
      if (other) {
        if (host()) sync(other);
        else {
          send(other, { kind: "constructed-sync" });
          void getCatalog().catch(() => {});
        }
      }
    }
    lobby.hidden = started;
    register.disabled = !session() || registering || starting || (!host() && !other);
    input.disabled = registering || starting;
    start.hidden = !host();
    start.disabled = starting || registering || !ownDeck || !other || guestDeck?.id !== other.id;
    const status = !session()
      ? "ルームに接続すると登録できます。"
      : host()
        ? `${ownStatus()} · ${other && guestDeck?.id === other.id ? "相手のデッキを登録済み" : "相手のデッキを待っています"}`
        : ownStatus();
    if (ready.textContent !== status) ready.textContent = status;
    board.show(view, !other, waiting);
  }

  function packet(seat) {
    const state = call("view", "string", ["number"], [seat - 1]);
    return { kind: "constructed-view", revision, seat, side: String(seat - 1), opponent: 3 - seat,
      round: 1, rounds: 1, heroes: [], board: state };
  }

  function publish() {
    if (!started) return;
    view = decodeDuel(packet(1));
    if (peer()) send(peer(), packet(2));
  }

  function sync(other) {
    if (started) publish();
    else send(other, { kind: "constructed-lobby", hero: guestDeck?.id === other.id
      ? guestDeck.deck.split(" ")[0] : null });
  }

  function move(seat, message) {
    if (!started || !peer() || message.revision !== revision ||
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

  register.addEventListener("click", async () => {
    const current = session();
    if (!current || registering || starting || started) return;
    const attempt = ++registration;
    registering = true;
    feedback.textContent = "デッキを確認中…";
    refresh();
    try {
      const text = input.value.trim();
      if (!text) throw new Error("Fabraryのカードリストまたは共有URLを入力してください。");
      const importer = createFabraryImporter(await getCatalog(), maxPool);
      const id = fabraryDeckId(text);
      let deck;
      if (id) {
        const response = await fetch(`${roomPath}/fabrary/${id}`);
        const payload = await response.json();
        if (!response.ok) throw new Error(payload.error);
        deck = importer.fromApi(payload);
      } else {
        deck = importer.fromText(text);
      }
      if (session() !== current || attempt !== registration) return;
      if (host()) {
        wasm = await loadWasm();
        if (session() !== current || attempt !== registration) return;
        const reason = validate(deck);
        if (reason) throw new Error(reason);
        ownDeck = deck;
        registeredHero = deck.split(" ")[0];
        feedback.textContent = "デッキを登録しました。";
      } else if (send(peer(), { kind: "constructed-register", attempt, deck })) {
        pendingDeck = deck;
        return;
      } else {
        throw new Error("ホストに接続してから登録してください。");
      }
    } catch (error) {
      if (session() === current && attempt === registration) feedback.textContent = error.message;
    }
    if (session() === current && attempt === registration) {
      registering = false;
      refresh();
    }
  });

  start.addEventListener("click", async () => {
    const current = session();
    const opponent = peer();
    if (!host() || starting || started || !ownDeck || !opponent || guestDeck?.id !== opponent.id) return;
    starting = true;
    feedback.textContent = "対戦を準備中…";
    refresh();
    try {
      const seed = crypto.getRandomValues(new Uint32Array(1))[0];
      if (!call("start", "number", ["number", "string", "string", "number"], [format, ownDeck, guestDeck.deck, seed])) {
        throw new Error("対戦を開始できませんでした。デッキの登録を確認してください。");
      }
      await lock(current, [opponent]);
      if (session() !== current) return;
      started = true;
      publish();
    } catch (error) {
      if (session() === current) {
        call("reset", null);
        feedback.textContent = error.message;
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
      link = undefined;
      feedback.textContent = "";
      refresh();
    },
    async receive(other, message) {
      if (peer() !== other) return;
      if (host()) {
        if (message.kind === "constructed-sync") sync(other);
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
          started = true;
          waiting = false;
          registering = false;
        } else if (message.kind === "constructed-registered" && registering &&
            message.attempt === registration && typeof message.reason === "string") {
          registering = false;
          feedback.textContent = message.reason || "デッキを登録しました。";
          if (!message.reason) registeredHero = pendingDeck?.split(" ")[0];
          pendingDeck = undefined;
        } else if (message.kind === "constructed-lobby" && !started &&
            (message.hero === null || typeof message.hero === "string")) {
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
