import { setText } from "./page-text.js";
import { connectionError } from "./duel-controls.js";
import { createDuelBoard } from "./duel.js";
import { playerBoard } from "./actor.js";

const url = new URL(location.href);
const start = document.querySelector("#match-start");
const retry = document.querySelector("#match-retry");
const invite = document.querySelector("#match-invite");
const field = invite.querySelector("input");
const status = document.querySelector("#match-status");
document.querySelector("#server-match").hidden = false;
document.querySelector(".draft-intro").hidden = true;
document.querySelector("#constructed-lobby").hidden = true;
document.querySelector("#enter").closest("section").hidden = true;
field.onclick = () => field.select();

let game = url.searchParams.get("match");
let current, busy = false, ready = false;
const board = createDuelBoard(({ index }) => {
  if (current && !busy) void run("move", index);
}, { standalone: true, minDeck: 40, exactDeck: true });

async function post(body) {
  const res = await fetch("/api/match", {
    method: "POST", headers: { "Content-Type": "application/json" },
    body: JSON.stringify(body), signal: AbortSignal.timeout(60000),
  });
  if (!res.ok) throw new Error(String(res.status));
  return res.json();
}

async function run(op, action) {
  if (busy) return;
  busy = true;
  status.removeAttribute("data-ready");
  const restoring = op === "state" && !retry.hidden;
  start.hidden = retry.hidden = true;
  if (op !== "state" || restoring || !status.textContent) {
    setText(status, op === "move" ? "操作を送信中…" :
      op === "create" ? "招待を作成中…" : op === "join" ? "参加中…" : "対戦状況を取得中…");
  }
  try {
    if (!ready) {
      await post({ op: "session" });
      board.setCatalog((await (await fetch("/silver-age/cards.json")).json()).cards);
      ready = true;
    }
    if (op === "create") game = crypto.randomUUID();
    if (current) board.show(current, false, true);
    const state = await post({
      op, game, ...(op === "join" ? { invite: url.hash.slice(1) } : {}),
      ...(op === "move" ? { action, revision: current.revision } : {}),
    });
    if (state.game !== game) throw new Error("invalid");
    url.searchParams.set("match", game);
    url.hash = "";
    history.replaceState(null, "", url);
    invite.hidden = !state.invite;
    field.value = state.invite ? url.href + "#" + state.invite : "";
    current = undefined;
    if (state.board) {
      // Lean provides an actor-relative board. The local side always renders as zero.
      current = { seat: 1, side: "0", revision: state.revision, board: playerBoard(state.board, state.seat) };
      setText(status, "あなたの手番です。");
      status.toggleAttribute("data-ready", true);
    } else if (state.invite || state.result === "ongoing") {
      setText(status, (restoring ? "再接続しました。 " : "") +
        (state.invite ? "招待 URL を共有して相手の参加を待ってください。" : "相手の手番です。自動で更新します。"));
      setTimeout(() => run("state"), 4000);
    } else {
      setText(status, state.result === "won" ? (state.winner === state.seat ? "勝利" : "敗北") :
        state.result === "truncated" ? "対戦上限に達しました。" : "引き分け");
      start.hidden = false;
    }
    board.show(current, false, false, { betweenTurns: state.result === "ongoing", restored: restoring });
  } catch (error) {
    current = undefined;
    board.show(undefined, false, false);
    const code = error.name === "TimeoutError" ? error.name : error.message;
    if (code === "401") ready = false;
    invite.hidden = true;
    field.value = "";
    retry.hidden = op === "create" || !game || ["401", "403", "404", "410"].includes(code);
    setText(status, connectionError(code, !retry.hidden));
    start.hidden = !retry.hidden;
  } finally {
    busy = false;
  }
}

function reconnect() {
  void run(url.hash ? "join" : "state");
}
start.onclick = () => run("create");
retry.onclick = reconnect;
if (game) reconnect();
