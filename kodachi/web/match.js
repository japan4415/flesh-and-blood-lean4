import { setText } from "./page-text.js";
import { connectionError } from "./duel-controls.js";
import { createDuelBoard } from "./duel.js";
import { playerBoard } from "./actor.js";

const url = new URL(location.href);
const start = document.querySelector("#match-start");
const join = document.querySelector("#match-join");
const retry = document.querySelector("#match-retry");
const invite = document.querySelector("#match-invite");
const field = document.querySelector("#match-url");
const copyResult = document.querySelector("#match-copy-result");
const help = document.querySelector("#match-help");
const status = document.querySelector("#match-status");
document.querySelector("#server-match").hidden = false;
document.querySelector(".draft-intro").hidden = true;
document.querySelector("#constructed-lobby").hidden = true;
document.querySelector("#enter").closest("section").hidden = true;
field.onclick = () => field.select();

function showInvite(link) {
  invite.hidden = !link;
  // Polling must preserve the selection for manual copy.
  if (field.value === link) return;
  field.value = link;
  setText(copyResult, "");
}

document.querySelector("#match-copy").onclick = async () => {
  const link = field.value;
  if (!link) return;
  try {
    await navigator.clipboard.writeText(link);
    if (field.value === link) setText(copyResult, "参加用リンクをコピーしました。");
  } catch {
    if (field.value !== link) return;
    field.focus();
    field.select();
    setText(copyResult, "選択したリンクを手動でコピーしてください。");
  }
};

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
  start.hidden = join.hidden = retry.hidden = true;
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
    if (op === "create") {
      game = crypto.randomUUID();
      help.hidden = true;
      setText(help, "参加後は同じブラウザでこのページを開き直すと、元の席に戻れます。Cookie は削除しないでください。");
      setText(start, "招待を作成");
    }
    if (current) board.show(current, false, true);
    const state = await post({
      op, game, ...(op === "join" ? { invite: url.hash.slice(1) } : {}),
      ...(op === "move" ? { action, revision: current.revision } : {}),
    });
    if (state.game !== game) throw new Error("invalid");
    url.searchParams.set("match", game);
    url.hash = "";
    history.replaceState(null, "", url);
    // Do not include unrelated page parameters in the shared link.
    const link = new URL(url.pathname, url.origin);
    link.searchParams.set("match", game);
    link.hash = state.invite ?? "";
    showInvite(state.invite ? link.href : "");
    help.hidden = !state.invite && state.result !== "ongoing";
    current = undefined;
    if (state.board) {
      // Lean provides an actor-relative board. The local side always renders as zero.
      current = { seat: 1, side: "0", revision: state.revision, board: playerBoard(state.board, state.seat) };
      setText(status, "あなたの手番です。");
      status.toggleAttribute("data-ready", true);
    } else if (state.invite || state.result === "ongoing") {
      setText(status, (restoring ? "再接続しました。 " : "") +
        (state.invite ? "相手の参加待ちです。一度だけ使えるリンクを相手に送ってください。" : "相手の手番です。自動で更新します。"));
      setTimeout(() => run("state"), 4000);
    } else {
      setText(status, state.result === "won" ? (state.winner === state.seat ? "勝利" : "敗北") :
        state.result === "truncated" ? "対戦上限に達しました。" : "引き分け");
      // A new match needs a new single-use invitation and explicit acceptance.
      setText(start, "同じ条件で再戦の招待を作成", "Create a rematch invite");
      setText(help, "新しいリンクを相手に送り、相手が参加すると再戦が始まります。",
        "Share the new link. The rematch starts when your opponent accepts.");
      help.hidden = false;
      start.hidden = false;
    }
    board.show(current, false, false, { betweenTurns: state.result === "ongoing", restored: restoring });
  } catch (error) {
    current = undefined;
    board.show(undefined, false, false);
    const code = error.name === "TimeoutError" ? error.name : error.message;
    if (code === "401") ready = false;
    showInvite("");
    help.hidden = true;
    const unavailable = ["400", "403", "404", "410"].includes(code);
    retry.hidden = op === "create" || !game || unavailable || code === "401";
    setText(status, (op === "join" && unavailable) || (op === "state" && code === "400") ? "この招待は利用できません。ホストに新しいリンクを依頼してください。"
      : connectionError(code, !retry.hidden));
    start.hidden = !retry.hidden;
  } finally {
    busy = false;
  }
}

function reconnect() {
  void run(url.hash ? "join" : "state");
}
start.onclick = () => run("create");
join.onclick = () => run("join");
retry.onclick = reconnect;
if (game && url.hash) {
  // Only an explicit gesture should redeem a single-use invite.
  start.hidden = true;
  join.hidden = help.hidden = false;
  setText(status, "参加すると対戦が始まります。招待は一度だけ使えます。");
} else if (game) reconnect();
