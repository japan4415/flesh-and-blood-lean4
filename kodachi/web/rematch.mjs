import { setText } from "./page-text.js";
export function finished(view) {
  return ["win", "loss", "draw"].includes(view?.board?.result);
}

// The host assigns a new serial to every offer and withdrawal. Agreeing to
// an earlier offer (or sending two simultaneous offers) never implies consent.
export function decideRematch(state, seat, request) {
  if (!state || state.start || ![1, 2].includes(seat) || request.revision !== state.revision ||
      request.serial !== state.serial) return;
  const next = { revision: state.revision, serial: state.serial + 1, from: 0 };
  if (!state.from) {
    if (request.action === "offer") return { ...next, from: seat };
  } else if (state.from === seat) {
    if (request.action === "cancel") return { ...next, notice: "cancel" };
  } else {
    if (request.action === "decline") return { ...next, notice: "decline" };
    if (request.action === "accept") return { ...next, start: true };
  }
}

const notices = {
  cancel: "再戦の申し込みを取り消しました。",
  decline: "今回は再戦を見送りました。",
  failed: "再戦を開始できませんでした。もう一度申し込んでください。",
};

export function rematchPanel(submit) {
  const panel = document.querySelector("#rematch");
  const status = panel.querySelector("p");
  const buttons = panel.querySelectorAll("button");
  let current;
  for (const button of buttons) {
    button.onclick = () => {
      if (!current || button.hidden) return;
      const { revision, serial } = current;
      submit({ kind: "constructed-rematch", revision, serial, action: button.dataset.rematch });
    };
  }

  return (view, state, connected) => {
    const opened = panel.hidden;
    current = connected && state?.revision === view?.revision ? state : undefined;
    panel.hidden = !finished(view);
    if (panel.hidden) return;
    const mine = current?.from === view.seat;
    const prompt = !connected ? "再接続後に改めて再戦を申し込めます。"
      : !current ? "相手の再戦機能を確認できません。"
      : current.start ? "双方が同意しました。再戦を準備しています…"
      : mine ? "相手の返答を待っています。"
      : current.from ? "相手から再戦の申し込みが届きました。"
      : notices[current.notice] ?? "同じ席と登録デッキで、先攻選択からやり直します。";
    if (status.textContent !== prompt) setText(status, prompt);
    const actions = !current || current.start ? [] : !current.from ? ["offer"] : mine ? ["cancel"] : ["accept", "decline"];
    for (const button of buttons) button.hidden = !actions.includes(button.dataset.rematch);
    if (opened) document.querySelector("#duel-status").focus();
  };
}
