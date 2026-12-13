import { createDraftPlay } from "./draft-play.js";
import { createConstructedPlay } from "./constructed.js";

const formats = new Map([
  ["/silver-age", { format: 0, minDeck: 40, maxPool: 55, exactDeck: true }],
  ["/classic-constructed", { format: 1, minDeck: 60, maxPool: 80 }],
]);
const pathname = location.pathname.replace(/\/+$/, "") || "/";
const constructed = formats.get(pathname);
const roomPath = constructed ? pathname : "/draft";
const channelLabel = constructed ? roomPath.slice(1) : "draft-test";
const wsSignaling = document.querySelector('meta[name="fab-signaling"]')?.content === "ws";

const enter = document.querySelector("#enter");
const reconnect = document.querySelector("#reconnect");
const probe = document.querySelector("#probe");
const leave = document.querySelector("#leave");
const invite = document.querySelector("#invite");
const inviteUrl = document.querySelector("#invite-url");
const status = document.querySelector("#draft-status");
const count = document.querySelector("#connection-count");
const table = document.querySelector("#connections");
const invitedRoom = new URL(location.href).searchParams.get("room");
const savedSeat = `${roomPath.slice(1)}-seat:${invitedRoom}`;
const copyResult = document.querySelector("#copy-result");
const newRoom = document.querySelector("#new-room");
document.querySelector("#copy-invite")?.addEventListener("click", async () => {
  const current = session;
  if (!current || current.seat !== 1) return;
  try {
    await navigator.clipboard.writeText(inviteUrl.value);
    if (current === session) copyResult.textContent = "参加用リンクをコピーしました。";
  } catch {
    if (current !== session) return;
    inviteUrl.focus();
    inviteUrl.select();
    copyResult.textContent = "選択したリンクを手動でコピーしてください。";
  }
});
const batchSize = 10;
const connectTimeout = 20_000;
const links = new Map();
const pendingAcks = new Map();
let session;
let pollTimer;
let reconnectTimer;
let socket;
let socketResumeTimer;
let socketHeartbeatTimer;
let socketResumeAttempt = 0;
let nextReqId = 1;
let reconnecting = false;
let run = 0;
let iceServers = [];

function clearPendingAcks(reason = "接続が切断されました") {
  for (const pending of pendingAcks.values()) {
    clearTimeout(pending.timer);
    pending.reject(new Error(reason));
  }
  pendingAcks.clear();
}

function closeSocket(code = 1000, reason = "") {
  clearTimeout(socketResumeTimer);
  clearInterval(socketHeartbeatTimer);
  socketResumeTimer = undefined;
  socketHeartbeatTimer = undefined;
  const previous = socket;
  socket = undefined;
  clearPendingAcks();
  if (previous && (previous.readyState === WebSocket.OPEN || previous.readyState === WebSocket.CONNECTING)) {
    try { previous.close(code, reason); } catch {}
  }
}

function buildWsUrl(params) {
  const url = new URL(`${roomPath}/ws`, location.origin);
  url.protocol = location.protocol === "https:" ? "wss:" : "ws:";
  for (const [k, v] of Object.entries(params)) {
    if (v !== undefined && v !== null) url.searchParams.set(k, String(v));
  }
  return url;
}

function handleSocketMessage(msg) {
  if (msg.kind === "ack" && pendingAcks.has(msg.reqId)) {
    const pending = pendingAcks.get(msg.reqId);
    pendingAcks.delete(msg.reqId);
    clearTimeout(pending.timer);
    pending.resolve(msg);
    return;
  }
  if (msg.kind === "error") {
    if (msg.reqId && pendingAcks.has(msg.reqId)) {
      const pending = pendingAcks.get(msg.reqId);
      pendingAcks.delete(msg.reqId);
      clearTimeout(pending.timer);
      pending.reject(Object.assign(new Error(msg.error || "エラーが発生しました"), { status: msg.status }));
      return;
    }
    status.textContent = msg.error || "通信エラーが発生しました";
    if (msg.status === 403 || msg.status === 404) stop(false);
    return;
  }
  if (msg.kind === "closed") {
    status.textContent = msg.error || "ルームが終了しました";
    stop(false);
    return;
  }
  if ((msg.kind === "joined" || msg.kind === "description" || msg.kind === "left") && session && !reconnecting) {
    void handleEvent(msg, session);
  }
}

function scheduleSocketResume(current) {
  clearTimeout(socketResumeTimer);
  const delay = Math.min(1000 * 2 ** socketResumeAttempt, 5000);
  socketResumeAttempt++;
  socketResumeTimer = setTimeout(async () => {
    if (session !== current || reconnecting) return;
    try {
      const { ws, events, attach } = await openSignalSocket({
        action: "resume",
        roomId: current.roomId,
        key: current.key,
      });
      if (session !== current || reconnecting) {
        ws.close(1000, "superseded");
        return;
      }
      socketResumeAttempt = 0;
      attach();
      for (const ev of events) void handleEvent(ev, current);
    } catch (error) {
      if (session !== current || reconnecting) return;
      if (error.status === 403 || error.status === 404) {
        status.textContent = error.status === 404 ? "ルームが終了しました" : error.message;
        stop(false);
      } else {
        scheduleSocketResume(current);
      }
    }
  }, delay);
}

function openSignalSocket(params) {
  return new Promise((resolve, reject) => {
    const ws = new WebSocket(buildWsUrl(params));
    let settled = false;
    let attached = false;
    const buffered = [];
    const timer = setTimeout(() => {
      if (settled) return;
      settled = true;
      try { ws.close(1000, "timeout"); } catch {}
      reject(new Error("シグナリングサーバーへの接続がタイムアウトしました"));
    }, 15_000);

    function fail(error) {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      try { ws.close(1000, "error"); } catch {}
      reject(error);
    }

    function attach() {
      if (attached) return;
      attached = true;
      socket = ws;
      clearInterval(socketHeartbeatTimer);
      socketHeartbeatTimer = setInterval(() => {
        if (socket === ws && ws.readyState === WebSocket.OPEN) {
          try { ws.send("ping"); } catch {}
        }
      }, 25_000);
      while (buffered.length) handleSocketMessage(buffered.shift());
    }

    ws.addEventListener("message", (event) => {
      if (event.data === "pong") return;
      let msg;
      try { msg = JSON.parse(event.data); } catch { return; }
      if (!settled) {
        if (msg.kind === "session" || msg.kind === "resumed") {
          settled = true;
          clearTimeout(timer);
          resolve({
            ws,
            room: msg.kind === "session" ? msg : undefined,
            events: Array.isArray(msg.events) ? msg.events : [],
            attach,
          });
          return;
        }
        if (msg.kind === "error") {
          fail(Object.assign(new Error(msg.error || "接続に失敗しました"), { status: msg.status }));
          return;
        }
      }
      if (!attached) {
        buffered.push(msg);
      } else {
        handleSocketMessage(msg);
      }
    });

    ws.addEventListener("error", () => {
      fail(new Error("シグナリングサーバーへ接続できませんでした"));
    });

    ws.addEventListener("close", (event) => {
      if (!settled) {
        fail(new Error("シグナリング接続が閉じられました"));
        return;
      }
      if (ws !== socket) return;
      socket = undefined;
      clearInterval(socketHeartbeatTimer);
      socketHeartbeatTimer = undefined;
      clearPendingAcks();
      if (!session || reconnecting) return;
      if (event.code === 4000 || event.code === 4003 || event.code === 4004) {
        status.textContent = event.reason || "ルームが終了しました";
        stop(false);
        return;
      }
      scheduleSocketResume(session);
    });
  });
}

function wsSend(payload) {
  if (!socket || socket.readyState !== WebSocket.OPEN) {
    throw new Error("シグナリング接続が切れています。再接続を待っています…");
  }
  socket.send(JSON.stringify(payload));
}

function wsRequest(payload) {
  return new Promise((resolve, reject) => {
    if (!socket || socket.readyState !== WebSocket.OPEN) {
      reject(new Error("シグナリング接続が切れています"));
      return;
    }
    const reqId = nextReqId++;
    const timer = setTimeout(() => {
      pendingAcks.delete(reqId);
      reject(new Error("サーバー応答がタイムアウトしました"));
    }, 10_000);
    pendingAcks.set(reqId, { resolve, reject, timer });
    try {
      socket.send(JSON.stringify({ ...payload, reqId }));
    } catch (error) {
      clearTimeout(timer);
      pendingAcks.delete(reqId);
      reject(error);
    }
  });
}

async function signal(message, keepalive = false) {
  if (wsSignaling) {
    if (message.action === "lock") {
      return wsRequest({ action: "lock", peers: message.peers });
    }
    if (message.action === "description") {
      wsSend({
        action: "description",
        target: message.target,
        generation: message.generation,
        description: { type: message.description.type, sdp: message.description.sdp },
      });
      return {};
    }
    if (message.action === "leave") {
      if (socket?.readyState === WebSocket.OPEN) {
        try { socket.send(JSON.stringify({ action: "leave" })); } catch {}
      }
      return {};
    }
    throw new Error(`Unsupported WS signaling action: ${message.action}`);
  }
  const response = await fetch(`${roomPath}/signal`, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(message),
    keepalive,
  });
  const payload = await response.json();
  if (!response.ok) throw Object.assign(new Error(payload.error), { status: response.status });
  return payload;
}

const ready = (link) => link?.pc.connectionState === "connected" && link.channel?.readyState === "open";
const connected = () => [...links.values()].filter(ready);
const play = (constructed ? createConstructedPlay : createDraftPlay)({
  ...constructed,
  roomPath,
  session: () => session,
  connected,
  lock: (room, peers) => signal({ ...room, action: "lock", peers: peers.map((peer) => peer.id) }),
  send(link, message) {
    if (!ready(link)) return false;
    try {
      link.channel.send(JSON.stringify(message));
      return true;
    } catch {
      return false;
    }
  },
});

function render() {
  const host = session?.seat !== undefined ? session.seat === 1 : !invitedRoom;
  const seats = host ? (constructed ? [2] : [2, 3, 4, 5, 6, 7, 8]) : [1];
  const active = connected().length;
  reconnect.hidden = !session || host || active > 0;
  reconnect.disabled = reconnecting;
  const total = !constructed ? `${active} / ${seats.length} 接続`
    : !session ? "未接続" : active ? "接続済み" : reconnecting ? "再接続中"
      : host && !links.size ? "参加待ち" : "接続中";
  if (constructed) {
    count.dataset.connected = String(active > 0);
    const title = document.querySelector("#room-title");
    title.textContent = session ? (host ? "ホスト" : "ゲスト") : invitedRoom ? "対戦への招待" : "対戦ルーム";
    leave.textContent = host ? "ルームを終了" : "退出";
    newRoom.hidden = !invitedRoom || Boolean(session);
    newRoom.href = roomPath;
  }
  if (count.textContent !== total) count.textContent = total;
  if (probe) probe.disabled = active === 0;
  table?.replaceChildren(...seats.map((seat) => {
    const link = [...links.values()].find((peer) => peer.seat === seat);
    const row = document.createElement("tr");
    row.dataset.seat = seat;
    const state = ready(link) ? "open" : link?.state ?? "waiting";
    row.dataset.state = state;
    const labels = { open: "接続済み", connecting: "接続中", closed: "切断", failed: "失敗", waiting: "待機中" };
    for (const value of [
      seat === 1 ? "ホスト" : `席 ${seat}`, labels[state],
      link?.sent ? `${link.acked} / ${link.sent}` : "—", link?.received || "—",
    ]) {
      const cell = document.createElement("td");
      cell.textContent = value;
      row.append(cell);
    }
    return row;
  }));
  play.refresh();
}

function receive(link, data) {
  const maxLength = session?.seat === 1 ? 4096 : 64 * 1024;
  if (typeof data !== "string" || data.length > maxLength || links.get(link.id) !== link) return;
  let message;
  try { message = JSON.parse(data); } catch { return; }
  if (typeof message?.kind !== "string") return;
  if (message.kind.startsWith(constructed ? "constructed-" : "draft-")) {
    play.receive(link, message);
    return;
  }
  if (constructed || !Number.isSafeInteger(message.run) || !Number.isSafeInteger(message.number) ||
      message.number < 1 || message.number > batchSize) return;
  if (message.kind === "ping") {
    if (message.number === 1 && message.run > link.incomingRun) {
      link.incomingRun = message.run;
      link.received = 0;
    }
    if (message.run !== link.incomingRun || message.number !== link.received + 1) return;
    link.received++;
    link.channel.send(JSON.stringify({ ...message, kind: "pong" }));
  } else if (message.kind === "pong" && message.run === link.outgoingRun &&
             message.number === link.acked + 1 && message.number <= link.sent) {
    link.acked++;
  }
  render();
}

function attachChannel(link, channel) {
  link.channel = channel;
  channel.addEventListener("open", () => connectionChanged(link));
  channel.addEventListener("message", (event) => receive(link, event.data));
  channel.addEventListener("close", () => {
    if (link.state !== "failed") link.state = "closed";
    connectionChanged(link);
  });
  render();
}

function scheduleReconnect(delay) {
  clearTimeout(reconnectTimer);
  reconnectTimer = setTimeout(reconnectGuest, delay);
}

function connectionChanged(link) {
  if (links.get(link.id) !== link) return;
  if (ready(link)) {
    clearTimeout(reconnectTimer);
    if (session?.seat !== 1) status.textContent = constructed ? "" : `席 ${session.seat} として参加中`;
  } else if (session?.seat !== 1 && !reconnecting &&
             (["closed", "failed", "disconnected"].includes(link.pc.connectionState) ||
              link.channel?.readyState === "closed")) {
    scheduleReconnect(2200);
  }
  render();
}

function createLink({ id, seat, generation }) {
  const pc = new RTCPeerConnection({ iceServers });
  const previous = links.get(id);
  const link = { id, seat, generation, pc, state: "connecting", sent: 0, acked: 0, received: 0, incomingRun: 0 };
  links.set(id, link);
  previous?.pc.close();
  pc.addEventListener("connectionstatechange", () => {
    if (pc.connectionState === "failed") {
      link.state = "failed";
      pc.close();
    } else if (pc.connectionState === "disconnected") {
      link.state = "closed";
    }
    connectionChanged(link);
  });
  pc.addEventListener("datachannel", ({ channel }) => {
    if (link.channel || channel.label !== channelLabel) channel.close();
    else attachChannel(link, channel);
  });
  render();
  return link;
}

async function publishDescription(link, current) {
  const { pc } = link;
  await pc.setLocalDescription();
  if (pc.iceGatheringState !== "complete") {
    await new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        pc.removeEventListener("icegatheringstatechange", onChange);
        if (pc.localDescription?.sdp?.includes("a=candidate:")) resolve();
        else reject(new Error("ICE候補の収集がタイムアウトしました"));
      }, 10_000);
      function onChange() {
        if (pc.iceGatheringState !== "complete") return;
        clearTimeout(timer);
        pc.removeEventListener("icegatheringstatechange", onChange);
        resolve();
      }
      pc.addEventListener("icegatheringstatechange", onChange);
    });
  }
  if (session === current && links.get(link.id) === link) {
    await signal({ ...current, action: "description", target: link.id,
      generation: link.generation, description: pc.localDescription });
  }
}

async function handleEvent(event, current) {
  if (event.kind === "left") {
    const previous = links.get(event.id);
    links.delete(event.id);
    previous?.pc.close();
    render();
    return;
  }
  try {
    if (event.kind === "joined") {
      const link = createLink(event);
      attachChannel(link, link.pc.createDataChannel(channelLabel, { ordered: true }));
      await publishDescription(link, current);
    } else if (event.kind === "description") {
      const existing = links.get(event.id);
      if (current.seat === 1 ? existing?.generation !== event.generation : current.generation !== event.generation) return;
      const link = existing ?? createLink(event);
      await link.pc.setRemoteDescription(event.description);
      if (event.description.type === "offer") await publishDescription(link, current);
    }
  } catch (error) {
    const link = links.get(event.id);
    if (session === current && link?.generation === event.generation) {
      link.state = "failed";
      link.pc.close();
      status.textContent = error.message;
      connectionChanged(link);
    }
  }
}

async function poll(current) {
  try {
    const { events } = await signal({ ...current, action: "poll" });
    if (session !== current || reconnecting) return;
    for (const event of events) {
      current.after = event.sequence;
      void handleEvent(event, current);
    }
  } catch (error) {
    if (session !== current || reconnecting) return;
    status.textContent = error.status === 404 ? "ルームが終了しました" : error.message;
    if (error.status === 403 || error.status === 404) stop(false);
  }
  if (session === current) pollTimer = setTimeout(() => poll(current), 350);
}

function clearLinks() {
  const previous = [...links.values()];
  links.clear();
  for (const link of previous) link.pc.close();
}

async function reconnectGuest() {
  const current = session;
  if (!current || current.seat === 1 || reconnecting || connected().length) return;
  reconnecting = true;
  clearTimeout(reconnectTimer);
  clearTimeout(pollTimer);
  clearLinks();
  status.textContent = "元の席に再接続中…";
  render();
  try {
    if (wsSignaling) {
      closeSocket(1000, "reconnect");
      const opened = await openSignalSocket({
        action: "reconnect",
        roomId: current.roomId,
        key: current.key,
      });
      if (session !== current) {
        opened.ws.close(1000, "superseded");
        return;
      }
      if (Array.isArray(opened.room?.iceServers)) iceServers = opened.room.iceServers;
      session = {
        roomId: opened.room.roomId,
        key: opened.room.key,
        seat: opened.room.seat,
        generation: opened.room.generation,
      };
      reconnecting = false;
      socketResumeAttempt = 0;
      scheduleReconnect(connectTimeout);
      render();
      opened.attach();
      return;
    }
    const room = await signal({ ...current, action: "reconnect" });
    if (session !== current) return;
    session = room;
    reconnecting = false;
    // The offer and answer can complete without opening a usable DataChannel.
    scheduleReconnect(connectTimeout);
    render();
    void poll(room);
  } catch (error) {
    if (session !== current) return;
    status.textContent = error.message;
    reconnecting = false;
    if (error.status === 403 || error.status === 404) stop(false);
    else scheduleReconnect(2200);
  } finally {
    if (session === current) render();
  }
}

function stop(notify) {
  if (!session) return;
  if (notify) void signal({ ...session, action: "leave" }, true).catch(() => {});
  if (wsSignaling) closeSocket(1000, "leave");
  session = undefined;
  reconnecting = false;
  clearTimeout(pollTimer);
  clearTimeout(reconnectTimer);
  clearLinks();
  play.reset();
  enter.disabled = false;
  enter.hidden = false;
  invite.hidden = true;
  if (copyResult) copyResult.textContent = "";
  leave.hidden = true;
  if (invitedRoom) enter.textContent = sessionStorage.getItem(savedSeat) ? "同じ席に再接続" : "ルームに参加";
  render();
}

enter.addEventListener("click", async () => {
  enter.disabled = true;
  status.textContent = "ルームに接続中…";
  try {
    let room;
    let openedWs;
    if (wsSignaling) {
      closeSocket(1000, "reenter");
      const key = invitedRoom && sessionStorage.getItem(savedSeat);
      if (key) {
        try {
          openedWs = await openSignalSocket({ action: "reconnect", roomId: invitedRoom, key });
        } catch (error) {
          if (error.status !== 403) throw error;
          sessionStorage.removeItem(savedSeat);
        }
      }
      openedWs ??= await openSignalSocket(
        invitedRoom ? { action: "join", roomId: invitedRoom } : { action: "create" },
      );
      if (Array.isArray(openedWs.room?.iceServers)) iceServers = openedWs.room.iceServers;
      room = {
        roomId: openedWs.room.roomId,
        key: openedWs.room.key,
        seat: openedWs.room.seat,
        generation: openedWs.room.generation,
      };
    } else {
      if (constructed) {
        const response = await fetch(`${roomPath}/ice`);
        if (!response.ok) throw new Error("WebRTC設定の読み込みに失敗しました。");
        iceServers = await response.json();
      }
      const key = invitedRoom && sessionStorage.getItem(savedSeat);
      if (key) {
        try {
          room = await signal({ action: "reconnect", roomId: invitedRoom, key });
        } catch (error) {
          if (error.status !== 403) throw error;
          sessionStorage.removeItem(savedSeat);
        }
      }
      room ??= await signal(invitedRoom ? { action: "join", roomId: invitedRoom } : { action: "create" });
    }
    if (invitedRoom) sessionStorage.setItem(savedSeat, room.key);
    session = room;
    socketResumeAttempt = 0;
    enter.hidden = true;
    leave.hidden = false;
    status.textContent = constructed ? "" : room.seat === 1 ? "ホストとして参加中" : `席 ${room.seat} として参加中`;
    if (room.seat === 1) {
      const url = new URL(roomPath, location.origin);
      url.searchParams.set("room", room.roomId);
      inviteUrl.value = url.href;
      invite.hidden = false;
    } else scheduleReconnect(connectTimeout);
    render();
    if (wsSignaling) openedWs.attach();
    else void poll(session);
  } catch (error) {
    if (wsSignaling) closeSocket(1000, "enter-failed");
    enter.disabled = false;
    status.textContent = constructed && invitedRoom && error.status === 404
      ? "ルームが見つかりません。ホストに新しい参加用リンクを依頼してください。"
      : error.message;
  }
});

probe?.addEventListener("click", () => {
  run++;
  for (const link of connected()) {
    link.outgoingRun = run;
    link.acked = 0;
    link.sent = batchSize;
    for (let number = 1; number <= batchSize; number++) {
      link.channel.send(JSON.stringify({ kind: "ping", run, number }));
    }
  }
  render();
});

leave.addEventListener("click", () => {
  stop(true);
  status.textContent = "ルームから退出しました";
});
reconnect.addEventListener("click", reconnectGuest);
inviteUrl.addEventListener("click", () => inviteUrl.select());
window.addEventListener("pagehide", (event) => {
  if (!event.persisted) stop(true);
});
if (invitedRoom) {
  enter.textContent = sessionStorage.getItem(savedSeat) ? "同じ席に再接続" : "ルームに参加";
  status.textContent = constructed && sessionStorage.getItem(savedSeat)
    ? "前回の席への再接続を試みます。席が残っていない場合は新しく参加します。"
    : "参加するとホストとの接続を開始します。";
}
if (!globalThis.RTCPeerConnection) {
  enter.disabled = true;
  status.textContent = "このブラウザではWebRTCを利用できません。";
}
render();
