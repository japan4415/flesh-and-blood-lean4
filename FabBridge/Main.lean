import Std.Data.HashMap
import Lean.Data.Json
import FabBridge.Catalog
import FabBridge.Session
import FabBridge.Protocol

/-!
# FabBridge.Main

Entrypoint for `fab-env-server`:
- `--export-cards [--format silver_age|classic_constructed]`: print static card feature JSON
- `--validate-deck <format> <hero> <pool...>`: validate one deck against full format rules
- (no args): persistent line-delimited JSON (NDJSON) server over stdin/stdout supporting:
  - `ping`
  - `register_matchup`
  - `reset`
  - `step`
  - `step_batch`
  - `run_random`
  - `quit`
-/

open Fab
open FabBridge
open Lean (Json)

private structure ServerState where
  matchups : Std.HashMap Nat MatchupTemplate := {}
  sessions : Std.HashMap Nat GameSession := {}

private def errJson (msg : String) : Json :=
  Json.mkObj [("ok", Json.bool false), ("error", Json.str msg)]

private def handleCommand (st : ServerState) (req : Json) : ServerState × Json × Bool :=
  match req.getObjValAs? String "cmd" with
  | .error e => (st, errJson s!"Missing cmd: {e}", false)
  | .ok "ping" =>
    (st, Json.mkObj [("ok", Json.bool true), ("pong", Json.bool true)], false)
  | .ok "quit" =>
    (st, Json.mkObj [("ok", Json.bool true)], true)
  | .ok "register_matchup" =>
    let res : Except String (Nat × MatchupTemplate) := do
      let mid ← req.getObjValAs? Nat "matchup_id"
      let d0Json ← req.getObjVal? "deck0"
      let d1Json ← req.getObjVal? "deck1"
      let d0 ← parseDeckLoadout d0Json
      let d1 ← parseDeckLoadout d1Json
      let cfg := match req.getObjVal? "config" with
        | .ok cj => parseSessionConfig cj
        | .error _ => parseSessionConfig req
      let tmpl ← createMatchupTemplate cfg d0 d1
      return (mid, tmpl)
    match res with
    | .error e => (st, errJson e, false)
    | .ok (mid, tmpl) =>
      let st' := { st with matchups := st.matchups.insert mid tmpl }
      let resp := Json.mkObj [
        ("ok", Json.bool true),
        ("matchup_id", Json.num mid),
        ("pruned_cards", Json.num tmpl.initialState.cards.cards.length)
      ]
      (st', resp, false)
  | .ok "reset" =>
    let res : Except String (Nat × GameSession × Bool × Bool) := do
      let slot ← req.getObjValAs? Nat "slot"
      let mid ← req.getObjValAs? Nat "matchup_id"
      let seed ← req.getObjValAs? Nat "seed"
      let includeView := (req.getObjValAs? Bool "include_view").toOption.getD true
      let includeOracle := (req.getObjValAs? Bool "include_oracle").toOption.getD false
      let some tmpl := st.matchups.get? mid
        | throw s!"Unknown matchup_id: {mid}"
      let sess ← resetSession tmpl seed.toUInt64
      return (slot, sess, includeView, includeOracle)
    match res with
    | .error e => (st, errJson e, false)
    | .ok (slot, sess, includeView, includeOracle) =>
      let st' := { st with sessions := st.sessions.insert slot sess }
      (st', encodeSessionResponse slot sess includeView includeOracle, false)
  | .ok "step" =>
    let res : Except String (Nat × GameSession × Bool × Bool) := do
      let slot ← req.getObjValAs? Nat "slot"
      let actionIdx ← req.getObjValAs? Nat "action_idx"
      let includeView := (req.getObjValAs? Bool "include_view").toOption.getD true
      let includeOracle := (req.getObjValAs? Bool "include_oracle").toOption.getD false
      let some sess := st.sessions.get? slot
        | throw s!"Unknown slot: {slot}"
      let sess' ← stepSession sess actionIdx
      return (slot, sess', includeView, includeOracle)
    match res with
    | .error e => (st, errJson e, false)
    | .ok (slot, sess', includeView, includeOracle) =>
      let st' := { st with sessions := st.sessions.insert slot sess' }
      (st', encodeSessionResponse slot sess' includeView includeOracle, false)
  | .ok "step_batch" =>
    let includeView := (req.getObjValAs? Bool "include_view").toOption.getD true
    let includeOracle := (req.getObjValAs? Bool "include_oracle").toOption.getD false
    match req.getObjValAs? (Array Json) "steps" with
    | .error e => (st, errJson s!"Invalid steps array: {e}", false)
    | .ok items =>
      let (st', results) := items.foldl (init := (st, #[])) fun (accSt, accRes) item =>
        let stepRes : Except String (Nat × GameSession) := do
          let slot ← item.getObjValAs? Nat "slot"
          let actionIdx ← item.getObjValAs? Nat "action_idx"
          let some sess := accSt.sessions.get? slot
            | throw s!"Unknown slot: {slot}"
          let sess' ← stepSession sess actionIdx
          return (slot, sess')
        match stepRes with
        | .error e => (accSt, accRes.push (errJson e))
        | .ok (slot, sess') =>
          ({ accSt with sessions := accSt.sessions.insert slot sess' },
           accRes.push (encodeSessionResponse slot sess' includeView includeOracle))
      (st', Json.mkObj [("ok", Json.bool true), ("results", Json.arr results)], false)
  | .ok "clone" =>
    let res : Except String (Nat × GameSession) := do
      let src ← req.getObjValAs? Nat "src"
      let dst ← req.getObjValAs? Nat "dst"
      let some sess := st.sessions.get? src
        | throw s!"Unknown src slot: {src}"
      return (dst, sess)
    match res with
    | .error e => (st, errJson e, false)
    | .ok (dst, sess) =>
      let st' := { st with sessions := st.sessions.insert dst sess }
      (st', Json.mkObj [("ok", Json.bool true), ("slot", Json.num dst)], false)
  | .ok "determinize" =>
    let res : Except String (Nat × GameSession × Bool) := do
      let src ← req.getObjValAs? Nat "src"
      let dst ← req.getObjValAs? Nat "dst"
      let obsNum ← req.getObjValAs? Nat "observer"
      let seed ← req.getObjValAs? Nat "seed"
      let keepBot := (req.getObjValAs? Nat "self_keep_bottom").toOption.getD 0
      let includeView := (req.getObjValAs? Bool "include_view").toOption.getD false
      let some sess := st.sessions.get? src
        | throw s!"Unknown src slot: {src}"
      -- The cached actions belong to this seat. Shuffling its hand would invalidate them.
      if sess.activeActor != some ⟨obsNum⟩ then
        throw "Observer must be the active seat."
      let det := determinizeSession sess ⟨obsNum⟩ seed.toUInt64 keepBot
      return (dst, det, includeView)
    match res with
    | .error e => (st, errJson e, false)
    | .ok (dst, det, includeView) =>
      let st' := { st with sessions := st.sessions.insert dst det }
      (st', encodeSessionResponse dst det includeView false, false)
  | .ok "drop" =>
    match req.getObjValAs? Nat "slot" with
    | .error e => (st, errJson e, false)
    | .ok slot =>
      let st' := { st with sessions := st.sessions.erase slot }
      (st', Json.mkObj [("ok", Json.bool true), ("slot", Json.num slot)], false)
  | .ok "run_random" =>
    let res : Except String (Nat × Nat × Nat × Nat × Nat) := do
      let mid ← req.getObjValAs? Nat "matchup_id"
      let games ← req.getObjValAs? Nat "games"
      let baseSeed := (req.getObjValAs? Nat "base_seed").toOption.getD 1
      let some tmpl := st.matchups.get? mid
        | throw s!"Unknown matchup_id: {mid}"
      runRandomBenchmark tmpl games baseSeed.toUInt64
    match res with
    | .error e => (st, errJson e, false)
    | .ok (completed, p0Wins, p1Wins, draws, decisions) =>
      let resp := Json.mkObj [
        ("ok", Json.bool true),
        ("completed", Json.num completed),
        ("p0_wins", Json.num p0Wins),
        ("p1_wins", Json.num p1Wins),
        ("draws_or_truncated", Json.num draws),
        ("total_decisions", Json.num decisions)
      ]
      (st, resp, false)
  | .ok other =>
    (st, errJson s!"Unknown cmd: {other}", false)

private partial def serveLoop (stdin stdout : IO.FS.Stream) (st : ServerState) : IO UInt32 := do
  let line ← stdin.getLine
  if line.isEmpty then
    return 0
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    serveLoop stdin stdout st
  else
    let (st', resp, shouldQuit) :=
      match Json.parse trimmed with
      | .error e => (st, errJson s!"JSON parse error: {e}", false)
      | .ok req => handleCommand st req
    stdout.putStrLn resp.compress
    stdout.flush
    if shouldQuit then return 0
    else serveLoop stdin stdout st'

/-- Serve JSON lines or run a one-shot catalog or deck command. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | "--export-cards" :: rest =>
    let fmt := match rest with
      | ["--format", f] => f
      | [f] => f
      | _ => "silver_age"
    match exportCardsJson fmt with
    | .ok out =>
      IO.println out
      return 0
    | .error e =>
      IO.eprintln e
      return 1
  | "--validate-deck" :: fmt :: hero :: pool =>
    match validateDeck fmt ⟨hero⟩ (pool.map CardId.mk) with
    | .ok _ =>
      IO.println "ok"
      return 0
    | .error e =>
      IO.eprintln e
      return 1
  | [] =>
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    serveLoop stdin stdout {}
  | _ =>
    IO.eprintln "Usage: fab-env-server [--export-cards [--format silver_age|classic_constructed] | --validate-deck <fmt> <hero> <pool...>]"
    return 2
