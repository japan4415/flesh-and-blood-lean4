import Fab
import FabDriver.Run
import FabDriver.DuelLog
import FabBridge.Catalog
import Lean.Data.Json

/-!
# FabBridge.Session

Game session management for RL / self-play:
- Four independent PRNG streams (`firstChooser`, `seat0Deck`, `seat1Deck`, `midgame`) so Duplicate
  Matches preserve identical deck shuffles even if `chooseFirstPlayer` choices diverge
- Match-scoped pruned `CardDB` + cached initial `GameState` templates (`MatchupTemplate`)
- Automatic resolution of `Actor.chance` frames with synthetic shuffle events
- Configurable `autoLoadout`, `firstPlayerPolicy`, `autoSingleChoice`, `allowConcede`
- Deadlock-safe `.cancelPlay` suppression + O(1) rollback loop prevention
- Per-observer sanitized event stream + Pitch Stack synthetic events
-/

namespace FabBridge

open Fab
open FabDriver (Rng)
open Lean (Json)

/-- Explicit Start-of-Game default loadout for one seat. -/
structure DeckLoadout where
  /-- Registered hero ID. -/
  hero : CardId
  /-- Registered card pool, excluding the hero. -/
  pool : List CardId
  /-- Preferred starting equipment. -/
  equip : List CardId
  /-- Preferred starting deck, including duplicates. -/
  deck : List CardId
deriving Repr

/-- Session configuration flags. -/
structure SessionConfig where
  /-- Constructed format identifier. -/
  format : String := "silver_age"
  /-- Fill the starting zones from each seat's preferred loadout. -/
  autoLoadout : Bool := true
  /-- Policy used when the chooser decides who starts. -/
  firstPlayerPolicy : String := "chooser_first"  -- "chooser_first" | "chooser_second" | "agent"
  /-- Advance past prompts with just one available action. -/
  autoSingleChoice : Bool := true
  /-- Include public history only for interactive sessions. -/
  duelLog : Bool := false
  /-- Offer concession in player decision frames. -/
  allowConcede : Bool := false
  /-- Hide cancellation when another action is available. -/
  suppressCancelPlay : Bool := true
  /-- Engine fuel per submitted action. -/
  stepFuel : Nat := 2048
  /-- Turn limit for one episode. -/
  maxTurns : Nat := 100
  /-- Player decision limit for one episode. -/
  maxDecisions : Nat := 2000
deriving Repr

/-- Cached validated matchup with pruned `CardDB` and pre-shuffle initial `GameState`. -/
structure MatchupTemplate where
  /-- Rules and automation settings for this matchup. -/
  config : SessionConfig
  /-- Preferred loadout for seat zero. -/
  loadout0 : DeckLoadout
  /-- Preferred loadout for seat one. -/
  loadout1 : DeckLoadout
  /-- Validated position before random setup. -/
  initialState : GameState

/-- Four independent PRNG streams for reproducible Duplicate Matches. -/
structure RngStreams where
  /-- Random choice of starting player. -/
  firstChooser : Rng
  /-- Initial shuffle for seat zero. -/
  seat0Deck : Rng
  /-- Initial shuffle for seat one. -/
  seat1Deck : Rng
  /-- Random choices after setup. -/
  midgame : Rng
deriving Repr

/-- Split an episode seed into independent setup and play streams. -/
def RngStreams.fromSeed (seed : UInt64) : RngStreams :=
  let mix (k : UInt64) : Rng :=
    ⟨(seed ^^^ k) * 6364136223846793005 + 1442695040888963407⟩
  { firstChooser := mix 0x9e3779b97f4a7c15
    seat0Deck := mix 0xbf58476d1ce4e5b9
    seat1Deck := mix 0x94d049bb133111eb
    midgame := mix 0xd6e8feb86659fd93 }

/-- Synthetic / sanitized observable event emitted to Python. -/
structure BridgeEvent where
  /-- Wire event discriminator. -/
  kind : String
  /-- Seat associated with the event, when known. -/
  owner : Option Nat := none
  /-- Card identity when visible to the observer. -/
  cardId : Option String := none
  /-- Number of affected cards, when applicable. -/
  count : Option Nat := none
  /-- Additional event information for the observer. -/
  detail : Option String := none
deriving Repr

/-- Live mutable game session stored per slot. -/
structure GameSession where
  /-- Validated starting position and episode settings. -/
  template : MatchupTemplate
  /-- Current engine position. -/
  game : GameState
  /-- UI-only history, separate from per-observer training events. -/
  log : FabDriver.DuelLog := {}
  /-- Random streams remaining in this episode. -/
  rng : RngStreams
  /-- Player decisions already submitted. -/
  decisions : Nat := 0
  /-- Whether a limit stopped the episode. -/
  truncated : Bool := false
  /-- Actions suppressed after a rollback in this priority window. -/
  blockedActions : List Action := []
  /-- State and action at the start of the current announcement. -/
  pendingAnchor : Option (GameState × Action) := none
  /-- Rollback count in the current turn. -/
  rollbacksInTurn : Nat := 0
  /-- Whether the previous decision triggered a rollback. -/
  lastRolledBack : Bool := false
  /-- Turn used to reset the rollback counter. -/
  lastTurn : Nat := 0
  /-- Observable events since the last decision. -/
  pendingEvents : List BridgeEvent := []
  /-- Ordered actions offered at the current decision. -/
  cachedActions : List Action := []
  /-- Seat expected to act, absent when the episode stops. -/
  activeActor : Option PlayerId := none

/-- Build a validated, pruned `MatchupTemplate` ready for fast episode resets. -/
def createMatchupTemplate (cfg : SessionConfig) (d0 d1 : DeckLoadout) :
    Except String MatchupTemplate := do
  let deck0 ← validateDeck cfg.format d0.hero d0.pool
  let deck1 ← validateDeck cfg.format d1.hero d1.pool
  let (prunedCfg, prunedDB) ← buildPrunedMatchConfig cfg.format deck0 deck1
  let some initState := GameState.initial prunedCfg prunedDB [deck0, deck1]
    | throw "GameState.initial failed on validated decks."
  return {
    config := cfg
    loadout0 := d0
    loadout1 := d1
    initialState := initState
  }

/-- Resolve one `Actor.chance` frame using the appropriate independent PRNG stream. -/
private def resolveChance? (s : GameState) (rng : RngStreams) :
    Option (ActionKind × RngStreams × List BridgeEvent) :=
  match s.pending with
  | .chanceFirstPlayer :: _ =>
    let (i, r') := rng.firstChooser.nextNat s.playerCount
    some (.chanceFirstChooser ⟨i⟩, { rng with firstChooser := r' }, [])
  | .chanceShuffle zone :: _ =>
    let cards := s.zone zone
    match zone with
    | .player ⟨0⟩ .deck =>
      let (order, r') := rng.seat0Deck.shuffle cards
      some (.shuffleOrder order, { rng with seat0Deck := r' },
        [{ kind := "deck_shuffled", owner := some 0, count := some cards.length }])
    | .player ⟨1⟩ .deck =>
      let (order, r') := rng.seat1Deck.shuffle cards
      some (.shuffleOrder order, { rng with seat1Deck := r' },
        [{ kind := "deck_shuffled", owner := some 1, count := some cards.length }])
    | _ =>
      let (order, r') := rng.midgame.shuffle cards
      some (.shuffleOrder order, { rng with midgame := r' }, [])
  | .chanceShufflePrefix zone count :: _ =>
    let prefixCards := (s.zone zone).take count
    let (order, r') := rng.midgame.shuffle prefixCards
    let evs := match zone with
      | .player p .deck =>
        [{ kind := "deck_prefix_shuffled", owner := some p.n, count := some count }]
      | _ => []
    some (.shuffleOrder order, { rng with midgame := r' }, evs)
  | .chanceDie6 .. :: _ =>
    let (roll, r') := rng.midgame.nextNat 6
    some (.die6Roll (roll + 1), { rng with midgame := r' },
      [{ kind := "die6", count := some (roll + 1) }])
  | .chanceEffect _ _ _ _ (first :: rest) :: _ =>
    let (idx, r') := rng.midgame.nextNat (first :: rest).length
    some (.pickMode idx, { rng with midgame := r' }, [])
  | _ => none

/-- Count how many instances of `cid` are already outside inventory for player `p` in `z`. -/
private def countCardInZone (s : GameState) (z : Zone) (cid : CardId) : Nat :=
  (s.zone z).countP fun oid =>
    match s.cardDefOf? oid with
    | some c => c.id == cid
    | none => false

/-- Count how many times `cid` appears in a list. -/
private def countId (xs : List CardId) (cid : CardId) : Nat :=
  xs.countP (· == cid)

/-- Pick the next automatic setup action when `autoLoadout = true`. -/
private def autoSetupAction? (cfg : SessionConfig) (d0 d1 : DeckLoadout) (s : GameState) :
    Option Action :=
  match s.pending with
  | .chooseFirstPlayer chooser :: _ =>
    if cfg.firstPlayerPolicy == "chooser_first" then
      some ⟨.player chooser, .pickFirstPlayer chooser⟩
    else if cfg.firstPlayerPolicy == "chooser_second" then
      let other : PlayerId := ⟨(chooser.n + 1) % s.playerCount⟩
      some ⟨.player chooser, .pickFirstPlayer other⟩
    else
      none
  | .chooseLoadout p :: _ =>
    if !cfg.autoLoadout then none
    else
      let lo := if p.n == 0 then d0 else d1
      let inv := s.zone (.player p .inventory)
      -- 1. Equip desired equipment/weapons not yet equipped
      let equipPick := inv.find? fun oid =>
        match s.cardDefOf? oid, loadoutEquipDest? s p oid with
        | some card, some dest =>
          let desired := countId lo.equip card.id
          let current := countCardInZone s dest card.id
          current < desired
        | _, _ => false
      match equipPick with
      | some oid => some ⟨.player p, .loadoutEquip oid⟩
      | none =>
        -- 2. Move desired deck cards into starting deck
        let deckPick := inv.find? fun oid =>
          if !loadoutCanAddDeck s p oid then false
          else
            match s.cardDefOf? oid with
            | some card =>
              let desired := countId lo.deck card.id
              let current := countCardInZone s (.player p .deck) card.id
              current < desired
            | none => false
        match deckPick with
        | some oid => some ⟨.player p, .loadoutToDeck oid⟩
        | none =>
          if loadoutCanFinish s p then
            some ⟨.player p, .loadoutDone⟩
          else
            -- Fallback if default_loadout fell short: add any valid deck card
            match inv.find? (loadoutCanAddDeck s p) with
            | some oid => some ⟨.player p, .loadoutToDeck oid⟩
            | none => none
  | _ => none

/-- Fast equivalent of `Fab.step` for actions already witnessed by `legalFrameActions` (which
satisfy `Legal s a` by theorem I6), avoiding redundant `decidableLegal` recomputation. -/
private def stepLegal (fuel : Nat) (s : GameState) (a : Action) :
    Except RuleError (GameState × List Event) :=
  match applyAction s a with
  | some (s1, es) =>
    let (settled, returned) := settleTemporaryBanishments s1
    let events := es ++ returned
    advance fuel (recordCombatStatGain s settled events) events
  | none => .error (.internal "applyAction")

/-- The fast path preserves the entire result of the checked step, including all events. -/
private theorem stepLegal_eq_step (fuel : Nat) (s : GameState) (a : Action)
    (h : Legal s a) : stepLegal fuel s a = step fuel s a := by
  rw [step, ite_eq_left h]
  rfl

/-- I6 supplies the precondition for every offered frame action in a live game. -/
example (fuel : Nat) (s : GameState) (a : Action) (live : s.result = none)
    (ha : a ∈ legalFrameActions s) : stepLegal fuel s a = step fuel s a :=
  stepLegal_eq_step fuel s a ⟨live, Or.inl ((legalFrameActions_iff s a).mp ha).1⟩

/-- Remove duplicate identical actions while preserving engine order (e.g. hero scanned twice). -/
private def dedupActions (acts : List Action) : List Action :=
  (acts.foldl (init := ([] : List Action)) fun acc a =>
    if acc.contains a then acc else a :: acc).reverse

/-- Filter pre-computed `legalFrameActions` safely:
- Deduplicates identical actions (preserving order)
- Excludes `.concede` if `allowConcede = false`
- Excludes actions that rolled back with zero state change in this priority window
- Suppresses `.cancelPlay` only when other non-concede actions remain (never causing a deadlock) -/
private def filterFrameActions (cfg : SessionConfig) (blocked : List Action)
    (frameActs : List Action) (p : PlayerId) : List Action :=
  let own := dedupActions (frameActs.filter fun a => a.actor == .player p)
  let withConcede :=
    if cfg.allowConcede then own ++ [⟨.player p, .concede⟩] else own
  let noBlocked := withConcede.filter fun a => !blocked.contains a
  let base := if noBlocked.isEmpty then withConcede else noBlocked
  if cfg.suppressCancelPlay then
    let withoutCancel := base.filter fun a => a.kind != .cancelPlay
    if withoutCancel.isEmpty then base else withoutCancel
  else
    base

/-- Extract synthetic owner-observable bottom-of-deck event when a player commits a card to deck bottom. -/
private def syntheticBottomEvents (s : GameState) (a : Action) : List BridgeEvent :=
  match a.actor, a.kind with
  | .player p, .pitchReturnPick oid =>
    let cid := (s.cardDefOf? oid).map (·.id.val)
    [{ kind := "self_deck_bottom", owner := some p.n, cardId := cid, detail := some "pitch" }]
  | .player p, .optPick false moid =>
    let targetOid := match moid with
      | some id => some id
      | none =>
        match s.pending with
        | .chooseOpt _ first _ _ _ :: _ => some first
        | _ => none
    let cid := targetOid.bind fun oid => (s.cardDefOf? oid).map (·.id.val)
    [{ kind := "self_deck_bottom", owner := some p.n, cardId := cid, detail := some "opt" }]
  | .player p, .handToDeckPick oid =>
    let cid := (s.cardDefOf? oid).map (·.id.val)
    [{ kind := "self_deck_bottom", owner := some p.n, cardId := cid, detail := some "hand_to_deck" }]
  | _, _ => []

/-- Sanitize raw `Fab.Event`s so private opponent information cannot leak to `observer`. -/
def sanitizeEvent (observer : PlayerId) (e : Event) : Option BridgeEvent :=
  match e with
  | .damageDealt target _ amount =>
    some { kind := "damage_dealt", owner := some target.n, count := some amount }
  | .lifeGained player amount =>
    some { kind := "life_gained", owner := some player.n, count := some amount }
  | .lifeLost player amount =>
    some { kind := "life_lost", owner := some player.n, count := some amount }
  | .pitched player _ resources _ =>
    some { kind := "pitched", owner := some player.n, count := some resources }
  | .revealed player _ card =>
    some { kind := "revealed", owner := some player.n, cardId := some card.val }
  | .madePublic player _ card =>
    some { kind := "made_public", owner := some player.n, cardId := some card.val }
  | .opted player top bottom =>
    some { kind := "opted", owner := some player.n, count := some top, detail := some (toString bottom) }
  | .clashed _ _ winner =>
    some { kind := "clashed", owner := winner.map (·.n) }
  | .tokenCreated _ recipient token =>
    some { kind := "token_created", owner := some recipient.n, cardId := some token.val }
  | .drawn player _ =>
    -- Only count (never ObjId/CardId) so opponent hand stays secret
    some { kind := "drawn", owner := some player.n }
  | .banished owner _ faceDown _ =>
    if faceDown && owner != observer then
      some { kind := "banished_facedown", owner := some owner.n }
    else
      some { kind := "banished", owner := some owner.n }
  | _ => none

/-- Detect no-op / rolled-back transition where board state did not advance. -/
private def isNoProgress (before after : GameState) : Bool :=
  after.pending == before.pending &&
  after.zones == before.zones &&
  after.pools == before.pools &&
  after.heroLife == before.heroLife &&
  after.combat == before.combat &&
  after.activeEffects == before.activeEffects

private def isPriorityFrame (s : GameState) : Bool :=
  match s.pending with
  | .priority _ _ :: _ => true
  | _ => false

private def isAnnouncementAction (a : Action) : Bool :=
  match a.kind with
  | .playCard .. | .attackWeapon .. | .activateAbility .. => true
  | _ => false

/-- Update multi-step rollback anchor and blocked-action set after a transition `s → s'`. -/
private def updateRollbackState
    (sess : GameSession) (s s' : GameState) (action : Action) :
    Bool × List Action × Option (GameState × Action) :=
  match sess.pendingAnchor with
  | some (anchorState, anchorAction) =>
    if action.kind == .cancelPlay || isNoProgress anchorState s' then
      -- Multi-step announcement rolled back (or canceled) back to the pre-announcement priority state.
      (true, anchorAction :: sess.blockedActions, none)
    else if isPriorityFrame s' then
      -- Announcement committed and returned to priority with genuine progress.
      (false, [], none)
    else if isNoProgress s s' then
      -- Single sub-step no-op inside the announcement.
      (true, action :: sess.blockedActions, some (anchorState, anchorAction))
    else
      -- Still mid-announcement (e.g. paying costs / choosing modes).
      (false, sess.blockedActions, some (anchorState, anchorAction))
  | none =>
    if isNoProgress s s' then
      (true, action :: sess.blockedActions, none)
    else if isPriorityFrame s && isAnnouncementAction action && !isPriorityFrame s' then
      -- Entered a multi-step announcement sub-prompt from priority; remember pre-announcement anchor.
      (false, sess.blockedActions, some (s, action))
    else
      (false, [], none)

/-- Observe interactive sessions only. Training keeps the fast path for known legal actions. -/
private def sessionStep (sess : GameSession) (action : Action) (knownLegal := false) :
    FabDriver.LoggedResult :=
  let cfg := sess.template.config
  if cfg.duelLog then sess.log.step cfg.stepFuel sess.game action
  else
    let run := if knownLegal then stepLegal else step
    (run cfg.stepFuel sess.game action).map (·, sess.log)

/-- Advance automatic frames (chance, auto-setup, optional single-choice) until a real player
decision or terminal/truncated state is reached. -/
private def advanceLoop : Nat → GameSession → Except String GameSession
  | 0, sess =>
    .ok { sess with truncated := true, cachedActions := [], activeActor := none }
  | budget + 1, sess =>
    let s := sess.game
    let cfg := sess.template.config
    if s.result.isSome then
      .ok { sess with cachedActions := [], activeActor := none }
    else if s.turn > cfg.maxTurns || sess.decisions ≥ cfg.maxDecisions then
      .ok { sess with truncated := true, cachedActions := [], activeActor := none }
    else
      -- 1. Chance frames
      match resolveChance? s sess.rng with
      | some (kind, rng', synEvs) =>
        match sessionStep sess ⟨.chance, kind⟩ with
        | .error e => .error s!"Chance step failed: {repr e}"
        | .ok ((s', _), log) =>
          advanceLoop budget { sess with
            game := s'
            log
            rng := rng'
            blockedActions := []
            pendingEvents := sess.pendingEvents ++ synEvs
          }
      | none =>
        -- 2. Automatic setup / loadout
        match autoSetupAction? cfg sess.template.loadout0 sess.template.loadout1 s with
        | some a =>
          match sessionStep sess a with
          | .error e => .error s!"Auto setup step failed ({repr a.kind}): {repr e}"
          | .ok ((s', _), log) =>
            advanceLoop budget { sess with
              game := s', blockedActions := []
              log }
        | none =>
        -- 3. Player decision (compute `legalFrameActions` once)
        let frameActs := legalFrameActions s
        match frameActs.head?.map (fun a => a.actor) with
        | some (Actor.player actor) =>
          let acts := filterFrameActions cfg sess.blockedActions frameActs actor
          match acts with
          | [] =>
            .error s!"Zero legal actions for player {actor.n} at frame {repr s.pending.head?}"
          | [single] =>
            if cfg.autoSingleChoice then
              let synEvs := syntheticBottomEvents s single
              match sessionStep sess single true with
              | .error e => .error s!"Auto single-choice step failed: {repr e}"
              | .ok ((s', rawEvs), log) =>
                let sanEvs := rawEvs.filterMap (sanitizeEvent actor)
                let (rolledBack, newBlocked, newAnchor) := updateRollbackState sess s s' single
                if rolledBack && newAnchor.isNone && sess.pendingAnchor.isNone then
                  .ok { sess with truncated := true, cachedActions := [], activeActor := none }
                else
                  advanceLoop budget { sess with
                    game := s'
                    log
                    blockedActions := newBlocked
                    pendingAnchor := newAnchor
                    lastRolledBack := sess.lastRolledBack || rolledBack
                    pendingEvents := sess.pendingEvents ++ synEvs ++ sanEvs
                  }
            else
              .ok { sess with cachedActions := [single], activeActor := some actor }
          | many =>
            .ok { sess with cachedActions := many, activeActor := some actor }
        | _ =>
          .ok { sess with truncated := true, cachedActions := [], activeActor := none }

/-- Start a fresh episode from a cached `MatchupTemplate` and seed. -/
def resetSession (tmpl : MatchupTemplate) (seed : UInt64) : Except String GameSession :=
  let s0 : GameSession := {
    template := tmpl
    game := tmpl.initialState
    rng := RngStreams.fromSeed seed
  }
  advanceLoop 4096 s0

/-- Apply player action at `actionIdx` in `sess.cachedActions` and advance to next decision. -/
def stepSession (sess : GameSession) (actionIdx : Nat) : Except String GameSession := do
  if sess.game.result.isSome || sess.truncated then
    throw "Cannot step a finished or truncated session."
  let some actor := sess.activeActor
    | throw "No active actor in session."
  let some action := sess.cachedActions[actionIdx]?
    | throw s!"Action index {actionIdx} out of bounds (len={sess.cachedActions.length})."
  let s := sess.game
  let synEvs := syntheticBottomEvents s action
  match sessionStep sess action true with
  | .error e => throw s!"step failed for action {repr action.kind}: {repr e}"
  | .ok ((s', rawEvs), log) =>
    let sanEvs := rawEvs.filterMap (sanitizeEvent actor)
    let (rolledBack, newBlocked, newAnchor) := updateRollbackState sess s s' action
    let newRollbacks :=
      if s'.turn != sess.lastTurn then (if rolledBack then 1 else 0)
      else sess.rollbacksInTurn + (if rolledBack then 1 else 0)
    let truncatedNow := newRollbacks ≥ 32
    let nextSess : GameSession := { sess with
      game := s'
      log
      decisions := sess.decisions + 1
      truncated := truncatedNow
      blockedActions := newBlocked
      pendingAnchor := newAnchor
      rollbacksInTurn := newRollbacks
      lastRolledBack := rolledBack
      lastTurn := s'.turn
      pendingEvents := synEvs ++ sanEvs
      cachedActions := []
      activeActor := none
    }
    if truncatedNow then .ok nextSess
    else advanceLoop 4096 nextSess

/-- Create an I10-safe determinization of `sess` from `observer`'s perspective for MCTS / lookahead:
- Randomly permutes the opponent's hidden pool (`opp_hand ++ opp_deck`) while keeping exact zone sizes
- Randomly permutes the unknown upper portion of `observer`'s own deck (keeping the bottom
  `selfKeepBottom` known pitch-stack cards intact)
- Reseeds midgame RNG streams from `seed` so rollouts explore independent random outcomes
Does not modify `observer`'s hand, arsenal, or any public zone, so `cachedActions` remains valid. -/
def determinizeSession
    (sess : GameSession) (observer : PlayerId) (seed : UInt64) (selfKeepBottom : Nat := 0) :
    GameSession :=
  let s := sess.game
  let opp : PlayerId := ⟨1 - observer.n⟩
  let r0 : Rng := ⟨(seed ^^^ 0x9e3779b97f4a7c15) * 6364136223846793005 + 1442695040888963407⟩
  let oppHand := s.zone (.player opp .hand)
  let oppDeck := s.zone (.player opp .deck)
  let (oppShuf, r1) := r0.shuffle (oppHand ++ oppDeck)
  let s1 := (s.setZone (.player opp .hand) (oppShuf.take oppHand.length))
              |>.setZone (.player opp .deck) (oppShuf.drop oppHand.length)
  let selfDeck := s1.zone (.player observer .deck)
  let keepBot := min selfKeepBottom selfDeck.length
  let unkCount := selfDeck.length - keepBot
  let (selfTopShuf, r2) := r1.shuffle (selfDeck.take unkCount)
  let s2 := s1.setZone (.player observer .deck) (selfTopShuf ++ selfDeck.drop unkCount)
  { sess with
    game := s2
    rng := { sess.rng with midgame := r2 }
    pendingEvents := []
    lastRolledBack := false
  }

/-- Run `numGames` full random rollouts natively inside Lean for upper-bound throughput benchmarking. -/
def runRandomBenchmark (tmpl : MatchupTemplate) (numGames : Nat) (baseSeed : UInt64) :
    Except String (Nat × Nat × Nat × Nat × Nat) := do
  -- returns (completed, p0Wins, p1Wins, drawsOrTrunc, totalDecisions)
  let mut completed := 0
  let mut p0Wins := 0
  let mut p1Wins := 0
  let mut drawsOrTrunc := 0
  let mut totalDecisions := 0
  for g in List.range numGames do
    let seed := baseSeed + g.toUInt64
    let mut sess ← resetSession tmpl seed
    let mut policyRng : Rng := ⟨(seed ^^^ 0x517cc1b727220a95) * 6364136223846793005 + 1⟩
    for _ in List.range (tmpl.config.maxDecisions + 10) do
      if sess.game.result.isSome || sess.truncated then
        break
      let n := sess.cachedActions.length
      if n == 0 then
        throw "Unexpected 0 actions during random benchmark."
      let (idx, r') := policyRng.nextNat n
      policyRng := r'
      sess ← stepSession sess idx
    completed := completed + 1
    totalDecisions := totalDecisions + sess.decisions
    match sess.game.result with
    | some (.won winners) =>
      if winners.contains ⟨0⟩ then p0Wins := p0Wins + 1
      else if winners.contains ⟨1⟩ then p1Wins := p1Wins + 1
      else drawsOrTrunc := drawsOrTrunc + 1
    | _ => drawsOrTrunc := drawsOrTrunc + 1
  return (completed, p0Wins, p1Wins, drawsOrTrunc, totalDecisions)

end FabBridge
