module

public import Fab

/-! Bounded spectator-safe history for interactive duels. Never serialize raw events. -/

@[expose] public section

namespace FabDriver
open Fab

/-- Shared by both seats. Each row contains only a turn, actor, public fact and optional face. -/
structure DuelLog where
  /-- Monotone cursor, including entries that have scrolled out of the window. -/
  count : Nat := 0
  /-- Oldest first, for reconnecting clients as well as live play. -/
  rows : List String := []

/-- Do not follow a layer's source into hand, deck, face-down equipment or a private search. -/
def publicLogCard (s : GameState) (id : ObjId) : Option CardId := do
  let obj ← s.obj? id
  guard (s.hasPublicFace id)
  match obj.kind with
  | .layer source .. | .attackProxy source _ =>
    guard (s.hasPublicFace source)
    (← s.obj? source).kind.cardId?
  | kind => kind.cardId?

/-- Record one accepted transition, including chance steps. Stack additions are
listed in placement order. Drawn card identities never enter the history. -/
def DuelLog.record (log : DuelLog) (before after : GameState) (events : List Event) : DuelLog := Id.run do
  if after.phase == .setup then return log
  let row (p : PlayerId) (kind : String) (card : Option CardId) (amount : Nat := 0) :=
    String.intercalate "\t" [toString before.turn, toString p.n, kind, (card.map (·.val)).getD "-", toString amount]
  let canceled := match before.playRollback with
    | some snapshot =>
      if after.playRollback.isNone && after.nextId == snapshot.nextId &&
          after.pending == snapshot.pending && after.zones == snapshot.zones then
        match snapshot.pending with
        | .priority p _ :: _ => [row p "cancel" none]
        | _ => []
      else []
    | none => []
  let old := before.zone .stack
  let stack := after.zone .stack
  let resolved := old.filterMap fun id => do
    guard (!stack.contains id)
    let obj ← before.obj? id
    let resolving := before.pending.contains (.finishResolve id) ||
      before.pending.head? == some (.combatStep .attack id)
    guard resolving
    return row obj.controller "resolve" (publicLogCard before id)
  let facts := events.filterMap fun
    | .destroyed id => do
      let card ← publicLogCard before id
      let face ← before.objectFace? id
      guard (face.hasType .equipment || face.hasType .weapon)
      let obj ← before.obj? id
      return row obj.controller "gearDestroyed" (some card)
    | .drawn p _ => some (row p "draw" none 1)
    | .pitched p id energy _ => some (row p "pitch" (publicLogCard after id) energy)
    | .damageDealt p _ amount => some (row p "damage" none amount)
    | .lifeGained p amount => some (row p "gain" none amount)
    | .lifeLost p amount => some (row p "loss" none amount)
    | .tokenCreated _ p token => some (row p "token" (some token))
    | _ => none
  let added := stack.reverse.filterMap fun id => do
    guard (!old.contains id)
    let obj ← after.obj? id
    let kind := match obj.kind with
      | .layer _ _ _ true => "trigger"
      | .layer .. | .attackProxy .. => "activate"
      | _ => "play"
    return row obj.controller kind (publicLogCard after id)
  let chain := before.zone .combatChain
  let combat := (after.combat.bind CombatChain.activeLink?).toList.flatMap fun link =>
    let attacks := link.attack.toList.filterMap fun id =>
      if chain.contains id then none else some (row link.attacker "attack" (publicLogCard after id))
    let blocks := link.defending.filterMap fun id =>
      if chain.contains id then none else some (row link.defender "defend" (publicLogCard after id))
    attacks ++ blocks
  let fresh := if canceled.isEmpty then resolved ++ facts ++ combat ++ added else canceled
  if fresh.isEmpty then return log
  let rows := log.rows ++ fresh
  return { count := log.count + fresh.length, rows := rows.drop (rows.length - 48) }

/-- A logged step returns the unmodified game result and the updated public history. -/
abbrev LoggedResult := Except RuleError ((GameState × List Event) × DuelLog)

/-- Observe each automatic frame before the next one can remove a newly stacked trigger.
The projection theorem below keeps this loop in sync with the engine's fuel and error behavior. -/
def DuelLog.advance : Nat → GameState → List Event → DuelLog → LoggedResult
  | 0, s, es, log => (Fab.advance 0 s es).map (·, log)
  | n + 1, s, es, log =>
    match arsenalOverflowChoice? s with
    | some choice => .ok (({ s with pending := arsenalOverflowFrame choice :: s.pending }, es), log)
    | none =>
      match s.pending with
      | f :: _ =>
        if f.isWork then
          match microStep s with
          | some (s', es') =>
            let (settled, returned) := settleTemporaryBanishments s'
            let events := es' ++ returned
            let next := recordCombatStatGain s settled events
            DuelLog.advance n next (es ++ events) (log.record s next events)
          | none => .error (.internal "microStep")
        else .ok ((s, es), log)
      | [] => .ok ((s, es), log)

/-- Observing the work frames does not change the engine result, even on fuel exhaustion. -/
theorem DuelLog.advance_eq (fuel : Nat) (s : GameState) (es : List Event) (log : DuelLog) :
    (DuelLog.advance fuel s es log).map Prod.fst = Fab.advance fuel s es := by
  induction fuel generalizing s es log with
  | zero =>
    rw [DuelLog.advance]
    cases Fab.advance 0 s es <;> rfl
  | succ n ih =>
    rw [DuelLog.advance, Fab.advance]
    cases arsenalOverflowChoice? s with
    | some => rfl
    | none =>
      cases s.pending with
      | nil => rfl
      | cons f fs =>
        cases h : f.isWork
        · simp only [h]; rfl
        · simp only [h, ↓reduceIte]
          cases microStep s with
          | none => rfl
          | some result =>
            cases result
            exact ih _ _ _

/-- Execute a checked interactive action, keeping transient stack changes in the public log. -/
def DuelLog.step (log : DuelLog) (fuel : Nat) (s : GameState) (a : Action) : LoggedResult :=
  -- Opening draws happen during setup. Publish them together only once setup ends.
  if s.phase == .setup then
    (Fab.step fuel s a).map fun result => (result, log.record s result.1 result.2)
  else if Legal s a then
    match applyAction s a with
    | some (s1, es) =>
      let (settled, returned) := settleTemporaryBanishments s1
      let events := es ++ returned
      let next := recordCombatStatGain s settled events
      DuelLog.advance fuel next events (log.record s next events)
    | none => .error (.internal "applyAction")
  else .error .illegal

/-- The log observer preserves every accepted action, event, and rejection. -/
theorem DuelLog.step_eq (log : DuelLog) (fuel : Nat) (s : GameState) (a : Action) :
    (log.step fuel s a).map Prod.fst = Fab.step fuel s a := by
  rw [DuelLog.step]
  split
  · cases Fab.step fuel s a <;> rfl
  rw [Fab.step]
  split
  · cases applyAction s a with
    | none => rfl
    | some result =>
      cases result
      exact DuelLog.advance_eq _ _ _ _
  · rfl

/-- Sequence numbers distinguish identical consecutive triggers from repeated observations. -/
def DuelLog.encode (log : DuelLog) : List String :=
  log.rows.zipIdx (log.count - log.rows.length + 1) |>.map fun (row, i) => s!"l\t{i}\t{row}"

end FabDriver
