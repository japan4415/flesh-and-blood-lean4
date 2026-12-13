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
def DuelLog.record (log : DuelLog) (before after : GameState) (events : List Event)
    (passed : Bool := false) : DuelLog := Id.run do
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
      (passed && (resolvableStack before).head? == some id)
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

/-- Sequence numbers distinguish identical consecutive triggers from repeated observations. -/
def DuelLog.encode (log : DuelLog) : List String :=
  log.rows.zipIdx (log.count - log.rows.length + 1) |>.map fun (row, i) => s!"l\t{i}\t{row}"

end FabDriver
