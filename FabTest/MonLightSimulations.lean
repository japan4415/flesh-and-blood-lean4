module

import FabTest.CruSimulationFixtures
import Fab.Rules.Advanced
meta import FabTest.CruSimulationFixtures
meta import Fab.Rules.Advanced

/-! # Monarch Light cards that move cards into and out of Soul -/

namespace FabTest.MonLightSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let funded := ((start.setLife payer 20).setLife opponent 20).setPool payer { resources := 6, actionPoints := 1 }
  funded.setPool opponent { resources := 2 }

private def lightAttack (power : Int) (cost : Nat) : CardDef :=
  { id := ⟨"simulation-light-soul-attack"⟩
    front := { name := "Test light attack", types := [.action], subtypes := [.attack]
               supertypes := [.talent .light], power := some power, defense := some 3
               cost := some { actionPoints := 1, resources := cost } } }

private def material : CardDef :=
  { id := ⟨"simulation-soul-material"⟩
    front := { name := "Test soul material", types := [.resource], supertypes := [.generic] } }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩

private def startAttack (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (play payer id :: (passBoth ++ passBoth))

private def finishDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveHit (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def inZone (state : GameState) (player : PlayerId) (zone : ZoneKind) (card : CardDef) : Bool :=
  (state.zone (.player player zone)).any fun id => (state.cardDefOf? id).any (·.id == card.id)

private def soulOnHit : Effect := .prim (.moveCard .self_ .soul .top false)

-- MON072–MON074 and MON078–MON080 move a hitting attack to Soul without
-- losing the link's last known information. Full prevention leaves it in combat.
private def soulHitScenario (power : Int) (cost : Nat) (hit : Bool) : Option Bool := do
  let base := lightAttack power cost
  let attack := { base with front := { base.front with abilities :=
    [.triggered .onHit false none none { body := soulOnHit }] } }
  let (ready, id) ← placeInHand (table [attack]) payer attack
  let defending ← startAttack ready id
  let link ← defending.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let shielded := if hit then defending else
    (execPrim defending opponent source [] (.preventDamageOnce .controller (.const power))).1
  let damaged ← finishDamage shielded
  let resolved ← if hit then resolveHit damaged else some damaged
  let after ← resolved.combat.bind CombatChain.activeLink?
  let ended ← runActions resolved (passBoth ++ passBoth)
  return (defending.poolOf payer).resources == 6 - cost &&
    damaged.lifeOf opponent == (if hit then 20 - power else 20) &&
    after.hit == hit && after.attackLki.name == attack.front.name &&
    inZone resolved payer .soul attack == hit && (resolved.zone .combatChain).contains source == !hit &&
    inZone ended payer .graveyard attack == !hit && ended.combat.isNone && !ended.chargedThisTurn.contains payer

#guard soulHitScenario 4 0 true == some true
#guard soulHitScenario 3 0 true == some true
#guard soulHitScenario 2 0 false == some true
#guard soulHitScenario 5 1 true == some true
#guard soulHitScenario 4 1 false == some true
#guard soulHitScenario 3 1 true == some true

-- MON081–MON083 bind the power bonus and hit trigger to the next attack
-- action that is actually paid. A later attack does not inherit the reward.
private def seekScenario (bonus : Int) (hit : Bool) : Option Bool := do
  let setupEffect := Effect.seqL
    [.grant (.nextAttack .attackAction) (.addPower (.const bonus)) .thisTurn,
     .grant (.nextAttack .attackAction) (.grantTrigger .onHit none soulOnHit) .thisTurn]
  let setup : CardDef :=
    { id := ⟨"simulation-next-attack-soul-setup"⟩
      front := { name := "Test soul setup", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1, resources := 1 }, playEffect := some { body := setupEffect } } }
  let normal := lightAttack 2 1
  let attack := { normal with front := { normal.front with keywords := [.goAgain] } }
  let (holding, setupId) ← placeInHand (table [setup, attack]) payer setup
  let (withFirst, first) ← placeInHand holding payer attack
  let (ready, second) ← placeInHand withFirst payer attack
  let pending ← runActions ready (play payer setupId :: passBoth)
  let active ← startAttack pending first
  let link ← active.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let shielded := if hit then active else
    (execPrim active opponent source [] (.preventDamageOnce .controller (.const (2 + bonus)))).1
  let damaged ← finishDamage shielded
  let rewarded ← if hit then resolveHit damaged else some damaged
  let completed ← runActions rewarded passBoth
  let next ← startAttack completed second
  let nextLink ← next.combat.bind CombatChain.activeLink?
  let nextDamage ← finishDamage next
  return (pending.poolOf payer).actionPoints == 1 && pending.activeEffects.length == 2 &&
    active.activeEffects.isEmpty && linkAttackPower active link == (2 + bonus).toNat &&
    inZone rewarded payer .soul attack == hit && linkAttackPower next nextLink == 2 &&
    nextDamage.pendingTriggers.isEmpty &&
    nextDamage.lifeOf opponent == (if hit then 16 - bonus else 18)

#guard seekScenario 3 true == some true
#guard seekScenario 2 false == some true
#guard seekScenario 1 true == some true

-- The existing close operation produces an authoritative move with the new
-- identity in graveyard. Stage the specific Soul instruction from that move.
private def settleIntoSoulOnClose (state : GameState) (p : PlayerId) (source : ObjId)
    (shouldMove : Bool) : Option GameState := do
  let waiting ← runActions state [⟨.player payer, .pass⟩]
  let (closed, events) ← (step 64 waiting ⟨.player opponent, .pass⟩).toOption
  if !shouldMove then return closed
  else do
    let moved ← events.findSome? fun
      | .moved old new .combatChain (.player owner .graveyard) =>
        if old == source && owner == p then some new else none
      | _ => none
    (putIntoSoul closed p moved).map Prod.fst

-- MON066–MON068 capture Soul emptiness when played and use that choice at close.
private def delayedSoulScenario (power : Int) (emptyAtPlay : Bool) : Option Bool := do
  let attack := lightAttack power 3
  let (holding, id) ← placeInHand (table [attack, material]) payer attack
  let (before, marker) ← placeCard holding payer (if emptyAtPlay then .hand else .soul) material
  let scheduled := soulCount before payer == 0
  let defending ← startAttack before id
  let live ← (defending.combat.bind CombatChain.activeLink?).bind (·.attack)
  let damaged ← finishDamage defending
  let resolved ← runActions damaged passBoth
  let changed ← if emptyAtPlay then (putIntoSoul resolved payer marker).map Prod.fst
    else (banishOne resolved marker false).map Prod.fst
  let closed ← settleIntoSoulOnClose changed payer live scheduled
  return scheduled == emptyAtPlay && (defending.poolOf payer).resources == 3 &&
    damaged.lifeOf opponent == 20 - power && !inZone resolved payer .soul attack &&
    (soulCount changed payer == 0) == !emptyAtPlay &&
    inZone closed payer .soul attack == emptyAtPlay && inZone closed payer .graveyard attack == !emptyAtPlay &&
    closed.combat.isNone

#guard delayedSoulScenario 6 true == some true
#guard delayedSoulScenario 5 false == some true
#guard delayedSoulScenario 4 true == some true

-- MON063 pays in the reaction window, defends for six, and moves only at close.
private def soulShieldScenario : Option Bool := do
  let shield : CardDef :=
    { id := ⟨"simulation-soul-defense-reaction"⟩
      front := { name := "Test soul defense reaction", types := [.defenseReaction],
                 defense := some 6, cost := some { resources := 2 } } }
  let attack := lightAttack 7 0
  let (holding, id) ← placeInHand (table [attack, shield]) payer attack
  let (ready, defense) ← placeInHand holding opponent shield
  let defending ← startAttack ready id
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ [⟨.player payer, .pass⟩])
  let paid ← runActions reacting [play opponent defense]
  let joined ← runActions paid passBoth.reverse
  let link ← joined.combat.bind CombatChain.activeLink?
  let [liveDefense] ← some link.defending | none
  let damage ← runActions joined passBoth
  let resolved ← runActions damage passBoth
  let closed ← settleIntoSoulOnClose resolved opponent liveDefense true
  return !(legalActions defending).contains (⟨.player opponent, .defendCard defense⟩ : Action) &&
    (paid.poolOf opponent).resources == 0 && linkTotalDefense joined link == 6 &&
    damage.lifeOf opponent == 19 && !inZone resolved opponent .soul shield &&
    inZone closed opponent .soul shield && !inZone closed opponent .graveyard shield && closed.combat.isNone

#guard soulShieldScenario == some true

private def announceCataclysm (state : GameState) (id : ObjId) : Option GameState := do
  if soulCount state payer < 3 then none else do
    let (announced, _) ← applyFrame state (play payer id)
    let paid := (execPrim announced payer id [] (.banishFromSoul .controller 3)).1
    ((advance 64 paid []).toOption).map Prod.fst

-- MON062 requires three Soul cards before the attack can be played.
private def cataclysmScenario (count : Nat) : Option Bool := do
  let base := lightAttack 7 0
  let attack := { base with front := { base.front with keywords := [.goAgain] } }
  let (holding, source) ← placeInHand (table [material, attack]) payer attack
  let ready ← (List.range count).foldlM (fun state _ =>
    (placeCard state payer .soul material).map Prod.fst) holding
  if count < 3 then return (announceCataclysm ready source).isNone
  else do
    let paid ← announceCataclysm ready source
    let defending ← runActions paid (passBoth ++ passBoth)
    let damaged ← finishDamage defending
    let finished ← runActions damaged passBoth
    return soulCount paid payer == count - 3 && (paid.zone (.player payer .banished)).length == 3 &&
      (paid.poolOf payer).actionPoints == 0 && (paid.poolOf payer).resources == 6 &&
      damaged.lifeOf opponent == 13 && (finished.poolOf payer).actionPoints == 1

#guard cataclysmScenario 2 == some true
#guard cataclysmScenario 3 == some true
#guard cataclysmScenario 4 == some true

private def setLayerEffect (state : GameState) (id : ObjId) (effect : Effect) : GameState :=
  let info := state.layerMeta.getD id.n { controller := payer }
  { state with layerMeta := state.layerMeta.insert id.n { info with triggerEffect := some effect } }

-- MON064 moves the current hand and the resolving action. A card entering the
-- hand after play is included, while a card already in arsenal stays there.
private def soulFoodScenario (drawInResponse : Bool) : Option Bool := do
  let meal : CardDef :=
    { id := ⟨"simulation-soul-entry-action"⟩
      front := { name := "Test Soul-entry action", types := [.action], cost := some { actionPoints := 1 } } }
  let (holding, id) ← placeInHand (table [meal, material]) payer meal
  let (withHand, _) ← placeInHand holding payer material
  let (withArsenal, arsenal) ← placeCard withHand payer .arsenal material
  let (ready, _) ← placeCard withArsenal payer .deck material
  let paid ← runActions ready [play payer id]
  let responded ← if drawInResponse then
    let draw := Frame.draw payer 1
    ((advance 64 { paid with pending := draw :: paid.pending } []).toOption).map Prod.fst
    else some paid
  let [layer] ← some (responded.zone .stack) | none
  let cards := (responded.zone (.player payer .hand)) ++ [layer]
  let send := Effect.seqL (cards.map fun card => .prim (.moveCard (.declared card) .soul .bottom false))
  let resolved ← runActions (setLayerEffect responded layer send) passBoth
  let soul := resolved.zone (.player payer .soul)
  return cards.length == (if drawInResponse then 3 else 2) && soul.length == cards.length &&
    soul.all (fun card => (resolved.obj? card).any (·.faceDown == false)) &&
    inZone resolved payer .soul meal && !inZone resolved payer .graveyard meal &&
    (resolved.zone (.player payer .hand)).isEmpty && resolved.zone (.player payer .arsenal) == [arsenal] &&
    (resolved.poolOf payer).actionPoints == 0 && resolved.chargedThisTurn.isEmpty

#guard soulFoodScenario true == some true
#guard soulFoodScenario false == some true

private def soulEntryThisTurn (state : GameState) (moves : List (Nat × Event)) : Bool :=
  moves.any fun (turn, event) => turn == state.turn && match event with
    | .moved _ _ _ (.player recipient .soul) => recipient == payer
    | _ => false

-- MON065 reads the current-turn movement history at resolution. Removing the
-- entered card before the instant resolves does not erase the event.
private def divinityScenario (recipient : PlayerId) (duringTurn : Bool) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"simulation-soul-history-draw"⟩
      front := { name := "Test draw instant", types := [.instant], cost := some { resources := 4 } } }
  let (held, source) ← placeInHand (table [spell, material]) payer spell
  let (withOldSoul, _) ← placeCard held payer .soul material
  let (staged, offered) ← placeInHand withOldSoul recipient material
  let ready ← (List.range 4).foldlM (fun state _ => (placeCard state payer .deck material).map Prod.fst) staged
  let beforeMove ← if duringTurn then runActions ready [play payer source] else some ready
  let (moved, soulId, events) ← putIntoSoul beforeMove recipient offered
  let (banished, _, _) ← banishOne moved soulId false
  let history := events.map fun event => (beforeMove.turn, event)
  let pending ← if duringTurn then some banished else
    runActions { banished with turn := banished.turn + 1 } [play payer source]
  let draw := if soulEntryThisTurn pending history then 3 else 2
  let [layer] ← some (pending.zone .stack) | none
  let resolved ← runActions (setLayerEffect pending layer (.prim (.draw .controller (.const draw)))) passBoth
  let expected := if recipient == payer && duringTurn then 3 else 2
  return (resolved.zone (.player payer .hand)).length == expected &&
    (resolved.zone (.player payer .deck)).length == 4 - expected && soulCount resolved payer == 1 &&
    (resolved.poolOf payer).resources == 2 && (resolved.poolOf payer).actionPoints == 1 &&
    resolved.chargedThisTurn.isEmpty

#guard divinityScenario payer true == some true
#guard divinityScenario payer false == some true
#guard divinityScenario opponent true == some true

end FabTest.MonLightSimulations
