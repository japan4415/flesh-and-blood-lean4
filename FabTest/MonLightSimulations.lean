module

import FabTest.CruSimulationFixtures
import Fab.Rules.Advanced
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import Fab.Rules.Advanced
meta import FabCards.MON

/-! # Monarch Light cards that move cards into and out of Soul -/

namespace FabTest.MonLightSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.MON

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

private def stackSingleTrigger (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  let turnPlayer ← state.active
  runActions state [⟨.player turnPlayer, .pickTriggerStart trigger.controller⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩]

private def resolveHit (state : GameState) : Option GameState := do
  let stacked ← stackSingleTrigger state
  runActions stacked passBoth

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

-- MON066–MON068 capture Soul emptiness when played and use that choice at close.
private def delayedSoulScenario (attack : CardDef) (emptyAtPlay : Bool) : Option Bool := do
  let power ← attack.front.power
  let (holding, id) ← placeInHand (table [attack, material]) payer attack
  let (before, marker) ← placeCard holding payer (if emptyAtPlay then .hand else .soul) material
  let played ← runActions before [play payer id]
  let changed ← if emptyAtPlay then (putIntoSoul played payer marker).map Prod.fst
    else (banishOne played marker false).map Prod.fst
  let checked ← if emptyAtPlay then do
    let stacked ← stackSingleTrigger changed
    runActions stacked passBoth
    else some changed
  let defending ← runActions checked (passBoth ++ passBoth)
  let damaged ← finishDamage defending
  let resolved ← runActions damaged passBoth
  let closing ← runActions resolved passBoth
  let closed ← if emptyAtPlay then stackSingleTrigger closing else some closing
  return played.pendingTriggers.isEmpty == !emptyAtPlay && (defending.poolOf payer).resources == 3 &&
    damaged.lifeOf opponent == 20 - power && !inZone resolved payer .soul attack &&
    (soulCount changed payer == 0) == !emptyAtPlay &&
    inZone closed payer .soul attack == emptyAtPlay && inZone closed payer .graveyard attack == !emptyAtPlay &&
    closed.combat.isNone

#guard delayedSoulScenario MON_066_R true == some true
#guard delayedSoulScenario MON_067_Y false == some true
#guard delayedSoulScenario MON_068_B true == some true

-- MON063 pays in the reaction window, defends for six, and moves only at close.
private def soulShieldScenario : Option Bool := do
  let shield := MON_063_Y
  let attack := lightAttack 7 0
  let (holding, id) ← placeInHand (table [attack, shield]) payer attack
  let (ready, defense) ← placeInHand holding opponent shield
  let defending ← startAttack ready id
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ [⟨.player payer, .pass⟩])
  let paid ← runActions reacting [play opponent defense]
  let joined ← runActions paid passBoth.reverse
  let link ← joined.combat.bind CombatChain.activeLink?
  let damage ← runActions joined passBoth
  let resolved ← runActions damage passBoth
  let closing ← runActions resolved passBoth
  let closed ← stackSingleTrigger closing
  return !(legalActions defending).contains (⟨.player opponent, .defendCard defense⟩ : Action) &&
    (paid.poolOf opponent).resources == 0 && linkTotalDefense joined link == 6 &&
    damage.lifeOf opponent == 19 && !inZone resolved opponent .soul shield &&
    resolved.cardsEnteredSoulThisTurn.isEmpty && closed.cardsEnteredSoulThisTurn == [opponent] &&
    inZone closed opponent .soul shield && !inZone closed opponent .graveyard shield && closed.combat.isNone

#guard soulShieldScenario == some true

-- MON062 requires three Soul cards before the attack can be played.
private def cataclysmScenario (count : Nat) : Option Bool := do
  let attack := MON_062_Y
  let (holding, source) ← placeInHand (table [material, attack]) payer attack
  let ownSoul ← (List.range count).foldlM (fun state _ =>
    (placeCard state payer .soul material).map Prod.fst) holding
  let (ready, otherSoul) ← placeCard ownSoul opponent .soul material
  let playAction := play payer source
  if count < 3 then
    return !(legalActions ready).contains playAction && (runActions ready [playAction]).isNone
  else do
    let choosing ← runActions ready [playAction]
    let soul := choosing.zone (.player payer .soul)
    let selected := soul.reverse.take 3
    let pick := fun card => (⟨.player payer, .pickShuffleCard card⟩ : Action)
    let two ← runActions choosing ((selected.take 2).map (pick ∘ some))
    let third ← selected.getLast?
    let chosen ← runActions two [pick (some third)]
    let paid ← runActions chosen [pick none]
    let defending ← runActions paid (passBoth ++ passBoth)
    let damaged ← finishDamage defending
    let finished ← runActions damaged passBoth
    let unselected := soul.filter (!selected.contains ·)
    return !(legalActions choosing).contains (pick (some otherSoul)) && !(legalActions two).contains (pick none) &&
      (legalActions chosen).contains (pick none) &&
      unselected.all (fun id => !(legalActions chosen).contains (pick (some id))) &&
      (paid.zone (.player payer .soul)) == unselected &&
      (paid.zone (.player opponent .soul)) == [otherSoul] && (paid.zone (.player payer .banished)).length == 3 &&
      (paid.poolOf payer).actionPoints == 0 && (paid.poolOf payer).resources == 6 &&
      damaged.lifeOf opponent == 13 && (finished.poolOf payer).actionPoints == 1

#guard cataclysmScenario 2 == some true
#guard cataclysmScenario 3 == some true
#guard cataclysmScenario 4 == some true

-- MON064 moves the current hand and the resolving action. A card entering the
-- hand after play is included, while a card already in arsenal stays there.
private def soulFoodScenario (drawInResponse : Bool) : Option Bool := do
  let meal := MON_064_Y
  let (holding, id) ← placeInHand (table [meal, material]) payer meal
  let (withHand, _) ← placeInHand holding payer material
  let (withArsenal, arsenal) ← placeCard withHand payer .arsenal material
  let (ready, _) ← placeCard withArsenal payer .deck material
  let paid ← runActions ready [play payer id]
  let responded ← if drawInResponse then
    let draw := Frame.draw payer 1
    ((advance 64 { paid with pending := draw :: paid.pending } []).toOption).map Prod.fst
    else some paid
  let resolved ← runActions responded passBoth
  let count := if drawInResponse then 3 else 2
  let soul := resolved.zone (.player payer .soul)
  return soul.length == count && resolved.cardsEnteredSoulThisTurn == [payer] &&
    soul.all (fun card => (resolved.obj? card).any (·.faceDown == false)) &&
    inZone resolved payer .soul meal && !inZone resolved payer .graveyard meal &&
    (resolved.zone (.player payer .hand)).isEmpty && resolved.zone (.player payer .arsenal) == [arsenal] &&
    (resolved.poolOf payer).actionPoints == 0 && resolved.chargedThisTurn.isEmpty

#guard soulFoodScenario true == some true
#guard soulFoodScenario false == some true

-- MON065 reads the current-turn movement history at resolution. Removing the
-- entered card before the instant resolves does not erase the event.
private def divinityScenario (recipient : PlayerId) (duringTurn : Bool) : Option Bool := do
  let spell := MON_065_Y
  let (held, source) ← placeInHand (table [spell, material]) payer spell
  let (withOldSoul, _) ← placeCard held payer .soul material
  let (staged, offered) ← placeInHand withOldSoul recipient material
  let ready ← (List.range 4).foldlM (fun state _ => (placeCard state payer .deck material).map Prod.fst) staged
  let beforeMove ← if duringTurn then runActions ready [play payer source] else some ready
  let (moved, soulId, _) ← putIntoSoul beforeMove recipient offered
  let (banished, _, _) ← banishOne moved soulId false
  let pending ← if duringTurn then some banished else do
    let (ended, _) ← microStep { banished with pending := [.endTurnCleanup payer] }
    let next := ended.setPool payer { resources := 6, actionPoints := 1 }
    runActions { next with turn := next.turn + 1, pending := [.priority payer 0] } [play payer source]
  let resolved ← runActions pending passBoth
  let expected := if recipient == payer && duringTurn then 3 else 2
  return (resolved.zone (.player payer .hand)).length == expected &&
    (resolved.zone (.player payer .deck)).length == 4 - expected && soulCount resolved payer == 1 &&
    (resolved.poolOf payer).resources == 2 && (resolved.poolOf payer).actionPoints == 1 &&
    resolved.chargedThisTurn.isEmpty

#guard divinityScenario payer true == some true
#guard divinityScenario payer false == some true
#guard divinityScenario opponent true == some true

private def rayScenario (shadow higherLife weapon duringCombat : Bool) : Option Bool := do
  let ray := MON_087_Y
  let rival : CardDef :=
    { id := ⟨"ray-of-hope-defender"⟩
      front := { name := "Test Ray of Hope defender", types := [.hero], intellect := some 4, life := some 20
                 supertypes := if shadow then [.talent .shadow] else [.talent .light] } }
  let attack := lightAttack 3 0
  let blade := MON_155
  let (withHero, _) ← placeCard (table [ray, rival, attack, blade]) opponent .hero rival
  let (withAttack, attackId) ← placeCard withHero payer (if weapon then .weapon else .hand)
    (if weapon then blade else attack)
  let (ready, rayId) ← placeInHand (withAttack.setLife opponent (if higherLife then 21 else 20)) payer ray
  let start (s : GameState) := runActions s
    (⟨.player payer, if weapon then .attackWeapon attackId else .playCard attackId⟩ :: (passBoth ++ passBoth))
  let resolved ← if duringCombat then do
      let defending ← start ready
      runActions defending ([⟨.player opponent, .defendDone⟩, play payer rayId] ++ passBoth)
    else do
      let prepared ← runActions ready (play payer rayId :: passBoth)
      start prepared
  let link ← resolved.combat.bind CombatChain.activeLink?
  let basePower := if weapon then 1 else 3
  let containsRay (zone : ZoneKind) := (resolved.zone (.player payer zone)).any fun id =>
    (resolved.cardDefOf? id).any (·.id == ray.id)
  return containsRay .soul == (shadow && higherLife) &&
    containsRay .graveyard == !(shadow && higherLife) &&
    linkAttackPower resolved link == basePower + (if shadow then 1 else 0) &&
    linkAttackPower (resolved.expireEffects .thisTurn) link == basePower

#guard [true, false].all fun shadow => [true, false].all fun lead =>
  [true, false].all fun weapon => [true, false].all fun during =>
    rayScenario shadow lead weapon during == some true

end FabTest.MonLightSimulations
