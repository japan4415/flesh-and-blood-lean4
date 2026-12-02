module

import FabCards.OUT
import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynastyWeaponsAndTarpit

open Fab FabCards FabTest.CruSimulationFixtures

private def ordinary := WTR.WTR_203_R
private def aegis := DYN.DYN_246
private def rok := DYN.DYN_005
private def jubeel := DYN.DYN_067
private def axe := DYN.DYN_068
private def yoroi := DYN.DYN_045
private def tarpit := OUT.OUT_108_Y

private def incoming (power : Nat) : CardDef :=
  { id := ⟨"fixture-tarpit-attack-" ++ toString power⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack], cost := some { actionPoints := 1 }
      power := some power, keywords := [.goAgain]
      abilities := [.triggered .onHitHero false none none { body := .prim (.gainResource .controller (.const 1)) }] } }

private def guardedHead : CardDef :=
  { id := ⟨"fixture-tarpit-damage-observer"⟩
    front := {
      name := "Fixture damage observer", types := [.equipment], subtypes := [.head]
      abilities := [.triggered .onControllerDamaged false none none
        { body := .prim (.gainResource .controller (.const 2)) }] } }

private def fixture (cards : List CardDef := []) (active : PlayerId := payer) : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨[ordinary, aegis, rok, jubeel, axe, yoroi, tarpit, incoming 3, incoming 8, guardedHead] ++ cards⟩
    active := some active, turnOrder := [payer, opponent], phase := .actionPhase, turn := 7
    pending := [.priority active 0] }
  let assets : AssetPool := { resources := 20, actionPoints := 9 }
  (((s.setLife payer 40).setLife opponent 40).setPool payer assets).setPool opponent assets

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def rockAttack : Option Bool := do
  let (s, id) ← placeCard (fixture []) payer .weapon rok
  let (nonempty, _) ← placeInHand s payer ordinary
  let attack := act (.attackWeapon id)
  let shield : ReplacementEffect := {
    id := 0, source := ⟨0⟩, controller := opponent, stage := .prevention, action := .shieldPrevent 7 (some .physical) }
  let s := { s with activeReplacements := [shield] }
  let opened ← runActions s (attack :: passBoth ++ passBoth)
  let link ← opened.combat.bind CombatChain.activeLink?
  let damage ← runActions opened (other .defendDone :: passBoth ++ passBoth)
  return !(legalActions nonempty).contains attack &&
    (legalActions s).contains attack && !linkDamagePreventable opened link &&
    (damage.poolOf payer).resources == 17 && damage.lifeOf opponent == 33 &&
    damage.activeReplacements.contains shield

#guard rok.front.wfBool && rockAttack == some true

private def swordHit (alreadyHasAegis : Bool) : Option Bool := do
  let (s, sword) ← placeCard (fixture []) payer .weapon jubeel
  let armed ← if alreadyHasAegis then (placeCard s payer .permanent aegis).map Prod.fst else some s
  let attacking ← runActions armed (act (.attackWeapon sword) :: passBoth ++ passBoth)
  let hit ← runActions attacking (other .defendDone :: passBoth ++ passBoth)
  let done ← if alreadyHasAegis then some hit else resolveSingleTrigger hit
  let tokens := (done.zone (.player payer .permanent)).countP fun id =>
    (done.cardDefOf? id).any (·.id == aegis.id)
  return hit.pendingTriggers.length == (if alreadyHasAegis then 0 else 1) &&
    tokens == 1 && done.lifeOf opponent == 37

#guard jubeel.front.wfBool && [false, true].all fun present => swordHit present == some true

private def overpower (added : Int) : Option Bool := do
  let (s, weapon) ← placeCard (fixture []) payer .weapon axe
  let modifier : ContinuousEffect := {
    id := 0, source := weapon, controller := payer, target := .nextAttack .any
    op := .addPower added, duration := .thisTurn, timestamp := ⟨0⟩ }
  let announced ← runActions { s with activeEffects := [modifier] } (act (.attackWeapon weapon) :: passBoth)
  let resolved ← resolveSingleTrigger announced
  let link ← resolved.combat.bind CombatChain.activeLink?
  return linkHasKeyword resolved link .overpower == decide (added > 3) &&
    Int.ofNat (linkAttackPower resolved link) == 3 + added

#guard axe.front.wfBool && [0, 3, 4, 5].all fun bonus => overpower bonus == some true

private def startOrdinary (s : GameState) : Option GameState := do
  let (s, id) ← placeInHand s payer ordinary
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def chainDefense (priorLinks : Nat) : Option Bool := do
  let (s, chest) ← placeCard (fixture []) opponent .chest yoroi
  let chain ← (List.range priorLinks).foldlM (fun current _ => do
    let attacking ← startOrdinary current
    runActions attacking (other .defendDone :: passBoth ++ passBoth ++ passBoth)) s
  let attacking ← startOrdinary chain
  let defended ← runActions attacking [other (.defendCard chest), other .defendDone]
  let link ← defended.combat.bind CombatChain.activeLink?
  let armor ← link.defending.head?
  return link.linkId.n == priorLinks + 1 &&
    cardDefenseOnLink defended link armor == (if priorLinks ≥ 3 then 5 else 1)

#guard yoroi.front.wfBool && [0, 2, 3, 4].all fun prior => chainDefense prior == some true

private def settleTriggers : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s => do
    let choice := (legalActions s).find? fun action =>
      match action.kind with
      | .pickTriggerStart _ | .pickTrigger .. => true
      | .pass => !(s.zone .stack).isEmpty
      | _ => false
    match choice with
    | none => some s
    | some action => settleTriggers fuel (← runActions s [action])

private def startIncoming (s : GameState) (power : Nat) : Option GameState := do
  let (s, id) ← placeInHand s opponent (incoming power)
  runActions s (other (.playCard id) :: passBoth.reverse ++ passBoth.reverse)

private def waitingSuppression (s : GameState) : Bool :=
  s.delayedTriggers.any fun t => t.watch == .suppressNextAttackActionHitThisTurn s.turn

private def suppress (stopFirst : Bool) : Option Bool := do
  let (s, _) ← placeCard (fixture [] opponent) payer .head guardedHead
  let (s, defense) ← placeInHand s payer tarpit
  let first ← startIncoming s (if stopFirst then 3 else 8)
  let reactions ← runActions first (act .defendDone :: passBoth.reverse ++ [other .pass])
  let declared ← runActions reactions (act (.playCard defense) :: passBoth)
  let prepared ← resolveSingleTrigger declared
  let damaged ← runActions prepared passBoth.reverse
  let between ← runActions damaged passBoth.reverse
  let second ← startIncoming between 8
  let hit ← runActions second (act .defendDone :: passBoth.reverse ++ passBoth.reverse)
  let done ← settleTriggers 20 hit
  return waitingSuppression prepared && waitingSuppression damaged == stopFirst &&
    damaged.pendingTriggers.isEmpty && !waitingSuppression done &&
    hit.pendingTriggers.length == (if stopFirst then 0 else 2) &&
    (done.poolOf opponent).resources == (if stopFirst then 20 else 21) &&
    (done.poolOf payer).resources == (if stopFirst then 20 else 22)

#guard tarpit.front.wfBool && [false, true].all fun stopFirst => suppress stopFirst == some true

end FabTest.DynastyWeaponsAndTarpit
