module

import FabCards.ROS
import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaStaves

open Fab FabCards FabTest.CruSimulationFixtures

private def verdant := ROS.ROS_015
private def volzar := ROS.ROS_021
private def embodiment := ELE.ELE_109

private def earth : CardDef := {
  id := ⟨"fixture-staff-earth"⟩
  front := {
    name := "Earth Pitch", types := [.action],
    supertypes := [.talent .earth], pitch := some 3 } }

private def generic : CardDef := {
  id := ⟨"fixture-staff-generic"⟩
  front := { name := "Generic Pitch", types := [.action], pitch := some 3 } }

private def lightning : CardDef := {
  id := ⟨"fixture-staff-lightning"⟩
  front := {
    name := "Lightning Instant", types := [.instant], cost := some {},
    supertypes := [.talent .lightning] } }

private def spell : CardDef := {
  id := ⟨"fixture-staff-arcane"⟩
  front := {
    name := "Arcane Instant", types := [.instant], cost := some {},
    playEffect := some { body := .prim (.dealDamage .arcane (.seated opponent) (.const 1)) } } }

private def livingSpell : CardDef := {
  id := ⟨"fixture-staff-living-arcane"⟩
  front := {
    name := "Targeted Arcane Instant", types := [.instant], cost := some {},
    playEffect := some {
      targets := [{ kind := .livingCard }],
      body := .prim (.dealDamageToLiving .arcane (.slot 0) (.const 1)) } } }

private def sigil : CardDef := {
  id := ⟨"fixture-staff-sigil"⟩
  front := { name := "Test Sigil", types := [.instant], subtypes := [.aura] } }

private def ally : CardDef := {
  id := ⟨"fixture-staff-ally"⟩
  front := { name := "Test Ally", types := [.action], subtypes := [.ally], life := some 8 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (resources : Nat) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[verdant, volzar, embodiment, earth, generic, lightning, spell, livingSpell, sigil, ally]⟩
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((state.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := 1 }

private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def verdantScenario (payment : Option CardDef) (prevent : Bool) : Option Bool := do
  let (s, staff) ← placeCard (board (if payment.isSome then 0 else 3)) payer .weapon verdant
  let (s, _) ← placeCard s payer .pitch earth
  let (s, pitch) ← match payment with
    | none => some (s, none)
    | some card => do
      let (withCard, id) ← placeInHand s payer card
      some (withCard, some id)
  let activate := act (.activateAbility staff 0)
  let paid ← runActions s (activate :: pitch.toList.map (act ∘ ActionKind.pitchCard))
  let hasTrigger := (payment.map (·.id)) == some earth.id
  let stacked ← if hasTrigger then resolveSingleTrigger paid else some paid
  let ready ← runActions stacked passBoth
  let guarded := if prevent then
    (execPrim ready opponent staff [] (.preventNextDamage .controller (.const 2) .thisTurn)).1
    else ready
  let first ← play guarded spell
  let damage ← if prevent then play first spell else some first
  let rewarded ← if hasTrigger then resolveSingleTrigger damage else some damage
  let next ← play rewarded spell
  return verdant.wfBool && (paid.pendingTriggers.length == if hasTrigger then 1 else 0) &&
    (stacked.delayedTriggers.length == if hasTrigger then 1 else 0) &&
    (first.delayedTriggers.length == if hasTrigger && prevent then 1 else 0) &&
    (ready.poolOf payer).actionPoints == 1 && !(legalActions ready).contains activate &&
    (damage.lifeOf opponent == if prevent then 29 else 28) &&
    (controlledPermanentCount next payer embodiment.id == if hasTrigger then 1 else 0)

private def verdantDamagesAlly : Option Bool := do
  let (s, staff) ← placeCard (board 0) payer .weapon verdant
  let (s, pitch) ← placeInHand s payer earth
  let (s, target) ← placeCard s opponent .permanent ally
  let paid ← runActions s [act (.activateAbility staff 0), act (.pitchCard pitch)]
  let stacked ← resolveSingleTrigger paid
  let ready ← runActions stacked passBoth
  let (ready, spell) ← placeInHand ready payer livingSpell
  let damage ← runActions ready ([act (.playCard spell), act (.pickObjectTarget target)] ++ passBoth)
  let rewarded ← resolveSingleTrigger damage
  return (livingPermanent? damage target).map Prod.snd == some 6 &&
    damage.delayedTriggers.isEmpty && controlledPermanentCount rewarded payer embodiment.id == 1

private def volzarScenario : Option Bool := do
  let (s, staff) ← placeCard (board 0) payer .weapon volzar
  let (s, defendingSigil) ← placeCard s payer .hand sigil
  let (s, _) ← moveObj s defendingSigil .combatChain
  let (s, _) ← placeCard s opponent .permanent sigil
  let activate := act (.activateAbility staff 0)
  let unfunded := !(legalActions s).contains activate
  let (s, controlled) ← placeCard s payer .permanent sigil
  let first ← play s lightning
  let paid ← runActions first [activate]
  let second ← play paid lightning
  let fixed ← runActions second passBoth
  let later ← play fixed lightning
  let spent ← play later spell
  let next ← play spent spell
  return unfunded && volzar.wfBool && first.locate controlled == some (.player payer .permanent) &&
    !(legalActions fixed).contains activate && spent.lifeOf opponent == 27 && next.lifeOf opponent == 26

#guard verdantScenario (some earth) false == some true
#guard verdantScenario (some earth) true == some true
#guard verdantScenario (some generic) false == some true
#guard verdantScenario none false == some true
#guard verdantDamagesAlly == some true
#guard volzarScenario == some true

end FabTest.RosettaStaves
