module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.BloodRunsDeep

open Fab FabCards FabTest.CruSimulationFixtures

private def blood := HNT.HNT_057_R
private def draconic := Supertype.talent .draconic
private def dagger : CardDef := {
  id := ⟨"Blood Runs Deep Dagger"⟩, front := {
    name := "Blood Runs Deep Dagger", types := [.weapon], subtypes := [.dagger, .oneHanded],
    power := some 1 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[blood, dagger]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0], markedPlayers := [opponent] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 2 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def allDaggers : Option Bool := do
  let (s, attack) ← placeInHand board payer blood
  let (s, first) ← placeCard s payer .weapon dagger
  let (s, second) ← placeCard s payer .weapon dagger
  let (s, enemy) ← placeCard s opponent .weapon dagger
  let attacking ← runActions s (act (.playCard attack) :: passBoth)
  let choosing ← resolveSingleTrigger attacking
  let ordered ← runActions choosing [pick (some first), pick (some second)]
  let (resolved, events) ← (step 64 ordered (pick none)).toOption
  let relevant := events.filter fun
    | .flickedDaggerHit .. | .destroyed _ => true
    | _ => false
  let link ← resolved.combat.bind CombatChain.activeLink?
  return blood.wfBool && blood.front.keywords.contains .goAgain &&
    (runActions choosing [pick (some enemy)]).isNone &&
    (runActions choosing [pick (some first), pick none]).isNone &&
    relevant == [.flickedDaggerHit payer opponent first, .flickedDaggerHit payer opponent second,
      .destroyed first, .destroyed second] &&
    resolved.lifeOf opponent == 28 && !resolved.markedPlayers.contains opponent &&
    !link.hit && link.flickedDaggerHits.length == 2 && resolved.locate enemy == some (.player opponent .weapon)

private def unarmed : Option Bool := do
  let (ready, attack) ← placeInHand board payer blood
  let attacking ← runActions ready (act (.playCard attack) :: passBoth)
  let (armed, weapon) ← placeCard attacking payer .weapon dagger
  let resolved ← resolveSingleTrigger armed
  return attacking.pendingTriggers.length == 1 && resolved.lifeOf opponent == 29 &&
    resolved.locate weapon == none && !resolved.markedPlayers.contains opponent

private def costDiscount : Option Bool := do
  let (s, attack) ← placeInHand board payer blood
  let prior : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent,
    attackLki := { captureLki board ⟨0⟩ payer with supertypes := [draconic] } }
  let chain := { s with combat := some { step := .resolution, links := [prior] } }
  return (modifiedCardPlayCost s payer blood (source := some attack)).resources == 2 &&
    (modifiedCardPlayCost chain payer blood (source := some attack)).resources == 1

#guard allDaggers == some true
#guard unarmed == some true
#guard costDiscount == some true

end FabTest.BloodRunsDeep
