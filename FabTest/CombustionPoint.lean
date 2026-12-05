module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.CombustionPoint

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef := {
  id := ⟨"Combustion Point fixture attack"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 4
    supertypes := [.talent .draconic], cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def defender (defense : Int) : CardDef := {
  id := ⟨"Combustion Point fixture defender " ++ toString defense⟩
  front := { name := "Fixture Defender", types := [.action], defense := some defense } }

private def armor : CardDef := {
  id := ⟨"Combustion Point fixture armor"⟩
  front := { name := "Fixture Armor", types := [.equipment], subtypes := [.arms], defense := some 1 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def block (id : ObjId) : Action := ⟨.player opponent, .defendCard id⟩
private def done : Action := ⟨.player opponent, .defendDone⟩

private def scenario (pickPrior decline : Bool) : Option Bool := do
  let card := UPR.UPR_050_R
  let base : GameState := {
    config := .ccDuel, cards := ⟨[card, attack, defender 1, defender 2, armor]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((base.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 1 }
  let (s, first) ← placeInHand s payer attack
  let (s, second) ← placeInHand s payer attack
  let (s, spell) ← placeInHand s payer card
  let (s, earlier) ← placeInHand s opponent (defender 1)
  let (s, equal) ← placeInHand s opponent (defender 2)
  let (s, current) ← placeInHand s opponent (defender 1)
  let (s, gear) ← placeCard s opponent .arms armor
  let preparing ← runActions s (act (.playCard first) :: passBoth ++ passBoth)
  let between ← runActions preparing ([block earlier, done] ++ passBoth ++ passBoth ++ passBoth)
  let oldLink ← between.combat.bind CombatChain.activeLink?
  let [prior] := oldLink.defending | none
  let next ← runActions between (act (.playCard second) :: passBoth ++ passBoth)
  let reaction ← runActions next ([block equal, block current, block gear, done] ++ passBoth)
  let incoming ← reaction.combat.bind CombatChain.activeLink?
  let [large, small, sameGear] := incoming.defending | none
  let selecting ← runActions reaction (act (.playCard spell) :: passBoth)
  let pick (choice : Option ObjId) := act (.pickShuffleCard choice)
  let target := if pickPrior then prior else small
  let chosen ← if decline then some selecting else runActions selecting [pick (some target)]
  let settled ← runActions chosen [pick none]
  let link ← settled.combat.bind CombatChain.activeLink?
  let allowed := legalActions selecting
  return card.wfBool && incoming.defending.length == 3 && sameGear == gear &&
    allowed.contains (pick (some prior)) && allowed.contains (pick (some small)) &&
    !(allowed.contains (pick (some large))) && !(allowed.contains (pick (some gear))) &&
    linkAttackPower settled link == 5 &&
    linkTotalDefense settled link == (if decline || pickPrior then 4 else 3) &&
    (settled.zone (.player opponent .banished)).length == (if decline then 0 else 1)

#guard scenario true false == some true
#guard scenario false false == some true
#guard scenario false true == some true

end FabTest.CombustionPoint
