module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.MeganeticLockwave

open Fab FabCards FabTest.CruSimulationFixtures

private def lockwave := EVO.EVO_143_B

private def armor (name : String) (slot : Subtype) : CardDef := {
  id := ⟨"Meganetic fixture " ++ name⟩
  front := { name, types := [.equipment], subtypes := [slot], defense := some 2 } }

private def hero : CardDef := {
  id := ⟨"Meganetic fixture hero"⟩
  front := { name := "Test Hero", types := [.hero], life := some 30 } }

private def attack (forbid : Bool) : CardDef := {
  id := ⟨if forbid then "Meganetic restricted attack" else "Meganetic fixture attack"⟩
  front := {
    name := "Test Attack", types := [.action], subtypes := [.attack], power := some 3, defense := some 3,
    cost := some { actionPoints := 1 }, keywords := [.goAgain],
    abilities := if forbid then [.static_ none .self_ .forbidEquipmentDefenseOnAttack] else [] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def chooseCandidate (s : GameState) (id : ObjId) : Option GameState := do
  let .chooseModal _ _ _ _ choices _ :: _ := s.pending | none
  let selected ← choices.findIdx? fun
    | .prim (.equipmentOperation (.chooseRequiredDefender _ ids)) => ids.getLast? == some id
    | _ => false
  runActions s [defend (.pickMode selected)]

private def chooseRequired (s : GameState) (id : ObjId) : Option GameState := do
  let .chooseModal _ _ _ _ choices _ :: _ := s.pending | none
  let selected ← choices.findIdx? fun
    | .prim (.equipmentOperation (.requireDefender _ target)) => id == target
    | _ => false
  runActions s [act (.pickMode selected)]

private def scenario (x : Nat) (forbid : Bool) : Option Bool := do
  let helmet := armor "Helmet" .head
  let chest := armor "Breastplate" .chest
  let arms := armor "Gloves" .arms
  let s : GameState := {
    config := .ccDuel, cards := ⟨[lockwave, hero, helmet, chest, arms, attack false, attack true]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 6 }
  let (s, _) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, head) ← placeCard s opponent .head helmet
  let (s, vest) ← placeCard s opponent .chest chest
  let (s, gloves) ← placeCard s opponent .arms arms
  let (s, block) ← placeInHand s opponent (attack false)
  let (s, spell) ← placeInHand s payer lockwave
  let (s, attackCard) ← placeInHand s payer (attack forbid)
  let first ← runActions s ([act (.playCard spell), act (.pickHeroTarget opponent),
    act (.pickVariableResources (some x))] ++ passBoth)
  let ready ← if x == 0 then some first else do
    let nominating ← chooseCandidate first head
    let nominated ← chooseCandidate nominating gloves
    let wrong := chooseRequired nominated vest
    if wrong.isSome then none else chooseRequired nominated gloves
  let attack ← runActions ready (act (.playCard attackCard) :: passBoth ++ passBoth)
  let choices := legalActions attack
  let mustDefend := x > 0 && !forbid
  let verified ← if mustDefend then do
    let preview ← runActions attack [defend (.defendCard block)]
    let required ← runActions preview [defend (.defendCard gloves)]
    return !(legalActions preview).contains (defend .defendDone) &&
      (legalActions required).contains (defend .defendDone)
    else some true
  return lockwave.wfBool && (choices.contains (defend .defendDone)) == !mustDefend &&
    (choices.contains (defend (.defendCard gloves))) == !forbid &&
    choices.contains (defend (.defendCard block)) && verified &&
    (ready.poolOf payer).resources == 6 - 3 * x

#guard scenario 2 false == some true
#guard scenario 2 true == some true
#guard scenario 0 false == some true

end FabTest.MeganeticLockwave
