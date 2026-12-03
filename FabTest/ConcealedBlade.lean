module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.ConcealedBlade

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (qualified : Bool) : CardDef := {
  id := ⟨if qualified then "Concealed Blade fixture Ninja" else "Concealed Blade fixture Generic"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 3
    cost := some { actionPoints := 1 }, supertypes := if qualified then [.class_ .ninja] else [.generic] } }

private def block : CardDef := {
  id := ⟨"Concealed Blade fixture blocker"⟩
  front := { name := "Fixture Defense", types := [.action], defense := some 4 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def scenario (qualified blocked full : Bool) : Option Bool := do
  let card := OUT.OUT_143_B
  let first := WTR.WTR_078
  let second := OUT.OUT_007
  let twoHanded := WTR.WTR_040
  let s : GameState := {
    config := .ccDuel,
    cards := ⟨[card, attack qualified, block, first, second, twoHanded]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, incoming) ← placeInHand s payer (attack qualified)
  let (s, reaction) ← placeInHand s payer card
  let (s, shield) ← placeInHand s opponent block
  let (s, left) ← placeCard s payer .inventory first
  let (s, right) ← placeCard s payer .inventory second
  let (s, _) ← if full then placeCard s payer .weapon twoHanded else some (s, left)
  let attacking ← runActions s (act (.playCard incoming) :: passBoth ++ passBoth)
  let blocks := if blocked then [other (.defendCard shield)] else []
  let react ← runActions attacking (blocks ++ [other .defendDone] ++ passBoth)
  let play := act (.playCard reaction)
  if !qualified then return !(legalActions react).contains play
  let strengthened ← runActions react (play :: passBoth)
  let hit ← runActions strengthened passBoth
  let rewarded ← if blocked then some hit else resolveSingleTrigger hit
  let equipped ← if blocked || full then some rewarded else runActions rewarded [act (.pickMode 1)]
  let current := equipped.zone (.player payer .weapon)
  let inventory := equipped.zone (.player payer .inventory)
  return card.wfBool && activeAttackPower? strengthened == some 4 &&
    hit.pendingTriggers.length == (if blocked then 0 else 1) &&
    ((current.any fun id => (equipped.cardDefOf? id).any (·.id == first.id))) == (!blocked && !full) &&
    inventory.contains right && inventory.contains left == (blocked || full)

#guard scenario true false false == some true
#guard scenario true true false == some true
#guard scenario true false true == some true
#guard scenario false false false == some true

end FabTest.ConcealedBlade
