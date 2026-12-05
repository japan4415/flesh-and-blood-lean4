module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.RealityRefractor

open Fab FabCards FabTest.CruSimulationFixtures

private def aura (illusionist : Bool) : CardDef := {
  id := ⟨if illusionist then "Refractor fixture Illusionist Aura" else "Refractor fixture Generic Aura"⟩
  front := {
    name := "Fixture Aura", types := [.action], subtypes := [.aura], keywords := [.goAgain]
    supertypes := if illusionist then [.class_ .illusionist] else [.generic] } }

private def board (orb : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[orb, aura true, aura false]⟩
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 4 }

private def isWeapon (s : GameState) (id : ObjId) : Bool :=
  (s.characteristics id).any (·.types.contains .weapon)

private def scenario (refractor : Bool) : Option Bool := do
  let orb := if refractor then DTD.DTD_216 else MON.MON_088
  let (s, _) ← placeCard (board orb) payer .weapon orb
  let (s, _) ← placeCard s opponent .weapon orb
  let (s, own) ← placeCard s payer .permanent (aura true)
  let (s, other) ← placeCard s opponent .permanent (aura true)
  let (s, generic) ← placeCard s payer .permanent (aura false)
  let offTurn := { s with active := some opponent, phase := .endPhase }
  let attacking ← runActions s (⟨.player payer, .attackWeapon own⟩ :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let reacted ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let finished := (closeCombatChainStep reacted).1
  let ready := { finished with pending := [.priority payer 0] }
  return orb.wfBool && isWeapon s own && isWeapon offTurn own == refractor &&
    isWeapon s other == refractor && !isWeapon s generic &&
    !(canAttackWithWeapon s payer other) && !(canAttackWithWeapon offTurn opponent other) &&
    linkAttackPower attacking link == (if refractor then 5 else 4) &&
    (attacking.poolOf payer).resources == (if refractor then 2 else 1) &&
    linkHasKeyword attacking link .goAgain == !refractor && !(canAttackWithWeapon ready payer own)

#guard scenario true == some true
#guard scenario false == some true

end FabTest.RealityRefractor
