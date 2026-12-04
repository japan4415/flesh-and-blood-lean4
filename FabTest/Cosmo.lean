module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.Cosmo

open Fab FabCards FabTest.CruSimulationFixtures

private def aura (name : String) (ward : Option Nat) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.aura], supertypes := [.generic], color := some .red
    keywords := .goAgain :: (ward.map KeywordInst.ward).toList } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MST.MST_130, MST.MST_132_B, aura "Ward Aura" (some 2), aura "Plain Aura" none]⟩
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 4 }

private def changes : Option Bool := do
  let (s, _) ← placeCard board payer .weapon MST.MST_130
  let (s, own) ← placeCard s payer .permanent (aura "Ward Aura" (some 2))
  let (s, plain) ← placeCard s payer .permanent (aura "Plain Aura" none)
  let (s, opposing) ← placeCard s opponent .permanent (aura "Ward Aura" (some 2))
  let (s, variableAura) ← placeCard s payer .permanent MST.MST_132_B
  let endPhase := { s with phase := .endPhase }
  let offTurn := { s with active := some opponent }
  let attacking ← runActions s (⟨.player payer, .attackWeapon own⟩ :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let boosted := updateSingleObject attacking own (·.addCounterVal .plusOnePower 1)
  let reacted ← runActions boosted (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  let finished := (closeCombatChainStep reacted).1
  let ready := { finished with pending := [.priority payer 0] }
  return MST.MST_130.wfBool &&
    (s.characteristics own).any (fun c => c.types.contains .weapon && c.basePower == some 2) &&
    (s.characteristics variableAura).any (fun c => c.types.contains .weapon && c.basePower == some 6) &&
    (endPhase.characteristics own).any (·.types.contains .weapon) &&
    !(offTurn.characteristics own).any (·.types.contains .weapon) &&
    !(s.characteristics opposing).any (·.types.contains .weapon) &&
    !(s.characteristics plain).any (·.types.contains .weapon) &&
    linkAttackPower attacking link == 2 && linkAttackPower boosted link == 3 &&
    !(linkHasKeyword attacking link .goAgain) && linkHasKeyword boosted link .goAgain &&
    link.attackLki.color == some .red &&
    (attacking.poolOf payer).resources == 3 && (reacted.poolOf payer).actionPoints == 2 &&
    !(canAttackWithWeapon ready payer own)

#guard changes == some true

end FabTest.Cosmo
