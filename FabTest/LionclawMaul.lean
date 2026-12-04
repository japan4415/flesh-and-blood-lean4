module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.LionclawMaul

open Fab FabCards FabTest.CruSimulationFixtures

private def maul := OMN.OMN_247
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def lionclaw : Option Bool := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[maul]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }
  let (s, weapon) ← placeCard s payer .weapon maul
  let bonus : ContinuousEffect := {
    id := s.nextTimestamp, source := weapon, controller := payer, target := .obj weapon,
    op := .addPower 3, timestamp := ⟨s.nextTimestamp⟩ }
  let boosted := { s with activeEffects := [bonus], nextTimestamp := s.nextTimestamp + 1 }
  let paid ← runActions boosted [act (.attackWeapon weapon)]
  let attacking ← runActions paid (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let finished ← resolveSingleTrigger hit
  return maul.wfBool && objEffectivePower s weapon == some 1 && objEffectivePower boosted weapon == some 5 &&
    (paid.obj? weapon).any (·.tapped) && (paid.poolOf payer).resources == 0 &&
    linkAttackPower attacking link == 5 && linkAttackPower attacking { link with powerBonus := -3 } == 1 &&
    hit.lifeOf opponent == 25 && finished.crowdResponsesThisTurn.contains (payer, .boo)

#guard lionclaw == some true

end FabTest.LionclawMaul
