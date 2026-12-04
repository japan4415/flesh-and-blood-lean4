module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.SwarmingGloomveil

open Fab FabCards FabTest.CruSimulationFixtures

private def attack := EVR.EVR_105_R

private def aura : CardDef := {
  id := ⟨"Swarming Aura Fixture"⟩, front := {
    name := "Swarming Aura Fixture", types := [.action], subtypes := [.aura],
    keywords := [.goAgain], cost := some { actionPoints := 1 } } }

private def token : CardDef := {
  id := ⟨"Swarming Aura Token"⟩, front := {
    name := "Swarming Aura Token", types := [.token], subtypes := [.aura] } }

private def creates : CardDef := {
  id := ⟨"Swarming Token Maker"⟩, front := {
    name := "Swarming Token Maker", types := [.instant], cost := some {},
    playEffect := some { body := .prim (.createToken .controller token.id 2) } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, aura, token, creates]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def runAttack (s : GameState) : Option (GameState × ChainLink) := do
  let (s, card) ← placeInHand s payer attack
  let attacking ← runActions s (act (.playCard card) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (attacking, link)

private def threshold (count : Nat) : Option Bool := do
  let st := { board with auraCreationsThisTurn := List.replicate count payer ++ [opponent] }
  let (attacking, link) ← runAttack st
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  return attack.wfBool && linkAttackPower attacking link == (if count ≥ 2 then 4 else 3) &&
    linkHasKeyword attacking link .goAgain == (count ≥ 1) &&
    !hit.pendingTriggers.isEmpty == (count ≥ 3)

private def noPrevention : Option Bool := do
  let (s, spell) ← placeInHand board payer aura
  let (s, maker) ← placeInHand s payer creates
  let setup ← runActions s ([act (.playCard spell)] ++ passBoth ++ [act (.playCard maker)] ++ passBoth)
  let (attacking, _) ← runAttack setup
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let resolved ← resolveSingleTrigger hit
  let effect : ReplacementEffect := {
    id := 999, source := ⟨900⟩, controller := opponent, stage := .prevention,
    action := .fixedPrevent 3 }
  let shielded := { resolved with activeReplacements := effect :: resolved.activeReplacements }
  let life := shielded.lifeOf opponent
  let arcane := applyDamageWithPrevention shielded opponent .arcane 3 (some (payer, ⟨900⟩))
  let physical := applyDamageWithPrevention shielded opponent .physical 3 (some (payer, ⟨900⟩))
  let other := applyDamageWithPrevention shielded opponent .arcane 3 (some (opponent, ⟨901⟩))
  let expired := applyDamageWithPrevention (shielded.expireEffects .thisTurn)
    opponent .arcane 3 (some (payer, ⟨900⟩))
  return setup.auraActivityCount payer == 3 &&
    (damagePreventionFrame? shielded opponent .arcane 3 (origin := some (payer, ⟨900⟩))).isNone &&
    arcane.1.lifeOf opponent == life - 3 && physical.1.lifeOf opponent == life &&
    other.1.lifeOf opponent == life && expired.1.lifeOf opponent == life

#guard threshold 0 == some true
#guard threshold 1 == some true
#guard threshold 2 == some true
#guard threshold 3 == some true
#guard noPrevention == some true

end FabTest.SwarmingGloomveil
