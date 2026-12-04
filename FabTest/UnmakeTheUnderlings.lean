module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.UnmakeTheUnderlings

open Fab FabCards FabTest.CruSimulationFixtures

private def unmake := OMN.OMN_228_B
private def ally : CardDef := {
  id := ⟨"Unmake Ally"⟩, front := {
    name := "Fixture Ally", types := [.action], subtypes := [.ally], life := some 3 } }
private def block : CardDef := {
  id := ⟨"Unmake Block"⟩, front := { name := "Fixture Action", types := [.action], defense := some 1 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[unmake, ally, block]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩

private def concealAlly : Option Bool := do
  let (s, attack) ← placeInHand board payer unmake
  let (s, target) ← placeCard s opponent .graveyard ally
  let (s, nonAlly) ← placeCard s opponent .graveyard block
  let (s, own) ← placeCard s payer .graveyard ally
  let attacking ← runActions s (act (.playCard attack) :: passBoth)
  let settled ← resolveSingleTrigger attacking
  return unmake.wfBool && (settled.obj? target).any Object.faceDown &&
    (settled.obj? nonAlly).any (!·.faceDown) && (settled.obj? own).any (!·.faceDown)

private def destroysHitAlly : Option Bool := do
  let (s, attack) ← placeInHand board payer unmake
  let (s, victim) ← placeCard s opponent .permanent ally
  let (s, another) ← placeCard s opponent .permanent ally
  let attacking ← runActions s ([act (.playCard attack), act (.pickObjectTarget victim)] ++ passBoth ++ passBoth)
  let dealt ← runActions attacking passBoth
  let link ← dealt.combat.bind CombatChain.activeLink?
  let settled ← resolveSingleTrigger dealt
  return link.hit && link.damageDealt == 1 && dealt.pendingTriggers.length == 1 &&
    (dealt.obj? victim).any (fun object => object.life == some 2) &&
    settled.locate victim == none && settled.locate another == some (.player opponent .permanent) &&
    settled.lifeOf opponent == 25 && settled.combat.isSome

#guard concealAlly == some true
#guard destroysHitAlly == some true

end FabTest.UnmakeTheUnderlings
