module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.BanishedRecoverySimulations

open Fab FabTest.CruSimulationFixtures

private def zombie := FabCards.IAR.IAR_084_R
private def ordinary := FabCards.WTR.WTR_203_R
private def solace := FabCards.IAR.IAR_081_B
private def strength := FabCards.IAR.IAR_082_R
private def swiftness := FabCards.IAR.IAR_083_Y
private def corporal := FabCards.IAR.IAR_085_R

private def board (source : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[zombie, ordinary, source]⟩, active := some payer,
      turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 22).setLife opponent 25).setPool payer { resources := 8, actionPoints := 3 }

private def choice (index : Nat) : Action := ⟨.player payer, .pickMode index⟩

private def recovery (source : CardDef) (index expectedPower : Nat) (life : Int) (goAgain : Bool) :
    Option Bool := do
  let (s, attack) ← placeInHand (board source) payer ordinary
  let (s, normal) ← placeCard s payer .banished ordinary
  let (s, hidden) ← placeCard s payer .banished zombie
  let s := updateSingleObject s hidden (fun obj => { obj with faceDown := true })
  let (s, spell) ← placeInHand s payer source
  let deciding ← runActions s (⟨.player payer, .playCard spell⟩ :: passBoth)
  let actions := legalActions deciding
  let (returned, events) ← (step 64 deciding (choice index)).toOption
  let graveyard := returned.zone (.player payer .graveyard)
  let visibleZombie := graveyard.any fun id =>
    (returned.cardDefOf? id).any (·.id == zombie.id) && (returned.obj? id).any (fun obj => !obj.faceDown)
  let next ← runActions returned (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  let link ← next.combat.bind CombatChain.activeLink?
  let picked := if index == 1 then hidden else normal
  let moved := events.any fun
    | .moved oldId newId sourceZone dest =>
      oldId == picked && sourceZone == .player payer .banished &&
        dest == .player payer .graveyard && graveyard.contains newId
    | _ => false
  return [0, 1, 2].all (fun idx => actions.contains (choice idx)) &&
    returned.lifeOf payer == life && visibleZombie == (index == 1) &&
    moved == (index != 0) && returned.physIds.length == s.physIds.length &&
    linkAttackPower next link == expectedPower && linkHasKeyword next link .goAgain == goAgain

#guard recovery solace 0 4 22 false == some true
#guard recovery solace 1 4 23 false == some true
#guard recovery solace 2 4 22 false == some true
#guard recovery strength 1 7 22 false == some true
#guard recovery strength 2 4 22 false == some true
#guard recovery swiftness 1 4 22 true == some true

private def activateCorporal : Option Bool := do
  let (s, source) ← placeCard (board corporal) payer .permanent corporal
  let (s, away) ← placeCard s payer .banished ordinary
  let finished ← runActions s (⟨.player payer, .activateAbility source 0⟩ :: passBoth)
  return (finished.obj? source).any (·.tapped) &&
    (finished.locate away).isNone && (finished.zone (.player payer .banished)).isEmpty &&
    (finished.zone (.player payer .graveyard)).length == 1 &&
    (finished.poolOf payer).actionPoints == (s.poolOf payer).actionPoints

#guard activateCorporal == some true

end FabTest.BanishedRecoverySimulations
