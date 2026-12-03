module

import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.TekloEvoSuite

open Fab FabCards FabTest.CruSimulationFixtures

private def head := TCC.TCC_007_B
private def chest := TCC.TCC_008_B
private def arms := TCC.TCC_009_B
private def legs := TCC.TCC_010_B
private def blaster := TCC.TCC_002
private def professor := TCC.TCC_001

private def players : List PlayerId := [payer, opponent, ⟨2⟩, ⟨3⟩]
private def distant : PlayerId := ⟨2⟩

private def board : GameState :=
  let s : GameState := {
    config := { format := .upf, mode := .upf 4 }, cards := ⟨[
      professor, blaster, TCC.TCC_003, TCC.TCC_004, TCC.TCC_005, TCC.TCC_006, head, chest, arms, legs]⟩,
    active := some payer, turnOrder := players, turn := 4, phase := .actionPhase, pending := [.priority payer 0] }
  (players.foldl (fun state player => state.setLife player 20) s).setPool payer { actionPoints := 6, resources := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def passes : List Action := players.map fun player => ⟨.player player, .pass⟩

private def improvements : Option Bool := do
  let (s, hero) ← placeCard board payer .hero professor
  let (s, baseHead) ← placeCard s payer .head TCC.TCC_003
  let (s, _) ← placeCard s payer .chest TCC.TCC_004
  let (s, _) ← placeCard s payer .arms TCC.TCC_005
  let (s, _) ← placeCard s payer .legs TCC.TCC_006
  let (s, weapon) ← placeCard s payer .weapon blaster
  let (s, a) ← placeCard s payer .banished head
  let (s, b) ← placeInHand s payer chest
  let (s, c) ← placeInHand s payer arms
  let (s, d) ← placeInHand s payer legs
  let (s, foreign) ← placeCard s opponent .banished head
  let withoutHero := (destroyObject s hero).1
  let atDistance := act (.pickHeroTarget distant)
  let before ← runActions s [act (.attackWeapon weapon)]
  let equipped ← runActions s ([a, b, c, d].flatMap fun id => act (.playCard id) :: passes)
  let emerging ← runActions equipped [act (.attackWeapon weapon)]
  let paid ← runActions emerging [atDistance]
  let attack ← runActions paid passes
  let link ← attack.combat.bind CombatChain.activeLink?
  let afterElimination := equipped.setLife opponent 0
  let baseCount := equipped.zone (.player payer .subcards)
  return [head, chest, arms, legs, professor].all (·.wfBool) &&
    canPlayCard s payer a && !(canPlayCard withoutHero payer a) && !(canPlayCard s payer foreign) &&
    cardResourceAdjustment s payer head == -3 && baseCount.length == 4 &&
    (equipped.locate baseHead).isNone && (equipped.poolOf payer).resources == 6 &&
    !(legalActions before).contains atDistance && (legalActions emerging).contains atDistance &&
    (paid.poolOf payer).resources == 6 && link.defender == distant &&
    linkAttackPower attack link == 5 && linkHasKeyword attack link .goAgain &&
    nextWeaponAttackResourceCost afterElimination payer weapon 3 == 1 &&
    (afterElimination.characteristics weapon).bind (·.power) == some 4

#guard improvements == some true

end FabTest.TekloEvoSuite
