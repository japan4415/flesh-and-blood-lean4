module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilSacredArts

open Fab FabCards FabTest.CruSimulationFixtures

private def sample : CardDef :=
  { id := ⟨"Fixture attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack], color := some .red,
      power := some 3, defense := some 3, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def inertAura : CardDef :=
  { id := ⟨"Fixture aura without ward"⟩
    front := { name := "Fixture aura without ward", types := [.action], subtypes := [.aura] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [sample, inertAura, DYN.DYN_065, MON.MON_104]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 14, actionPoints := 6 }

private def modes (s : GameState) : List Nat :=
  (legalActions s).filterMap fun action =>
    match action.kind with
    | .pickMode index => some index
    | _ => none

private def jadeTiming : Option Bool := do
  let card := MST.MST_053_B
  let (s, first) ← placeInHand (board [card]) payer card
  let (s, second) ← placeInHand s payer card
  let choosingFirst ← runActions s [act (.playCard first)]
  let firstPaid ← runActions choosingFirst [act (.pickMode 0)]
  let choosingSecond ← runActions firstPaid [act (.playCard second)]
  let finished ← runActions choosingSecond ([act (.pickMode 3)] ++ passBoth ++ passBoth)
  let hand := finished.zone (.player payer .hand)
  return card.front.wfBool && modes choosingFirst == [0, 1, 2] && modes choosingSecond == [3] &&
    hand.countP (fun id => (finished.cardDefOf? id).any (·.id == DYN.DYN_065.id)) == 4 &&
    hand.any (fun id => (finished.objectFace? id).any (·.hasSubtype .chi))

#guard jadeTiming == some true

private def prepareBlue (s : GameState) : GameState :=
  { s with cardColorsPlayedThisTurn := [(payer, .blue, ⟨99⟩)] }

private def shrine : Option Bool := do
  let card := MST.MST_032_B
  let (s, aura) ← placeCard (prepareBlue (board [card])) payer .permanent inertAura
  let s := createTokens s payer MON.MON_104.id 1
  let (s, id) ← placeInHand s payer card
  let ready ← runActions s [act (.playCard id), act (.pickMode 3)]
  let finished ← runActions ready passBoth
  let shields := (finished.zone (.player payer .permanent)).filter fun oid =>
    (finished.cardDefOf? oid).any (·.id == MON.MON_104.id)
  return card.front.wfBool && shields.length == 3 &&
    shields.all (fun oid => (finished.obj? oid).any (·.plusPowerCounters == 1)) &&
    (finished.obj? aura).any (·.plusPowerCounters == 0)

#guard shrine == some true

private def desires (takeTwo : Bool) : Option Bool := do
  let card := MST.MST_010_B
  let (s, one) ← placeCard (prepareBlue (board [card, MST.MST_023, MST.MST_024])) opponent .graveyard sample
  let (s, two) ← placeCard s opponent .graveyard sample
  let (s, _) ← placeCard s payer .graveyard sample
  let (s, id) ← placeInHand s payer card
  let waiting ← runActions s ([act (.playCard id), act (.pickMode 3)] ++ passBoth)
  let choose := if takeTwo then [act (.pickShuffleCard (some one)), act (.pickShuffleCard (some two))] else []
  let finished ← runActions waiting (choose ++ [act (.pickShuffleCard none)])
  let hand := finished.zone (.player payer .hand)
  return card.front.wfBool && hand.length == 3 &&
    hand.any (fun oid => (finished.objectFace? oid).any (·.hasSubtype .chi)) &&
    (finished.zone (.player opponent .banished)).length == (if takeTwo then 2 else 0) &&
    (finished.zone (.player payer .graveyard)).length == 1

#guard [false, true].all fun take => desires take == some true

private def etchings (card : CardDef) (count : Nat) : Option Bool := do
  let s := { board [card] with active := some opponent }
  let (s, _) ← placeCard s payer .permanent inertAura
  let s := createTokens (createTokens s opponent MON.MON_104.id 1) payer MON.MON_104.id 1
  let ours ← (s.zone (.player payer .permanent)).head?
  let (s, id) ← placeInHand s payer card
  let waiting ← runActions s [act (.playCard id true)]
  let targets := (legalActions waiting).filterMap fun a =>
    match a.kind with
    | .pickObjectTarget target => some target
    | _ => none
  let paid ← runActions waiting [act (.pickObjectTarget ours)]
  let finished ← runActions paid passBoth
  return card.front.wfBool && targets == [ours] && (finished.obj? ours).any (·.plusPowerCounters == count) &&
    (finished.poolOf payer).actionPoints == (s.poolOf payer).actionPoints

#guard [(MST.MST_134_R, 3), (MST.MST_135_Y, 2), (MST.MST_136_B, 1)].all fun (card, count) =>
  etchings card count == some true

private def closeLink (s : GameState) : Option GameState :=
  runActions s (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth)

private def playAttack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def khakkara : Option Bool := do
  let card := MST.MST_159
  let (s, id) ← placeCard (board [card]) payer .weapon card
  let attacking ← runActions s (act (.attackWeapon id) :: passBoth)
  let triggered ← resolveSingleTrigger attacking
  let previous ← closeLink triggered
  let tiger ← playAttack previous DYN.DYN_065
  let link ← tiger.combat.bind CombatChain.activeLink?
  return card.front.wfBool && linkAttackPower tiger link == 1

#guard khakkara == some true

private def chase (previousTiger : Bool) : Option Bool := do
  let card := MST.MST_161_R
  let previous ← playAttack (board [card]) (if previousTiger then DYN.DYN_065 else sample)
  let settled ← closeLink previous
  let waiting ← playAttack settled card
  let chasing ← if previousTiger then resolveSingleTrigger waiting else some waiting
  let link ← chasing.combat.bind CombatChain.activeLink?
  let following ← closeLink chasing
  let tiger ← playAttack following DYN.DYN_065
  let next ← tiger.combat.bind CombatChain.activeLink?
  return card.front.wfBool && linkHasKeyword chasing link .goAgain == previousTiger &&
    linkAttackPower tiger next == (if previousTiger then 3 else 0)

#guard [false, true].all fun previous => chase previous == some true

end FabTest.MistveilSacredArts
