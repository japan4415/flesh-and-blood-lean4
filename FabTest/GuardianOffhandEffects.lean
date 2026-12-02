module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.GuardianOffhandEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def attack := WTR.WTR_203_R

private def offhand (defense : Int) (guardian : Bool := true) : CardDef :=
  let name := "Fixture off-hand " ++ toString defense ++ if guardian then " Guardian" else " Other"
  { id := ⟨name⟩
    front := {
      name, types := [.equipment], subtypes := [.offHand], defense := some defense
      supertypes := [.class_ (if guardian then .guardian else .warrior)] } }

private def board (cards : List CardDef) (turnPlayer : PlayerId := payer) : GameState :=
  let s : GameState := {
    cards := ⟨attack :: cards⟩, config := .ccDuel
    turn := 7, active := some turnPlayer, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority turnPlayer 0] }
  let assets : AssetPool := { resources := 20, actionPoints := 8 }
  (((s.setLife payer 40).setLife opponent 40).setPool payer assets).setPool opponent assets

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def reduce (s : GameState) (id : ObjId) (count : Nat) :=
  updateSingleObject s id (·.addCounterVal .minusOneDefense count)
private def counters (s : GameState) (id : ObjId) :=
  ((s.obj? id).map (·.counterCount .minusOneDefense)).getD 0

private def startAttack (s : GameState) (who : PlayerId) : Option GameState := do
  let (s, id) ← placeInHand s who attack
  let passes := if who == payer then passBoth else passBoth.reverse
  runActions s (⟨.player who, .playCard id⟩ :: passes ++ passes)

private def shieldBash (card : CardDef) (guardian damaged hasHand discard : Bool) : Option Bool := do
  let shield := offhand 1 guardian
  let (s, item) ← placeCard (board [card, shield] opponent) payer .weapon shield
  let s := reduce s item (if damaged then 1 else 0)
  let (s, spare) ← if hasHand then placeInHand s opponent attack else some (s, ⟨0⟩)
  let (s, bash) ← placeInHand s payer card
  let attacking ← startAttack s opponent
  let ready ← runActions attacking ([act (.defendCard item), act .defendDone] ++ passBoth.reverse ++ [other .pass])
  let offered ← runActions ready (act (.playCard bash) :: passBoth)
  let qualifies := guardian && !damaged
  let choose := if qualifies && hasHand then
    [other (.pickMode (if discard then 1 else 0))] ++ (if discard then [other (.pickDiscardCard spare)] else [])
    else []
  let done ← runActions offered choose
  let lost := qualifies && !(hasHand && discard)
  return done.lifeOf opponent == (if lost then 39 else 40) &&
    (if hasHand then (done.zone (.player opponent .hand)).contains spare == !(qualifies && discard) else true)

#guard [DYN.DYN_030_R, DYN.DYN_031_Y, DYN.DYN_032_B].all fun card =>
  card.front.wfBool && [(true, false, true, true), (true, false, true, false), (true, false, false, false),
    (true, true, true, false), (false, false, true, false)].all fun (guardian, damaged, hasHand, discard) =>
      shieldBash card guardian damaged hasHand discard == some true

private def reinforce (card : CardDef) (maximum : Int) (qualifies otherOwner : Bool) : Option Bool := do
  let shield := offhand (if qualifies then maximum else maximum + 1)
  let owner := if otherOwner then opponent else payer
  let (s, item) ← placeCard (board [card, shield]) owner .weapon shield
  let (s, id) ← placeInHand (reduce s item 2) payer card
  let choosing ← runActions s (act (.playCard id) :: passBoth)
  let works := qualifies && !otherOwner
  let done ← runActions choosing (if works then [act (.pickMode 0)] else [])
  return counters done item == (if works then 1 else 2) &&
    !(legalActions choosing).contains (act (.pickMode 1))

#guard [(DYN.DYN_039_R, 3), (DYN.DYN_040_Y, 2), (DYN.DYN_041_B, 1)].all fun (card, cap) =>
  card.front.wfBool && [false, true].all fun qualifies => [false, true].all fun otherOwner =>
    reinforce card cap qualifies otherOwner == some true

private def withstand (card : CardDef) (bonus : Int) (owner : PlayerId) : Option Bool := do
  let turnPlayer := if owner == payer then opponent else payer
  let passes := if turnPlayer == payer then passBoth else passBoth.reverse
  let shield := offhand 2
  let invalid := offhand 4 false
  let (s, item) ← placeCard (board [card, shield, invalid] turnPlayer) owner .weapon shield
  let (s, forbidden) ← placeCard s turnPlayer .weapon invalid
  let (s, id) ← placeInHand s payer card
  let s ← runActions s (if turnPlayer == opponent then [other .pass] else [])
  let choosing ← runActions s [act (.playCard id)]
  let ready ← runActions choosing (act (.pickObjectTarget item) :: passBoth)
  let attacking ← startAttack ready turnPlayer
  let defended ← runActions attacking [⟨.player owner, .defendCard item⟩, ⟨.player owner, .defendDone⟩]
  let closed ← runActions defended (List.replicate 4 passes).flatten
  let later ← startAttack closed turnPlayer
  let defendedAgain ← runActions later [⟨.player owner, .defendCard item⟩, ⟨.player owner, .defendDone⟩]
  return !(legalActions choosing).contains (act (.pickObjectTarget forbidden)) &&
    objEffectiveDefense ready item == some 2 &&
    objEffectiveDefense defended item == some (2 + bonus) &&
    defended.combat.isSome && closed.combat.isNone && objEffectiveDefense defendedAgain item == some 2

#guard [(DYN.DYN_042_R, 6), (DYN.DYN_043_Y, 5), (DYN.DYN_044_B, 4)].all fun (card, bonus) =>
  card.front.wfBool && [payer, opponent].all fun owner => withstand card bonus owner == some true

end FabTest.GuardianOffhandEffects
