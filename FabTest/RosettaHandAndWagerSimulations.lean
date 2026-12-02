module

import FabCards.ROS
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaHandAndWagerSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"fixture-rosetta-hand-hero"⟩
    front := { name := "Fixture hero", types := [.hero], life := some 30, intellect := some 4 } }

private def ally : CardDef :=
  { id := ⟨"fixture-rosetta-hand-ally"⟩
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 5 } }

private def attack (runeblade : Bool) : CardDef :=
  let name := if runeblade then "Fixture Runeblade attack" else "Fixture generic attack"
  { id := ⟨name⟩, front := {
      name, types := [.action], subtypes := [.attack], power := some 2,
      cost := some { actionPoints := 1 }, defense := some 12,
      supertypes := if runeblade then [.class_ .runeblade] else [.generic] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero :: ally :: attack false :: attack true :: cards⟩
    active := some payer, turn := 1, phase := .actionPhase
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def attackDamage (s : GameState) (strike : ObjId) : Option GameState := do
  let defending ← runActions s ([act (.playCard strike), act ((AttackTarget.hero opponent).selection)] ++
    passBoth ++ passBoth)
  runActions defending (defend .defendDone :: passBoth ++ passBoth)

private def succumb (asInstant : Bool) (runeblade : Bool) : Option Bool := do
  let card := ROS.ROS_119_Y
  let damage := UPR.UPR_173_R
  let (s, _) ← placeCard (board [card, damage]) payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, victim) ← placeCard s opponent .permanent ally
  let (s, arcane) ← placeInHand s payer damage
  let (s, source) ← placeInHand s payer card
  let (s, strike) ← placeInHand s payer (attack runeblade)
  let (s, kept) ← placeInHand s opponent (attack false)
  let (s, discarded) ← placeInHand s opponent (attack true)
  let hurt ← runActions s ([act (.playCard arcane), act (.pickObjectTarget victim)] ++ passBoth)
  let cast ← runActions hurt (act (.playCard source asInstant) :: passBoth)
  let dealt ← attackDamage cast strike
  let use := if runeblade then do
      let choice ← resolveSingleTrigger dealt
      let selected ← runActions choice [act (.pickShuffleCard (some discarded))]
      let (result, events) ← (step 64 selected (act (.pickShuffleCard none))).toOption
      return (result.zone (.player opponent .hand)) == [kept] &&
        events.any (fun | .discarded seat _ => seat == opponent | _ => false) &&
        !result.delayedTriggers.any (fun trigger => match trigger.watch with
          | .attackHitThisTurn _ _ => true | _ => false)
    else some (dealt.pendingTriggers.isEmpty && (dealt.zone (.player opponent .hand)).length == 2 &&
      dealt.delayedTriggers.any (fun trigger => match trigger.watch with
        | .attackHitThisTurn _ _ => true | _ => false))
  return !(legalActions s).contains (act (.playCard source true)) &&
    (legalActions hurt).contains (act (.playCard source true)) &&
    hurt.hasDealtArcaneDamage payer false && !hurt.hasDealtArcaneDamage payer true &&
    (cast.poolOf payer).actionPoints == (hurt.poolOf payer).actionPoints + (if asInstant then 1 else 0) &&
    use == some true

#guard [false, true].all fun instant => [false, true].all fun runeblade =>
  succumb instant runeblade == some true

private def bulletproof (isDefender transforms : Bool) : Option Bool := do
  let card := ROS.ROS_217_R
  let owner := if isDefender then opponent else payer
  let (s, original) ← placeCard (board [card]) owner .hero hero
  let (s, source) ← placeInHand s owner card
  let attacking ← if isDefender then do
      let (s, strike) ← placeInHand s payer (attack false)
      let defending ← runActions s (act (.playCard strike) :: passBoth ++ passBoth)
      runActions defending [defend (.defendCard source), defend .defendDone]
    else runActions s (act (.playCard source) :: passBoth)
  let scheduled ← resolveSingleTrigger attacking
  let (updated, _) ← if transforms then do
      let (removed, _) ← moveRuleObj scheduled original (.player owner .graveyard)
      placeCard removed owner .hero hero
    else some (scheduled, original)
  let othersEnd := beginEndPhase updated (if isDefender then payer else opponent) []
  let ownEnd := beginEndPhase othersEnd owner []
  let expected := if transforms then 4 else 2
  return scheduled.intellectOf owner == 4 && othersEnd.intellectOf owner == 4 &&
    ownEnd.intellectOf owner == expected && ownEnd.refillCount owner == expected &&
    ownEnd.finishTurnEffects.intellectOf owner == 4

#guard [false, true].all fun defending => [false, true].all fun replaces =>
  bulletproof defending replaces == some true

private def wager (accept hit : Bool) : Option Bool := do
  let card := ROS.ROS_244_R
  let betsy := HVY.Meta.HVY_045_meta
  let winner := if hit then payer else opponent
  let loser := if hit then opponent else payer
  let (s, _) ← placeCard (board [card, betsy]) payer .hero betsy
  let (s, _) ← placeCard s opponent .hero hero
  let (s, strike) ← placeInHand s payer card
  let (s, shield) ← placeInHand s opponent (attack false)
  let (s, _) ← placeCard s winner .deck (attack false)
  let (s, unwanted) ← placeInHand s loser (attack true)
  let (s, retained) ← placeInHand s loser (attack false)
  let announced ← runActions s (act (.playCard strike) :: passBoth)
  let offered ← resolveSingleTrigger announced
  let registered ← runActions offered [act (.pickMay accept)]
  let guarding ← runActions registered passBoth
  let ready ← if hit then some guarding else runActions guarding [defend (.defendCard shield)]
  let damage ← runActions ready (defend .defendDone :: passBoth ++ passBoth)
  if !accept then return damage.pendingTriggers.isEmpty &&
    (damage.zone (.player winner .deck)).length == 1 && (damage.zone (.player loser .hand)).contains unwanted
  let prompted ← resolveSingleTrigger damage
  let (done, events) ← (step 64 prompted ⟨.player loser, .pickDiscardCard unwanted⟩).toOption
  return (prompted.zone (.player winner .deck)).isEmpty &&
    !(done.zone (.player loser .hand)).contains unwanted &&
    (done.zone (.player loser .hand)).contains retained &&
    events.any (fun | .discarded seat _ => seat == loser | _ => false) &&
    (damage.lifeOf opponent == (if hit then 22 else 30))

#guard [false, true].all fun accept => [false, true].all fun hit => wager accept hit == some true

end FabTest.RosettaHandAndWagerSimulations
