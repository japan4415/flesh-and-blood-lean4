module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoEquippedThresholdSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def gear : CardDef :=
  { id := ⟨"Threshold Evo"⟩
    front := { name := "Threshold Evo", types := [.equipment], subtypes := [.evo], defense := some 1 } }

private def blocker : CardDef :=
  { id := ⟨"Threshold defender"⟩
    front := { name := "Threshold defender", types := [.action], defense := some 2 } }

private def extraArsenal : CardDef :=
  { id := ⟨"Threshold extra arsenal"⟩
    front := {
      name := "Threshold extra arsenal"
      types := [.equipment]
      subtypes := [.legs]
      abilities := [.static_ none .self_ .extraArsenalWithFaceUpCard] } }

private def hero : CardDef :=
  { id := ⟨"Threshold hero"⟩
    front := { name := "Threshold hero", types := [.hero], intellect := some 4, life := some 30 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [gear, blocker, extraArsenal, hero]⟩, active := some payer,
    phase := .actionPhase, turn := 5, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 10 }

private def install (s : GameState) (count : Nat) : Option GameState :=
  ([ZoneKind.head, .chest, .arms, .legs].take count).foldlM (fun state slot =>
    (placeCard state payer slot gear).map Prod.fst) s

private def play (card : ObjId) : Action := ⟨.player payer, .playCard card⟩
private def block (card : ObjId) : Action := ⟨.player opponent, .defendCard card⟩
private def done : Action := ⟨.player opponent, .defendDone⟩

private def attackThresholds (card : CardDef) (count : Nat) : Option Bool := do
  let s ← install (board [card]) count
  let (s, id) ← placeInHand s payer card
  let paid ← runActions s [play id]
  let layer ← (paid.zone .stack).head?
  let chars ← paid.characteristics layer
  let attacking ← runActions paid (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let damaged ← runActions attacking (done :: passBoth ++ passBoth)
  let power := if count == 4 then 9 else 6
  return (paid.poolOf payer).resources == (if count ≥ 2 then 7 else 4) &&
    chars.power == some (Int.ofNat power) && linkAttackPower attacking link == power &&
    linkHasKeyword attacking link .overpower == (count ≥ 3) &&
    damaged.pendingTriggers.length == (if count ≥ 1 then 1 else 0)

#guard [EVO_054_R, EVO_055_R, EVO_056_R].all fun card =>
  (List.range 5).all fun count => attackThresholds card count == some true

private def hitReward (card : CardDef) : Option Bool := do
  let s ← install (board [card]) 1
  let (s, attacking) ← placeInHand s payer card
  let (s, defender) ← placeInHand s opponent blocker
  let (s, equipment) ← placeCard s opponent .head gear
  let (s, _) ← placeCard s opponent .legs extraArsenal
  let (s, discard) ← placeInHand s opponent blocker
  let (s, spare) ← placeInHand s opponent blocker
  let (s, arsenal) ← placeCard s opponent .arsenal blocker
  let (s, _) ← placeCard s opponent .arsenal blocker
  let s := updateSingleObject s arsenal (fun obj => { obj with faceDown := true })
  let defending ← runActions s (play attacking :: passBoth ++ passBoth)
  let blocked ← runActions defending [block defender, block equipment]
  let damaged ← runActions blocked (done :: passBoth ++ passBoth)
  let reward ← resolveSingleTrigger damaged
  let resolved ← if card.id == EVO_055_R.id then
      runActions reward [⟨.player opponent, .pickDiscardCard discard⟩]
    else some reward
  let graveyard := resolved.zone (.player opponent .graveyard)
  let chain := resolved.zone .combatChain
  return damaged.lifeOf opponent == 27 &&
    graveyard.length == (if card.id == EVO_055_R.id then 1 else 2) &&
    chain.length == (if card.id == EVO_054_R.id then 1 else 3) &&
    (resolved.zone (.player opponent .arsenal)).length == (if card.id == EVO_056_R.id then 0 else 2) &&
    resolved.locate spare == some (.player opponent .hand) &&
    (resolved.locate discard).isNone == (card.id == EVO_055_R.id)

#guard [EVO_054_R, EVO_055_R, EVO_056_R].all fun card => hitReward card == some true

private def leveler (count : Nat) : Option Bool := do
  let s ← install (board [EVO_009]) count
  let (s, weapon) ← placeCard s payer .weapon EVO_009
  let fire : Action := ⟨.player payer, .attackWeapon weapon⟩
  if count == 0 then return !(legalActions s).contains fire
  let paid ← runActions s [fire]
  let attacking ← runActions paid (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let stripped := (s.equippedCardIds payer).foldl
    (fun current id => if id == weapon then current else (destroyObject current id).1) attacking
  return (paid.poolOf payer).resources == (if count ≥ 2 then 9 else 7) &&
    linkAttackPower attacking link == (if count ≥ 4 then 3 else 2) &&
    linkHasKeyword attacking link .goAgain == (count ≥ 3) &&
    linkAttackPower stripped link == 2 && !linkHasKeyword stripped link .goAgain

#guard (List.range 5).all fun count => leveler count == some true

private def mindfield : Option Bool := do
  let (s, _) ← placeCard (board [EVO_243_B]) payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, id) ← placeInHand s payer EVO_243_B
  let applied ← runActions s (play id :: passBoth)
  let (upkeep, _) ← (advance 64 { applied with pending := [.startPhaseWork payer, .priority payer 0] } []).toOption
  let [trigger] := upkeep.pendingTriggers | none
  let removed ← runActions upkeep [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  return applied.intellectOf payer == 3 && applied.intellectOf opponent == 3 &&
    removed.intellectOf payer == 4 && removed.intellectOf opponent == 4 &&
    (removed.zone (.player payer .permanent)).isEmpty

#guard mindfield == some true

end FabTest.EvoEquippedThresholdSimulations
