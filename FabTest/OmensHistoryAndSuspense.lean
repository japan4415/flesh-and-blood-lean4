module

import FabCards.OMN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.OmensHistoryAndSuspense

open Fab FabCards FabTest.CruSimulationFixtures

private def plain := WTR.WTR_203_R
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨plain :: cards⟩, turn := 5, phase := .actionPhase,
    active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 8 }

private def addDestruction (s : GameState) (owner : PlayerId) (kind : Subtype) : Option GameState := do
  let permanent : CardDef := {
    id := ⟨"Fixture destruction target"⟩
    front := { name := "Fixture destroyed card", types := [.action], subtypes := [kind] } }
  let registered := { s with cards := ⟨permanent :: s.cards.cards⟩ }
  let (before, id) ← placeCard registered owner .permanent permanent
  let (after, events) := destroyObjToGraveyard before id
  return queueRuleEventTriggers after events (before := some before)

private def respite (owner : PlayerId) (kind : Subtype) (increase : Int) : Option Bool := do
  let card := OMN.OMN_218_Y
  let s ← addDestruction (board [card]) owner kind
  let (s, hand) ← placeInHand s payer card
  let resolved ← runActions s (act (.playCard hand) :: passBoth)
  return resolved.lifeOf payer == 20 + increase

#guard respite payer .aura 3 == some true
#guard respite opponent .aura 2 == some true
#guard respite payer .item 2 == some true

private def aggression (destroyed : Bool) : Option Bool := do
  let card := OMN.OMN_216_R
  let s := board [card]
  let s ← if destroyed then addDestruction s payer .aura else some s
  let (s, attackingCard) ← placeInHand s payer plain
  let (s, reaction) ← placeInHand s payer card
  let queued ← runActions s [act (.playCard attackingCard)]
  let [target] := queued.zone .stack | none
  let announcing ← runActions queued [act (.playCard reaction)]
  let resolved ← runActions announcing (act (.pickObjectTarget target) :: passBoth ++ passBoth)
  let link ← resolved.combat.bind CombatChain.activeLink?
  return linkAttackPower resolved link == plain.front.power.getD 0 + (if destroyed then 4 else 2)

#guard [true, false].all fun destroyed => aggression destroyed == some true

private def excavation (recover auraDestroyed : Bool) : Option Bool := do
  let card := OMN.OMN_217_B
  let instant := OMN.OMN_218_Y
  let ponder := DYN.DYN_244
  let s := board [card, instant, ponder]
  let s ← if auraDestroyed then addDestruction s payer .aura else some s
  let (s, id) ← placeCard s payer .graveyard instant
  let (s, _) ← placeCard s payer .graveyard plain
  let (s, hand) ← placeInHand s payer card
  let deciding ← runActions s (act (.playCard hand) :: passBoth)
  let answer ← runActions deciding [act (.pickMay recover)]
  let resolved ← if recover then do
      let chosen ← runActions answer [act (.pickShuffleCard (some id)), act (.pickShuffleCard none)]
      runActions chosen [⟨.chance, .shuffleOrder (chosen.zone (.player payer .deck))⟩]
    else some answer
  return (resolved.zone (.player payer .deck)).any (fun id => (resolved.cardDefOf? id).any (·.id == instant.id)) == recover &&
    controlledPermanentCount resolved payer ponder.id == (if auraDestroyed then 1 else 0)

#guard [true, false].all fun recover => [true, false].all fun destroyed =>
  excavation recover destroyed == some true

private def feralInstinct : Bool :=
  let card := OMN.OMN_229_Y
  let s := board [card]
  let fromUs := { s with intimidatedOpponentsThisTurn := [payer] }
  let fromThem := { s with intimidatedOpponentsThisTurn := [opponent] }
  (modifiedCardPlayCost s payer card).resources == 3 &&
    (modifiedCardPlayCost fromUs payer card).resources == 0 &&
    (modifiedCardPlayCost fromThem payer card).resources == 3

#guard feralInstinct

private def tiara : Option Bool := do
  let card := SUP.SUP_272
  let aura := SUP.SUP_074_R
  let (s, gear) ← placeCard (board [card, aura]) payer .head card
  let (s, target) ← placeCard s payer .permanent aura
  let (s, other) ← placeCard s opponent .permanent aura
  let ready := { s with crowdResponsesThisTurn := [(payer, .cheer)] }
  let offered := availableActivations ready payer
  let ability := act (.activateAbility gear 0)
  let choosing ← runActions ready (ability :: passBoth)
  let done ← runActions choosing [act (.pickMode 0)]
  return !(availableActivations s payer).contains (gear, 0, none, none) &&
    offered.contains (gear, 0, none, none) && done.locate gear == none &&
    (done.obj? target).any (fun obj => obj.counterCount SUP.suspenseCounter == 1) &&
    (done.obj? other).any (fun obj => obj.counterCount SUP.suspenseCounter == 0)

#guard tiara == some true

end FabTest.OmensHistoryAndSuspense
