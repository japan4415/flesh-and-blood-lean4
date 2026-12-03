module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.FilteredActivationPayment

open Fab FabCards FabTest.CruSimulationFixtures

private def cap := PEN.PEN_057
private def ponder := DYN.DYN_244

private def fixture (evo : Bool) (pitch : Nat) : CardDef :=
  let name := "Sparkcap payment fixture " ++ toString (evo, pitch)
  { id := ⟨name⟩
    front := {
      name
      types := if evo then [.action, .equipment] else [.action]
      subtypes := if evo then [.evo, .chest] else []
      pitch := some pitch } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[cap, ponder] ++ cards⟩, active := some payer, turn := 2
    turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def hand := Zone.player payer .hand
private def pitchZone := Zone.player payer .pitch

private def spark (taxed : Bool) : Option Bool := do
  let evo := fixture true 3
  let ordinary := fixture false 2
  let (s, source) ← placeCard (board [evo, ordinary]) payer .head cap
  let s := if taxed then
    applyChainLinkMod s opponent source [] (.player (.seated payer)) (.modifyCost 2) .thisTurn
    else s
  let (alone, normal) ← placeInHand s payer ordinary
  let (ready, chosen) ← placeInHand alone payer evo
  let start := act (.activateAbility source 0)
  let alreadyTapped := updateSingleObject ready source (fun object => { object with tapped := true })
  let picking ← runActions ready [start]
  let cancelled ← runActions picking [act .cancelPlay]
  let reserved ← runActions picking [act (.pickHandCostCard chosen)]
  let paid ← if taxed then runActions reserved [act (.pitchCard normal)] else some reserved
  let resolved ← runActions paid passBoth
  let [banished] := resolved.zone (.player payer .banished) | none
  return cap.wfBool && !(legalActions alone).contains start && !(legalActions alreadyTapped).contains start &&
    (legalActions ready).contains start &&
    (legalActions picking).contains (act (.pickHandCostCard chosen)) &&
    !(legalActions picking).contains (act (.pickHandCostCard normal)) &&
    !(legalActions reserved).contains (act (.pitchCard chosen)) &&
    cancelled.zone hand == ready.zone hand && cancelled.activeEffects == ready.activeEffects &&
    cancelled.poolOf payer == ready.poolOf payer && (cancelled.obj? source).any (!·.tapped) &&
    (paid.obj? source).any (·.tapped) && paid.playRollback.isNone &&
    (paid.poolOf payer).actionPoints == 0 && (resolved.zone pitchZone).length == (if taxed then 1 else 0) &&
    (resolved.cardDefOf? banished).any (·.id == evo.id) && (resolved.obj? banished).any (!·.faceDown) &&
    controlledPermanentCount paid payer ponder.id == 0 &&
    controlledPermanentCount resolved payer ponder.id == 1

#guard [false, true].all fun taxed => spark taxed == some true

private def cannotPitchThePayment : Option Bool := do
  let evo := fixture true 3
  let (s, source) ← placeCard (board [evo]) payer .head cap
  let (s, _) ← placeInHand s payer evo
  let taxed := applyChainLinkMod s opponent source [] (.player (.seated payer))
    (.modifyCost 2) .thisTurn
  return !(legalActions taxed).contains (act (.activateAbility source 0))

#guard cannotPitchThePayment == some true

end FabTest.FilteredActivationPayment
