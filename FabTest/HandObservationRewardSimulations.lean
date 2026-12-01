module

import FabCards.DYN
import FabCards.EVR
import FabCards.HNT
import FabCards.MST
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.EVR
meta import FabCards.HNT
meta import FabCards.MST
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.HandObservationRewardSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def fixture (label : String) (types : List CardType) (power defense : Option Int) : CardDef :=
  { id := ⟨"hand-reward-fixture-" ++ label⟩, front := { name := label, types, power, defense } }

private def absent := fixture "Absent" [.instant] none none
private def zero := fixture "Zero" [.action] (some 6) (some 0)
private def reaction := fixture "Reaction" [.attackReaction] (some 7) (some 3)

private def board (card : CardDef) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[card, absent, zero, reaction]⟩, active := some payer, turn := 6,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def weakest : Option Bool := do
  let card := MST.MST_192_R
  let (s, hidden) ← placeInHand (board card) opponent absent
  let (s, zeroID) ← placeInHand s opponent zero
  let (s, _) ← placeCard s payer .deck reaction
  let [.triggered _ _ _ _ effect] := card.front.abilities | none
  let .prim body := effect.body.bindDefendingHero opponent | none
  let (next, events, queue) := execPrim s payer ⟨0⟩ [] body
  let [.chooseShuffleCards viewer 1 [eligible] [] false (some selection)] := queue | none
  let selecting := { next with pending := queue ++ next.pending }
  let choice : Action := ⟨.player payer, .pickShuffleCard (some hidden)⟩
  let selected ← runActions selecting [choice]
  let (finished, log) ← (step 64 selected ⟨.player payer, .pickShuffleCard none⟩).toOption
  return viewer == payer && eligible == hidden && selection.viewedCards == some [zeroID, hidden] &&
    events.isEmpty && !(legalActions selecting).contains ⟨.player payer, .pickShuffleCard (some zeroID)⟩ &&
    (finished.zone (.player opponent .hand)) == [zeroID] &&
    (finished.zone (.player payer .hand)).length == 1 &&
    log.any (fun event => match event with | .discarded owner _ => owner == opponent | _ => false)

#guard weakest == some true

private def fullHand (card : CardDef) (redraw : Bool) : Option Bool := do
  let (s, a) ← placeInHand (board card) opponent absent
  let (s, b) ← placeInHand s opponent zero
  let (s, c) ← placeInHand s opponent reaction
  let (s, _) ← placeCard s opponent .deck absent
  let (s, _) ← placeCard s opponent .deck zero
  let [.triggered _ _ _ _ effect] := card.front.abilities | none
  let .prim body := effect.body.bindDefendingHero opponent | none
  let (changed, events, frames) := execPrim s payer ⟨0⟩ [] body
  let (settled, _) ← (advance 64 { changed with pending := frames ++ changed.pending } []).toOption
  return events.contains (.revealed opponent a absent.id) &&
    events.contains (.revealed opponent b zero.id) && events.contains (.revealed opponent c reaction.id) &&
    (settled.zone (.player opponent .graveyard)).length == 2 &&
    (settled.zone (.player opponent .hand)).length == (if redraw then 3 else 1) &&
    settled.lifeOf opponent == (if redraw then 30 else 28)

#guard fullHand EVR.EVR_088_R false == some true
#guard fullHand PEN.PEN_128_R true == some true

private def cloth (card : CardDef) (revealsReaction : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let candidate := if revealsReaction then reaction else zero
  let (s, material) ← placeInHand s opponent candidate
  let declared ← runActions s [⟨.player payer, .playCard id⟩,
    ⟨.player payer, .pickHeroTarget opponent⟩, ⟨.player payer, .pass⟩]
  let (resolved, log) ← (step 64 declared ⟨.player opponent, .pass⟩).toOption
  return (isPlayerMarked resolved opponent == revealsReaction) && !isPlayerMarked resolved payer &&
    log.contains (.revealed opponent material candidate.id) && !(resolved.activeEffects.isEmpty)

#guard [HNT.HNT_202_R, HNT.HNT_203_Y, HNT.HNT_204_B].all fun card =>
  cloth card true == some true && cloth card false == some true

end FabTest.HandObservationRewardSimulations
