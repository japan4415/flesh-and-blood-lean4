module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SpiritOfEirina

open Fab FabCards FabTest.CruSimulationFixtures

private def spirit := DYN.DYN_066_Y
private def ascension := MON.MON_034_Y
private def halo := MON.MON_061
private def charge := MON.MON_045_R
private def drawCard := DYN.DYN_082_R

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[spirit, ascension, halo, charge, drawCard]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩

private def arenaInsteadOfSoul (s : GameState) : Bool :=
  (s.zone (.player payer .soul)).isEmpty && !s.cardsEnteredSoulThisTurn.contains payer &&
    (s.zone (.player payer .permanent)).any (fun id => (s.cardDefOf? id).any (·.id == spirit.id))

private def chargeReplacesPlacement : Option Bool := do
  let (s, payment) ← placeInHand board payer spirit
  let (s, attack) ← placeInHand s payer charge
  let choosing ← runActions s [act (.playCard attack), act (.pickMay true)]
  let (paid, events) ← (step 64 choosing (act (.pickHandCostCard payment))).toOption
  let [entered] := paid.zone (.player payer .permanent) | none
  let [layer] := paid.zone .stack | none
  return spirit.wfBool && arenaInsteadOfSoul paid && paid.chargedThisTurn.count payer == 1 &&
    events.contains (.moved payment entered (.player payer .hand) (.player payer .permanent)) &&
    events.contains (.charged payer entered) &&
    (paid.layerMeta.get? layer.n).any (fun info => info.chargedColor == some .yellow && info.chargedForPlay)

private def haloStillDraws : Option Bool := do
  let (s, source) ← placeCard board payer .head halo
  let (s, payment) ← placeInHand s payer spirit
  let (s, _) ← placeCard s payer .deck drawCard
  let choosing ← runActions s (act (.activateAbility source 0 none) :: passBoth)
  let resolved ← runActions choosing [act (.pickShuffleCard (some payment)), act (.pickShuffleCard none)]
  return arenaInsteadOfSoul resolved && !resolved.chargedThisTurn.contains payer &&
    (resolved.zone (.player payer .hand)).any (fun id => (resolved.cardDefOf? id).any (·.id == drawCard.id))

private def timingPermission : Option Bool := do
  let (s, source) ← placeCard board payer .permanent spirit
  let (ready, card) ← placeInHand s payer ascension
  let offTurn := { ready with active := some opponent }
  let played ← runActions offTurn [act (.playCard card true)]
  let [layer] := played.zone .stack | none
  let (gone, _) ← moveObj offTurn source (.player payer .graveyard)
  let hidden := updateSingleObject offTurn source (fun obj => { obj with faceDown := true })
  let normal ← runActions ready [act (.playCard card)]
  return (played.layerMeta.get? layer.n).any (·.playedAsInstant) &&
    (played.poolOf payer).actionPoints == 1 && (normal.poolOf payer).actionPoints == 0 &&
    (runActions offTurn [act (.playCard card)]).isNone &&
    (runActions gone [act (.playCard card true)]).isNone &&
    (runActions hidden [act (.playCard card true)]).isNone

#guard chargeReplacesPlacement == some true
#guard haloStillDraws == some true
#guard timingPermission == some true

end FabTest.SpiritOfEirina
