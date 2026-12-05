module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpgAnnexationArsenal

open Fab FabCards FabTest.CruSimulationFixtures

private def annexation := MPG.MPG_029_Y

private def guardian : CardDef := {
  id := ⟨"Annexation Guardian fixture"⟩
  front := {
    name := "Annexation Guardian fixture", types := [.hero], supertypes := [.class_ .guardian]
    intellect := some 4, life := some 30
    abilities := [.static_ none .self_ .extraArsenalWithFaceUpCard] } }

private def instant : CardDef := {
  id := ⟨"Public arsenal fixture"⟩
  front := {
    name := "Public arsenal fixture", types := [.instant], cost := some { resources := 1 }
    playEffect := some { body := .prim (.gainLife .controller (.const 2)) } } }

private def board : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[annexation, guardian, instant]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 6 }

private def arsenalAccess : Option Bool := do
  let (s, _) ← placeCard board opponent .hero guardian
  let (s, strike) ← placeInHand s payer annexation
  let (s, publicCard) ← placeCard s opponent .arsenal instant
  let (s, hiddenCard) ← placeCard s opponent .arsenal instant
  let s := updateSingleObject s hiddenCard (fun object => { object with faceDown := true })
  let attacking ← runActions s (⟨.player payer, .playCard strike⟩ :: passBoth ++ passBoth)
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let resolved ← resolveSingleTrigger hit
  let wealthy := resolved.setPool opponent { resources := 1 }
  let publicPlay : Action := ⟨.player payer, .playCard publicCard⟩
  let paid ← runActions resolved [publicPlay]
  let layer ← (paid.zone .stack).head?
  let finished ← runActions paid passBoth
  let opposingTurn := { wealthy with active := some opponent, turn := wealthy.turn + 1 }
  let nextOwnTurn := { opposingTurn.finishTurnEffects with active := some payer, turn := wealthy.turn + 2 }
  let expired := nextOwnTurn.finishTurnEffects
  return annexation.wfBool && hit.lifeOf opponent == 22 &&
    !(canPlayCard wealthy opponent publicCard) && canPlayCard wealthy opponent hiddenCard &&
    !canPlayCard wealthy payer hiddenCard && canPlayCard nextOwnTurn payer publicCard &&
    !canPlayCard expired payer publicCard &&
    (paid.obj? layer).any (fun card => card.owner == opponent && card.controller == payer) &&
    finished.lifeOf payer == 32 && finished.lifeOf opponent == 22 &&
    ((finished.zone (.player opponent .graveyard)).any fun id => (finished.cardDefOf? id).any (·.id == instant.id)) &&
    (finished.poolOf payer).resources == 0

#guard arsenalAccess == some true

end FabTest.MpgAnnexationArsenal
