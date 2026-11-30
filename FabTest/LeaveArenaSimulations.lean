module

import FabCards.OMN
import FabCards.PEN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.LeaveArenaSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let funded := ((start.setLife payer 20).setLife opponent 20).setPool payer
    { resources := 4, actionPoints := 2 }
  funded.setPool opponent { resources := 4 }

private def play (start : GameState) (card : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand start payer card
  runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)

private def stackTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]

private def shelter (sigil token : CardDef) : Option Bool := do
  let bolt := FabCards.OMN.OMN_106_R
  let entered ← play (board [sigil, bolt, token]) sigil
  let [oldId] ← some (entered.zone (.player payer .permanent)) | none
  let (prepared, spell) ← placeInHand entered opponent bolt
  let announce : List Action := [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard spell⟩,
    ⟨.player opponent, .pickHeroTarget payer⟩, ⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
  let queued ← runActions prepared announce
  let [trigger] ← some queued.pendingTriggers | none
  let stacked ← stackTrigger queued
  let after ← runActions stacked passBoth
  let [created] ← some (after.zone (.player payer .permanent)) | none
  return trigger.source == oldId && (queued.obj? oldId).isNone &&
    trigger.sourceLki.cardId == some sigil.id &&
    (after.cardDefOf? created).any (·.id == token.id) &&
    after.lifeOf payer == 18

#guard shelter FabCards.ROS.ROS_045_B FabCards.ELE.ELE_109 == some true
#guard shelter FabCards.ROS.ROS_088_B FabCards.ELE.ELE_110 == some true

private def fate : Option Bool := do
  let future := FabCards.PEN.PEN_119_B
  let sigil := FabCards.PEN.PEN_120
  let reveal := FabCards.OMN.OMN_106_R
  let tokens ← play (board [future, sigil, reveal]) future
  let [oldId] ← some (tokens.zone (.player payer .permanent)) | none
  let (decked, _) ← placeCard tokens payer .deck reveal
  let (phase, _) ← (advance 64 { decked with pending := [.actionPhaseStart payer] } []).toOption
  let destroy ← stackTrigger phase
  let queued ← runActions destroy passBoth
  let [departure] ← some queued.pendingTriggers | none
  let stacked ← stackTrigger queued
  let opt ← runActions stacked passBoth
  let .chooseOpt player top _ _ _ :: _ := opt.pending | none
  return departure.source == oldId && departure.sourceLki.cardId == some sigil.id &&
    (opt.cardDefOf? top).any (·.id == reveal.id) && player == payer &&
    (opt.zone (.player payer .permanent)).isEmpty

#guard fate == some true

private def activationDeparture : Option Bool := do
  let before := FabCards.PEN.PEN_120
  let ability := Ability.activated .instant false {} [{ cost := .destroySelf }]
    none false { body := .nop }
  let sigil := { before with front := { before.front with abilities := ability :: before.front.abilities } }
  let (ready, id) ← placeCard (board [sigil]) payer .permanent sigil
  let after ← runActions ready [⟨.player payer, .activateAbility id 0 none⟩]
  let [trigger] ← some after.pendingTriggers | none
  return trigger.source == id && trigger.sourceLki.cardId == some sigil.id &&
    (after.zone (.player payer .permanent)).isEmpty

#guard activationDeparture == some true

end FabTest.LeaveArenaSimulations
