module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.BoostBanishTriggerSimulations

open Fab FabTest.CruSimulationFixtures

private def driver : CardDef :=
  let existing := FabCards.ARC.ARC_036_R
  { existing with front := { existing.front with abilities := [] } }
private def attack := FabCards.EVO.EVO_192_R

private def board (payload : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0],
      cards := ⟨[driver, attack, payload]⟩ }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 10 }

private def steam (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .steam)).getD 0

private def boostTrigger (payload : CardDef) (pay : Bool) : Option Bool := do
  let (s, ownFirst) ← placeCard (board payload) payer .permanent driver
  let (s, ownSecond) ← placeCard s payer .permanent driver
  let (s, theirDriver) ← placeCard s opponent .permanent driver
  let (s, top) ← placeCard s payer .deck payload
  let (s, src) ← placeInHand s payer attack
  let paid ← runActions s [⟨.player payer, .playCard src⟩, ⟨.player payer, .pickMay pay⟩]
  if pay then
    let [trigger] ← some paid.pendingTriggers | none
    let choices ← runActions paid ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    let slots := (legalActions choices).filter fun action =>
      match action.kind with
      | .pickMode _ => true
      | _ => false
    let select (i : Nat) : Action := ⟨.player payer, .pickMode i⟩
    let first ← runActions choices [select 0]
    let second ← runActions choices [select 1]
    return !((paid.zone (.player payer .deck)).contains top) &&
      (paid.locate trigger.source == some (.player payer .banished)) &&
      slots.length == 2 && slots.contains (select 0) && slots.contains (select 1) &&
      !(slots.contains (select 2)) &&
      steam first theirDriver == steam s theirDriver && steam second theirDriver == steam s theirDriver &&
      (steam first ownFirst + steam first ownSecond == steam s ownFirst + steam s ownSecond + 1) &&
      (steam second ownFirst + steam second ownSecond == steam s ownFirst + steam s ownSecond + 1) &&
      steam first ownFirst != steam second ownFirst
  else
    return paid.pendingTriggers.isEmpty && (paid.zone (.player payer .deck)).contains top &&
      steam paid ownFirst == steam s ownFirst && steam paid ownSecond == steam s ownSecond

#guard [FabCards.DYN.DYN_101_R, FabCards.DYN.DYN_102_Y, FabCards.DYN.DYN_103_B,
        FabCards.EVO.EVO_177_R, FabCards.EVO.EVO_178_Y, FabCards.EVO.EVO_179_B].all fun card =>
  boostTrigger card true == some true && boostTrigger card false == some true

private def ordinaryBanish : Option Bool := do
  let card := FabCards.DYN.DYN_101_R
  let (s, id) ← placeCard (board card) payer .permanent driver
  let (s, top) ← placeCard s payer .deck card
  let prepared := { s with pending := [.run payer id false [] [.prim (.banish (.declared top) false)]] }
  let (turned, _) ← microStep prepared
  return turned.pendingTriggers.isEmpty && steam turned id == steam s id

#guard ordinaryBanish == some true

end FabTest.BoostBanishTriggerSimulations
