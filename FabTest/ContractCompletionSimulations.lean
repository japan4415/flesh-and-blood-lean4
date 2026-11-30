module

import FabCards.MPA
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.ContractCompletionSimulations

open Fab FabTest.CruSimulationFixtures FabCards.MPA

private def arakni := FabCards.DYN.Meta.DYN_114_meta
private def uzuri := FabCards.OUT.Meta.OUT_002_meta
private def silver := FabCards.EVR.EVR_195
private def frailty := FabCards.OUT.OUT_235

private def victim (isAssassin : Bool) : CardDef :=
  { id := ⟨"contract-completion-victim"⟩
    front := {
      name := "Public match fixture"
      types := [.action], cost := some { actionPoints := 1, resources := 1 }
      supertypes := if isAssassin then [.class_ .assassin] else [.generic] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨silver :: frailty :: cards⟩, active := some payer, turn := 4
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 12, actionPoints := 5 }

private def attackAndHit (s : GameState) (attack : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer attack
  let defend ← runActions s (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  runActions defend (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def stack (s : GameState) (triggers : List PendingTrigger) : Option GameState :=
  runActions s (⟨.player payer, .pickTriggerStart payer⟩ ::
    triggers.map fun trigger => ⟨.player trigger.controller, .pickTrigger trigger.id⟩)

private def resolve (s : GameState) : Option GameState := do
  let stacked ← stack s s.pendingTriggers
  runActions stacked (s.pendingTriggers.flatMap fun _ => passBoth)

private def arakniGate (attack : CardDef) (isArakni isAssassin : Bool) : Option Bool := do
  let hero := if isArakni then arakni else uzuri
  let top := victim isAssassin
  let (s, _) ← placeCard (board [hero, attack, top]) payer .hero hero
  let (s, _) ← placeCard s opponent .deck top
  let hit ← attackAndHit s attack
  let chosen ← resolve hit
  let fulfills := isArakni && isAssassin
  let paid ← if fulfills then resolve chosen else some chosen
  return (paid.zone (.player opponent .banished)).length == (if isArakni then 1 else 0) &&
    controlledPermanentCount paid payer silver.id == (if fulfills then 1 else 0)

#guard [MPA_070_R, MPA_071_Y, MPA_072_B].all fun card =>
  arakniGate card true true == some true && arakniGate card true false == some true &&
    arakniGate card false true == some true

private def rewards : Option Bool := do
  let attack := FabCards.DYN.DYN_124_R
  let top := victim false
  let (s, _) ← placeCard (board [arakni, attack, top, MPA_013, MPA_016, MPA_066_B, MPA_067_B]) payer .hero arakni
  let (s, head) ← placeCard s payer .head MPA_013
  let (s, legs) ← placeCard s payer .legs MPA_016
  let (s, serums) ← placeCard s payer .permanent MPA_066_B
  let (s, valuables) ← placeCard s payer .permanent MPA_067_B
  let heads : Action := ⟨.player payer, .activateAbility head 0 none⟩
  let foot : Action := ⟨.player payer, .activateAbility legs 0 none⟩
  let first ← runActions s (heads :: passBoth)
  let ready ← runActions first (foot :: passBoth)
  let (loaded, _) ← placeCard ready opponent .deck top
  let offered ← attackAndHit loaded attack >>= resolve
  let resolved ← resolve offered
  let settled ← runActions resolved passBoth
  let (second, _) ← placeCard settled opponent .deck top
  let later ← attackAndHit second attack >>= resolve
  let completed ← resolve later
  return offered.pendingTriggers.length == 5 &&
    (resolved.poolOf payer).actionPoints == (offered.poolOf payer).actionPoints + 2 &&
    (resolved.obj? serums).isNone && (resolved.obj? valuables).isNone &&
    controlledPermanentCount resolved payer silver.id == 4 &&
    later.pendingTriggers.length == 4 && controlledPermanentCount completed payer silver.id == 8 &&
    (completed.poolOf payer).actionPoints == (later.poolOf payer).actionPoints

#guard rewards == some true

private def vest (accept : Bool) : Option Bool := do
  let attack := FabCards.DYN.DYN_124_R
  let top := victim false
  let (s, _) ← placeCard (board [uzuri, attack, top, MPA_014]) payer .hero uzuri
  let (s, armor) ← placeCard s payer .chest MPA_014
  let (s, _) ← placeCard s opponent .deck top
  let offered ← attackAndHit s attack >>= resolve
  let rewards := offered.pendingTriggers.filter (·.source != armor)
  let equipment := offered.pendingTriggers.filter (·.source == armor)
  let layers ← stack offered (rewards ++ equipment)
  let waiting ← runActions layers passBoth
  let answered ← runActions waiting [⟨.player payer, .pickMay accept⟩]
  let resolved ← runActions answered passBoth
  return (resolved.obj? armor).isNone == accept &&
    (resolved.poolOf payer).resources == (offered.poolOf payer).resources + (if accept then 2 else 0) &&
    controlledPermanentCount resolved payer silver.id == 1

#guard vest true == some true
#guard vest false == some true

private def sickIntent (protect : Bool) : Option Bool := do
  let (s, mask) ← placeCard (board [MPA_027_R, AMO_003]) opponent .head AMO_003
  let protective : ContinuousEffect :=
    { id := s.nextTimestamp, source := mask, controller := opponent, target := .player opponent
      op := .cantCreateDiseaseTokens, timestamp := ⟨s.nextTimestamp⟩ }
  let ready := if protect then { s with activeEffects := [protective], nextTimestamp := s.nextTimestamp + 1 }
    else s
  let picked ← attackAndHit ready MPA_027_R >>= resolve
  let (infected, events) ← (step 64 picked ⟨.player payer, .pickMode 0⟩).toOption
  let awarded ← if protect then some infected else resolve infected
  return events.contains (.tokenCreated payer opponent frailty.id) == !protect &&
    controlledPermanentCount awarded opponent frailty.id == (if protect then 0 else 1) &&
    controlledPermanentCount awarded payer silver.id == (if protect then 0 else 1) &&
    (if protect then infected.pendingTriggers.isEmpty else infected.pendingTriggers.length == 1)

#guard sickIntent false == some true
#guard sickIntent true == some true

end FabTest.ContractCompletionSimulations
