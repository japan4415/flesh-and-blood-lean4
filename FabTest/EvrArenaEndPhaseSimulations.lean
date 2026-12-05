module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrArenaEndPhaseSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool payer { resources := 6, actionPoints := 5 }

private def actionCard (name : String) (attack : Bool) (power : Int := 2) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := if attack then [.attack] else [],
               power := some power, defense := some 3, cost := some { actionPoints := 1 },
               keywords := [.goAgain] } }

private def beginAttacking (s : GameState) (card : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard card⟩ :: (passBoth ++ passBoth))

private def hitWindow (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def performTriggerSelection (s : GameState) : Option GameState := do
  let trigger ← s.pendingTriggers.head?
  runActions s [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]

private def countNamed (s : GameState) (zone : Zone) (name : String) : Nat :=
  (s.zone zone).countP fun id => (s.objectFace? id).any (·.name == name)

private def mask (accepts : Bool) : Option Bool := do
  let small := actionCard "Test eligible Mask attack" true 2
  let big := actionCard "Test too much power" true 3
  let other := actionCard "Test card without attack subtype" false 2
  let (armed, mask) ← placeCard (board [small, big, other, EVR_037]) payer .head EVR_037
  let (stocked, eligible) ← placeCard armed payer .deck small
  let (stocked, tooBig) ← placeCard stocked payer .deck big
  let (stocked, notAttack) ← placeCard stocked payer .deck other
  let (ready, attack) ← placeInHand stocked payer small
  let dealt ← beginAttacking ready attack >>= hitWindow
  let offered ← resolveSingleTrigger dealt
  let chosen ← runActions offered [⟨.player payer, .pickMay accepts⟩]
  if !accepts then
    return chosen.locate mask == some (.player payer .head) && (chosen.zone (.player payer .banished)).isEmpty
  let select (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let choices := legalActions chosen
  let shuffling ← runActions chosen [select (some eligible), select none]
  let finished ← runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone (.player payer .deck)).reverse⟩]
  let result ← (finished.zone (.player payer .banished)).head?
  return choices.contains (select (some eligible)) && !(choices.contains (select (some tooBig))) &&
    !(choices.contains (select (some notAttack))) && finished.locate mask == none &&
    hasBanishedPlayPermission finished payer result && !hasBanishedPlayPermission finished.finishTurnEffects payer result

#guard [true, false].all fun accepts => mask accepts == some true

private def destroyFromEffect (s : GameState) (source target : ObjId) : Option GameState :=
  let work := Frame.run payer source false [] [.prim (.destroy (.declared target))]
  let state := { s with pending := work :: .flushTriggers :: s.pending }
  (advance 64 state []).toOption.map Prod.fst

private def simpleAura (name : String) (isToken illusionist : Bool) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := if isToken then [.token] else [.action], subtypes := [.aura],
               supertypes := if illusionist then [.class_ .illusionist] else [.generic] } }

private def haze (isToken illusionist : Bool) : Option Bool := do
  let spectral := FabCards.MON.Meta.MON_104_meta
  let aura := simpleAura "Test possible Haze Bending event" isToken illusionist
  let (withHaze, source) ← placeCard (board [EVR_141_B, spectral, aura]) payer .permanent EVR_141_B
  let (ready, target) ← placeCard withHaze payer .permanent aura
  let first ← destroyFromEffect ready source target
  let qualifies := !isToken && illusionist
  let settled ← if qualifies then resolveSingleTrigger first else some first
  let second ← destroyFromEffect settled source source
  let done ← if qualifies then some second else resolveSingleTrigger second
  return first.pendingTriggers.length == (if qualifies then 1 else 0) &&
    second.pendingTriggers.length == (if qualifies then 0 else 1) &&
    countNamed done (.player payer .permanent) "Spectral Shield" == 1

#guard [true, false].all fun token => [true, false].all fun illusionist =>
  haze token illusionist == some true

private def ironhide : Option Bool := do
  let attack := actionCard "Test Ironhide attack action" true
  let ordinary := actionCard "Test Ironhide non-attack" false
  let (withPotion, potion) ← placeCard (board [attack, ordinary, EVR_186_B]) payer .permanent EVR_186_B
  let (held, yours) ← placeInHand withPotion payer attack
  let (other, theirs) ← placeInHand held opponent attack
  let (ready, otherCard) ← placeInHand other payer ordinary
  let swapped := updateSingleObject (updateSingleObject ready yours (fun card => { card with controller := opponent }))
    theirs (fun card => { card with controller := payer })
  let buffed ← runActions swapped (⟨.player payer, .activateAbility potion 0⟩ :: passBoth)
  let expired := buffed.finishTurnEffects
  return objEffectiveDefense buffed yours == some 4 && objEffectiveDefense buffed theirs == some 3 &&
    objEffectiveDefense buffed otherCard == some 3 && objEffectiveDefense expired yours == some 3

#guard ironhide == some true

private def revel (otherAction attackPlayed : Bool) : Option Bool := do
  let attack := actionCard "Test other attack played before Revel" true
  let blessing := actionCard "Test other non-attack action played before Revel" false
  let runes := FabCards.ARC.ARC_112
  let (withRevel, revel) ← placeInHand (board [EVR_106_R, attack, blessing, runes]) payer EVR_106_R
  let withOther ← if otherAction then do
    let (stocked, spell) ← placeInHand withRevel payer blessing
    runActions stocked (⟨.player payer, .playCard spell⟩ :: passBoth)
  else some withRevel
  let ready ← if attackPlayed then do
    let (stocked, strike) ← placeInHand withOther payer attack
    let hit ← beginAttacking stocked strike >>= hitWindow
    runActions hit (passBoth ++ passBoth)
  else some withOther
  let resolved ← runActions ready (⟨.player payer, .playCard revel⟩ :: passBoth)
  let firstCount := countNamed resolved (.player payer .permanent) "Runechant"
  let own := createTokens resolved payer runes.id 1
  let readyEnd := createTokens own opponent runes.id 1
  let (endState, _) ← (advance 64 (beginEndPhase readyEnd payer []) []).toOption
  let cleaned ← performTriggerSelection endState
  return firstCount == (if attackPlayed && otherAction then 4 else 0) &&
    countNamed cleaned (.player payer .permanent) "Runechant" == 0 &&
    countNamed cleaned (.player opponent .permanent) "Runechant" == 1

#guard [true, false].all fun other => [true, false].all fun attack => revel other attack == some true

private def balance (behind : Bool) : Option Bool := do
  let load := actionCard "Test top of deck for Talisman of Balance" true
  let (present, source) ← placeCard (board [load, EVR_188_B]) payer .permanent EVR_188_B
  let (stocked, _) ← placeCard present payer .deck load
  let ready ← if behind then (placeCard stocked opponent .arsenal load).map Prod.fst else some stocked
  let (due, _) ← (advance 64 (beginEndPhase ready payer []) []).toOption
  let ended ← performTriggerSelection due
  let arsenal := ended.zone (.player payer .arsenal)
  return (ended.locate source).isNone == behind && arsenal.length == (if behind then 1 else 0) &&
    arsenal.all fun id => (ended.obj? id).any (·.faceDown)

#guard [true, false].all fun behind => balance behind == some true

end FabTest.EvrArenaEndPhaseSimulations
