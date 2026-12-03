module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.GraveyardFacing

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Graveyard trigger test attack"⟩
    front := {
      name := "Graveyard trigger test attack", types := [.action], subtypes := [.attack]
      power := some 7, defense := some 3, cost := some { actionPoints := 1 } } }

private def ordinaryWatery : CardDef :=
  { attack with
    id := ⟨"Keyword-only Watery Grave attack"⟩
    front := { attack.front with name := "Keyword-only Watery Grave attack", keywords := [.wateryGrave] } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, ordinaryWatery, card]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 8, actionPoints := 3 }
  s.setPool opponent { resources := 8 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def defending (explicit : Bool) : Option Bool := do
  let card := if explicit then PEN.PEN_158_Y else ordinaryWatery
  let (s, fromHand) ← placeInHand (board card) payer attack
  let (s, defense) ← placeInHand s opponent card
  let entering ← runActions s (act (.playCard fromHand) :: passBoth ++ passBoth)
  let guarding ← if explicit then
      runActions entering ([defAct .defendDone] ++ passBoth ++
        [act .pass, defAct (.playCard defense)] ++ passBoth.reverse)
    else runActions entering [defAct (.defendCard defense), defAct .defendDone]
  let ready ← if explicit then some guarding else runActions guarding passBoth
  let defendingLink ← ready.combat.bind CombatChain.activeLink?
  let [deployed] := defendingLink.defending | none
  let afterHit ← runActions ready passBoth
  let closed ← runActions afterHit (passBoth ++ passBoth)
  let zone := Zone.player opponent .graveyard
  let current ← (closed.zone zone).find? fun id => (closed.cardDefOf? id).any (·.id == card.id)
  if !explicit then return (closed.obj? current).any (!·.faceDown) && closed.pendingTriggers.isEmpty
  let [trigger] := closed.pendingTriggers | none
  let pending ← runActions closed [act (.pickTriggerStart opponent), defAct (.pickTrigger trigger.id)]
  let resolved ← runActions pending passBoth
  let moved := (moveRuleObj pending current (.player opponent .banished)).map Prod.fst
  let withoutCard ← (moved.bind fun state => runActions state passBoth)
  return card.wfBool && current != deployed && trigger.source == current && (closed.obj? current).any (!·.faceDown) &&
    (resolved.obj? current).any (·.faceDown) && (resolved.faceUpGraveyardContents opponent).isEmpty &&
    (withoutCard.zone zone).isEmpty && (withoutCard.zone (.player opponent .banished)).any (fun id =>
      (withoutCard.obj? id).any (!·.faceDown))

#guard defending true == some true
#guard defending false == some true

private def gauntlet (zone : ZoneKind) : Option Bool := do
  let card := PEN.PEN_192
  let (s, gear) ← placeCard (board card) payer zone card
  let properGrave := Zone.player payer .graveyard
  let (moved, movedId) ← moveRuleObj s gear properGrave
  let events := ruleMoveEvents s gear movedId (.player payer zone) properGrave
  return card.wfBool && (moved.locate movedId) == some (.player payer .banished) &&
    (moved.obj? movedId).any (!·.faceDown) && events.contains (.banished payer movedId false (some payer))

#guard [.arms, .inventory, .deck].all fun zone => gauntlet zone == some true

end FabTest.GraveyardFacing
