module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoCogwerxSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def candidates : List (CardDef × ZoneKind) :=
  [(EVO_014, .head), (EVO_015, .chest), (EVO_016, .arms), (EVO_017, .legs)]

private def attack (name : String) (mechanologist : Bool) : CardDef :=
  { id := ⟨name⟩
    front := {
      name
      types := [.action]
      subtypes := [.attack]
      supertypes := if mechanologist then [.class_ .mechanologist] else [.generic]
      cost := some { actionPoints := 1 }
      power := some 3 } }

private def mech := attack "Cogwerx Mechanologist attack" true
private def generic := attack "Cogwerx generic attack" false
private def weapon := FabCards.TCC.TCC_002

private def board (cards : List CardDef := []) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨candidates.map Prod.fst ++ cards ++ [mech, generic, weapon]⟩,
    active := some payer, phase := .actionPhase, turn := 5,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 10 }

private def steamOf (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .steam)).getD 0

private def activate (id : ObjId) : Action := ⟨.player payer, .activateAbility id 1⟩

private def setup (card : CardDef) (slot : ZoneKind) : Option Bool := do
  let (s, id) ← placeCard (board []) payer .inventory card
  let choice := { s with pending := [.chooseLoadout payer] }
  let equipped ← runActions choice [⟨.player payer, .loadoutEquip id⟩]
  let [fresh] := equipped.zone (.player payer slot) | none
  let pending := [Frame.revealLoadouts, .openingDraws, .priority payer 0]
  let (started, _) ← (advance 64 { equipped with pending } []).toOption
  return steamOf equipped fresh == 0 && steamOf started fresh == 1 &&
    !(started.obj? fresh).any (·.faceDown) && !(legalActions started).contains (activate fresh)

#guard candidates.all fun (card, slot) => setup card slot == some true

private def inGameEquip : Option Bool := do
  let (s, id) ← placeCard (board []) payer .graveyard EVO_015
  let effect := Effect.prim .equipSelfFromGraveyard
  let pending := [Frame.run payer id false [] [effect], .flushTriggers, .priority payer 0]
  let (entering, _) ← (advance 64 { s with pending } []).toOption
  let [chest] := entering.zone (.player payer .chest) | none
  let [trigger] := entering.pendingTriggers | none
  let resolved ← resolveSingleTrigger entering
  let afterReturn := queueRuleEventTriggers resolved [.moved chest chest .combatChain (.player payer .chest)]
  return trigger.source == chest && steamOf entering chest == 0 && steamOf resolved chest == 1 &&
    afterReturn.pendingTriggers.isEmpty

#guard inGameEquip == some true

private def steamReady (s : GameState) (card : CardDef) (slot : ZoneKind) : Option (GameState × ObjId) := do
  let (s, id) ← placeCard s payer slot card
  return (updateSingleObject { s with boostsThisTurn := [payer] } id (·.addCounterVal .steam 1), id)

private def assets (chest : Bool) : Option Bool := do
  let (s, id) ← steamReady (board []) (if chest then EVO_015 else EVO_017) (if chest then .chest else .legs)
  let used ← runActions s [activate id]
  let rewarded ← runActions used passBoth
  let restored := updateSingleObject rewarded id (·.addCounterVal .steam 1)
  return steamOf used id == 0 && (used.poolOf payer).resources == 9 &&
    (rewarded.poolOf payer).resources == (if chest then 11 else 9) &&
    (rewarded.poolOf payer).actionPoints == (if chest then 3 else 4) &&
    !(legalActions restored).contains (activate id)

#guard [false, true].all fun chest => assets chest == some true

private def head : Option Bool := do
  let (s, source) ← steamReady (board []) EVO_014 .head
  let (s, matchId) ← placeCard s payer .banished mech
  let (s, hidden) ← placeCard s payer .banished mech
  let (s, other) ← placeCard s payer .banished generic
  let s := updateSingleObject s hidden (fun o => { o with faceDown := true })
  let choice ← runActions s (activate source :: passBoth)
  let select : Action := ⟨.player payer, .pickShuffleCard (some matchId)⟩
  let finish : Action := ⟨.player payer, .pickShuffleCard none⟩
  let queued ← runActions choice [select, finish]
  let [deck] := queued.zone (.player payer .deck) | none
  let shuffled ← runActions queued [⟨.chance, .shuffleOrder [deck]⟩]
  return (legalActions choice).contains select && !(legalActions choice).contains finish &&
    !(legalActions choice).contains ⟨.player payer, .pickShuffleCard (some hidden)⟩ &&
    !(legalActions choice).contains ⟨.player payer, .pickShuffleCard (some other)⟩ &&
    shuffled.locate matchId == none && (shuffled.cardDefOf? deck).any (·.id == mech.id)

#guard head == some true

private def arms : Option Bool := do
  let (s, source) ← steamReady (board []) EVO_016 .arms
  let (s, cast) ← placeInHand s payer mech
  let (s, gun) ← placeCard s payer .weapon weapon
  let played ← runActions s [⟨.player payer, .playCard cast⟩]
  let activated ← runActions played (activate source :: passBoth)
  let defending ← runActions activated (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let closed ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  let next ← runActions closed (⟨.player payer, .attackWeapon gun⟩ :: passBoth ++ passBoth)
  let weaponLink ← next.combat.bind CombatChain.activeLink?
  return linkAttackPower defending link == 3 && linkAttackPower next weaponLink == 3

#guard arms == some true

end FabTest.EvoCogwerxSimulations
