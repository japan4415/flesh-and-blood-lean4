module

import FabCards.PEN
import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.RecoveryAndCharge

open Fab FabCards FabTest.CruSimulationFixtures

private def action (name : String) (subtypes : List Subtype := []) (keywords : List KeywordInst := []) :
    CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes, keywords, power := some 3, pitch := some 2
      cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 2, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def embalming (banished : Bool) : Option Bool := do
  let card := PEN.PEN_193_Y
  let valid := action "Embalm attack with Blood Debt" [.attack] [.bloodDebt]
  let invalid := action "Embalm non-attack with Blood Debt" [] [.bloodDebt]
  let filler := action "Embalm deck filler"
  let (s, exact) ← placeCard (board [card, valid, invalid, filler]) payer .graveyard valid
  let (s, other) ← placeCard s payer .graveyard invalid
  let (s, hidden) ← placeCard s payer .graveyard valid
  let (s, top) ← placeCard s payer .deck filler
  let s := updateSingleObject s hidden (fun object => { object with faceDown := true })
  let (s, played) ← placeCard s payer (if banished then .banished else .hand) card
  let play := act (.playCard played)
  let hiddenPlay := updateSingleObject s played (fun obj => { obj with faceDown := true })
  let selecting ← runActions s (play :: passBoth)
  let options := legalActions selecting
  let done ← runActions selecting [pick (some exact), pick none]
  let deck := done.zone (.player payer .deck)
  return card.wfBool && (!banished || !(legalActions hiddenPlay).contains play) &&
    options.contains (pick (some exact)) && !options.contains (pick none) &&
    [other, hidden].all (fun id => !(options.contains (pick (some id)))) &&
    deck.head? == some top && deck.length == 2 &&
    (deck.getLast?.bind done.cardDefOf?).any (·.id == valid.id) &&
    (done.poolOf payer).actionPoints == (if banished then 1 else 0)

#guard [false, true].all fun banished => embalming banished == some true

private def beam (precharged returnCard : Bool) : Option Bool := do
  let card := PEN.PEN_178_Y
  let attack := action "Roaring Beam attack" [.attack]
  let material := action "Roaring Beam charge"
  let (s, attackId) ← placeInHand (board [card, attack, material, DTD.DTD_232]) payer attack
  let (s, reaction) ← placeInHand s payer card
  let (s, other) ← placeInHand s payer material
  let ready ← if precharged then do
      let (s, _) ← placeCard s payer .soul material
      pure s
    else some s
  let defending ← runActions ready (act (.playCard attackId) :: passBoth ++ passBoth)
  let responding ← runActions defending (defAct .defendDone :: passBoth)
  let selection ← runActions responding (act (.playCard reaction) :: passBoth)
  let hand := selection.zone (.player payer .hand)
  let returning := hand.find? (fun id => (selection.cardDefOf? id).any (·.id == card.id))
  let paid ← if precharged then some selection else do
    let choice ← if returnCard then returning else some other
    runActions selection [pick (some choice), pick none]
  let [soul] := paid.zone (.player payer .soul) | none
  return card.wfBool && returning.isSome == !precharged &&
    controlledPermanentCount paid payer DTD.DTD_232.id == 1 &&
    (paid.cardDefOf? soul).any (·.id == (if !precharged && returnCard then card.id else material.id)) &&
    paid.chargedThisTurn.count payer == (if precharged then 0 else 1) &&
    (precharged || !(legalActions selection).contains (pick none))

#guard [false, true].all fun precharged => [false, true].all fun returning =>
  beam precharged returning == some true

private def pickup (choose : Bool) : Option Bool := do
  let card := OMN.OMN_231_R
  let item := action "Swift Pickup valid item" [.shuriken, .item]
  let noItem := action "Swift Pickup shuriken without item" [.shuriken]
  let noShuriken := action "Swift Pickup item without shuriken" [.item]
  let filler := action "Swift Pickup deck filler"
  let (s, valid) ← placeCard (board [card, item, noItem, noShuriken, filler]) payer .graveyard item
  let (s, wrongFirst) ← placeCard s payer .graveyard noItem
  let (s, wrongSecond) ← placeCard s payer .graveyard noShuriken
  let (s, other) ← placeCard s opponent .graveyard item
  let (s, top) ← placeCard s payer .deck filler
  let (ready, attacker) ← placeInHand s payer card
  let triggered ← runActions ready (act (.playCard attacker) :: passBoth)
  let selecting ← resolveSingleTrigger triggered
  let options := legalActions selecting
  let settled ← runActions selecting ((if choose then [pick (some valid)] else []) ++ [pick none])
  let link ← settled.combat.bind CombatChain.activeLink?
  let deck := settled.zone (.player payer .deck)
  return card.wfBool && options.contains (pick (some valid)) && options.contains (pick none) &&
    [wrongFirst, wrongSecond, other].all (fun id => !(options.contains (pick (some id)))) &&
    linkAttackPower settled link == (if choose then 4 else 3) && linkHasKeyword settled link .goAgain &&
    deck.head? == some top && deck.length == (if choose then 2 else 1)

#guard [false, true].all fun choose => pickup choose == some true

end FabTest.RecoveryAndCharge
