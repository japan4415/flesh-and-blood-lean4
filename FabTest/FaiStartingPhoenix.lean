module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.FaiStartingPhoenix

open Fab FabCards FabTest.CruSimulationFixtures

private def flame := UPR.UPR_101_R

private def filler : CardDef := {
  id := ⟨"Fai filler"⟩, front := { name := "Fixture Filler", types := [.action], cost := some {} } }

private def board (hero : CardDef) (phase : Phase) (frames : List Frame) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, flame, filler]⟩, active := some payer
    phase, turnOrder := [payer, opponent], pending := frames }
  (s.setLife payer 30).setLife opponent 30

private def choose (card : Option ObjId) : Action :=
  ⟨.player payer, .pickShuffleCard card⟩

private def opening (hero : CardDef) (accept : Bool) : Option Bool := do
  let deck := Zone.player payer .deck
  let graveyard := Zone.player payer .graveyard
  let s := board hero .setup [.revealLoadouts, .chanceShuffle deck, .openingDraws, .beginTurn]
  let (s, _) ← placeCard s payer .hero hero
  let (s, phoenix) ← placeCard s payer .deck flame
  let (s, decoy) ← placeCard s payer .deck filler
  let (s, _) ← placeCard s payer .deck filler
  let (s, _) ← placeCard s payer .deck filler
  let (s, _) ← placeCard s payer .deck filler
  let (selecting, _) ← (advance 64 s []).toOption
  let chosen ← if accept then runActions selecting [choose (some phoenix)] else some selecting
  let (shuffling, events) ← (step 64 chosen (choose none)).toOption
  let privateCard := shuffling.startingGraveyardCards.head?.bind (shuffling.obj? ∘ Prod.snd)
  let order := (shuffling.zone deck).reverse
  let finished ← runActions shuffling [⟨.chance, .shuffleOrder order⟩]
  let inGrave := (finished.zone graveyard).any fun id => (finished.cardDefOf? id).any (·.id == flame.id)
  return hero.wfBool && (legalActions selecting).contains (choose (some phoenix)) &&
    !(legalActions selecting).contains (choose (some decoy)) && events.isEmpty &&
    (shuffling.zone graveyard).isEmpty && privateCard.any (·.faceDown) == accept &&
    order.length == (if accept then 4 else 5) && finished.startingGraveyardCards.isEmpty &&
    inGrave == accept && (finished.zone (.player payer .hand)).length == 4

private def chainLink (number : Nat) : ChainLink := {
  linkId := ⟨number⟩, attacker := payer, defender := opponent
  attackLki := LkiSnapshot.ofFace payer payer (some flame.id) flame.front }

private def recovery (hero : CardDef) (links : Nat) : Option Bool := do
  let s := board hero .actionPhase [.priority payer 0]
  let s := { s with turn := 4, combat := some { step := .resolution, links := (List.range links).map chainLink } }
  let s := s.setPool payer { resources := 3 }
  let (s, source) ← placeCard s payer .hero hero
  let (s, pick) ← placeCard s payer .graveyard flame
  let (s, _) ← placeCard s payer .graveyard flame
  let use : Action := ⟨.player payer, .activateAbility source 0⟩
  let offered ← runActions s (use :: passBoth)
  let returned ← runActions offered [choose (some pick), choose none]
  let [returnedCard] := returned.zone (.player payer .hand) | none
  return !(legalActions offered).contains (choose none) &&
    (returned.cardDefOf? returnedCard).any (·.id == flame.id) &&
    !(legalActions returned).contains use && (returned.poolOf payer).resources == min links 3

#guard [UPR.UPR_044, UPR.UPR_045].all fun hero =>
  opening hero true == some true && opening hero false == some true &&
  recovery hero 0 == some true && recovery hero 1 == some true && recovery hero 3 == some true

end FabTest.FaiStartingPhoenix
