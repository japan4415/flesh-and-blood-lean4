module

import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.TccSongSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.TCC

private def third : PlayerId := ⟨2⟩
private def eliminated : PlayerId := ⟨3⟩
private def seated : List PlayerId := [third, eliminated, payer, opponent]

private def attack : CardDef :=
  { id := ⟨"Test attack for the Bard's song"⟩
    front := { name := "Test attack for the Bard's song", types := [.action], subtypes := [.attack] } }

private def marker : CardDef :=
  { id := ⟨"Test marker for the Bard's song"⟩
    front := { name := "Test marker for the Bard's song", types := [.action] } }

private def board (songCard : CardDef) : GameState :=
  let state : GameState :=
    { config := { format := .upf, mode := .upf 4 }, active := some payer,
      cards := ⟨[songCard, FabCards.WTR.WTR_225, TCC_105, TCC_107, attack, marker]⟩,
      turnOrder := seated.filter (· != eliminated), phase := .actionPhase, pending := [.priority payer 0] }
  (((state.setLife payer 20).setLife opponent 23).setLife third 26).setPool payer { actionPoints := 1 }

private def sing (state : GameState) (songCard : CardDef) : Option GameState := do
  let (ready, card) ← placeInHand state payer songCard
  runActions ready (⟨.player payer, .playCard card⟩ ::
    [payer, opponent, third].map fun player => ⟨.player player, .pass⟩)

private def tokenSong (songCard : CardDef) (token : CardDef) : Option Bool := do
  let done ← sing (board songCard) songCard
  return seated.all fun player =>
    controlledPermanentCount done player token.id == (if player == opponent || player == third then 1 else 0)

#guard tokenSong TCC_064_B FabCards.WTR.WTR_225 == some true
#guard tokenSong TCC_066_B TCC_107 == some true
#guard tokenSong TCC_067_B TCC_105 == some true

private def gainLife : Option Bool := do
  let done ← sing (board TCC_065_B) TCC_065_B
  return [payer, opponent, third, eliminated].map done.lifeOf == [20, 24, 27, 0]

private def draw : Option Bool := do
  let state ← seated.foldlM (fun state player =>
    (placeCard state player .deck marker).map Prod.fst) (board TCC_068_B)
  let done ← sing state TCC_068_B
  return [payer, opponent, third, eliminated].map (fun player =>
    (done.zone (.player player .hand)).length) == [0, 1, 1, 0]

#guard gainLife == some true
#guard draw == some true

private def yesteryears (skipFirst : Bool) : Option Bool := do
  let withDeck ← seated.foldlM (fun state player =>
    (placeCard state player .deck marker).map Prod.fst) (board TCC_069_B)
  let (s, own) ← placeCard withDeck payer .graveyard attack
  let (s, ineligible) ← placeCard s opponent .graveyard marker
  let (s, first) ← if skipFirst then some (s, ineligible) else placeCard s opponent .graveyard attack
  let (s, second) ← placeCard s third .graveyard attack
  let pick (player : PlayerId) (id : Option ObjId) : Action := ⟨.player player, .pickShuffleCard id⟩
  let resolving ← sing s TCC_069_B
  let choosing ← if skipFirst then some resolving else
    runActions resolving [pick opponent (some first), pick opponent none]
  let done ← runActions choosing [pick third (some second), pick third none]
  let ids (player : PlayerId) := (done.zone (.player player .deck)).filterMap fun id =>
    (done.cardDefOf? id).map (·.id)
  return !(legalActions resolving).contains (pick opponent none) &&
    !(legalActions resolving).contains (pick opponent (some ineligible)) &&
    (legalActions resolving).contains (pick third (some second)) == skipFirst &&
    !(legalActions choosing).contains (pick third none) &&
    ids opponent == (if skipFirst then [marker.id] else [marker.id, attack.id]) &&
    ids third == [marker.id, attack.id] && ids payer == [marker.id] &&
    done.locate own == some (.player payer .graveyard)

#guard [true, false].all fun skipFirst => yesteryears skipFirst == some true

end FabTest.TccSongSimulations
