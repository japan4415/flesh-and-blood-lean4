module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilDefenseTriggers

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"fixture attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some 7 } }

private def inner : CardDef :=
  { id := ⟨"fixture chi"⟩
    front := { name := "Inner Chi", types := [.resource], subtypes := [.chi], pitch := some 3, pitchAsset := .chi } }

private def blue : CardDef :=
  { id := ⟨"fixture blue instant"⟩
    front := { name := "Fixture blue instant", types := [.instant], color := some .blue } }

private def combo : CardDef :=
  { id := ⟨"fixture combo"⟩
    front := { name := "Fixture Combo", types := [.action], keywords := [.combo] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [strike, inner, blue, combo]⟩, active := some payer,
    turn := 6, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, chi := 3, actionPoints := 4 }

private def beginDefense (s : GameState) : Option GameState := do
  let (s, id) ← placeInHand s payer strike
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def traverse (take : Bool) : Option Bool := do
  let card := MST.MST_066
  let (s, gear) ← placeCard (board [card]) opponent .head card
  let (s, chi) ← placeCard s opponent .deck inner
  let (s, wrong) ← placeCard s opponent .deck strike
  let defending ← beginDefense s
  let declared ← runActions defending [other (.defendCard gear), other .defendDone]
  let search ← resolveSingleTrigger declared
  let choices := legalActions search
  let actions := if take then [other (.pickShuffleCard (some chi))] else []
  let shuffled ← runActions search (actions ++ [other (.pickShuffleCard none)])
  let done ← runActions shuffled [⟨.chance, .shuffleOrder ((shuffled.zone (.player opponent .deck)).reverse)⟩]
  return card.front.wfBool && choices.contains (other (.pickShuffleCard (some chi))) &&
    !choices.contains (other (.pickShuffleCard (some wrong))) &&
    (done.zone (.player opponent .hand)).length == (if take then 1 else 0)

#guard [true, false].all fun take => traverse take == some true

private def whiskers : Option Bool := do
  let card := MST.MST_160
  let (s, gear) ← placeCard (board [card]) opponent .head card
  let (s, top) ← placeCard s opponent .deck blue
  let (s, chosen) ← placeCard s opponent .graveyard combo
  let (s, wrong) ← placeCard s opponent .graveyard strike
  let defending ← beginDefense s
  let declared ← runActions defending [other (.defendCard gear), other .defendDone]
  let choosing ← resolveSingleTrigger declared
  let done ← runActions choosing [other (.pickShuffleCard (some chosen)), other (.pickShuffleCard none)]
  let [first, last] := done.zone (.player opponent .deck) | none
  return card.front.wfBool && first == top && (done.cardDefOf? last).any (·.id == combo.id) &&
    done.zone (.player opponent .graveyard) == [wrong]

#guard whiskers == some true

private def kasaya (accept : Bool) : Option Bool := do
  let card := MST.MST_048
  let (s, gear) ← placeCard (board [card, CRU.CRU_075, MST.MST_096_B]) payer .chest card
  let (s, first) ← placeInHand s payer blue
  let (s, second) ← placeInHand s payer MST.MST_096_B
  let prepared ← runActions s (act (.playCard first) :: passBoth)
  let transcended ← runActions prepared (act (.playCard second) :: passBoth)
  let offered ← resolveSingleTrigger transcended
  let rewarded ← runActions offered [act (.pickMay accept)]
  let done ← runActions rewarded (act (.activateAbility gear 1) :: passBoth)
  return card.front.wfBool && rewarded.transcendedThisTurn.contains payer &&
    (rewarded.poolOf payer).resources == (s.poolOf payer).resources + (if accept then 1 else 0) &&
    (done.poolOf payer).chi == 0 && (done.locate gear).isNone &&
    (done.zone (.player payer .permanent)).any (fun id => (done.cardDefOf? id).any (·.id == CRU.CRU_075.id))

#guard [true, false].all fun accept => kasaya accept == some true

private def tigerInstant (name : String) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.instant], playEffect := some { body := DYN.createTiger 1 .hand } } }

private def territorial (creator : PlayerId) : Option Bool := do
  let card := MST.MST_163_B
  let inst := tigerInstant "fixture tiger creation"
  let (s, create) ← placeInHand (board [card, inst, DYN.DYN_065]) creator inst
  let (s, territory) ← placeInHand s opponent card
  let defending ← beginDefense s
  let reacting ← runActions defending ([other .defendDone] ++ passBoth)
  let reacted ← runActions reacting ([act .pass, other (.playCard territory)] ++ passBoth.reverse)
  let link ← reacted.combat.bind CombatChain.activeLink?
  let playing := if creator == payer then [act (.playCard create)] else [act .pass, other (.playCard create)]
  let resolving := if creator == payer then passBoth else passBoth.reverse
  let done ← runActions reacted (playing ++ resolving)
  let updated ← done.combat.bind CombatChain.activeLink?
  return card.front.wfBool && linkTotalDefense reacted link == 2 &&
    done.objectsCreatedThisTurn.contains (creator, DYN.DYN_065.id) &&
    linkTotalDefense done updated == (if creator == opponent then 5 else 2)

#guard [payer, opponent].all fun creator => territorial creator == some true

end FabTest.MistveilDefenseTriggers
