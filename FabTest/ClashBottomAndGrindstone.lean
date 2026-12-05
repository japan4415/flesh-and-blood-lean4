module

import FabCards.SUP
import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.ClashBottomAndGrindstone

open Fab FabCards FabTest.CruSimulationFixtures

private def filler := WTR.WTR_203_R
private def hero : CardDef :=
  { id := ⟨"Fixture clash hero"⟩
    front := { name := "Fixture hero", types := [.hero], life := some 40, intellect := some 4 } }

private def opponentTop : CardDef :=
  { filler with id := ⟨"Fixture anchor attack"⟩, front := { filler.front with power := some 5 } }

private def revealCard (value : Int) : CardDef :=
  { filler with id := ⟨"Fixture compared attack " ++ toString value⟩, front := { filler.front with power := some value } }

private def board (cards : List CardDef) : Option GameState := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [filler, hero, opponentTop]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 4 }
  let (s, _) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  return s

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def smashup (card prize : CardDef) (value : Int) (putOnBottom : Bool) : Option Bool := do
  let ours := revealCard value
  let s ← board [card, prize, ours]
  let (s, theirCard) ← placeCard s payer .deck opponentTop
  let (s, tail) ← placeCard s opponent .deck filler
  let (s, chosen) ← placeCard s opponent .deck ours
  let (s, attacker) ← placeInHand s payer filler
  let (s, blocker) ← placeInHand s opponent card
  let ready ← runActions s (act (.playCard attacker) :: passBoth ++ passBoth)
  let blocked ← runActions ready [defend (.defendCard blocker), defend .defendDone]
  let choosing ← resolveSingleTrigger blocked
  let done ← runActions choosing [defend (.pickMay putOnBottom)]
  return (done.zone (.player payer .deck)).head? == some theirCard &&
    (done.zone (.player opponent .deck)) == (if putOnBottom then [tail, chosen] else [chosen, tail]) &&
    controlledPermanentCount done opponent prize.id == (if value > 5 then 1 else 0) &&
    controlledPermanentCount done payer prize.id == (if value < 5 then 1 else 0)

#guard [
  (SUP.SUP_046_R, SUP.SUP_241), (SUP.SUP_047_Y, SUP.SUP_241), (SUP.SUP_048_B, SUP.SUP_241),
  (SUP.SUP_164_R, TCC.TCC_107), (SUP.SUP_165_Y, TCC.TCC_107), (SUP.SUP_166_B, TCC.TCC_107)
].all fun (card, prize) => [4, 5, 6].all fun value => [true, false].all fun bottom =>
  smashup card prize value bottom == some true

private def grindstone (value : Int) : Option Bool := do
  let card := HVY.HVY_050
  let ours := revealCard value
  let s ← board [card, ours]
  let (s, source) ← placeCard s payer .weapon card
  let (s, _) ← placeCard s payer .deck ours
  let (s, otherTail) ← placeCard s opponent .deck filler
  let (s, first) ← placeCard s opponent .deck opponentTop
  let entered ← runActions s (act (.attackWeapon source) :: passBoth ++ passBoth)
  let hit ← runActions entered (defend .defendDone :: passBoth ++ passBoth)
  let resolved ← resolveSingleTrigger hit
  return resolved.lifeOf opponent == 36 &&
    (resolved.zone (.player opponent .deck)) == (if value > 5 then [otherTail] else [first, otherTail]) &&
    objEffectivePower resolved source == some (if value < 5 then 3 else 4) &&
    (resolved.obj? source).any (fun object =>
      object.counterCount .minusOnePower == (if value < 5 then 1 else 0))

#guard [4, 5, 6].all fun value => grindstone value == some true

end FabTest.ClashBottomAndGrindstone
