module

import FabCards.LSS
import FabTest.CruSimulationFixtures
meta import FabCards.LSS
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Drinking Buddy searches Potion or Brew items for each hero
-/

namespace FabTest.DrinkingBuddySimulations

open Fab FabTest.CruSimulationFixtures

private def drinkingBuddy := FabCards.LSS.LSS_023_R

private def potionCard : CardDef :=
  { id := ⟨"drinking-potion"⟩
    front := { name := "Potion of Cheer", types := [.action], subtypes := [.item],
               cost := some {} } }

private def brewCard : CardDef :=
  { id := ⟨"drinking-brew"⟩
    front := { name := "Brew of Cheer", types := [.action], subtypes := [.item],
               cost := some {} } }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[drinkingBuddy, potionCard, brewCard]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 9, actionPoints := 2 }

/-- Advance, resolving any deck shuffle requested by a search. -/
private partial def advanceState (s : GameState) : Option GameState := do
  let (next, _) ← (advance 64 s []).toOption
  match next.pending with
  | .chanceShuffle zone :: _ =>
    let shuffled ← runActions next [⟨.chance, .shuffleOrder (next.zone zone)⟩]
    advanceState shuffled
  | _ => some next

/-- Each hero may search a Potion or Brew item into the arena. -/
private def scenario : Option Bool := do
  let (s, _buddy) ← placeCard board payer .weapon drinkingBuddy
  let (s, potion) ← placeCard s payer .deck potionCard
  let (s, brew) ← placeCard s opponent .deck brewCard
  let (st, _, frames) := execPrim s payer ⟨0⟩ []
    (.heroGroup (.searchNamedItemIntoArenaForEachHero
      { anySubtypes := [.item], anyNameContains := ["Potion", "Brew"] }))
  let offered ← advanceState { st with pending := frames ++ st.pending }
  let (picked, _) ← (step 64 offered (act payer (.pickShuffleCard (some potion)))).toOption
  let (confirmed, _) ← (step 64 picked (act payer (.pickShuffleCard none))).toOption
  let afterFirst ← advanceState confirmed
  let (pickedOpp, _) ← (step 64 afterFirst (act opponent (.pickShuffleCard (some brew)))).toOption
  let (confirmedOpp, _) ← (step 64 pickedOpp (act opponent (.pickShuffleCard none))).toOption
  let done ← advanceState confirmedOpp
  return (done.zone (.player payer .permanent)).length == 1 &&
    (done.zone (.player opponent .permanent)).length == 1

#guard scenario == some true

end FabTest.DrinkingBuddySimulations
