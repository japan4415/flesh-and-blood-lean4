module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.SeaWateryGraveSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.SEA

private def plain : CardDef :=
  { id := ⟨"Watery Grave test attack"⟩
    front :=
      { name := "Watery Grave test attack"
        types := [.action], subtypes := [.attack], power := some 8, defense := some 3
        cost := some { actionPoints := 1 } } }

private def watery : CardDef :=
  { plain with
    id := ⟨"Watery Grave test witness"⟩
    front := { plain.front with name := "Watery Grave test witness", keywords := [.wateryGrave] } }

private def board (card : CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[card, plain, watery]⟩, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def graveyardHas (s : GameState) (p : PlayerId) (card : CardDef) : Bool :=
  (s.zone (.player p .graveyard)).any fun id =>
    (s.declaredCardDefOf? id).any (fun candidate => candidate.id == card.id) &&
      (s.obj? id).any (!·.faceDown)

private inductive Choice where
  | skip | discard | destroy
  deriving BEq

private def putOptions (s : GameState) (p : PlayerId) (reward : Choice) (matching : Bool) :
    Option (GameState × ObjId × ObjId × CardDef) := do
  let actual := if matching then watery else plain
  let other := if matching then plain else watery
  let (s, hand) ← placeInHand s p (if reward == .destroy then other else actual)
  let (s, _) ← placeCard s p .deck other
  -- The top card must be destroyed even if the card directly below it would grant the bonus.
  let (s, deck) ← placeCard s p .deck (if reward == .discard then other else actual)
  return (s, hand, deck, actual)

private def settleChoice (s : GameState) (p : PlayerId) (choice : Choice) (hand top : ObjId)
    (actual : CardDef) : Option (GameState × Bool) := do
  let mode := match choice with | .skip => 0 | .discard => 1 | .destroy => 2
  let matchAction : Action := ⟨.player p, .pickMode mode⟩
  let (selected, choiceEvents) ← (step 64 s matchAction).toOption
  let (done, discardEvents) ← if choice == .discard then
    (step 64 selected ⟨.player p, .pickDiscardCard hand⟩).toOption
  else some (selected, [])
  let events := choiceEvents ++ discardEvents
  let ok := events.contains (.destroyed top) == (choice == .destroy) &&
    events.contains (.discardedAtRandom p hand) == false &&
    (done.locate hand).isNone == (choice == .discard) &&
    (done.locate top).isNone == (choice == .destroy) &&
    graveyardHas done p actual == (choice != .skip)
  return (done, ok)

private def attackReward (card : CardDef) (power : Nat) (keyword : Option KeywordInst)
    (choice : Choice) (matching : Bool) : Option Bool := do
  let (s, hand, deck, actual) ← putOptions (board card) payer choice matching
  let (s, attack) ← placeInHand s payer card
  let attacked ← runActions s (⟨.player payer, .playCard attack⟩ :: passBoth)
  let ready ← resolveSingleTrigger attacked
  let (done, correctChoice) ← settleChoice ready payer choice hand deck actual
  let link ← done.combat.bind CombatChain.activeLink?
  let granted := matching && choice != .skip
  return correctChoice &&
    linkAttackPower done link == (card.front.power.getD 0).toNat + (if granted then power else 0) &&
    keyword.all (fun kw => linkHasKeyword done link kw == granted)

#guard [(SEA_062_R, 1, none), (SEA_063_Y, 1, none), (SEA_064_B, 1, none),
    (SEA_065_R, 0, some .overpower), (SEA_066_Y, 0, some .overpower), (SEA_067_B, 0, some .overpower),
    (SEA_068_R, 0, some .goAgain), (SEA_069_Y, 0, some .goAgain), (SEA_070_B, 0, some .goAgain),
    (SEA_071_R, 0, some .goAgain), (SEA_072_Y, 0, some .goAgain), (SEA_073_B, 0, some .goAgain)].all
    fun (card, power, keyword) => [Choice.skip, .discard, .destroy].all fun choice =>
      [false, true].all fun matching => attackReward card power keyword choice matching == some true

private def defenseReward (equipment : Bool) (choice : Choice) (matching : Bool) : Option Bool := do
  let card := if equipment then SEA_046 else SEA_047_R
  let (s, hand, deck, actual) ← putOptions (board card) opponent choice matching
  let (s, block) ← placeCard s opponent (if equipment then .arms else .hand) card
  let (s, attack) ← placeInHand s payer plain
  let attacking ← runActions s (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  let doneDefending : Action := ⟨.player opponent, .defendDone⟩
  let defended ← if equipment then
    runActions attacking [⟨.player opponent, .defendCard block⟩, doneDefending]
  else
    runActions attacking ([doneDefending] ++ passBoth ++
      [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard block⟩] ++ passBoth.reverse)
  let ready ← resolveSingleTrigger defended
  let (done, correctChoice) ← settleChoice ready opponent choice hand deck actual
  let link ← done.combat.bind CombatChain.activeLink?
  return correctChoice && linkTotalDefense done link ==
    (card.front.defense.getD 0).toNat + (if matching && choice != .skip then 2 else 0)

#guard [false, true].all fun equipment => [Choice.skip, .discard, .destroy].all fun choice =>
  [false, true].all fun matching => defenseReward equipment choice matching == some true

private def headStone (withDeck : Bool) : Option Bool := do
  let (s, helm) ← placeCard (board SEA_081) opponent .head SEA_081
  let (s, top) ← if withDeck then placeCard s opponent .deck watery else some (s, helm)
  let waiting := { s with pending := [.priority opponent 1] }
  let activated ← runActions waiting [⟨.player opponent, .activateAbility helm 0⟩]
  let done ← runActions activated passBoth.reverse
  return graveyardHas done opponent SEA_081 && graveyardHas done opponent watery == withDeck &&
    (done.locate top).isNone && (done.poolOf payer).actionPoints == 1

#guard [false, true].all fun withDeck => headStone withDeck == some true

end FabTest.SeaWateryGraveSimulations
