module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.GoldTransfers

open Fab FabCards FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243
private def third : PlayerId := ⟨2⟩
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def hero : CardDef :=
  { id := ⟨"Fixture hero"⟩
    front := { name := "Fixture hero", types := [.hero], life := some 30, intellect := some 4 } }
private def thief : CardDef :=
  { hero with id := ⟨"Fixture Thief"⟩, front := {
      hero.front with name := "Fixture Thief", supertypes := [.class_ .thief] } }
private def imitation : CardDef :=
  { id := ⟨"Fixture Gold item"⟩
    front := {
      name := "Fixture Gold item"
      types := [.action]
      subtypes := [.item]
      abilities := [.static_ none .self_ .countsAsGold] } }

private def board (card : CardDef) (isThief multi : Bool := false) : Option GameState := do
  let players := if multi then [payer, opponent, third] else [payer, opponent]
  let config := if multi then { GameConfig.ccDuel with format := .upf, mode := .upf 3 } else .ccDuel
  let state : GameState := {
    config, cards := ⟨[card, hero, thief, imitation, gold, SEA.SEA_245]⟩, turn := 4,
    phase := .actionPhase, active := some payer, turnOrder := players, pending := [.priority payer 0] }
  let s := (players.foldl (fun board player => board.setLife player 30) state).setPool payer {
    actionPoints := 2, resources := 10 }
  let (s, _) ← placeCard s payer .hero (if isThief then thief else hero)
  let (s, _) ← placeCard s opponent .hero hero
  if multi then (placeCard s third .hero hero).map Prod.fst else some s

private def tip (accept : Bool) : Option Bool := do
  let card := SEA.SEA_132_B
  let initial ← board card
  let initial := createTokens initial payer gold.id 1
  let [token] := initial.zone (.player payer .permanent) | none
  let (s, filler) ← placeCard initial payer .deck hero
  let (s, action) ← placeInHand s payer card
  let choice ← runActions s (act (.playCard action) :: passBoth)
  let accepted := if accept then 1 else 0
  let (done, events) ← (step 64 choice (act (.pickMode accepted))).toOption
  let deck := done.zone (.player payer .deck)
  let lastCard := deck.getLast?.bind done.cardDefOf?
  return events.contains (.changedControl token payer opponent) == accept &&
    (done.obj? token).any (·.owner == payer) &&
    (done.obj? token).any (·.controller == (if accept then opponent else payer)) &&
    deck.head? == some filler && lastCard.any (·.id == (if accept then card.id else hero.id)) &&
    controlledPermanentCount done payer SEA.SEA_245.id == 1 && (done.poolOf payer).actionPoints == 2

#guard [true, false].all fun accept => tip accept == some true

private def mutiny (card : CardDef) (reward : EffectOp) : Option Bool := do
  let initial ← board card false true
  let s := createTokens (createTokens initial opponent gold.id 1) third gold.id 1
  let (s, source) ← placeInHand s payer card
  let (s, decoy) ← placeCard s opponent .permanent imitation
  let [first] := (s.zone (.player opponent .permanent)).filter (· != decoy) | none
  let [second] := s.zone (.player third .permanent) | none
  let choose ← runActions s (act (.playCard source) :: passBoth ++ [⟨.player third, .pass⟩])
  let next ← runActions choose [act (.pickMode 0)]
  let (done, events) ← (step 64 next (act (.pickMode 0))).toOption
  return events.contains (.changedControl second third payer) &&
    (done.zone (.player payer .permanent)).contains first &&
    (done.zone (.player payer .permanent)).contains second &&
    (done.zone (.player opponent .permanent)).contains decoy && done.controlledGoldCount payer == 2 &&
    done.activeEffects.any (fun effect => effect.target == .nextAttack .any && effect.op == reward)

#guard [
  (SEA.SEA_176_B, EffectOp.addPower 2), (SEA.SEA_177_B, .grantKeyword .overpower),
  (SEA.SEA_178_B, .grantKeyword .goAgain)
].all fun (card, reward) => mutiny card reward == some true

private def noTokens : Option Bool := do
  let card := SEA.SEA_176_B
  let s ← board card
  let (s, decoy) ← placeCard s opponent .permanent imitation
  let (s, source) ← placeInHand s payer card
  let done ← runActions s (act (.playCard source) :: passBoth)
  return done.controlledGoldCount opponent == 1 && (done.zone (.player opponent .permanent)).contains decoy &&
    done.activeEffects.all (·.target != .nextAttack .any)

#guard noTokens == some true

private def extort (card : CardDef) (isThief accept : Bool) : Option Bool := do
  let initial ← board card isThief
  let s := createTokens initial opponent gold.id 1
  let [token] := s.zone (.player opponent .permanent) | none
  let (s, source) ← placeInHand s payer card
  let entered ← runActions s (act (.playCard source) :: passBoth ++ passBoth)
  let hit ← runActions entered (defend .defendDone :: passBoth ++ passBoth)
  let choices ← resolveSingleTrigger hit
  let .chooseModal _ _ _ _ _ (some chooser) :: _ := choices.pending | none
  let index := if accept then 1 else 0
  let (after, events) ← (step 64 choices (defend (.pickMode index))).toOption
  let done ← if isThief && !accept then runActions after [defend (.pickMode 0)] else some after
  let damage := (if isThief then 4 else 2) - (if accept then 2 else 0)
  return chooser == opponent && !(legalActions choices).contains (act (.pickMode index)) &&
    events.contains (.changedControl token opponent payer) == accept &&
    done.controlledGoldCount payer == (if accept then 1 else 0) &&
    done.lifeOf opponent == 30 - card.front.power.getD 0 - damage

#guard [SEA.SEA_203_R, SEA.SEA_204_Y, SEA.SEA_205_B].all fun card =>
  [true, false].all fun isThief => [true, false].all fun accept => extort card isThief accept == some true

end FabTest.GoldTransfers
