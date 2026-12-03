module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.PlagueHive

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩

private def spell : CardDef := {
  id := ⟨"Plague Hive fixture spell"⟩
  front := { name := "Fixture Spell", types := [.action], cost := some { actionPoints := 1, resources := 2 } } }

private def scenario (first : Nat) : Option Bool := do
  let card := OUT.OUT_000_Y
  let tokens := [OUT.OUT_234, OUT.OUT_235, OUT.OUT_236]
  let second := (first + 1) % tokens.length
  let firstToken ← tokens[first]?
  let secondToken ← tokens[second]?
  let players := [payer, opponent, third]
  let s : GameState := {
    config := { format := .upf, mode := .upf 3 }, cards := ⟨[card, spell] ++ tokens⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := players, pending := [.priority payer 0] }
  let s := (players.foldl (fun game player => game.setLife player 30) s).setPool payer { actionPoints := 1 }
  let (s, gem) ← placeInHand s payer card
  let (s, action) ← placeInHand s payer spell
  let act (kind : ActionKind) := Action.mk (.player payer) kind
  let pitched ← runActions s [act (.playCard action), act (.pitchCard gem)]
  let [trigger] := pitched.pendingTriggers | none
  let passes := players.map fun player => Action.mk (.player player) .pass
  let deciding ← runActions pitched ([act (.pickTriggerStart payer), act (.pickTrigger trigger.id)] ++ passes)
  let .chanceEffect _ _ _ _ firstChoices :: _ := deciding.pending | none
  let (one, firstEvents) ← (step 64 deciding ⟨.chance, .pickMode first⟩).toOption
  let .chanceEffect _ _ _ _ secondChoices :: _ := one.pending | none
  let (done, secondEvents) ← (step 64 one ⟨.chance, .pickMode second⟩).toOption
  let tokenCount (player : PlayerId) (token : CardDef) := controlledPermanentCount done player token.id
  return card.wfBool && firstChoices.length == 3 && secondChoices.length == 3 &&
    firstEvents.contains (.tokenCreated payer opponent firstToken.id) &&
    secondEvents.contains (.tokenCreated payer third secondToken.id) &&
    tokenCount opponent firstToken == 1 && tokenCount opponent secondToken == 0 &&
    tokenCount third secondToken == 1 && tokenCount third firstToken == 0 &&
    tokens.all (fun token => tokenCount payer token == 0)

#guard [0, 1, 2].all fun first => scenario first == some true

end FabTest.PlagueHive
