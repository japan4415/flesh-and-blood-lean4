module

import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.PermanentPlayCostSimulations

open Fab FabTest.CruSimulationFixtures

private def silver := FabCards.EVR.EVR_195
private def cut := FabCards.MPA.MPA_046_R

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, silver]⟩, active := some payer, turn := 4,
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 22).setLife opponent 25).setPool payer { resources := 2, actionPoints := 2 }

private def play (source : ObjId) : Action := ⟨.player payer, .playCard source⟩
private def pick (token : ObjId) : Action := ⟨.player payer, .pickObjectTarget token⟩
private def cancel : Action := ⟨.player payer, .cancelPlay⟩

private def addSilver (s : GameState) (p : PlayerId) : Option (GameState × ObjId) :=
  addObject s (.player p .permanent)
    { kind := .token silver.id, owner := p, controller := p, timestamp := ⟨s.nextTimestamp⟩ } .top

private def paySpiderCost (card : CardDef) : Option Bool := do
  let (s, source) ← placeInHand (board card) payer card
  let (s, rivalSilver) ← addSilver s opponent
  let missing := !(legalActions s).contains (play source)
  let (s, first) ← addSilver s payer
  let (s, second) ← addSilver s payer
  let choosing ← runActions s [play source]
  let legal := legalActions choosing
  let cancelled ← runActions choosing [cancel]
  let (paid, events) ← (step 64 choosing (pick second)).toOption
  let defending ← runActions paid (passBoth ++ passBoth)
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let triggers := hit.pendingTriggers.map fun t => Action.mk (.player payer) (.pickTrigger t.id)
  let rewarded ← runActions hit (⟨.player payer, .pickTriggerStart payer⟩ :: (triggers ++ passBoth))
  return missing && legal.contains (pick first) && legal.contains (pick second) &&
    !(legal.contains (pick rivalSilver)) && cancelled.locate source == some (.player payer .hand) &&
    controlledPermanentCount cancelled payer silver.id == 2 && cancelled.poolOf payer == s.poolOf payer &&
    events.contains (.destroyed second) && !(events.contains (.destroyed first)) &&
    paid.poolOf payer == { resources := 1, actionPoints := 1 } &&
    controlledPermanentCount rewarded payer silver.id == 3 &&
    controlledPermanentCount rewarded opponent silver.id == 1

#guard [cut, FabCards.MPA.MPA_047_Y, FabCards.MPA.MPA_048_B].all fun card =>
  paySpiderCost card == some true

private def payTwo : Option Bool := do
  let effect : EffectDef := { extraCosts := [{ cost := .destroyPermanent { nameIn := ["Silver"] } 2 }] }
  let card := { cut with front := { cut.front with playEffect := some effect } }
  let (s, source) ← placeInHand (board card) payer card
  let (s, first) ← addSilver s payer
  let missing := !(legalActions s).contains (play source)
  let (s, second) ← addSilver s payer
  let choosing ← runActions s [play source, pick first]
  let cancelled ← runActions choosing [cancel]
  let (paid, events) ← (step 64 choosing (pick second)).toOption
  return missing && !(legalActions choosing).contains (pick first) &&
    (legalActions choosing).contains (pick second) &&
    controlledPermanentCount choosing payer silver.id == 2 &&
    controlledPermanentCount cancelled payer silver.id == 2 &&
    cancelled.locate source == some (.player payer .hand) &&
    controlledPermanentCount paid payer silver.id == 0 &&
    events.contains (.destroyed first) && events.contains (.destroyed second)

#guard payTwo == some true

end FabTest.PermanentPlayCostSimulations
