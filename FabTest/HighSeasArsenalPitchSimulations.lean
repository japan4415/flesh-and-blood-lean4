module

import FabCards.SEA
import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.HighSeasArsenalPitchSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243
private def horizon := ELE.ELE_213
private def yellow := SEA.SEA_000_Y
private def red := WTR.WTR_203_R
private def blue := OMN.OMN_000_B
private def ally := SEA.SEA_074_Y

private def hero (pirate : Bool) : CardDef :=
  { id := ⟨"sea-arsenal-fixture-hero"⟩
    front := {
      name := "Fixture hero", types := [.hero], life := some 40, intellect := some 4
      supertypes := if pirate then [.class_ .pirate] else [.generic] } }

private def fixture (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[gold, horizon, yellow, red, blue, OMN.OMN_203, ally] ++ cards⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 32).setLife opponent 40).setPool payer { actionPoints := 4, resources := 18 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def attacking (s : GameState) (card : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand s payer card
  runActions ready (act (.playCard id) :: passBoth)

private def unblocked (s : GameState) : Option GameState :=
  runActions s (defend .defendDone :: passBoth ++ passBoth)

private def countTokens (s : GameState) (token : CardDef) : Nat :=
  (s.zone (.player payer .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == token.id)

private def saltwater (attack : CardDef) (top : CardDef) : Option Bool := do
  let (s, _) ← placeCard (fixture [attack]) payer .deck red
  let (ready, deckTop) ← placeCard s payer .deck top
  let start ← attacking ready attack
  let [trigger] := start.pendingTriggers | none
  let stacked ← runActions start [act (.pickTriggerStart payer), act (.pickTrigger trigger.id), act .pass]
  let (revealed, events) ← (step 64 stacked (defend .pass)).toOption
  let pitch := top.id == blue.id
  let finished ← if pitch then resolveSingleTrigger revealed else some revealed
  let expectedResource := 18 - (attack.front.cost.map (·.resources)).getD 0 + (if pitch then 3 else 0)
  return events.contains (.revealed payer deckTop top.id) && (finished.poolOf payer).resources == expectedResource &&
    (finished.zone (.player payer .pitch)).length == (if pitch then 1 else 0) &&
    ((finished.zone (.player payer .deck)).contains deckTop) == !pitch &&
    finished.pitchedMatchingThisTurn payer { color := some .blue } == pitch &&
    countTokens finished OMN.OMN_203 == (if pitch then 1 else 0)

#guard [SEA.SEA_141_R, SEA.SEA_142_Y, SEA.SEA_143_B].all fun card =>
  [blue, red, yellow].all fun top => saltwater card top == some true

private def crash (card : CardDef) (printed : Option Int) (alreadyRaised hasDeck : Bool) : Option Bool := do
  let top : CardDef := {
    id := ⟨"sea-arsenal-top-card"⟩
    front := { name := "Fixture top card", types := [.action], power := printed } }
  let (s, deckTop) ← if hasDeck then placeCard (fixture [card, top]) opponent .deck top
    else some (fixture [card, top], ⟨0⟩)
  let start ← attacking s card
  let combat := start.combat.map fun chain => chain.updateActiveLink fun link =>
    { link with powerBonus := if alreadyRaised then 1 else 0 }
  let resolved ← resolveSingleTrigger { start with combat }
  let link ← resolved.combat.bind CombatChain.activeLink?
  let base := (card.front.power.getD 0).toNat + (if alreadyRaised then 1 else 0)
  let bonus := if hasDeck && Int.ofNat base > printed.getD 0 then 2 else 0
  let waiting ← runActions resolved passBoth
  let hit ← unblocked waiting
  let finished ← resolveSingleTrigger hit
  return linkAttackPower resolved link == base + bonus &&
    (resolved.zone (.player opponent .deck)).contains deckTop == hasDeck &&
    (finished.zone (.player opponent .deck)).isEmpty &&
    (finished.zone (.player opponent .graveyard)).length == (if hasDeck then 1 else 0)

#guard [SEA.SEA_198_R, SEA.SEA_199_Y, SEA.SEA_200_B].all fun card =>
  [none, card.front.power, some 10].all fun power =>
    [false, true].all fun raised => crash card power raised true == some true

#guard crash SEA.SEA_198_R none false false == some true

private def conquers (blueCount arsenalCount : Nat) : Option Bool := do
  let card := SEA.SEA_130_R
  let state := fixture [card]
  let s ← (List.range blueCount).foldlM (fun current _ =>
    (placeCard current payer .pitch blue).map Prod.fst) state
  let (s, _) ← placeCard s opponent .head horizon
  let s ← (List.range arsenalCount).foldlM (fun current index => do
    let (next, id) ← placeCard current opponent .arsenal red
    return updateSingleObject next id fun obj => { obj with faceDown := index != 0 }) s
  let start ← attacking s card
  let link ← start.combat.bind CombatChain.activeLink?
  let waiting ← runActions start passBoth
  let hit ← unblocked waiting
  let finished ← resolveSingleTrigger hit
  return s.arsenalCapacity opponent == (if arsenalCount == 0 then 1 else 2) &&
    linkAttackPower start link == (card.front.power.getD 0).toNat + (if blueCount >= 2 then 1 else 0) &&
    linkHasKeyword start link .goAgain == (blueCount >= 2) &&
    (finished.zone (.player opponent .arsenal)).isEmpty &&
    countTokens finished gold == arsenalCount

#guard [0, 1, 2].all fun blueCount =>
  [0, 1, 2].all fun arsenalCount => conquers blueCount arsenalCount == some true

private def pilfer (card : CardDef) (choice : Nat) : Option Bool := do
  let (s, redId) ← placeCard (fixture [card]) opponent .graveyard red
  let (s, yellowId) ← placeCard s opponent .graveyard yellow
  let (s, hidden) ← placeCard s opponent .graveyard yellow
  let s := concealCards s [hidden]
  let start ← attacking s card
  let waiting ← runActions start passBoth
  let hit ← unblocked waiting
  let choosing ← resolveSingleTrigger hit
  let offered := (legalActions choosing).filter fun action =>
    match action.kind with | .pickMode _ => true | _ => false
  let finished ← runActions choosing [act (.pickMode choice)]
  return offered.length == 3 && (finished.obj? hidden).any (·.faceDown) &&
    (finished.obj? redId).any (·.faceDown) == (choice == 2) &&
    (finished.obj? yellowId).any (·.faceDown) == (choice == 1) &&
    countTokens finished gold == (if choice == 1 then 1 else 0)

#guard [SEA.SEA_138_R, SEA.SEA_139_Y, SEA.SEA_140_B].all fun card =>
  [0, 1, 2].all fun choice => pilfer card choice == some true

private def plank (card : CardDef) (pirate chooseHero : Bool) : Option Bool := do
  let (s, heroId) ← placeCard (fixture [card, hero pirate]) opponent .hero (hero pirate)
  let (s, allyId) ← placeCard s opponent .permanent ally
  let (s, other) ← placeCard s payer .permanent ally
  let (s, id) ← placeInHand s payer card
  let start ← runActions s ([act (.playCard id), act (.pickHeroTarget opponent)] ++ passBoth)
  let waiting ← runActions start passBoth
  let hit ← unblocked waiting
  let finished ← if pirate then do
      let choosing ← resolveSingleTrigger hit
      runActions choosing [act (.pickMode (if chooseHero then 0 else 1))]
    else if hit.pendingTriggers.isEmpty then some hit else none
  return (finished.obj? heroId).any (·.tapped) == (pirate && chooseHero) &&
    (finished.obj? allyId).any (·.tapped) == (pirate && !chooseHero) &&
    (finished.obj? other).any (!·.tapped)

#guard [SEA.SEA_235_R, SEA.SEA_236_Y, SEA.SEA_237_B].all fun card =>
  [false, true].all fun pirate => [false, true].all fun selectHero => plank card pirate selectHero == some true

end FabTest.HighSeasArsenalPitchSimulations
