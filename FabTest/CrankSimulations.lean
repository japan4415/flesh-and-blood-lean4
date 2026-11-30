module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.CrankSimulations

open Fab FabTest.CruSimulationFixtures

private def cog := FabCards.SEA.SEA_042
private def gold := FabCards.DYN.DYN_243

private def attack : CardDef :=
  { id := ⟨"mechanologist-attack-fixture"⟩
    front :=
      { name := "Attack fixture"
        types := [.action]
        subtypes := [.attack]
        supertypes := [.class_ .mechanologist]
        power := some 6
        cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef := []) : GameState :=
  let state : GameState :=
    { config := .ccDuel, cards := ⟨cog :: gold :: attack :: cards⟩, active := some payer, turn := 5
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 5 }

private def cogs (s : GameState) (owner : PlayerId) : List ObjId :=
  (s.zone (.player owner .permanent)).filter (fun id => (s.cardDefOf? id).any (·.id == cog.id))

private def paidForCogs (s : GameState) (player : PlayerId) (count paid : Nat) : Option Bool := do
  let request := Effect.prim (.createToken (.seated player) cog.id count)
  let (waiting, before) ← (advance 64 { s with pending := [.run payer ⟨0⟩ false [] [request]] } []).toOption
  let .chooseModal chooser _ _ _ modes _ :: _ := waiting.pending | none
  let (done, events) ← (step 64 waiting ⟨.player player, .pickMode paid⟩).toOption
  let made := cogs done player
  let spent := made.countP (fun id => (done.obj? id).any (fun token => token.counterCount .steam == 0))
  let cranked := events.filterMap fun
    | .cranked owner id => if owner == player then some id else none
    | _ => none
  return before.isEmpty && (cogs waiting player).isEmpty && chooser == player && modes.length == count + 1 &&
    made.length == count && spent == paid && cranked.length == paid && cranked.all made.contains &&
    events.count (.tokenCreated payer player cog.id) == count &&
    (done.poolOf player).actionPoints == (s.poolOf player).actionPoints + (if player == payer then paid else 0)

#guard paidForCogs (board []) payer 3 0 == some true
#guard paidForCogs (board []) payer 3 2 == some true
#guard paidForCogs (board []) payer 3 3 == some true
#guard paidForCogs (board []) opponent 1 1 == some true

private def upkeep (cranked decline : Bool) : Option Bool := do
  let s := createTokens (board []) payer cog.id 1 (if cranked then 1 else 0)
  let [id] ← some (cogs s payer) | none
  let (waiting, _) ← (advance 64 { s with pending := [.startPhaseWork payer, .priority payer 0] } []).toOption
  let [trigger] ← some waiting.pendingTriggers | none
  let coping ← runActions waiting [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]
  let done ← if cranked then some coping else
    runActions coping [⟨.player payer, .pickMode (if decline then 1 else 0)⟩]
  return (done.locate id).any Zone.isArena == (!cranked && !decline) &&
    (done.obj? id).all (fun token => token.counterCount .steam == 0)

#guard upkeep true false == some true
#guard upkeep false false == some true
#guard upkeep false true == some true

private def turbine (card : CardDef) (bonus : Nat) : Option Bool := do
  let (s, source) ← placeInHand (board [card]) payer card
  let (s, incoming) ← placeInHand s payer attack
  let choosing ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let paid ← runActions choosing [⟨.player payer, .pickMode 1⟩]
  let started ← runActions paid (⟨.player payer, .playCard incoming⟩ :: passBoth)
  let link ← started.combat.bind CombatChain.activeLink?
  return (cogs choosing payer).isEmpty && (cogs paid payer).length == 1 &&
    (paid.poolOf payer).actionPoints == 2 && linkAttackPower started link == 6 + bonus

#guard turbine FabCards.SEA.SEA_036_R 3 == some true
#guard turbine FabCards.SEA.SEA_037_Y 2 == some true
#guard turbine FabCards.SEA.SEA_038_B 1 == some true

private def galvanize (card : CardDef) (decline : Bool) : Option Bool := do
  let s := createTokens (board [card]) opponent gold.id 1
  let (s, source) ← placeInHand s payer attack
  let (s, shield) ← placeInHand s opponent card
  let incoming ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let defending ← runActions incoming [⟨.player opponent, .defendCard shield⟩, ⟨.player opponent, .defendDone⟩]
  let [trigger] ← some defending.pendingTriggers | none
  let choices ← runActions defending ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player opponent, .pickTrigger trigger.id⟩] ++ passBoth)
  let (done, startOfCrank) ← if decline then
    (step 64 choices ⟨.player opponent, .pickMode 0⟩).toOption
  else (step 64 choices ⟨.player opponent, .pickMode 1⟩).toOption
  let result ← if decline then some done else runActions done [⟨.player opponent, .pickMode 0⟩]
  return (cogs result opponent).length == (if decline then 0 else 1) &&
    controlledPermanentCount result opponent gold.id == (if decline then 1 else 0) &&
    !startOfCrank.contains (.tokenCreated opponent opponent cog.id)

#guard [FabCards.SEA.SEA_030_R, FabCards.SEA.SEA_031_Y, FabCards.SEA.SEA_032_B,
    FabCards.SEA.SEA_033_R, FabCards.SEA.SEA_034_Y, FabCards.SEA.SEA_035_B].all fun card =>
  galvanize card false == some true && galvanize card true == some true

end FabTest.CrankSimulations
