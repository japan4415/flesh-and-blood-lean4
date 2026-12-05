module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynastyRewardSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.DYN

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 3, resources := 8 }

private def tokenCount (s : GameState) (card : CardDef) : Nat :=
  (s.zone (.player payer .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == card.id)

private def lantern (card token : CardDef) (topColor : Option ColorStrip) (empty : Bool) : Option Bool := do
  let top : CardDef :=
    { id := ⟨"Test top card for Dynasty rewards"⟩
      front := { name := "Test top card for Dynasty rewards", types := [.action], color := topColor } }
  let (s, cast) ← placeInHand (board [card, token, top]) payer card
  let ready ← if empty then some s else (placeCard s payer .deck top).map Prod.fst
  let passing ← runActions ready [⟨.player payer, .playCard cast⟩, ⟨.player payer, .pass⟩]
  let (finished, events) ← (step 64 passing ⟨.player opponent, .pass⟩).toOption
  let reward := !empty && topColor == card.front.color
  let revealed := events.any fun event => match event with
    | .revealed player _ id => player == payer && id == top.id
    | _ => false
  return tokenCount finished token == (if reward then 1 else 0) && revealed == !empty &&
    finished.zone (.player payer .deck) == ready.zone (.player payer .deck) &&
    (finished.poolOf payer).actionPoints == 3

#guard [(DYN_188_R, FabCards.ARC.ARC_112), (DYN_189_Y, FabCards.ARC.ARC_112), (DYN_190_B, FabCards.ARC.ARC_112),
  (DYN_230_R, FabCards.MON.MON_104), (DYN_231_Y, FabCards.MON.MON_104), (DYN_232_B, FabCards.MON.MON_104)].all
  fun (card, token) => [none, some .red, some .yellow, some .blue].all fun color =>
    lantern card token color false == some true && lantern card token color true == some true

private def surge (card : CardDef) (amount amp prevention : Nat) (opt : Bool) : Option Bool := do
  let (s, cast) ← placeInHand (board [card, DYN_244]) payer card
  let (s, deckTop) ← placeCard s payer .deck card
  let effects : List ReplacementEffect :=
    (if amp == 0 then [] else
      [{ id := 0, source := ⟨900⟩, controller := payer, stage := .standard,
         action := .ampDamage amp, optional := false }]) ++
    (if prevention == 0 then [] else
      [{ id := 1, source := ⟨901⟩, controller := opponent, stage := .prevention,
         action := .shieldPrevent prevention (some .arcane), optional := false }])
  let announced ← runActions { s with activeReplacements := effects }
    [⟨.player payer, .playCard cast⟩, ⟨.player payer, .pickHeroTarget opponent⟩]
  let finished ← runActions announced passBoth
  let dealt := amount + amp - prevention
  let rewarded := amount < dealt
  let opting := finished.pending.any fun frame => match frame with
    | .chooseOpt chooser top _ _ _ => chooser == payer && top == deckTop
    | _ => false
  return finished.lifeOf opponent == 40 - Int.ofNat dealt &&
    opting == (opt && rewarded) && tokenCount finished DYN_244 == (if !opt && rewarded then 1 else 0)

#guard [(DYN_195_R, 5, false), (DYN_203_R, 3, true), (DYN_204_Y, 2, true), (DYN_205_B, 1, true)].all
  fun (card, amount, opt) => [(0, 0), (1, 0), (2, 1), (2, 2), (1, 10)].all fun (amp, prevention) =>
    surge card amount amp prevention opt == some true

private def spectral (card : CardDef) (keyword : KeywordInst) (before after : Bool) : Option Bool := do
  let shield := FabCards.MON.MON_104
  let (s, cast) ← placeInHand (board [card, shield]) payer card
  let initial := if before then createTokens s payer shield.id 1 else s
  let played ← runActions initial [⟨.player payer, .playCard cast⟩]
  let current := (played.zone (.player payer .permanent)).head?
  let response := if before && !after then (current.map (destroyObject played ·)).map Prod.fst |>.getD played
    else if !before && after then createTokens played payer shield.id 1 else played
  let resolved ← resolveSingleTrigger response
  let attacking ← runActions resolved (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return linkHasKeyword attacking link .phantasm && linkHasKeyword attacking link keyword == after

#guard [(DYN_224_R, .goAgain), (DYN_225_Y, .goAgain), (DYN_226_B, .goAgain),
  (DYN_227_R, .overpower), (DYN_228_Y, .overpower), (DYN_229_B, .overpower)].all fun (card, keyword) =>
  [false, true].all fun before => [false, true].all fun after => spectral card keyword before after == some true

end FabTest.DynastyRewardSimulations
