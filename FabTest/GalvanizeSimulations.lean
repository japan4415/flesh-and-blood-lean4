module

import FabCards.EVO
import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.GalvanizeSimulations

open Fab FabTest.CruSimulationFixtures

private def hero := FabCards.DYN.Meta.DYN_114_meta

private def attack : CardDef :=
  { id := ⟨"galvanize-test-attack"⟩
    front :=
      { name := "Attack fixture"
        types := [.action]
        subtypes := [.attack]
        power := some 8
        cost := some { actionPoints := 1 } } }

private def item : CardDef :=
  { id := ⟨"galvanize-test-item"⟩
    front := { name := "Item fixture", types := [.action], subtypes := [.item] } }

private def ordinaryBlock : CardDef :=
  { id := ⟨"galvanize-test-block"⟩
    front := { name := "Block fixture", types := [.block], defense := some 1 } }

private def gold := FabCards.DYN.DYN_243

private inductive Selection where
  | decline | destroyCard | destroyToken | noEligibleItem
deriving BEq

private def defendWith (card : CardDef) (selection : Selection) : Option Bool := do
  let board : GameState :=
    { config := .ccDuel, cards := ⟨[hero, attack, item, ordinaryBlock, gold, card]⟩
      turn := 3, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  let board := ((board.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (board, _) ← placeCard board payer .hero hero
  let (board, _) ← placeCard board opponent .hero hero
  let (board, opposingItem) ← placeCard board payer .permanent item
  let (board, ownItem) ←
    if selection == .noEligibleItem then some (board, none)
    else (placeCard board opponent .permanent item).map fun (updated, id) => (updated, some id)
  let board := if selection == .noEligibleItem then board else createTokens board opponent gold.id 1
  let ownToken := (board.zone (.player opponent .permanent)).find? fun id =>
    (board.cardDefOf? id).any (·.id == gold.id)
  let (board, attacker) ← placeInHand board payer attack
  let (board, blocker) ← placeInHand board opponent card
  let (board, otherBlocker) ← placeInHand board opponent ordinaryBlock
  let ready ← runActions board (⟨.player payer, .playCard attacker⟩ :: (passBoth ++ passBoth))
  let defending ← runActions ready [⟨.player opponent, .defendCard blocker⟩,
    ⟨.player opponent, .defendCard otherBlocker⟩, ⟨.player opponent, .defendDone⟩]
  let [trigger] ← some defending.pendingTriggers | none
  let waiting ← runActions defending [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player opponent, .pickTrigger trigger.id⟩, ⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩]
  let done ← match selection with
    | .noEligibleItem => pure waiting
    | _ => do
      let some (.chooseModal _ _ _ _ choices _) := waiting.pending.head? | none
      let target := if selection == .destroyCard then ownItem else ownToken
      let optionIndex ← if selection == .decline then some 0 else do
        let id ← target
        choices.findIdx? fun
          | .prim (.finishGalvanize (.defense 2) candidate) => candidate == id
          | _ => false
      if choices.length == 3 && (step 64 waiting ⟨.player opponent, .pickMode 3⟩).isOk == false then
        runActions waiting [⟨.player opponent, .pickMode optionIndex⟩]
      else none
  let link ← done.combat.bind CombatChain.activeLink?
  let ownCardPresent := ownItem.any fun id => (done.locate id).any Zone.isArena
  let ownTokenPresent := ownToken.any fun id => (done.locate id).any Zone.isArena
  let defenseChanged := selection == .destroyCard || selection == .destroyToken
  let source ← link.defending.find? fun id => (done.cardDefOf? id).any (·.id == card.id)
  let other ← link.defending.find? fun id => (done.cardDefOf? id).any (·.id == ordinaryBlock.id)
  return (done.locate opposingItem).any Zone.isArena &&
    ownCardPresent == (selection == .decline || selection == .destroyToken) &&
    ownTokenPresent == (selection == .decline || selection == .destroyCard) &&
    objEffectiveDefense done source == card.front.defense.map (· + if defenseChanged then 2 else 0) &&
    objEffectiveDefense done other == some 1 && link.defenseBonus == 0

private def cards : List CardDef :=
  [FabCards.EVO.EVO_117_R, FabCards.EVO.EVO_118_Y, FabCards.EVO.EVO_119_B,
   FabCards.EVO.EVO_120_R, FabCards.EVO.EVO_121_Y, FabCards.EVO.EVO_122_B,
   FabCards.EVO.EVO_123_R, FabCards.EVO.EVO_124_Y, FabCards.EVO.EVO_125_B]

#guard cards.all fun card => defendWith card .destroyCard == some true
#guard defendWith FabCards.EVO.EVO_117_R .destroyToken == some true
#guard defendWith FabCards.EVO.EVO_117_R .decline == some true
#guard defendWith FabCards.EVO.EVO_117_R .noEligibleItem == some true

end FabTest.GalvanizeSimulations
