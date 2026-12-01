module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.ItemDestructionSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def item : CardDef :=
  { id := ⟨"destruction-fixture-item"⟩
    front := {
      name := "Fixture item", types := [.action], subtypes := [.item]
      abilities := [.activated .instant false {} [{ cost := .destroySelf }] none false { body := .nop }] } }

private def card (name : String) (types : List CardType) : CardDef :=
  { id := ⟨"destruction-fixture-" ++ name⟩
    front := { name, types, defense := some 3 } }

private def board (attack : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, item, card "action" [.action], card "block" [.block]]⟩
    active := some payer, turn := 7, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 10 }

private def destroyItem (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .activateAbility id 0⟩ :: passBoth)

private def ratchetLive (attack : CardDef) : Option Bool := do
  let (s, installed) ← placeCard (board attack) payer .permanent item
  let (s, strike) ← placeInHand s payer attack
  let (s, actionCard) ← placeInHand s opponent (card "action" [.action])
  let (s, blockCard) ← placeInHand s opponent (card "block" [.block])
  let attacking ← runActions s (⟨.player payer, .playCard strike⟩ :: passBoth ++ passBoth)
  let defending ← runActions attacking [
    ⟨.player opponent, .defendCard actionCard⟩, ⟨.player opponent, .defendCard blockCard⟩,
    ⟨.player opponent, .defendDone⟩ ]
  let link ← defending.combat.bind CombatChain.activeLink?
  let after ← destroyItem defending installed
  let later ← after.combat.bind CombatChain.activeLink?
  return defending.itemsDestroyedThisTurn.isEmpty && after.itemsDestroyedThisTurn == [payer] &&
    linkTotalDefense defending link == 6 && linkTotalDefense after later == 5

#guard [EVO.EVO_105_R, EVO.EVO_106_Y, EVO.EVO_107_B].all (fun attack => ratchetLive attack == some true)

private def earned (attack : CardDef) (keyword : KeywordInst) : Option Bool := do
  let (s, installed) ← placeCard (board attack) payer .permanent item
  let (s, strike) ← placeInHand s payer attack
  let attacking ← runActions s (⟨.player payer, .playCard strike⟩ :: passBoth ++ passBoth)
  let defending ← runActions attacking [⟨.player opponent, .defendDone⟩]
  let link ← defending.combat.bind CombatChain.activeLink?
  let after ← destroyItem defending installed
  let later ← after.combat.bind CombatChain.activeLink?
  return !linkHasKeyword defending link keyword && linkHasKeyword after later keyword &&
    !linkHasKeyword { after with itemsDestroyedThisTurn := [opponent] } later keyword

#guard [EVO.EVO_111_R, EVO.EVO_112_Y, EVO.EVO_113_B].all (fun attack => earned attack .goAgain == some true)
#guard [EVO.EVO_114_R, EVO.EVO_115_Y, EVO.EVO_116_B].all (fun attack => earned attack .overpower == some true)

end FabTest.ItemDestructionSimulations
