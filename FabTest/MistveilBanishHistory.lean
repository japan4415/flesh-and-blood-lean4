module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilBanishHistory

open Fab FabCards FabTest.CruSimulationFixtures

private def sample (id name : String) (color : ColorStrip) (action : Bool := true) : CardDef :=
  { id := ⟨id⟩
    front := {
      name, color := some color, types := (if action then [.action] else [.instant]),
      cost := some {} } }

private def red := sample "red deer" "Deer" .red
private def sameName := sample "blue deer" "Deer" .blue
private def sameColor := sample "red bird" "Bird" .red
private def instant := sample "red instant" "Red instant" .red false

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, red, sameName, sameColor, instant]⟩
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 1 }

private def hit (s : GameState) (card : CardDef) : Option (GameState × ObjId) := do
  let (s, id) ← placeInHand s payer card
  let attacked ← runActions s (act (.playCard id) :: passBoth ++ passBoth)
  let attack ← attacked.combat.bind CombatChain.activeLink? |>.bind (·.attack)
  let damaged ← runActions attacked ([⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  return (damaged, attack)

private def history (s : GameState) (attack : ObjId) : List String :=
  (((s.combat.bind fun chain => chain.links.find? (·.attack == some attack)).map
    (·.sourcedBanishments)).getD []).map (·.2.name)

private def bonds (card grave : CardDef) (matching : Bool) : Option Bool := do
  let (s, _) ← placeCard (board card) opponent .deck red
  let (s, buried) ← placeCard s opponent .graveyard grave
  let (s, _) ← placeCard s opponent .banished grave
  let (damaged, attack) ← hit s card
  let choosing ← resolveSingleTrigger damaged
  let selected ← runActions choosing [act (.pickShuffleCard (some buried)), act (.pickShuffleCard none)]
  let finished ← if matching then resolveSingleTrigger selected else some selected
  return card.front.wfBool && choosing.lifeOf payer == 20 &&
    history choosing attack == [red.front.name] && history finished attack == [red.front.name, grave.front.name] &&
    (finished.zone (.player opponent .banished)).length == 3 &&
    finished.lifeOf payer == (if matching then 21 else 20) && finished.pendingTriggers.isEmpty

#guard [MST.MST_109_R, MST.MST_110_Y, MST.MST_111_B].all fun card =>
  bonds card sameColor true == some true && bonds card sameName false == some true

#guard [MST.MST_115_R, MST.MST_116_Y, MST.MST_117_B].all fun card =>
  bonds card sameName true == some true && bonds card sameColor false == some true

private def prognose (top : CardDef) (handAction : Bool) : Option Bool := do
  let card := MST.MST_104_B
  let (s, _) ← placeCard (board card) opponent .deck top
  let (s, matching) ← placeInHand s opponent (if handAction then sameColor else instant)
  let (s, wrongColor) ← placeInHand s opponent sameName
  let (damaged, attack) ← hit s card
  let choosing ← resolveSingleTrigger damaged
  let eligible := (legalActions choosing).filterMap fun a =>
    match a.kind with
    | .pickShuffleCard (some id) => some id
    | _ => none
  let selected ← runActions choosing [act (.pickShuffleCard (some matching)), act (.pickShuffleCard none)]
  let first ← if top.front.types.contains .action then resolveSingleTrigger selected else some selected
  let finished ← if handAction then resolveSingleTrigger first else some first
  return card.front.wfBool && eligible == [matching] && choosing.lifeOf payer == 20 &&
    finished.zone (.player opponent .hand) == [wrongColor] &&
    history finished attack == [top.front.name, (if handAction then sameColor else instant).front.name] &&
    finished.lifeOf payer == 20 + (if top.front.types.contains .action then 1 else 0) +
      (if handAction then 1 else 0)

#guard prognose red false == some true
#guard prognose instant true == some true

end FabTest.MistveilBanishHistory
