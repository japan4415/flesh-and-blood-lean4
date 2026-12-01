module

import FabCards.ARC
import FabCards.EVR
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ARC
meta import FabCards.EVR
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.ResolutionContextSimulations

open Fab FabTest.CruSimulationFixtures

private def blessings := [FabCards.ROS.ROS_223_R, FabCards.ROS.ROS_224_Y, FabCards.ROS.ROS_225_B]
private def unrelated := FabCards.WTR.WTR_203_R

private def board (cards : List CardDef) (opposingTurn : Bool := false) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩
      active := some (if opposingTurn then opponent else payer)
      turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 10, actionPoints := 1 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def blessing (card : CardDef) (start : Int) (otherColors : Bool) : Option Bool := do
  let (s, source) ← placeInHand (board (unrelated :: blessings)) payer card
  let (s, _) ← placeCard s opponent .graveyard card
  let (s, _) ← placeCard s payer .graveyard unrelated
  let matchingCards := if otherColors then blessings.filter (fun entry => entry.id != card.id) else []
  let ready ← matchingCards.foldlM
    (fun state matchCard => (placeCard state payer .graveyard matchCard).map Prod.fst) s
  let after ← runActions ready (play source :: passBoth)
  return after.lifeOf payer == 24 + start + Int.ofNat matchingCards.length &&
    after.lifeOf opponent == 24 && (after.zone (.player payer .graveyard)).length == matchingCards.length + 2

#guard (blessings.zip ([3, 2, 1] : List Int)).all fun (card, amount) =>
  blessing card amount false == some true && blessing card amount true == some true

private def scold (card : CardDef) (base : Int) (opposingTurn ownHero : Bool) : Option Bool := do
  let striders := FabCards.ARC.ARC_116
  let (s, spell) ← placeInHand (board [card, striders] opposingTurn) payer card
  let ready ← if opposingTurn then do
    let (geared, boots) ← placeCard s payer .legs striders
    let primed ← runActions geared (⟨.player payer, .activateAbility boots 0 none⟩ :: passBoth)
    match primed.pending with
    | .priority player _ :: _ =>
      if player == payer then some primed else runActions primed [⟨.player player, .pass⟩]
    | _ => none
  else some s
  let targeted := if ownHero then payer else opponent
  let cast : Action := ⟨.player payer, .playCard spell opposingTurn⟩
  let after ← runActions ready ([cast, ⟨.player payer, .pickHeroTarget targeted⟩] ++ passBoth)
  let amount := base + if opposingTurn then 2 else 0
  return after.lifeOf targeted == 24 - amount &&
    after.lifeOf (if ownHero then opponent else payer) == 24

#guard [(FabCards.EVR.EVR_125_R, 4), (FabCards.EVR.EVR_126_Y, 3), (FabCards.EVR.EVR_127_B, 2)].all
  fun (card, amount) => [false, true].all fun turn => [false, true].all fun own =>
    scold card amount turn own == some true

end FabTest.ResolutionContextSimulations
