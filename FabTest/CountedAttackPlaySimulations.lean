module

import FabCards.HNT
import FabCards.OMN
import FabCards.SEA
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.OMN
meta import FabCards.SEA
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.CountedAttackPlaySimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (tag : String) (supertypes : List Supertype) (goAgain : Bool) : CardDef :=
  { id := ⟨"counted-effects-fixture-" ++ tag⟩, front := {
      name := tag, supertypes, types := [.action], subtypes := [.attack],
      keywords := if goAgain then [.goAgain] else [], cost := some { actionPoints := 1 },
      power := some 4 } }

private def draconic := attack "Draconic attack" [.talent .draconic] false
private def plain := attack "Fixture attack" [.generic] false
private def runeblade := attack "Runeblade attack" [.class_ .runeblade] false
private def alwaysAgain := attack "Attack with Go Again" [.generic] true

private def testCard (key : String) (face : CardFace) : CardDef :=
  { id := ⟨key⟩, front := face }

private def playEffect := testCard "Fixture discounted action" {
    name := "Fixture discounted action", supertypes := [.talent .draconic], types := [.action],
    keywords := [.goAgain], cost := some { actionPoints := 1, resources := 3 } }

private def expensive := testCard "Fixture paid action" {
    name := "Fixture paid action", types := [.action], cost := some { actionPoints := 1, resources := 1 } }

private def ally := testCard "Fixture Watery Grave ally" {
    name := "Fixture Watery Grave ally", types := [.action], subtypes := [.ally], life := some 5,
    keywords := [.wateryGrave, .goAgain], cost := some { actionPoints := 1, resources := 4 } }

private def board (cards : List CardDef) (resources : Nat := 20) : GameState :=
  let start : GameState := {
    config := .ccDuel, cards := ⟨[draconic,plain,runeblade,alwaysAgain,playEffect,expensive,ally] ++ cards⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((start.setLife payer 100).setLife opponent 100).setPool payer { actionPoints := 8, resources }

private def cast (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def castCard (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (cast id :: passBoth)

private def attackWith (s : GameState) (card : CardDef) : Option (GameState × Nat × Bool) := do
  let played ← castCard s card
  let link ← played.combat.bind CombatChain.activeLink?
  let power := linkAttackPower played link
  let goAgain := linkHasKeyword played link .goAgain
  let defended ← runActions played passBoth
  let resolved ← runActions defended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  return (resolved, power, goAgain)

private def checkAttacks (s : GameState) (cases : List (CardDef × Nat × Bool)) : Option Bool := do
  let (_, valid) ← cases.foldlM (fun (s, valid) (card, expected, again) => do
    let (s, power, active) ← attackWith s card
    pure (s, valid && power == expected && active == again)) (s, true)
  return valid

private def uprising : Option Bool := do
  let card := UPR.UPR_088_R
  let paid ← castCard (board [card]) card
  checkAttacks paid ([(plain,4,false)] ++ List.replicate 4 (draconic,5,false) ++ [(draconic,4,false)])

#guard uprising == some true

private def quick (card : CardDef) (count : Nat) : Option Bool := do
  let paid ← castCard (board [card]) card
  if count == 1 then
    checkAttacks paid [(plain,4,false), (runeblade,4,true), (alwaysAgain,4,true)]
  else
    checkAttacks paid ([(plain,4,false), (runeblade,5,true)] ++
      List.replicate (count - 2) (alwaysAgain,5,true) ++ [(alwaysAgain,4,true)])

#guard [(OMN.OMN_083_R,3), (OMN.OMN_084_Y,2), (OMN.OMN_085_B,1)].all fun (card, count) =>
  quick card count == some true

private def cost (s : GameState) (card : CardDef) : Nat := (modifiedCardPlayCost s payer card).resources

private def dracai : Option Bool := do
  let gem := UPR.UPR_000_R
  let (ready, action) ← placeInHand (board [gem] 0) payer expensive
  let (ready, pitch) ← placeInHand ready payer gem
  let paid ← runActions ready [cast action, ⟨.player payer, .pitchCard pitch⟩]
  let [trigger] ← some paid.pendingTriggers | none
  let settled ← runActions paid ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth ++ passBoth)
  let funded := settled.setPool payer { actionPoints := 5, resources := 10 }
  let unrelated ← castCard funded expensive
  let (unfunded, reserved) ← placeInHand (unrelated.setPool payer { actionPoints := 4 }) payer playEffect
  let (unfunded, _) ← placeInHand unfunded payer gem
  let cancelled ← runActions unfunded [cast reserved, ⟨.player payer, .cancelPlay⟩]
  let first ← castCard unrelated playEffect
  let second ← castCard first playEffect
  let third ← castCard second playEffect
  return cost funded expensive == 1 && cost cancelled playEffect == 2 &&
    [cost unrelated playEffect, cost first playEffect, cost second playEffect, cost third playEffect] == [2,2,2,3] &&
    (third.poolOf payer).resources == 3

#guard dracai == some true

private def quarter : Option Bool := do
  let card := SEA.SEA_049_B
  let prep ← castCard (board [card]) card
  let first ← castCard prep ally
  let second ← castCard first ally
  return [cost prep ally, cost first ally, cost second ally] == [1,1,4] && cost prep playEffect == 3

#guard quarter == some true

private def art (isDraconic : Bool) : Option Bool := do
  let base := HNT.HNT_071_R
  let tags : List Supertype := if isDraconic then [.talent .draconic] else [.class_ .ninja]
  let card := { base with front := { base.front with supertypes := tags } }
  let pending ← castCard (board [card]) card
  let [trigger] ← some pending.pendingTriggers | none
  let prepared ← runActions pending ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let link ← prepared.combat.bind CombatChain.activeLink?
  return linkHasKeyword prepared link .goAgain == isDraconic &&
    cost prepared playEffect == (if isDraconic then 2 else 3)

#guard art true == some true
#guard art false == some true

end FabTest.CountedAttackPlaySimulations
