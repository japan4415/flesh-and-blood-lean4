module

import FabCards.HNT
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DraconicThresholdSimulations

open Fab FabTest.CruSimulationFixtures

private def ordinary := FabCards.WTR.WTR_203_R
private def draconic : Supertype := .talent .draconic
private def oldLink (index : Nat) (tags : List Supertype) : ChainLink :=
  { linkId := ⟨index + 1⟩, attacker := payer, defender := opponent,
    attackLki :=
      { cardId := none, name := "Earlier fixture attack", owner := payer,
        controller := payer, supertypes := tags } }

private def board (cards : List CardDef) (previous : List (List Supertype)) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨ordinary :: cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0],
      combat := if previous.isEmpty then none else some {
        step := .resolution, links := previous.zipIdx.map (fun (tags, index) => oldLink index tags) } }
  ((s.setLife payer 20).setLife opponent 23).setPool payer { actionPoints := 2, resources := 12 }

private def play (source : ObjId) : Action := ⟨.player payer, .playCard source⟩

private def attack (card : CardDef) (previous : List (List Supertype)) : Option GameState := do
  let (s, source) ← placeInHand (board [card] previous) payer card
  runActions s (play source :: passBoth)

private def linkBonus (card : CardDef) (previous : List (List Supertype)) :
    Option (Bool × Nat) := do
  let active ← attack card previous
  let link ← active.combat.bind CombatChain.activeLink?
  return (linkHasKeyword active link .goAgain, linkAttackPower active link)

#guard [FabCards.UPR.UPR_063_R, FabCards.UPR.UPR_064_Y, FabCards.UPR.UPR_065_B,
        FabCards.UPR.UPR_069_R, FabCards.UPR.UPR_070_Y, FabCards.UPR.UPR_071_B].all fun card =>
  ((linkBonus card []).map Prod.fst == some false) &&
  ((linkBonus card [[.generic]]).map Prod.fst == some false) &&
  ((linkBonus card [[draconic]]).map Prod.fst == some true)

#guard linkBonus FabCards.UPR.UPR_101_R [] == some (true, 0)
#guard linkBonus FabCards.UPR.UPR_101_R [[draconic]] == some (true, 1)

private def weaponBonus (previous : List (List Supertype)) : Option Bool := do
  let card := FabCards.UPR.UPR_046
  let (s, source) ← placeCard (board [card] previous) payer .weapon card
  let attacking ← runActions s (⟨.player payer, .attackWeapon source⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return linkHasKeyword attacking link .goAgain

#guard weaponBonus [] == some false
#guard weaponBonus [[draconic]] == some true

private def tome (previous : Nat) (canPlay : Bool) : Option Bool := do
  let card := FabCards.UPR.UPR_089_R
  let (s, source) ← placeInHand (board [card] (List.replicate previous [draconic])) payer card
  let (s, _) ← placeCard s payer .deck ordinary
  let (s, _) ← placeCard s payer .deck ordinary
  let accessible := (legalActions s).contains (play source)
  if canPlay then
    let finished ← runActions s (play source :: passBoth)
    return accessible && (finished.zone (.player payer .hand)).length == 2
  else
    return !accessible && !(step 64 s (play source)).isOk

#guard tome 3 false == some true
#guard tome 4 true == some true

private def resolveSingleTrigger (s : GameState) (ctrl : PlayerId) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart ctrl⟩, ⟨.player ctrl, .pickTrigger trigger.id⟩] ++ passBoth)

private def fightingSpirit (card : CardDef) (a b : Int) : Option Bool := do
  let (s, src) ← placeInHand (((board [card] []).setLife payer a).setLife opponent b) payer card
  let attacking ← runActions s (play src :: passBoth)
  if a < b then
    let recovered ← resolveSingleTrigger attacking payer
    return recovered.lifeOf payer == a + 1
  else
    return attacking.lifeOf payer == a && attacking.pendingTriggers.isEmpty

#guard [FabCards.UPR.UPR_194_R, FabCards.UPR.UPR_195_Y, FabCards.UPR.UPR_196_B].all fun card =>
  fightingSpirit card 20 23 == some true && fightingSpirit card 23 23 == some true

private def thresholdMark (card : CardDef) (satisfied : Bool) : Option Bool := do
  let attacked ← attack card (if satisfied then [[draconic]] else [])
  let link ← attacked.combat.bind CombatChain.activeLink?
  let defense ← runActions attacked passBoth
  let hit ← runActions defense (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  if satisfied then
    let marked ← resolveSingleTrigger hit payer
    return linkHasKeyword attacked link .goAgain && marked.markedPlayers.contains opponent
  else
    return !(linkHasKeyword attacked link .goAgain) && hit.pendingTriggers.isEmpty &&
      !(hit.markedPlayers.contains opponent)

#guard [FabCards.HNT.HNT_067_R, FabCards.HNT.HNT_069_R].all fun card =>
  thresholdMark card false == some true && thresholdMark card true == some true

private def dagger : CardDef :=
  { id := ⟨"threshold-test-dagger"⟩, front :=
    { name := "Draconic test dagger", types := [.weapon], subtypes := [.dagger, .oneHanded],
      supertypes := [draconic], power := some 2, abilities := [FabCards.WTR.weaponAttackAbility 1] } }

private def reaction (card : CardDef) (previous : List (List Supertype)) (legal : Bool) (boost : Nat) :
    Option Bool := do
  let (s, source) ← placeCard (board [card, dagger] previous) payer .weapon dagger
  let (s, react) ← placeInHand s payer card
  let defending ← runActions s (⟨.player payer, .attackWeapon source⟩ :: (passBoth ++ passBoth))
  let window ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  if legal then
    let after ← runActions window (play react :: passBoth)
    let link ← after.combat.bind CombatChain.activeLink?
    return (legalActions window).contains (play react) && linkAttackPower after link == 2 + boost
  else
    return !(legalActions window).contains (play react) && !(step 64 window (play react)).isOk

#guard [(FabCards.HNT.HNT_107_R, 4), (FabCards.HNT.HNT_112_R, 3)].all fun (card, power) =>
  reaction card [] false power == some true && reaction card [[draconic]] true power == some true

end FabTest.DraconicThresholdSimulations
