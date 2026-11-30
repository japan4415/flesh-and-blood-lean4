module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.DraconicChainSimulations

open Fab FabTest.CruSimulationFixtures

private def draconic := Supertype.talent .draconic

private def lead (dragon : Bool) : CardDef :=
  { id := ⟨if dragon then "draconic-chain-fixture" else "ordinary-chain-fixture"⟩
    front :=
      { name := if dragon then "Draconic link fixture" else "Ordinary link fixture"
        types := [.action]
        subtypes := [.attack]
        supertypes := if dragon then [draconic] else [.generic]
        power := some 2
        cost := some { actionPoints := 1 }
        keywords := [.goAgain] } }

private def dagger : CardDef :=
  { id := ⟨"draconic-chain-dagger-fixture"⟩
    front :=
      { name := "Dagger fixture"
        types := [.weapon]
        subtypes := [.dagger, .oneHanded]
        power := some 1
        abilities := [.activated .action true { actionPoints := 1 } [] none false { body := .prim .weaponAttack }] } }

private def board (cards : List CardDef) : GameState :=
  let state : GameState :=
    { config := .ccDuel, cards := ⟨[lead true, lead false, dagger] ++ cards⟩, turn := 4, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((state.setLife payer 30).setLife opponent 45).setPool payer { resources := 12, actionPoints := 1 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def declare (s : GameState) (card : CardDef) : Option (GameState × ObjId) := do
  let (s, id) ← placeInHand s payer card
  let ready ← runActions s [play id]
  let [layer] ← some (ready.zone .stack) | none
  return (ready, layer)

private def hit (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def trigger (s : GameState) : Option GameState := do
  let [ability] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger ability.id⟩] ++ passBoth)

private def previous (s : GameState) (links : List Bool) : Option GameState :=
  links.foldlM (fun state dragon => do
    let (stacked, _) ← declare state (lead dragon)
    let defending ← runActions stacked (passBoth ++ passBoth)
    let dealt ← hit defending
    runActions dealt passBoth) s

private def grow (card : CardDef) (links : List Bool) (power : Bool) : Option Bool := do
  let ready ← previous (board [card]) links
  let (stacked, id) ← declare ready card
  let shouldApply := links.getLast? == some true
  let current ← stacked.characteristics id
  let defending ← runActions stacked (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let base := (card.front.power.getD 0).toNat
  let expected := base + if shouldApply && power then 1 else 0
  return current.power == some (Int.ofNat expected) && linkAttackPower defending link == expected &&
    linkHasKeyword defending link .goAgain == (power || shouldApply)

#guard [FabCards.HNT.HNT_086_R, FabCards.HNT.HNT_087_Y, FabCards.HNT.HNT_088_B].all fun card =>
  [[], [true], [true, false], [false, true]].all fun links => grow card links true == some true
#guard [FabCards.HNT.HNT_089_R, FabCards.HNT.HNT_090_Y, FabCards.HNT.HNT_091_B].all fun card =>
  [[], [true], [true, false], [false, true]].all fun links => grow card links false == some true

private def tenet (card : CardDef) : Option Bool := do
  let (stacked, _) ← declare (board [card]) card
  let onAttack ← runActions stacked passBoth
  let resolved ← trigger onAttack
  let pendingDefense ← runActions resolved passBoth
  let dealt ← hit pendingDefense
  let ready ← runActions dealt passBoth
  let (ignoredStack, _) ← declare ready (lead false)
  let ignored ← runActions ignoredStack (passBoth ++ passBoth)
  let skipped ← ignored.combat.bind CombatChain.activeLink?
  let continued ← runActions (← hit ignored) passBoth
  let (matchedStack, _) ← declare continued (lead true)
  let matched ← runActions matchedStack (passBoth ++ passBoth)
  let rewarded ← matched.combat.bind CombatChain.activeLink?
  let continued ← runActions (← hit matched) passBoth
  let (lastStack, _) ← declare continued (lead true)
  let last ← runActions lastStack (passBoth ++ passBoth)
  let finalLink ← last.combat.bind CombatChain.activeLink?
  return linkAttackPower ignored skipped == 2 && linkAttackPower matched rewarded == 3 &&
    linkAttackPower last finalLink == 2

#guard [FabCards.HNT.HNT_083_R, FabCards.HNT.HNT_084_Y, FabCards.HNT.HNT_085_B].all fun card =>
  tenet card == some true

private def discount (card : CardDef) (links : List Bool) : Option Bool := do
  let (s, top) ← placeCard (board [card]) payer .deck (lead false)
  let ready ← previous s links
  let (stacked, _) ← declare ready card
  let count := links.count true
  let printed := (card.front.cost.map (·.resources)).getD 0
  let expected := printed - count
  let special := card.id == FabCards.HNT.HNT_155_R.id
  let resolved ← runActions stacked passBoth
  return ready.controlledChainLinkCount payer draconic == count &&
    (stacked.poolOf payer).resources == 12 - expected &&
    (resolved.poolOf payer).resources == 12 - expected + (if special then 1 else 0) &&
    ((resolved.locate top).isNone == special)

#guard [FabCards.HNT.HNT_062_R, FabCards.HNT.HNT_063_R, FabCards.HNT.HNT_151_R, FabCards.HNT.HNT_155_R].all
  fun card => [[], [true], [true, false, true]].all fun links => discount card links == some true

private def reaction (card : CardDef) (n power price : Nat) (mark : Bool) : Option Bool := do
  let (s, weaponId) ← placeCard (board [card]) payer .weapon dagger
  let (s, objectId) ← placeInHand s payer card
  let ready ← previous s (List.replicate n true)
  let defending ← runActions ready (⟨.player payer, .attackWeapon weaponId⟩ :: (passBoth ++ passBoth))
  let afterDefending ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let strengthened ← runActions afterDefending (play objectId :: passBoth)
  let active ← strengthened.combat.bind CombatChain.activeLink?
  let dealt ← runActions strengthened passBoth
  let resolved ← if mark then trigger dealt else some dealt
  return (strengthened.poolOf payer).resources == 12 - price &&
    linkAttackPower strengthened active == 1 + power &&
    dealt.pendingTriggers.length == (if mark then 1 else 0) && isPlayerMarked resolved opponent == mark

#guard [0, 1, 2, 3].all fun n =>
  let enough := n >= 2
  reaction FabCards.HNT.HNT_106_R n (if enough then 3 else 2) 0 false == some true &&
  reaction FabCards.HNT.HNT_113_R n (if enough then 4 else 3) 1 false == some true &&
  reaction FabCards.HNT.HNT_108_R n 3 (2-n) false == some true &&
  reaction FabCards.HNT.HNT_109_R n 2 (1-n) false == some true &&
  reaction FabCards.HNT.HNT_110_R n n 0 false == some true &&
  reaction FabCards.HNT.HNT_111_R n 2 0 enough == some true &&
  reaction FabCards.HNT.HNT_114_R n 3 1 enough == some true

end FabTest.DraconicChainSimulations
