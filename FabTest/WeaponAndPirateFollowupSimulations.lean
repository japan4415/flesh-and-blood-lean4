module

import FabCards.EVR
import FabCards.HNT
import FabCards.MST
import FabCards.RVD
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.HNT
meta import FabCards.MST
meta import FabCards.RVD
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.WeaponAndPirateFollowupSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def weapon (tags : List Subtype) : CardDef :=
  { id := ⟨"followup-fixture-weapon-" ++ toString (repr tags)⟩
    front := {
      name := "Fixture weapon", types := [.weapon], subtypes := tags, power := some 2,
      abilities := [WTR.weaponAttackAbility 1] } }

private def letter (color : ColorStrip) : CardDef :=
  { id := ⟨"followup-fixture-attack-" ++ toString (repr color)⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack], power := some 4,
      cost := some { actionPoints := 1 }, color := some color } }

private def ally (pirate : Bool) : CardDef :=
  { id := ⟨"followup-fixture-ally-" ++ toString pirate⟩
    front := {
      name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 5, power := some 2,
      supertypes := if pirate then [.class_ .pirate] else [.generic],
      abilities := [.activated .action true { actionPoints := 1 } [] none false { body := .prim .allyAttack }] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [DYN.DYN_243]⟩, active := some payer, turn := 7,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 60).setLife opponent 60).setPool payer { actionPoints := 7, resources := 20 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def attackWeapon (id : ObjId) : Action := ⟨.player payer, .attackWeapon id⟩
private def finishDefending : Action := ⟨.player opponent, .defendDone⟩

private def reaction (card : CardDef) (tags : List Subtype) (now next : Nat) (extraAction : Bool) : Option Bool := do
  let blade := weapon tags
  let (s, one) ← placeCard (board [card, blade]) payer .weapon blade
  let (s, two) ← placeCard s payer .weapon blade
  let (s, id) ← placeInHand s payer card
  let attacked ← runActions s (attackWeapon one :: passBoth ++ passBoth)
  let firstWindow ← runActions attacked (finishDefending :: passBoth)
  let modified ← runActions firstWindow (play id :: passBoth)
  let current ← modified.combat.bind CombatChain.activeLink?
  let continued ← runActions modified (passBoth ++ passBoth)
  let nextAttack ← runActions continued (attackWeapon two :: passBoth)
  let following ← nextAttack.combat.bind CombatChain.activeLink?
  return linkAttackPower modified current == 2 + now &&
    linkHasKeyword modified current .goAgain == extraAction &&
    linkAttackPower nextAttack following == 2 + next && !linkHasKeyword nextAttack following .goAgain

#guard [(EVR.EVR_060_R, 3), (EVR.EVR_061_Y, 2), (EVR.EVR_062_B, 1)].all fun (card, bonus) =>
  reaction card [.oneHanded, .sword] 0 bonus true == some true

#guard reaction RVD.DVR_013_Y [.oneHanded, .sword] 0 2 true == some true

#guard [(HNT.HNT_119_R, 3), (HNT.HNT_120_Y, 2), (HNT.HNT_121_B, 1)].all fun (card, bonus) =>
  reaction card [.oneHanded, .dagger] 1 bonus false == some true

private def settleHit (s : GameState) : Option GameState := do
  let [reward] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger reward.id⟩] ++ passBoth)

private def mistblade (color : ColorStrip) : Option Bool := do
  let dagger := MST.MST_003
  let next := letter color
  let (s, id) ← placeCard (board [dagger, next]) payer .weapon dagger
  let (s, later) ← placeInHand s payer next
  let attack ← runActions s (attackWeapon id :: passBoth ++ passBoth)
  let weaponLink ← attack.combat.bind CombatChain.activeLink?
  let hit ← runActions attack (finishDefending :: passBoth ++ passBoth)
  let rewarded ← settleHit hit
  let openLink ← runActions rewarded passBoth
  let attacked ← runActions openLink (play later :: passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  return linkHasKeyword attack weaponLink .goAgain &&
    linkHasKeyword attacked link .goAgain == (color == .blue) &&
    linkAttackPower attacked link == (if color == .blue then 5 else 4)

#guard mistblade .blue == some true
#guard mistblade .red == some true

private def pirates (card : CardDef) (tag : Option KeywordInst) (power : Nat) : Option Bool := do
  let regular := ally false
  let pirate := ally true
  let (s, start) ← placeInHand (board [card, regular, pirate]) payer card
  let (s, first) ← placeCard s payer .permanent regular
  let (s, second) ← placeCard s payer .permanent pirate
  let setup ← runActions s (play start :: passBoth)
  let attacked ← runActions setup (⟨.player payer, .activateAbility first 0⟩ :: passBoth ++ passBoth)
  let unmodified ← attacked.combat.bind CombatChain.activeLink?
  let next ← runActions attacked (finishDefending :: passBoth ++ passBoth ++ passBoth)
  let matched ← runActions next (⟨.player payer, .activateAbility second 0⟩ :: passBoth ++ passBoth)
  let modified ← matched.combat.bind CombatChain.activeLink?
  let hit ← runActions matched (finishDefending :: passBoth ++ passBoth)
  let reward ← settleHit hit
  return linkAttackPower attacked unmodified == 2 && !linkHasKeyword attacked unmodified .goAgain &&
    linkAttackPower matched modified == 2 + power && tag.all (linkHasKeyword matched modified) &&
    controlledPermanentCount reward payer DYN.DYN_243.id == 1

#guard pirates SEA.SEA_056_B (some .goAgain) 0 == some true
#guard pirates SEA.SEA_057_B (some .overpower) 0 == some true
#guard pirates SEA.SEA_058_B none 1 == some true

private def named (card : CardDef) (kind : ZoneKind) (goAgain : Bool) : Option Bool := do
  let next := letter .red
  let (s, id) ← placeCard (board [card, next]) payer kind card
  let (s, attack) ← placeInHand s payer next
  let activation : Action := ⟨.player payer, .activateAbility id 0⟩
  let opponentOnly := { s with cardNamesPlayedThisTurn := [(opponent, "Nimblism")] }
  let ready := { s with cardNamesPlayedThisTurn := [(payer, "Nimblism")] }
  let prepared ← runActions ready (activation :: passBoth)
  let played ← runActions prepared (play attack :: passBoth)
  let link ← played.combat.bind CombatChain.activeLink?
  return !(legalActions s).contains activation && !(legalActions opponentOnly).contains activation &&
    (prepared.locate id).isNone && linkHasKeyword played link .goAgain == goAgain &&
    linkAttackPower played link == (if goAgain then 4 else 6)

#guard named SEA.SEA_183 .arms false == some true
#guard named SEA.SEA_186 .legs true == some true

end FabTest.WeaponAndPirateFollowupSimulations
