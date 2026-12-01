module

import FabCards.MPG
import FabCards.OMN
import FabCards.ROS
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabCards.OMN
meta import FabCards.ROS
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.OpposingPermanentDestructionSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"permanent-removal-fixture-hero"⟩, front := { name := "Fixture hero", types := [.hero] } }

private def aura : CardDef :=
  { id := ⟨"permanent-removal-fixture-aura"⟩, front := { name := "Fixture aura", types := [.action], subtypes := [.aura] } }

private def ally : CardDef :=
  { id := ⟨"permanent-removal-fixture-ally"⟩,
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 8 } }

private def item : CardDef :=
  { id := ⟨"permanent-removal-fixture-item"⟩, front := { name := "Fixture item", types := [.action], subtypes := [.item] } }

private def blue : CardDef :=
  { id := ⟨"permanent-removal-fixture-blue"⟩,
    front := { name := "Fixture blue", types := [.action], color := some .blue, pitch := some 3 } }

private def board (card : CardDef) : Option GameState := do
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[card, hero, aura, ally, item, blue, OMN.OMN_203, DYN.DYN_244, WTR.WTR_075]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  let start := ((initial.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 10 }
  let (ready, _) ← placeCard start payer .hero hero
  let (ready, _) ← placeCard ready opponent .hero hero
  return ready

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def resolve (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def attackRewards (card token : CardDef) : Option Bool := do
  let ready ← board card
  let withOwn := createTokens ready payer token.id 1
  let theirs := createTokens (createTokens withOwn opponent token.id 2) opponent
    (if token.id == OMN.OMN_203.id then DYN.DYN_244.id else OMN.OMN_203.id) 1
  let (ready, attacker) ← placeInHand theirs payer card
  let defending ← runActions ready (play attacker :: (passBoth ++ passBoth))
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let choices ← resolve hit
  let modes := legalActions choices
  let settled ← runActions choices [⟨.player payer, .pickMode 1⟩]
  return modes.contains ⟨.player payer, .pickMode 1⟩ &&
    !modes.contains ⟨.player opponent, .pickMode 1⟩ &&
    controlledPermanentCount settled payer token.id == 1 &&
    controlledPermanentCount settled opponent token.id == 1

#guard [OMN.OMN_155_R, OMN.OMN_156_Y, OMN.OMN_157_B].all fun card =>
  attackRewards card OMN.OMN_203 == some true
#guard [MPG.MPG_076_R, MPG.MPG_077_Y, MPG.MPG_078_B].all fun card =>
  attackRewards card WTR.WTR_075 == some true

private def fleetfoot (card : CardDef) : Option Bool := do
  let ready ← board card
  let foes := createTokens ready opponent OMN.OMN_203.id 1
  let (ready, _) ← placeCard foes opponent .permanent aura
  let (ready, attacker) ← placeInHand ready payer card
  let defending ← runActions ready (play attacker :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let buffed := { defending with combat := defending.combat.map (fun chain =>
      chain.updateActiveLink (fun current => { current with grantedKeywords := [.goAgain] })) }
  let current ← buffed.combat.bind CombatChain.activeLink?
  let hit ← runActions buffed (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let after ← resolve hit
  return linkAttackPower buffed current == linkAttackPower defending link + 1 &&
    controlledPermanentCount after opponent OMN.OMN_203.id == 0 &&
    controlledPermanentCount after opponent aura.id == 1

#guard [OMN.OMN_062_R, OMN.OMN_063_Y, OMN.OMN_064_B].all fun card => fleetfoot card == some true

private def ship (card victim survivor : CardDef) : Option Bool := do
  let ready ← board card
  let (ready, victimId) ← placeCard ready opponent .permanent victim
  let (ready, survivorId) ← placeCard ready opponent .permanent survivor
  let (ready, p1) ← placeInHand ready payer blue
  let (ready, p2) ← placeInHand ready payer blue
  let (ready, _, _) ← pitchOne ready payer p1
  let (ready, _, _) ← pitchOne ready payer p2
  let (ready, attacker) ← placeInHand ready payer card
  let defending ← runActions ready ([play attacker, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let after ← resolve hit
  return linkAttackPower defending link == (card.front.power.getD 0).toNat + 1 &&
    linkHasKeyword defending link .overpower && (after.locate victimId).isNone &&
    (after.locate survivorId).isSome

#guard ship SEA.SEA_134_Y ally item == some true
#guard ship SEA.SEA_135_Y item ally == some true

private def spell (card : CardDef) (amp : Bool) (amount : Nat) : Option Bool := do
  let ready ← board card
  let (ready, own) ← placeCard ready payer .permanent aura
  let (ready, theirs) ← placeCard ready opponent .permanent aura
  let (ready, spell) ← placeInHand ready payer card
  let ready := if amp then { ready with activeReplacements := [{
    id := 0, source := own, controller := payer, stage := .standard, action := .ampDamage 1 }] } else ready
  let cast ← runActions ready ([play spell, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth)
  let dealt := amount + if amp then 1 else 0
  return cast.lifeOf opponent == 25 - Int.ofNat dealt &&
    (cast.locate own).isSome && (cast.locate theirs).isNone == amp

#guard [(ROS.ROS_176_R,3), (ROS.ROS_177_Y,2), (ROS.ROS_178_B,1)].all fun (card, damage) =>
  spell card true damage == some true && spell card false damage == some true

end FabTest.OpposingPermanentDestructionSimulations
