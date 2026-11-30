module

import FabCards.ARC
import FabCards.MPA
import FabCards.OMN
import FabCards.OUT
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.ARC
meta import FabCards.MPA
meta import FabCards.OMN
meta import FabCards.OUT
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.WeaponTapSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 2 }

private def armour : CardDef :=
  { id := ⟨"weapon-tap-test-armour"⟩
    front := { name := "Armor fixture", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def humourPlunge (infected block : Bool) : Option Bool := do
  let weapon := FabCards.MPA.AMO_002
  let disease := FabCards.OUT.OUT_234
  let (s, source) ← placeCard (board [weapon, disease, armour]) payer .weapon weapon
  let (s, shield) ← placeCard s opponent .head armour
  let ready := if infected then createTokens s opponent disease.id 1 else s
  let action : Action := ⟨.player payer, .attackWeapon source⟩
  let (paid, events) ← (step 64 ready action).toOption
  let opening ← runActions paid (passBoth ++ passBoth)
  let blocked ← if block then runActions opening [⟨.player opponent, .defendCard shield⟩] else some opening
  let link ← blocked.combat.bind CombatChain.activeLink?
  let damage ← runActions blocked (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let resolved ← runActions damage passBoth
  let base := 1 + (if infected then 1 else 0) + (if block then 1 else 0)
  return events.contains (.tapped payer source) && (paid.obj? source).any (·.tapped) &&
    (paid.poolOf payer).resources == 6 && linkAttackPower blocked link == base &&
    linkHasKeyword blocked link .goAgain &&
    (resolved.poolOf payer).actionPoints == 2 &&
    !(legalActions resolved).contains action

#guard humourPlunge true true == some true
#guard humourPlunge true false == some true
#guard humourPlunge false false == some true

private def thickBlock : CardDef :=
  { id := ⟨"weapon-tap-test-full-block"⟩
    front := { name := "Block fixture", types := [.action], defense := some 12 } }

private def pileDriver (hit : Bool) : Option Bool := do
  let weapon := FabCards.OMN.OMN_230
  let gold := FabCards.DYN.DYN_243
  let (s, source) ← placeCard (board [weapon, gold, thickBlock]) payer .weapon weapon
  let (s, shield) ← placeInHand s opponent thickBlock
  let (paid, events) ← (step 64 s ⟨.player payer, .attackWeapon source⟩).toOption
  let waiting ← runActions paid passBoth
  let [offer] ← some waiting.pendingTriggers | none
  let offerChoice ← runActions waiting ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger offer.id⟩] ++ passBoth)
  let defended ← runActions offerChoice (⟨.player payer, .pickMay true⟩ :: passBoth)
  let ready ← if hit then some defended else runActions defended [⟨.player opponent, .defendCard shield⟩]
  let finish ← runActions ready (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let [reward] ← some finish.pendingTriggers | none
  let awarded ← runActions finish ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger reward.id⟩] ++ passBoth)
  let winner := if hit then payer else opponent
  return (paid.poolOf payer).resources == 4 && events.contains (.tapped payer source) &&
    controlledPermanentCount awarded winner gold.id == 1

#guard pileDriver true == some true
#guard pileDriver false == some true

private def loadArsenal (fins : Bool) : Option Bool := do
  let bow := FabCards.SEA.SEA_094
  let gear := FabCards.SEA.SEA_097
  let arrow := FabCards.ARC.ARC_072_R
  let (s, bowId) ← placeCard (board [bow, gear, arrow, thickBlock]) payer .weapon bow
  let (s, gearId) ← placeCard s payer .arms gear
  let (s, arrowId) ← placeInHand s payer arrow
  let (s, wrong) ← placeInHand s payer thickBlock
  let source := if fins then gearId else bowId
  let chosen ← runActions s (⟨.player payer, .activateAbility source 0 none⟩ :: passBoth)
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let picked ← runActions chosen [pick (some arrowId)]
  let loaded ← if (legalActions picked).contains (pick none) then runActions picked [pick none] else pure picked
  let [arsenal] ← some (loaded.zone (.player payer .arsenal)) | none
  let movePower := (arrow.front.power.getD 0) + (if fins then 1 else 0)
  return !(legalActions chosen).contains (pick none) && !(legalActions chosen).contains (pick (some wrong)) &&
    (loaded.obj? arsenal).any (fun card => !card.faceDown) &&
    (loaded.characteristics arsenal).any (·.power == some movePower) &&
    (loaded.poolOf payer).actionPoints == 2 &&
    (if fins then (loaded.locate gearId).isNone && (loaded.poolOf payer).resources == 7
     else (loaded.obj? bowId).any (·.tapped) && (loaded.poolOf payer).resources == 8)

#guard loadArsenal true == some true
#guard loadArsenal false == some true

end FabTest.WeaponTapSimulations
