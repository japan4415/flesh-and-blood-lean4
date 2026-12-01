module

import FabCards.DYN
import FabCards.MON
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.MON
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArcaneSpellThresholdSimulations

open Fab FabTest.CruSimulationFixtures

private def plainSpell := FabCards.ARC.ARC_144_R
private def shield := FabCards.MON.MON_104
private def drawSpell := FabCards.WTR.WTR_160_Y

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer
      turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 20, actionPoints := 4 }

private def play (s : GameState) (card : CardDef) (targeted : Bool := true) : Option GameState := do
  let (ready, id) ← placeInHand s payer card
  let targets : List Action := if targeted then [⟨.player payer, .pickHeroTarget opponent⟩] else []
  runActions ready (⟨.player payer, .playCard id⟩ :: (targets ++ passBoth))

private def spellAtCost (name : String) (cost : Nat) : CardDef :=
  { plainSpell with
    id := ⟨name⟩
    front := { plainSpell.front with cost := some { actionPoints := 1, resources := cost } } }

private def costLimit (preparation : CardDef) (limit : Nat) : Option Bool := do
  let tooMuch := spellAtCost "arcane-over-limit" (limit + 1)
  let matching := spellAtCost "arcane-at-limit" limit
  let s := board [preparation, tooMuch, matching, drawSpell]
  let ready ← play s preparation false
  let notQualified ← play ready tooMuch
  let noDamage ← play notQualified drawSpell false
  let amplified ← play noDamage matching
  let spent ← play amplified matching
  return ready.lifeOf opponent == 24 && notQualified.lifeOf opponent == 21 &&
    noDamage.lifeOf opponent == 21 && amplified.lifeOf opponent == 17 && spent.lifeOf opponent == 14

#guard [(FabCards.DYN.DYN_209_R, 2), (FabCards.DYN.DYN_210_Y, 1), (FabCards.DYN.DYN_211_B, 0)].all
  fun (card, limit) => costLimit card limit == some true

private def surge (spell : CardDef) (base : Nat) (bonus warded : Bool) : Option Bool := do
  let preparation := FabCards.DYN.DYN_209_R
  let s := board [preparation, spell, shield]
  let prep := if warded then createTokens s opponent shield.id 1 else s
  let waiting ← if bonus then play prep preparation false else some prep
  let result ← play waiting spell
  let damage := base + (if bonus then 1 else 0) - (if warded then 1 else 0)
  return result.lifeOf opponent == 24 - Int.ofNat damage &&
    (result.poolOf payer).actionPoints + (if bonus && !warded then 0 else 1) ==
      (waiting.poolOf payer).actionPoints

#guard [(FabCards.DYN.DYN_197_R, 4), (FabCards.DYN.DYN_198_Y, 3), (FabCards.DYN.DYN_199_B, 2),
  (FabCards.ROS.ROS_207_R, 3), (FabCards.ROS.ROS_208_Y, 2), (FabCards.ROS.ROS_209_B, 1)].all
  fun (card, base) => [false, true].all fun bonus => [false, true].all fun ward =>
    surge card base bonus ward == some true

end FabTest.ArcaneSpellThresholdSimulations
