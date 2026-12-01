module

import FabCards.EVR
import FabCards.MON
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.MON
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IllusionistTokenTriggerSimulations

open Fab FabTest.CruSimulationFixtures

private def ash := FabCards.UPR.Meta.UPR_043_meta
private def shield := FabCards.MON.MON_104
private def stopsPhantasm := FabCards.WTR.WTR_197_R
private def ordinary := FabCards.WTR.WTR_203_R

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 6, actionPoints := 1 }

private def resolveToken (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def destroyed (attack token : CardDef) (qualifiedDefense : Bool) : Option Bool := do
  let defense := if qualifiedDefense then stopsPhantasm else ordinary
  let (s, id) ← placeInHand (board [attack, token, defense]) payer attack
  let (s, blocker) ← placeInHand s opponent defense
  let defending ← runActions s (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let closing ← runActions defending ([⟨.player opponent, .defendCard blocker⟩,
    ⟨.player opponent, .defendDone⟩] ++ passBoth)
  let resolved ← if qualifiedDefense then resolveToken closing else some closing
  return controlledPermanentCount resolved payer token.id == (if qualifiedDefense then 1 else 0) &&
    controlledPermanentCount resolved opponent token.id == 0 &&
    resolved.lifeOf opponent == 20 && resolved.combat.isNone == qualifiedDefense &&
    (resolved.zone (.player payer .graveyard)).length == (if qualifiedDefense then 1 else 0)

#guard [FabCards.UPR.UPR_021_R, FabCards.UPR.UPR_022_Y, FabCards.UPR.UPR_023_B,
    FabCards.UPR.UPR_027_R, FabCards.UPR.UPR_028_Y, FabCards.UPR.UPR_029_B].all fun card =>
  destroyed card ash true == some true && destroyed card ash false == some true

#guard [FabCards.EVR.EVR_147_R, FabCards.EVR.EVR_148_Y, FabCards.EVR.EVR_149_B].all fun card =>
  destroyed card shield true == some true && destroyed card shield false == some true

private def attacks (attack : CardDef) : Option Bool := do
  let (s, id) ← placeInHand (board [attack, ash]) payer attack
  let entering ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let resolved ← resolveToken entering
  let link ← resolved.combat.bind CombatChain.activeLink?
  return controlledPermanentCount entering payer ash.id == 0 &&
    controlledPermanentCount resolved payer ash.id == 1 && linkHasKeyword resolved link .goAgain &&
    resolved.lifeOf opponent == 20

#guard [FabCards.UPR.UPR_030_R, FabCards.UPR.UPR_031_Y, FabCards.UPR.UPR_032_B].all fun card =>
  attacks card == some true

end FabTest.IllusionistTokenTriggerSimulations
