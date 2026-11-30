module

import FabCards.ELE
import FabCards.HNT
import FabCards.IAR
import FabCards.OUT
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.HNT
meta import FabCards.IAR
meta import FabCards.OUT
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArsenalAndHitSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 3,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 1 }

private def powerFrom (card : CardDef) (zone : ZoneKind) : Option Int := do
  let (ready, id) ← placeCard (board [card]) payer zone card
  let attacked ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  return linkAttackPower attacked link

private def arsenalBonus (card : CardDef) (bonus : Int) : Bool :=
  powerFrom card .hand == card.front.power &&
    powerFrom card .arsenal == card.front.power.map (· + bonus)

#guard arsenalBonus FabCards.ELE.ELE_134_R 1
#guard arsenalBonus FabCards.ELE.ELE_135_Y 1
#guard arsenalBonus FabCards.ELE.ELE_136_B 1
#guard arsenalBonus FabCards.SUP.SUP_186_R 5
#guard arsenalBonus FabCards.SUP.SUP_187_Y 5
#guard arsenalBonus FabCards.SUP.SUP_188_B 5

private def finishHit : List Action :=
  ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth)

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def onHitToken (card token : CardDef) (recipient : PlayerId) : Option Bool := do
  let (ready, id) ← placeInHand (board [card, token]) payer card
  let hit ← runActions ready (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth ++ finishHit))
  let after ← resolveTrigger hit
  let [tok] ← some (after.zone (.player recipient .permanent)) | none
  return (after.cardDefOf? tok).any (·.id == token.id)

#guard onHitToken FabCards.OUT.OUT_024_R FabCards.OUT.Meta.OUT_234_meta opponent == some true
#guard onHitToken FabCards.OUT.OUT_037_Y FabCards.OUT.Meta.OUT_236_meta opponent == some true
#guard onHitToken FabCards.OUT.OUT_041_B FabCards.OUT.Meta.OUT_235_meta opponent == some true
#guard onHitToken FabCards.IAR.IAR_182_R FabCards.IAR.Meta.IAR_222_meta payer == some true
#guard onHitToken FabCards.IAR.IAR_187_B FabCards.IAR.Meta.IAR_222_meta payer == some true

private def daggerMarks : Option Bool := do
  let buff := FabCards.HNT.HNT_131_R
  let dagger := FabCards.WTR.WTR_078
  let (armed, weapon) ← placeCard (board [buff, dagger]) payer .weapon dagger
  let (ready, id) ← placeInHand armed payer buff
  let buffed ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let attacked ← runActions buffed (⟨.player payer, .attackWeapon weapon⟩ :: (passBoth ++ passBoth))
  let link ← attacked.combat.bind CombatChain.activeLink?
  let hit ← runActions attacked finishHit
  let marked ← resolveTrigger hit
  return linkAttackPower attacked link == (dagger.front.power.getD 0) + 4 &&
    !isPlayerMarked hit opponent && isPlayerMarked marked opponent

#guard daggerMarks == some true

end FabTest.ArsenalAndHitSimulations
