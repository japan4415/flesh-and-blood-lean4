module

import FabCards.MON
import FabCards.MPG
import FabCards.OMN
import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.MON
meta import FabCards.MPG
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.TokenAndArcaneSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 3
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 20).setLife opponent 20).setPool payer { resources := 6, actionPoints := 1 }

private def tokenCount (play token : CardDef) (count : Nat) : Option Bool := do
  let (ready, id) ← placeInHand (board [play, token]) payer play
  let resolved ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let permanents := resolved.zone (.player payer .permanent)
  return permanents.length == count &&
    permanents.all (fun id => (resolved.cardDefOf? id).any (·.id == token.id))

#guard tokenCount FabCards.MON.MON_092_R FabCards.MON.MON_104 3 == some true
#guard tokenCount FabCards.MON.MON_093_Y FabCards.MON.MON_104 2 == some true
#guard tokenCount FabCards.MON.MON_094_B FabCards.MON.MON_104 1 == some true
#guard tokenCount FabCards.MPG.MPG_024_Y FabCards.WTR.WTR_075 3 == some true
#guard tokenCount FabCards.PEN.PEN_219_R FabCards.ELE.ELE_109 3 == some true
#guard tokenCount FabCards.PEN.PEN_220_Y FabCards.ELE.ELE_109 2 == some true
#guard tokenCount FabCards.PEN.PEN_221_B FabCards.ELE.ELE_109 1 == some true
#guard tokenCount FabCards.OMN.OMN_133_B FabCards.DYN.DYN_244 2 == some true
#guard tokenCount FabCards.OMN.OMN_188_Y FabCards.OMN.OMN_203 2 == some true
#guard tokenCount FabCards.SUP.SUP_118_R FabCards.TCC.TCC_105 3 == some true

private def lightningChoice (index : Nat) (chosen other : CardDef) : Option Bool := do
  let play := FabCards.OMN.OMN_189_B
  let (ready, id) ← placeInHand (board [play, chosen, other]) payer play
  let choosing ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let decision : Action := ⟨.player payer, .pickMode index⟩
  let resolved ← runActions choosing [decision]
  let [token] ← some (resolved.zone (.player payer .permanent)) | none
  return (legalFrameActions choosing).contains decision &&
    (resolved.cardDefOf? token).any (·.id == chosen.id)

#guard lightningChoice 0 FabCards.ELE.ELE_110 FabCards.OMN.OMN_203 == some true
#guard lightningChoice 1 FabCards.OMN.OMN_203 FabCards.ELE.ELE_110 == some true

private def bolt (card : CardDef) (target : PlayerId) (damage : Nat) : Option Bool := do
  let (ready, id) ← placeInHand (board [card]) payer card
  let targeting ← runActions ready [⟨.player payer, .playCard id⟩]
  let decision : Action := ⟨.player payer, .pickHeroTarget target⟩
  let resolved ← runActions targeting (decision :: passBoth)
  let other := if target == payer then opponent else payer
  return (legalFrameActions targeting).contains decision &&
    resolved.lifeOf target == 20 - Int.ofNat damage && resolved.lifeOf other == 20

#guard bolt FabCards.OMN.OMN_106_R opponent 3 == some true
#guard bolt FabCards.OMN.OMN_107_Y payer 2 == some true
#guard bolt FabCards.OMN.OMN_108_B opponent 1 == some true

end FabTest.TokenAndArcaneSimulations
