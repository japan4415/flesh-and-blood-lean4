module

public import FabCards.MON.Meta
public import FabCards.WTR

@[expose] public section

namespace FabCards.MON

open Fab FabCards.MON.Meta

/-- Create the printed number of Spectral Shields. -/
def prismaticShield (card : CardDef) (count : Nat) : CardDef :=
  let effect : EffectDef := { body := .prim (.createToken .controller MON_104_meta.id count) }
  { card with front := { card.front with playEffect := some effect } }

/-- Prismatic Shield, red. -/
def MON_092_R : CardDef := { prismaticShield MON_092_R_meta 3 with status := .full }

/-- Prismatic Shield, yellow. -/
def MON_093_Y : CardDef := { prismaticShield MON_093_Y_meta 2 with status := .full }

/-- Prismatic Shield, blue. -/
def MON_094_B : CardDef := { prismaticShield MON_094_B_meta 1 with status := .full }

/-- Red Smash with Big Tree. -/
def MON_226_R : CardDef := { MON_226_R_meta with status := .full }

/-- Yellow Smash with Big Tree. -/
def MON_227_Y : CardDef := { MON_227_Y_meta with status := .full }

/-- Blue Smash with Big Tree. -/
def MON_228_B : CardDef := { MON_228_B_meta with status := .full }

/-- Spectral Shield's printed Ward prevents damage and destroys the token. -/
def MON_104 : CardDef := { MON_104_meta with status := .full }

/-- Enigma Chimera, red. -/
def MON_098_R : CardDef := { MON_098_R_meta with status := .full }

/-- Enigma Chimera, yellow. -/
def MON_099_Y : CardDef := { MON_099_Y_meta with status := .full }

/-- Enigma Chimera, blue. -/
def MON_100_B : CardDef := { MON_100_B_meta with status := .full }

/-- Spears of Surreality, red. -/
def MON_101_R : CardDef := { MON_101_R_meta with status := .full }

/-- Spears of Surreality, yellow. -/
def MON_102_Y : CardDef := { MON_102_Y_meta with status := .full }

/-- Spears of Surreality, blue. -/
def MON_103_B : CardDef := { MON_103_B_meta with status := .full }

/-- Talisman of Dousing can be destroyed by Spellvoid after it enters the arena. -/
def MON_302_Y : CardDef := { MON_302_Y_meta with status := .full }

/-- Spell Fray Cloak uses printed Spellvoid. -/
def BOL_006 : CardDef := { BOL_006_meta with status := .full }

/-- Spell Fray Gloves uses printed Spellvoid. -/
def CHN_006 : CardDef := { CHN_006_meta with status := .full }

/-- Spell Fray Leggings uses printed Spellvoid. -/
def PSM_007 : CardDef := { PSM_007_meta with status := .full }

/-- Check the life comparison when the attack is paid and queue the indicated modifier. -/
def lessLifePlay (card : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard card [.triggered .onPlay false none (some .lessLifeThanOpponent) {
    body := .grant .self_ modifier .thisChainLink }]

/-- Grant one power to the next weapon attack after this attack hits. -/
def brandish (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onHit false none none {
    body := .grant (.nextAttack .weaponAttack) (.addPower (.const 1)) .thisTurn }]

/-- Grant Go Again only when the attack hits. -/
def overloadAttack (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onHit false none none {
    body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }]

/-- Adrenaline Rush, red. -/
def MON_263_R : CardDef :=
  { lessLifePlay MON_263_R_meta (.addPower (.const 3)) with status := .full }

/-- Adrenaline Rush, yellow. -/
def MON_264_Y : CardDef :=
  { lessLifePlay MON_264_Y_meta (.addPower (.const 3)) with status := .full }

/-- Adrenaline Rush, blue. -/
def MON_265_B : CardDef :=
  { lessLifePlay MON_265_B_meta (.addPower (.const 3)) with status := .full }

/-- Brandish, red. -/
def MON_269_R : CardDef :=
  { brandish MON_269_R_meta with status := .full }

/-- Brandish, yellow. -/
def MON_270_Y : CardDef :=
  { brandish MON_270_Y_meta with status := .full }

/-- Brandish, blue. -/
def MON_271_B : CardDef :=
  { brandish MON_271_B_meta with status := .full }

/-- Overload, red. -/
def MON_275_R : CardDef :=
  { overloadAttack MON_275_R_meta with status := .full }

/-- Overload, yellow. -/
def MON_276_Y : CardDef :=
  { overloadAttack MON_276_Y_meta with status := .full }

/-- Overload, blue. -/
def MON_277_B : CardDef :=
  { overloadAttack MON_277_B_meta with status := .full }

/-- Pound for Pound, red. -/
def MON_278_R : CardDef :=
  { lessLifePlay MON_278_R_meta (.grantKeyword .dominate) with status := .full }

/-- Pound for Pound, yellow. -/
def MON_279_Y : CardDef :=
  { lessLifePlay MON_279_Y_meta (.grantKeyword .dominate) with status := .full }

/-- Pound for Pound, blue. -/
def MON_280_B : CardDef :=
  { lessLifePlay MON_280_B_meta (.grantKeyword .dominate) with status := .full }

/-- Dusk Path Pilgrimage strengthens a weapon attack and rewards a hit with another use of that weapon. -/
def duskPathPilgrimage (base : CardDef) (power : Int) : CardDef :=
  let scope := ModScope.nextAttack CardFilter.weaponAttack
  let hit := Effect.may (.grant (.obj .currentAttack) .additionalWeaponAttack .thisTurn) .nop
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.addPower (.const power)) .thisTurn,
    .grant scope (.grantTrigger .onHit none hit) .thisTurn ] })

/-- Dusk Path Pilgrimage, red. -/
def MON_110_R : CardDef := { duskPathPilgrimage MON_110_R_meta 3 with status := .full }

/-- Dusk Path Pilgrimage, yellow. -/
def MON_111_Y : CardDef := { duskPathPilgrimage MON_111_Y_meta 2 with status := .full }

/-- Dusk Path Pilgrimage, blue. -/
def MON_112_B : CardDef := { duskPathPilgrimage MON_112_B_meta 1 with status := .full }

/-- Minnowism waits for the next attack action whose base power is at most three. -/
def minnowism (base : CardDef) (power : Nat) : CardDef :=
  let filter := { CardFilter.attackAction with maxPower := some 3 }
  WTR.draftCard base [] (some {
    body := .grant (.nextCardPlayed filter) (.addPower (.const power)) .thisTurn })

/-- Minnowism, red. -/
def MON_296_R : CardDef := { minnowism MON_296_R_meta 3 with status := .full }

/-- Minnowism, yellow. -/
def MON_297_Y : CardDef := { minnowism MON_297_Y_meta 2 with status := .full }

/-- Minnowism, blue. -/
def MON_298_B : CardDef := { minnowism MON_298_B_meta 1 with status := .full }

/-- Rules-complete card definitions. -/
def overrides : List CardDef :=
  [
   MON_110_R, MON_111_Y, MON_112_B, MON_296_R, MON_297_Y, MON_298_B,
   MON_263_R, MON_264_Y, MON_265_B, MON_269_R, MON_270_Y, MON_271_B,
   MON_275_R, MON_276_Y, MON_277_B, MON_278_R, MON_279_Y, MON_280_B,
   MON_098_R, MON_099_Y, MON_100_B, MON_101_R, MON_102_Y, MON_103_B,
   MON_104, MON_226_R, MON_227_Y, MON_228_B, MON_302_Y, BOL_006, CHN_006, PSM_007, MON_092_R, MON_093_Y, MON_094_B]

/-- Logical cards introduced in the Monarch booster and its four launch-day Blitz decks. -/
def monCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MON

end
