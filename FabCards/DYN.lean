module

public import FabCards.DYN.Meta
public import FabCards.WTR

@[expose] public section

namespace FabCards.DYN

open Fab FabCards.DYN.Meta

/-- Steelbraid Buckler uses the standard off-hand defense and Temper rules. -/
def DYN_027 : CardDef := { DYN_027_meta with status := .full }

/-- Felling Swing increases one future axe attack. -/
def fellingSwing (base : CardDef) (power : Nat) : CardDef :=
  let axe := { CardFilter.weaponAttack with subtypes := [.axe] }
  WTR.draftCard base [] (some { body := .grant (.nextAttack axe) (.addPower (.const power)) .thisTurn })

/-- Red Felling Swing. -/
def DYN_082_R : CardDef := { fellingSwing DYN_082_R_meta 6 with status := .full }

/-- Yellow Felling Swing. -/
def DYN_083_Y : CardDef := { fellingSwing DYN_083_Y_meta 5 with status := .full }

/-- Blue Felling Swing. -/
def DYN_084_B : CardDef := { fellingSwing DYN_084_B_meta 4 with status := .full }

/-- Spell Fray Tiara uses the standard Spellvoid rule. -/
def DYN_236 : CardDef := { DYN_236_meta with status := .full }

/-- Destroy the blessing when its controller's turn begins, then resolve its reward. -/
def blessing (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfTurn false none none {
    body := .seqL [.prim (.destroy .self_), reward] }]

/-- A blessing grants power to the next qualifying attack, including weapon attacks. -/
def attackBlessing (base : CardDef) (filter : CardFilter) (power : Nat) : CardDef :=
  blessing base (.grant (.nextAttack filter) (.addPower (.const power)) .thisTurn)

/-- A blessing creates the stated number of tokens as its reward. -/
def tokenBlessing (base : CardDef) (token : CardId) (amount : Nat) : CardDef :=
  blessing base (.prim (.createToken .controller token amount))

/-- Grant power when the random discard paid for this attack meets the threshold. -/
def madcapMuscle (base : CardDef) : CardDef :=
  WTR.draftCard base [] (some {
    extraCosts := [{ cost := .discardRandom 1 }]
    body := .ifThen (.lastDiscardedMatches WTR.power6Filter)
      (.grant .self_ (.addPower (.const 3)) .thisChainLink) .nop })

/-- Use the previous attack's name to determine the bonus on this chain link. -/
def tigerCombo (base : CardDef) (power : Nat) (goAgain : Bool) : CardDef :=
  let powerBonus := Effect.grant .self_ (.addPower (.const power)) .thisChainLink
  let effect := if goAgain then
    Effect.seqL [powerBonus, .grant .self_ (.grantKeyword .goAgain) .thisChainLink]
    else powerBonus
  WTR.comboAttack base "Crouching Tiger" effect

/-- Red Blessing of Savagery. -/
def DYN_013_R : CardDef := { attackBlessing DYN_013_R_meta WTR.power6Filter 3 with status := .full }

/-- Yellow Blessing of Savagery. -/
def DYN_014_Y : CardDef := { attackBlessing DYN_014_Y_meta WTR.power6Filter 2 with status := .full }

/-- Blue Blessing of Savagery. -/
def DYN_015_B : CardDef := { attackBlessing DYN_015_B_meta WTR.power6Filter 1 with status := .full }

/-- Red Madcap Charger. -/
def DYN_016_R : CardDef := { WTR.breakneckBattery DYN_016_R_meta with status := .full }

/-- Yellow Madcap Charger. -/
def DYN_017_Y : CardDef := { WTR.breakneckBattery DYN_017_Y_meta with status := .full }

/-- Blue Madcap Charger. -/
def DYN_018_B : CardDef := { WTR.breakneckBattery DYN_018_B_meta with status := .full }

/-- Red Madcap Muscle. -/
def DYN_019_R : CardDef := { madcapMuscle DYN_019_R_meta with status := .full }

/-- Yellow Madcap Muscle. -/
def DYN_020_Y : CardDef := { madcapMuscle DYN_020_Y_meta with status := .full }

/-- Blue Madcap Muscle. -/
def DYN_021_B : CardDef := { madcapMuscle DYN_021_B_meta with status := .full }

/-- Red Pouncing Qi. -/
def DYN_056_R : CardDef := { tigerCombo DYN_056_R_meta 1 true with status := .full }

/-- Yellow Pouncing Qi. -/
def DYN_057_Y : CardDef := { tigerCombo DYN_057_Y_meta 1 true with status := .full }

/-- Blue Pouncing Qi. -/
def DYN_058_B : CardDef := { tigerCombo DYN_058_B_meta 1 true with status := .full }

/-- Red Qi Unleashed. -/
def DYN_059_R : CardDef := { tigerCombo DYN_059_R_meta 4 false with status := .full }

/-- Yellow Qi Unleashed. -/
def DYN_060_Y : CardDef := { tigerCombo DYN_060_Y_meta 4 false with status := .full }

/-- Blue Qi Unleashed. -/
def DYN_061_B : CardDef := { tigerCombo DYN_061_B_meta 4 false with status := .full }

/-- Red Blessing of Steel. -/
def DYN_073_R : CardDef := { attackBlessing DYN_073_R_meta .weaponAttack 3 with status := .full }

/-- Yellow Blessing of Steel. -/
def DYN_074_Y : CardDef := { attackBlessing DYN_074_Y_meta .weaponAttack 2 with status := .full }

/-- Blue Blessing of Steel. -/
def DYN_075_B : CardDef := { attackBlessing DYN_075_B_meta .weaponAttack 1 with status := .full }

/-- Red Blessing of Occult. -/
def DYN_179_R : CardDef := { tokenBlessing DYN_179_R_meta ⟨"ARC_112"⟩ 3 with status := .full }

/-- Yellow Blessing of Occult. -/
def DYN_180_Y : CardDef := { tokenBlessing DYN_180_Y_meta ⟨"ARC_112"⟩ 2 with status := .full }

/-- Blue Blessing of Occult. -/
def DYN_181_B : CardDef := { tokenBlessing DYN_181_B_meta ⟨"ARC_112"⟩ 1 with status := .full }

/-- Red Blessing of Spirits. -/
def DYN_218_R : CardDef := { tokenBlessing DYN_218_R_meta ⟨"MON_104"⟩ 3 with status := .full }

/-- Yellow Blessing of Spirits. -/
def DYN_219_Y : CardDef := { tokenBlessing DYN_219_Y_meta ⟨"MON_104"⟩ 2 with status := .full }

/-- Blue Blessing of Spirits. -/
def DYN_220_B : CardDef := { tokenBlessing DYN_220_B_meta ⟨"MON_104"⟩ 1 with status := .full }

/-- Gold is spent before its draw effect resolves. -/
def DYN_243 : CardDef := { WTR.draftCard DYN_243_meta [
    .activated .action false { actionPoints := 1, resources := 2 }
      [{ cost := .destroySelf }] none true { body := .prim (.draw .controller (.const 1)) }] with status := .full }

/-- Ponder destroys itself and draws a card at the start of its controller's end phase. -/
def DYN_244 : CardDef := { WTR.draftCard DYN_244_meta [
    .triggered .onStartOfEndPhase false none none { body := .seqL [
      .prim (.destroy .self_), .prim (.draw .controller (.const 1)) ] }] with status := .full }

/-- Spellbane Aegis uses printed Spellvoid. -/
def DYN_246 : CardDef := { DYN_246_meta with status := .full }

/-- Grant Go Again and the color-specific Piercing value to the next sword or dagger attack. -/
def precisionPress (base : CardDef) (piercing : Nat) : CardDef :=
  let scope := ModScope.nextAttack { CardFilter.weaponAttack with anySubtypes := [.sword, .dagger] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.grantKeyword .goAgain) .thisTurn,
    .grant scope (.grantKeyword (.piercing piercing)) .thisTurn ] })

/-- Precision Press, red. -/
def DYN_076_R : CardDef := { precisionPress DYN_076_R_meta 3 with status := .full }

/-- Precision Press, yellow. -/
def DYN_077_Y : CardDef := { precisionPress DYN_077_Y_meta 2 with status := .full }

/-- Precision Press, blue. -/
def DYN_078_B : CardDef := { precisionPress DYN_078_B_meta 1 with status := .full }

/-- Card definitions with behavior available in the simulation database. -/
def overrides : List CardDef := [DYN_027, DYN_082_R, DYN_083_Y, DYN_084_B, DYN_236,
   DYN_013_R, DYN_014_Y, DYN_015_B, DYN_016_R, DYN_017_Y,
   DYN_018_B, DYN_019_R, DYN_020_Y, DYN_021_B, DYN_056_R,
   DYN_057_Y, DYN_058_B, DYN_059_R, DYN_060_Y, DYN_061_B,
   DYN_073_R, DYN_074_Y, DYN_075_B, DYN_076_R, DYN_077_Y, DYN_078_B,
   DYN_179_R, DYN_180_Y,
   DYN_181_B, DYN_218_R, DYN_219_Y, DYN_220_B, DYN_243, DYN_244,
   DYN_246]

/-- Logical cards first printed in the Dynasty booster. -/
def dynCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.DYN

end
