module

public import FabCards.MON.Meta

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

/-- Rules-complete card definitions. -/
def overrides : List CardDef :=
  [MON_098_R, MON_099_Y, MON_100_B, MON_101_R, MON_102_Y, MON_103_B,
   MON_104, MON_226_R, MON_227_Y, MON_228_B, MON_302_Y, BOL_006, CHN_006, PSM_007, MON_092_R, MON_093_Y, MON_094_B]

/-- Logical cards introduced in the Monarch booster and its four launch-day Blitz decks. -/
def monCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MON

end
