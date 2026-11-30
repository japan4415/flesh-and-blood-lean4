module

public import FabCards.MON.Meta

@[expose] public section

namespace FabCards.MON

open Fab FabCards.MON.Meta

/-- Red Smash with Big Tree. -/
def MON_226_R : CardDef := { MON_226_R_meta with status := .full }

/-- Yellow Smash with Big Tree. -/
def MON_227_Y : CardDef := { MON_227_Y_meta with status := .full }

/-- Blue Smash with Big Tree. -/
def MON_228_B : CardDef := { MON_228_B_meta with status := .full }

/-- Spectral Shield's printed Ward prevents damage and destroys the token. -/
def MON_104 : CardDef := { MON_104_meta with status := .full }

/-- Rules-complete card definitions. -/
def overrides : List CardDef :=
  [MON_104, MON_226_R, MON_227_Y, MON_228_B]

/-- Logical cards introduced in the Monarch booster and its four launch-day Blitz decks. -/
def monCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MON

end
