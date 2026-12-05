module

public import FabCards.ARD.Meta

/-!
# Armory Deck Origins - Hala (`AHA`)

Effect IR overrides for the logical cards first printed in Armory Deck Origins - Hala (2026-04-17).
-/

@[expose] public section

namespace FabCards.ARD.AHA

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck Origins - Hala. -/
def ahaCards : List CardDef :=
  [
    AHA_003_meta, AHA_005_meta, AHA_006_meta, AHA_009_R_meta, AHA_011_R_meta, AHA_016_Y_meta,
    AHA_023_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AHA

end
