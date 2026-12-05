module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Maxx (`AMX`)

Effect IR overrides for the logical cards first printed in Armory Deck - Maxx (2025-04-17).
-/

@[expose] public section

namespace FabCards.ARD.AMX

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Maxx. -/
def amxCards : List CardDef :=
  [
    AMX_003_meta, AMX_004_meta, AMX_005_meta, AMX_006_meta, AMX_018_R_meta, AMX_022_Y_meta,
    AMX_026_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AMX

end
