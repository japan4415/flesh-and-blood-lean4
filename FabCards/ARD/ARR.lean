module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Rhinar (`ARR`)

Effect IR overrides for the logical cards first printed in Armory Deck - Rhinar (2025-11-14).
-/

@[expose] public section

namespace FabCards.ARD.ARR

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Rhinar. -/
def arrCards : List CardDef :=
  [
    ARR_003_meta, ARR_004_meta, ARR_006_meta, ARR_008_R_meta, ARR_009_R_meta, ARR_017_Y_meta,
    ARR_021_Y_meta, ARR_022_B_meta, ARR_028_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.ARR

end
