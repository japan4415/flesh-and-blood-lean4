module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Arakni (`AAC`)

Effect IR overrides for the logical cards first printed in Armory Deck - Arakni (2025-12-12).
-/

@[expose] public section

namespace FabCards.ARD.AAC

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Arakni. -/
def aacCards : List CardDef :=
  [
    AAC_004_meta, AAC_005_meta, AAC_006_meta, AAC_007_meta, AAC_009_R_meta, AAC_014_R_meta,
    AAC_022_Y_meta, AAC_028_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AAC

end
