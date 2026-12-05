module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Ira (`ASR`)

Effect IR overrides for the logical cards first printed in Armory Deck - Ira (2025-07-11).
-/

@[expose] public section

namespace FabCards.ARD.ASR

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Ira. -/
def asrCards : List CardDef :=
  [
    ASR_001_meta, ASR_003_meta, ASR_004_meta, ASR_005_meta, ASR_008_R_meta, ASR_012_R_meta,
    ASR_020_B_meta, ASR_022_B_meta, ASR_025_B_meta, ASR_026_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.ASR

end
