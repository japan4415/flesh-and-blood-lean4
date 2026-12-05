module

public import FabCards.ARD.Meta

/-!
# Armory Deck Origins - Jarl Vetreiði (`AJV`)

Effect IR overrides for the logical cards first printed in Armory Deck Origins - Jarl Vetreiði (2024-11-29).
-/

@[expose] public section

namespace FabCards.ARD.AJV

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck Origins - Jarl Vetreiði. -/
def ajvCards : List CardDef :=
  [
    AJV_002_meta, AJV_004_meta, AJV_005_meta, AJV_006_meta, AJV_007_meta, AJV_013_R_meta,
    AJV_017_B_meta, AJV_018_B_meta, AJV_020_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AJV

end
