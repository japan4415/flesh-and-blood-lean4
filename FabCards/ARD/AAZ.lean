module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Azalea (`AAZ`)

Effect IR overrides for the logical cards first printed in Armory Deck - Azalea (2024-08-02).
-/

@[expose] public section

namespace FabCards.ARD.AAZ

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Azalea. -/
def aazCards : List CardDef :=
  [
    AAZ_004_meta, AAZ_005_meta, AAZ_006_meta, AAZ_007_meta, AAZ_016_R_meta, AAZ_024_Y_meta,
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AAZ

end
