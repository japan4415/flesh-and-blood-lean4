module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Olympia (`AOL`)

Effect IR overrides for the logical cards first printed in Armory Deck - Olympia (2026-08-07).
-/

@[expose] public section

namespace FabCards.ARD.AOL

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Olympia. -/
def aolCards : List CardDef :=
  [
    AOL_004_meta, AOL_005_meta, AOL_006_meta, AOL_010_R_meta, AOL_014_R_meta, AOL_023_B_meta,
    AOL_026_B_meta, AOL_028_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AOL

end
