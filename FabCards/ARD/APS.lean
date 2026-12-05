module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Pleiades (`APS`)

Effect IR overrides for the logical cards first printed in Armory Deck - Pleiades (2025-09-19).
-/

@[expose] public section

namespace FabCards.ARD.APS

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Pleiades. -/
def apsCards : List CardDef :=
  [
    APS_003_meta, APS_008_R_meta, APS_019_B_meta, APS_024_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.APS

end
