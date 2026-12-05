module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Kayo (`AKO`)

Effect IR overrides for the logical cards first printed in Armory Deck - Kayo (2024-05-03).
-/

@[expose] public section

namespace FabCards.ARD.AKO

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Kayo. -/
def akoCards : List CardDef :=
  [
    AKO_004_meta, AKO_005_meta, AKO_013_R_meta, AKO_024_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AKO

end
