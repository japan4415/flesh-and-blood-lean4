module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Zyggy (`AZS`)

Effect IR overrides for the logical cards first printed in Armory Deck - Zyggy (2026-05-29).
-/

@[expose] public section

namespace FabCards.ARD.AZS

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Zyggy. -/
def azsCards : List CardDef :=
  [
    AZS_006_meta, AZS_014_R_meta, AZS_017_R_meta, AZS_025_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AZS

end
