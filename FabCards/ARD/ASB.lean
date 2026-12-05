module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Boltyn (`ASB`)

Effect IR overrides for the logical cards first printed in Armory Deck - Boltyn (2024-07-12).
-/

@[expose] public section

namespace FabCards.ARD.ASB

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Boltyn. -/
def asbCards : List CardDef :=
  [
    ASB_003_meta, ASB_004_meta, ASB_005_meta, ASB_006_meta, ASB_025_Y_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.ASB

end
