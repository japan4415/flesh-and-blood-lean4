module

public import FabCards.PRM.Meta

/-!
# FAB promos (`FAB`)

Effect IR overrides for the logical cards first printed in FAB promos (promo release).
-/

@[expose] public section

namespace FabCards.PRM.FAB

open Fab FabCards.PRM.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in FAB promos. -/
def fabCards : List CardDef :=
  [
    FAB_094_meta, FAB_165_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PRM.FAB

end
