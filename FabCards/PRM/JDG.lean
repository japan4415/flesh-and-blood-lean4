module

public import FabCards.PRM.Meta

/-!
# JDG judge promos (`JDG`)

Effect IR overrides for the logical cards first printed in JDG judge promos (promo release).
-/

@[expose] public section

namespace FabCards.PRM.JDG

open Fab FabCards.PRM.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in JDG judge promos. -/
def jdgCards : List CardDef :=
  [
    JDG_000_meta, JDG_001_meta, JDG_003_meta, JDG_005_meta, JDG_006_meta, JDG_009_meta,
    JDG_019_meta, JDG_024_meta, JDG_025_meta, JDG_030_meta, JDG_038_meta, JDG_060_meta,
    JDG_062_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PRM.JDG

end
