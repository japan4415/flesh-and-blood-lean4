module

public import FabCards.PRM.Meta

/-!
# HER hero promos (`HER`)

Effect IR overrides for the logical cards first printed in HER hero promos (promo release).
-/

@[expose] public section

namespace FabCards.PRM.HER

open Fab FabCards.PRM.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in HER hero promos. -/
def herCards : List CardDef :=
  [
    HER_100_meta, HER_117_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PRM.HER

end
