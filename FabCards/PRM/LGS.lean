module

public import FabCards.PRM.Meta

/-!
# LGS local game store promos (`LGS`)

Effect IR overrides for the logical cards first printed in LGS local game store promos (promo release).
-/

@[expose] public section

namespace FabCards.PRM.LGS

open Fab FabCards.PRM.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in LGS local game store promos. -/
def lgsCards : List CardDef :=
  [
    LGS_099_Y_meta, LGS_176_R_meta, LGS_177_Y_meta, LGS_178_B_meta, LGS_355_B_meta, LGS_360_Y_meta,
    LGS_361_B_meta, LGS_387_R_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PRM.LGS

end
