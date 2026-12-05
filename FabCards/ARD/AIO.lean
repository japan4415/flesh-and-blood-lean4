module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Dash I/O (`AIO`)

Effect IR overrides for the logical cards first printed in Armory Deck - Dash I/O (2024-10-18).
-/

@[expose] public section

namespace FabCards.ARD.AIO

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Dash I/O. -/
def aioCards : List CardDef :=
  [
    AIO_003_meta, AIO_004_meta, AIO_005_meta, AIO_006_meta, AIO_009_R_meta, AIO_026_B_meta,
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AIO

end
