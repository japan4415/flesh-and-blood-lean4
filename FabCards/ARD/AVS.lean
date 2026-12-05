module

public import FabCards.ARD.Meta

/-!
# Armory Deck Legends - Viserai (`AVS`)

Effect IR overrides for the logical cards first printed in Armory Deck Legends - Viserai (2025-07-24).
-/

@[expose] public section

namespace FabCards.ARD.AVS

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck Legends - Viserai. -/
def avsCards : List CardDef :=
  [
    AVS_003_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AVS

end
