module

public import FabCards.ARD.Meta

/-!
# Armory Deck - Aurora (`AST`)

Effect IR overrides for the logical cards first printed in Armory Deck - Aurora (2025-03-14).
-/

@[expose] public section

namespace FabCards.ARD.AST

open Fab FabCards.ARD.Meta

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := []

/-- Logical cards first printed in Armory Deck - Aurora. -/
def astCards : List CardDef :=
  [
    AST_003_meta, AST_004_meta, AST_005_meta, AST_006_meta, AST_013_R_meta, AST_015_R_meta,
    AST_023_Y_meta, AST_027_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AST

end
