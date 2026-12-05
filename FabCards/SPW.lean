module

public import FabCards.SPW.Meta

/-!
# Smash Palace - Chorus of Steel (SPW)

Handwritten effect IR transcriptions for the four logical cards first printed in the
Smash Palace - Chorus of Steel event product.
-/

@[expose] public section

namespace FabCards.SPW

open Fab FabCards.SPW.Meta

/-- Logical cards first printed in Smash Palace - Chorus of Steel. -/
def spwCards : List CardDef := Meta.allMeta

end FabCards.SPW

end
