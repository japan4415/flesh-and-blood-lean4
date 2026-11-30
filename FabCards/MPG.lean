module

public import FabCards.MPG.Meta
public import FabCards.WTR

@[expose] public section

namespace FabCards.MPG

open Fab FabCards.MPG.Meta

/-- Seismic Eruption creates three Seismic Surges at instant speed. -/
def MPG_024_Y : CardDef := { WTR.draftCard MPG_024_Y_meta [] (some {
  body := .prim (.createToken .controller WTR.WTR_075.id 3) }) with status := .full }

/-- Logical cards introduced with Mastery Pack Guardian and Smash Palace. -/
def mpgCards : List CardDef :=
  Meta.allMeta.map fun base => if base.id == MPG_024_Y.id then MPG_024_Y else base

end FabCards.MPG

end
