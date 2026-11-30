module

public import FabCards.OMN.Meta

@[expose] public section

namespace FabCards.OMN

open Fab FabCards.OMN.Meta

/-- Electrolyze, red. -/
def OMN_163_R : CardDef := { OMN_163_R_meta with status := .full }

/-- Electrolyze, yellow. -/
def OMN_164_Y : CardDef := { OMN_164_Y_meta with status := .full }

/-- Electrolyze, blue. -/
def OMN_165_B : CardDef := { OMN_165_B_meta with status := .full }

/-- Logical cards first printed in Omens of the Third Age. -/
def omnCards : List CardDef :=
  let overrides := [OMN_163_R, OMN_164_Y, OMN_165_B]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.OMN

end
