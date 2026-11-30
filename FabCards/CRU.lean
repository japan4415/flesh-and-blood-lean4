module

public import FabCards.CRU.Meta

@[expose] public section

namespace FabCards.CRU

open Fab FabCards.CRU.Meta

/-- Red Brutal Assault. -/
def CRU_192_R : CardDef := { CRU_192_R_meta with status := .full }

/-- Yellow Brutal Assault. -/
def CRU_193_Y : CardDef := { CRU_193_Y_meta with status := .full }

/-- Rules-complete card definitions. -/
def overrides : List CardDef :=
  [CRU_192_R, CRU_193_Y]

/-- Crucible of War cards with new logical IDs. Earlier printings retain their own IDs. -/
def cruCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.CRU

end
