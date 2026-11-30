module

public import FabCards.CRU.Meta

@[expose] public section

namespace FabCards.CRU

open Fab

/-- Crucible of War cards with new logical IDs. Earlier printings retain their own IDs. -/
def cruCards : List CardDef :=
  Meta.allMeta

end FabCards.CRU

end
