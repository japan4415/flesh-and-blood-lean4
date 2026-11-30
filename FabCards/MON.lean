module

public import FabCards.MON.Meta

@[expose] public section

namespace FabCards.MON

open Fab

/-- Logical cards introduced in the Monarch booster and its four launch-day Blitz decks. -/
def monCards : List CardDef :=
  Meta.allMeta

end FabCards.MON

end
