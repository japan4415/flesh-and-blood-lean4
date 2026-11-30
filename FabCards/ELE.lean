module

public import FabCards.ELE.Meta

@[expose] public section

namespace FabCards.ELE

open Fab

/-- Logical cards first printed in the Tales of Aria release. -/
def eleCards : List CardDef := Meta.allMeta

end FabCards.ELE

end
