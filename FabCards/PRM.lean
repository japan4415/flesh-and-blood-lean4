module

public import FabCards.PRM.FAB
public import FabCards.PRM.HER
public import FabCards.PRM.JDG
public import FabCards.PRM.LGS

/-!
# Promo logical cards (FAB / HER / JDG / LGS)

One module per promo set holds the effect IR overrides for the constructed-format promos
and the special-use judge and social promos that are not part of a booster or Armory Deck.
-/

@[expose] public section

namespace FabCards.PRM

open Fab

/-- Logical cards first printed in a promo set. -/
def prmCards : List CardDef :=
  FAB.fabCards ++ HER.herCards ++ JDG.jdgCards ++ LGS.lgsCards

end FabCards.PRM

end
