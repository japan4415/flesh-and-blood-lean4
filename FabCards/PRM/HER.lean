module

public import FabCards.DYN
public import FabCards.PRM.Meta
public import FabCards.WTR

/-!
# HER hero promos (`HER`)

Effect IR overrides for the logical cards first printed in HER hero promos (promo release).
-/

@[expose] public section

namespace FabCards.PRM.HER

open Fab FabCards.PRM.Meta

/-- Cards in this product whose effect IR is transcribed. -/
/-- Squizzy & Floof trades a Bauble on each opposing turn start for a Gold token. -/
def HER_100 : CardDef :=
  { WTR.draftCard HER_100_meta [
      .triggered .onOpponentStartOfTurn false none none {
        body := .mayForPlayer .opposingHero
          (.prim (.createCard .opposingHero WTR.WTR_224_Y.id 1 .hand))
          (.prim (.createToken .controller DYN.DYN_243.id 1)) } ]
    with status := .full }

/-- Cards whose effect IR is transcribed. -/
def overrides : List CardDef := [HER_100]

/-- Logical cards first printed in HER hero promos. -/
def herCards : List CardDef :=
  [
    HER_100_meta, HER_117_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PRM.HER

end
