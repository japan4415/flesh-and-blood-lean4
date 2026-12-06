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

/-- Squizzy & Floof trades a Bauble on each opposing turn start for a Gold token. -/
def HER_100 : CardDef :=
  { WTR.draftCard HER_100_meta [
      .triggered .onOpponentStartOfTurn false none none {
        body := .mayForPlayer .opposingHero
          (.prim (.createCard .opposingHero WTR.WTR_224_Y.id (.const 1) .hand))
          (.prim (.createToken .controller DYN.DYN_243.id 1)) } ]
    with status := .full }

/-- Blaze, Firemind stores energy counters when opting and banishes an arcane action for X. -/
def HER_117 : CardDef :=
  { WTR.draftCard HER_117_meta [
      .triggered .onOpt false none none {
        body := .bindNumber ⟨0⟩ (.const 0)
          (.prim (.addCounter .self_ .energy (.varVal ⟨0⟩))) },
      .activated .instant true {} [{ cost := .removeCountersX .energy }] none false {
        body := .prim (.banishedCardEffect (.banishHandArcaneX
          { supertypes := [.class_ .wizard] })) } ]
    with status := .full }

/-- Cards whose effect IR is transcribed. -/
def overrides : List CardDef := [HER_100, HER_117]

/-- Logical cards first printed in HER hero promos. -/
def herCards : List CardDef :=
  [
    HER_100_meta, HER_117_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PRM.HER

end
