module

public import FabCards.PRM.Meta
public import FabCards.WTR

/-!
# FAB promos (`FAB`)

Effect IR overrides for the logical cards first printed in FAB promos (promo release).
-/

@[expose] public section

namespace FabCards.PRM.FAB

open Fab FabCards.PRM.Meta

/-- Hummingbird offers one of three start-of-turn choices for every hero. -/
def FAB_094 : CardDef :=
  { WTR.draftCard FAB_094_meta [
      .triggered .onStartOfTurn false none none {
        modes := [
          { label := some "Quicken", body := .prim (.eachHeroCreatesToken WTR.WTR_225.id) },
          { label := some "Draw", body := .prim (.drawForEachHero true) },
          { label := some "Life", body := .prim (.gainLifeForEachHero true) } ] } ]
    with status := .full }

/-- Diamond destroys itself to draw a card with Go Again. -/
def FAB_165 : CardDef :=
  { WTR.draftCard FAB_165_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
        body := .prim (.draw .controller (.const 1)) } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [FAB_094, FAB_165]

/-- Logical cards first printed in FAB promos. -/
def fabCards : List CardDef :=
  [
    FAB_094_meta, FAB_165_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PRM.FAB

end
