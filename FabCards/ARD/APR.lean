module

public import FabCards.ARD.Meta
public import FabCards.WTR

/-!
# Armory Deck Legends - Prism (`APR`)

Effect IR overrides for the logical cards first printed in Armory Deck Legends - Prism (2025-07-24).
-/

@[expose] public section

namespace FabCards.ARD.APR

open Fab FabCards.ARD.Meta

/-- Halo of Lumina Light can return a banished yellow aura to the arena when destroyed. -/
def APR_003 : CardDef :=
  { WTR.draftCard APR_003_meta [
      .triggered .onDestroy false none none {
        body := .prim (.putPublicPermanents .controller
          { subtypes := [.aura], color := some .yellow } 1 false) } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [APR_003]

/-- Logical cards first printed in Armory Deck Legends - Prism. -/
def aprCards : List CardDef :=
  [
    APR_003_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.APR

end
