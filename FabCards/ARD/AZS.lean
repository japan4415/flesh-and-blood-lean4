module

public import FabCards.ARD.Meta
public import FabCards.ELE
public import FabCards.OMN
public import FabCards.WTR

/-!
# Armory Deck - Zyggy (`AZS`)

Effect IR overrides for the logical cards first printed in Armory Deck - Zyggy (2026-05-29).
-/

@[expose] public section

namespace FabCards.ARD.AZS

open Fab FabCards.ARD.Meta

/-- Blitz Kicks is an instant-speed token source after an instant was played. -/
def AZS_006 : CardDef :=
  { WTR.draftCard AZS_006_meta [
      .activated .instant false { resources := 1 } [{ cost := .destroySelf }]
        (some (.playedCardTypeThisTurn .instant)) false {
        body := .prim (.createToken .controller ELE.ELE_110.id 1) } ]
    with status := .full }

/-- Shattering Stardust amps when it fragments and blinks a Lightning aura on hit. -/
def AZS_014_R : CardDef :=
  { WTR.draftCard AZS_014_R_meta [
      .triggered .onFragment false none none { body := .prim (.amp .controller 1) },
      .triggered .onHitHero false none none { body := .may OMN.holoFlicker .nop } ]
    with status := .full }

/-- Stardust Spike rewards leaving the arena with a resource and an Amp. -/
def AZS_017_R : CardDef :=
  { WTR.draftCard AZS_017_R_meta [
      .triggered .onLeaveArena false none none {
        body := .seqL [
          .prim (.gainResource .controller (.const 1)),
          .prim (.amp .controller 1) ] } ]
    with status := .full }

/-- Blur Reality blinks a Lightning aura to reset its holo counter. -/
def AZS_025_B : CardDef :=
  { WTR.draftCard AZS_025_B_meta [] (some { body := OMN.holoFlicker }) with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [AZS_006, AZS_014_R, AZS_017_R, AZS_025_B]

/-- Logical cards first printed in Armory Deck - Zyggy. -/
def azsCards : List CardDef :=
  [
    AZS_006_meta, AZS_014_R_meta, AZS_017_R_meta, AZS_025_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AZS

end
