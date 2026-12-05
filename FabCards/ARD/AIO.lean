module

public import FabCards.ARD.Meta
public import FabCards.EVO
public import FabCards.WTR

/-!
# Armory Deck - Dash I/O (`AIO`)

Effect IR overrides for the logical cards first printed in Armory Deck - Dash I/O (2024-10-18).
-/

@[expose] public section

namespace FabCards.ARD.AIO

open Fab FabCards.ARD.Meta

/-- Heavy Industry Surveillance can banish a Mechanologist card to raise its own defense. -/
def AIO_003 : CardDef :=
  { WTR.draftCard AIO_003_meta [
      .triggered .onDefend false none none {
        body := .may (.bindBanishTopCount .controller 1 { supertypes := [.class_ .mechanologist] }
          ⟨0⟩ (.grant .self_ (.addDefense (.varVal ⟨0⟩)) .thisTurn)) .nop } ]
    with status := .full }

/-- Heavy Industry Power Plant rewards every later Boost this turn with a resource. -/
def AIO_004 : CardDef :=
  { WTR.draftCard AIO_004_meta [
      .activated .action false { resources := 1 } [{ cost := .destroySelf }] none true {
        body := .onBoostThisTurn (.prim (.gainResource .controller (.const 1))) } ]
    with status := .full }

/-- Heavy Industry Ram Stop can pay one resource for an extra point of defense. -/
def AIO_005 : CardDef :=
  { WTR.draftCard AIO_005_meta [
      .triggered .onDefend false none none {
        body := .mayPayResources .controller 1 (.grant .self_ (.addDefense (.const 1)) .thisTurn) } ]
    with status := .full }

/-- Heavy Industry Gear Shift converts banished Mechanologist cards into action points. -/
def AIO_006 : CardDef :=
  { WTR.draftCard AIO_006_meta [
      .activated .action false {} [{ cost := .destroySelf }] none false {
        body := .bindBanishTopCount .controller 2 { supertypes := [.class_ .mechanologist] } ⟨0⟩
          (.prim (.gainAP .controller (.varVal ⟨0⟩))) } ]
    with status := .full }

/-- Fast and Furious grows after a crank and loads a cranked item when banished for Boost. -/
def AIO_009_R : CardDef :=
  { WTR.draftCard AIO_009_R_meta [
      .static_ (some .crankedThisTurn) .self_ (.addPower (.const 1)),
      .triggered .onBanishedForBoost false none none {
        body := .prim (.addCounterToControlledPermanent { subtypes := [.item], keywords := [.crank] }
          .steam 1) } ]
    with status := .full }

/-- Cerebellum Processor is a cranked item that draws once each turn. -/
def AIO_026_B : CardDef :=
  { EVO.crankItem AIO_026_B_meta 2 [
      .activated .action true {} [] none false { body := .prim (.draw .controller (.const 1)) } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [AIO_003, AIO_004, AIO_005, AIO_006, AIO_009_R, AIO_026_B]

/-- Logical cards first printed in Armory Deck - Dash I/O. -/
def aioCards : List CardDef :=
  [
    AIO_003_meta, AIO_004_meta, AIO_005_meta, AIO_006_meta, AIO_009_R_meta, AIO_026_B_meta,
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AIO

end
