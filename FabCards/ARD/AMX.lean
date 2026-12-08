module

public import FabCards.ARD.Meta
public import FabCards.EVO
public import FabCards.WTR

/-!
# Armory Deck - Maxx (`AMX`)

Effect IR overrides for the logical cards first printed in Armory Deck - Maxx (2025-04-17).
-/

@[expose] public section

namespace FabCards.ARD.AMX

open Fab FabCards.ARD.Meta

/-- Breaker Helm Protos trades a Hyper Driver for a card and extra defense. -/
def AMX_003 : CardDef :=
  let driver : CardFilter := { nameIn := ["Hyper Driver"] }
  { WTR.draftCard AMX_003_meta [
      .triggered .onDefend false none (some (.zoneCountGe .controller .hand driver 1)) {
        body := .may (.seqL [
          .prim (.discardChoice .controller driver (.const 1)),
          .prim (.draw .controller (.const 1)),
          .grant .self_ (.addDefense (.const 1)) .thisTurn ]) .nop } ]
    with status := .full }

/-- Fist Pump rewards banishing a Hyper Driver for Boost with wrench power. -/
def AMX_005 : CardDef :=
  { WTR.draftCard AMX_005_meta [
      .triggered (.onBoostBanishMatching { nameIn := ["Hyper Driver"] }) false none none {
        targets := [{ kind := .weapon .controller, filter := { subtypes := [.wrench] } }]
        body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisTurn } ]
    with status := .full }

/-- Drive Brake removes its own defense counter when a Hyper Driver is banished for Boost. -/
def AMX_006 : CardDef :=
  { WTR.draftCard AMX_006_meta [
      .triggered (.onBoostBanishMatching { nameIn := ["Hyper Driver"] }) false none none {
        body := .prim (.removeCounter .self_ .minusOneDefense (.const 1)) } ]
    with status := .full }

/-- Clamp Press is a cranked item that strengthens every controlled wrench. -/
def AMX_026_B : CardDef :=
  { EVO.crankItem AMX_026_B_meta 2 [
      .static_ none (.allMatching .controller { subtypes := [.wrench] }) (.addPower (.const 2)) ]
    with status := .full }

/-- Puffer Jacket adds a steam counter to non-token Hyper Drivers entering the arena. -/
def AMX_004 : CardDef :=
  let hyper : CardFilter := { nameIn := ["Hyper Driver"], excludeTypes := [.token] }
  { WTR.draftCard AMX_004_meta [
      .static_ none (.allMatchingCards hyper) (.entersWithCounterMatching hyper .steam 1) ]
    with status := .full }

/-- Twintek Charging Station strengthens the next boosted attack and can recycle a Hyper Driver. -/
def AMX_018_R : CardDef :=
  let hyper : CardFilter := { nameIn := ["Hyper Driver"] }
  let recycle : Effect := .may (.seqL [
    .prim (.putGraveyardCardOnDeck .controller hyper false false),
    .prim (.shuffleZone .controller .deck),
    .prim (.gainResource .controller (.const 1)) ]) .nop
  { WTR.draftCard AMX_018_R_meta [] (some {
      body := .seqL [
        .grant (.nextAttackWithCost .boost) (.addPower (.const 3)) .thisTurn,
        .ifThen (.zoneCountGe .controller .graveyard hyper 1) recycle .nop ] })
    with status := .full }

/-- Construct Bank Breaker transforms an equipped wrench and three Hyper Drivers into a weapon. -/
def AMX_022_Y : CardDef :=
  let wrench : CardFilter := { types := [.weapon], subtypes := [.wrench] }
  let driver : CardFilter := { nameIn := ["Hyper Driver"] }
  let requirements := [(wrench, 1), (driver, 3)]
  let back := AMX_022_Y_meta.back.map fun face => { face with
    activationLimits := [(0, 2)]
    abilities := [
      .activated .action true { actionPoints := 1, resources := 1 } [] (some .crankedThisTurn) false {
        body := .prim (.arenaAttack .wrench) },
      .triggered .onAttack false none none {
        body := .banishSubcardForAttack .self_ [.overpower, .goAgain] } ] }
  { AMX_022_Y_meta with back, front := { AMX_022_Y_meta.front with
      playEffect := some { body := .prim (.transform (.constructEquipped requirements)) } }, status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [AMX_003, AMX_004, AMX_005, AMX_006, AMX_018_R, AMX_022_Y, AMX_026_B]

/-- Logical cards first printed in Armory Deck - Maxx. -/
def amxCards : List CardDef :=
  [
    AMX_003_meta, AMX_004_meta, AMX_005_meta, AMX_006_meta, AMX_018_R_meta, AMX_022_Y_meta,
    AMX_026_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AMX

end
