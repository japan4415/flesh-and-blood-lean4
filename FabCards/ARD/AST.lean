module

public import FabCards.ARD.Meta
public import FabCards.ELE
public import FabCards.WTR

/-!
# Armory Deck - Aurora (`AST`)

Effect IR overrides for the logical cards first printed in Armory Deck - Aurora (2025-03-14).
-/

@[expose] public section

namespace FabCards.ARD.AST

open Fab FabCards.ARD.Meta

/-- Shock Frock pays for a resource after a Lightning card was played. -/
def AST_004 : CardDef :=
  { WTR.draftCard AST_004_meta [
      .activated .action false {} [{ cost := .destroySelf }]
        (some (.playedSupertypeThisTurn (.talent .lightning))) true {
        body := .prim (.gainResource .controller (.const 1)) } ]
    with status := .full }

/-- Zap Clappers reveals an instant card to deal arcane damage to the attacker. -/
def AST_005 : CardDef :=
  { WTR.draftCard AST_005_meta [
      .triggered .onDefend false none none {
        body := .prim (.revealHandSubset .controller 1 false
          (.optionalArcaneFromMatchingCard { types := [.instant] } .attackingHero)) } ]
    with status := .full }

/-- Starlight Striders reveal an instant card to create an Embodiment of Lightning. -/
def AST_006 : CardDef :=
  { WTR.draftCard AST_006_meta [
      .triggered .onDefend false none none {
        body := .prim (.revealHandSubset .controller 1 false
          (.optionalTokenFromMatchingCard { types := [.instant] } ELE.ELE_110.id)) } ]
    with status := .full }

/-- Skyzyk grows while it has Go Again. -/
def AST_013_R : CardDef :=
  { WTR.draftCard AST_013_R_meta [
      .static_ (some (.sourceHasKeyword .goAgain)) .self_ (.addPower (.const 1)) ]
    with status := .full }

/-- Skyward Serenade chooses two of its three modes. -/
def AST_023_Y : CardDef :=
  let lightning : Effect := .prim (.createToken .controller ELE.ELE_110.id 1)
  let skyzyk : Effect := .prim (.searchDeck .controller { nameIn := ["Skyzyk"] } (some 1)
    .banished true (some .thisTurn))
  let power : Effect := .grant (.nextAttack {}) (.addPower (.const 1)) .thisTurn
  let pair (first second : Effect) : Effect := .seqL [first, .chooseOneL [second]]
  { WTR.draftCard AST_023_Y_meta [] (some {
      body := .chooseOneL [
        pair lightning skyzyk, pair lightning power,
        pair skyzyk lightning, pair skyzyk power,
        pair power lightning, pair power skyzyk ] })
    with status := .full }

/-- Spark Spray can pay one resource for extra power once defended. -/
def AST_015_R : CardDef :=
  { WTR.draftCard AST_015_R_meta [
      .triggered (.onDefendedThreshold 1) false none none {
        body := .mayPayResources .controller 1
          (.grant .self_ (.addPower (.const 1)) .thisChainLink) } ]
    with status := .full }

/-- Written in the Stars draws after arcane damage was dealt this turn. -/
def AST_027_B : CardDef :=
  { WTR.draftCard AST_027_B_meta [] (some {
      body := .seqL [
        .prim (.createToken .controller ELE.ELE_110.id 1),
        .ifThen (.dealtArcaneDamageThisTurn) (.prim (.draw .controller (.const 1))) .nop ] })
    with status := .full }

/-- Cap of Quick Thinking installs a this-turn discard-instant prevention. -/
def AST_003 : CardDef :=
  { WTR.draftCard AST_003_meta [
      .activated .instant false {} [{ cost := .destroySelf }] none false {
        body := .prim (.equipmentOperation (.installDiscardInstantPrevention 1)) } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [AST_003, AST_004, AST_005, AST_006, AST_013_R, AST_015_R, AST_023_Y, AST_027_B]

/-- Logical cards first printed in Armory Deck - Aurora. -/
def astCards : List CardDef :=
  [
    AST_003_meta, AST_004_meta, AST_005_meta, AST_006_meta, AST_013_R_meta, AST_015_R_meta,
    AST_023_Y_meta, AST_027_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AST

end
