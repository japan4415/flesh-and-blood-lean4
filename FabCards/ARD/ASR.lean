module

public import FabCards.ARD.Meta
public import FabCards.WTR

/-!
# Armory Deck - Ira (`ASR`)

Effect IR overrides for the logical cards first printed in Armory Deck - Ira (2025-07-11).
-/

@[expose] public section

namespace FabCards.ARD.ASR

open Fab FabCards.ARD.Meta

/-- Ira, Scarlet Revenger strengthens the second attack of each turn. -/
def ASR_001 : CardDef :=
  { WTR.draftCard ASR_001_meta [.static_ none (.attackOrdinal 2) (.addPower (.const 1))]
    with status := .full }

/-- Iris of the Blossom searches and banishes a Whirling Mist Blossom. -/
def ASR_003 : CardDef :=
  { WTR.draftCard ASR_003_meta [
      .activated .instant false {} [{ cost := .tapSource }, { cost := .discardChoice .any 1 }]
        (some .controllerHitHeroThisTurn) false {
        body := .prim (.searchDeck .controller { nameIn := ["Whirling Mist Blossom"] } (some 1)
          .banished false (some .thisTurn) true) } ]
    with status := .full }

/-- Robe of Autumn's Fall trades itself for a resource after an Edge of Autumn hit. -/
def ASR_004 : CardDef :=
  { WTR.draftCard ASR_004_meta [
      .triggered (.onControlledWeaponHitMatching { nameIn := ["Edge of Autumn"] }) false none none {
        body := .may (.destroyThen .self_ (.prim (.gainResource .controller (.const 1)))) .nop } ]
    with status := .full }

/-- Enact Vengeance destroys the hit hero's arsenal after a qualifying Combo. -/
def ASR_008_R : CardDef :=
  let combo := Condition.or_ (.prevChainLinkNamed "Edge of Autumn")
    (.prevChainLinkNameContains "Vengeance")
  { WTR.draftCard ASR_008_R_meta [
      .triggered .onHitHero false none (some combo) {
        body := .prim (.destroyArsenal .defendingHero) } ]
    with status := .full }

/-- Seek Vengeance gains Go Again after Edge of Autumn. -/
def seekVengeance (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none (some (.prevChainLinkNamed "Edge of Autumn")) {
    body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }]

/-- Seek Vengeance, red. -/
def ASR_012_R : CardDef := { seekVengeance ASR_012_R_meta with status := .full }

/-- Seek Vengeance, blue. -/
def ASR_022_B : CardDef := { seekVengeance ASR_022_B_meta with status := .full }

/-- Vengeance Never Rests banishes itself after a qualifying hit so it can be played again. -/
def ASR_025_B : CardDef :=
  { WTR.draftCard ASR_025_B_meta [
      .triggered .onAttack false none (some (.prevChainLinkNamed "Edge of Autumn")) {
        body := .seqL [
          .grant .self_ (.grantKeyword .goAgain) .thisChainLink,
          .grant .self_ (.grantTrigger .onHitHero none
            (.prim (.banishCardToPlay .self_))) .thisChainLink ] } ]
    with status := .full }

/-- Bittering Thorns strengthens the next attack after a hit. -/
def ASR_020_B : CardDef :=
  { WTR.draftCard ASR_020_B_meta [
      .triggered .onHit false none none {
        body := .grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn } ]
    with status := .full }

/-- Legacy of Ikaru strengthens a Ninja attack and rewards an Edge of Autumn follow-up. -/
def ASR_026_B : CardDef :=
  let ninja : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .ninja] }
  let reward := Effect.grant (.obj (.slot 0))
    (.grantTrigger .onHit (some (.prevChainLinkNamed "Edge of Autumn"))
      (.prim (.draw .controller (.const 1)))) .thisChainLink
  let effect : EffectDef := {
    targets := [{ kind := .attackOnChainOrQueue, filter := ninja }]
    body := .seqL [.grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink, reward] }
  { WTR.draftCard ASR_026_B_meta [] (some effect) with status := .full }

/-- Okana Scar Wraps trades an Edge of Autumn for power and recovers one after a Vengeance hit. -/
def ASR_005 : CardDef :=
  let edge : CardFilter := { nameIn := ["Edge of Autumn"] }
  let ninja : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .ninja] }
  { WTR.draftCard ASR_005_meta [
      .activated .attackReaction false {}
        [{ cost := .tapSource }, { cost := .banishControlledPermanent edge .minusOneDefense }]
        none false {
        targets := [{ kind := .attackOnChainOrQueue, filter := ninja }]
        body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink },
      .triggered .onControlledAttackHitsHero false none
        (some (.activeAttackNameContains "Vengeance")) {
        body := .may (.prim (.retrieveWeapon edge .banished)) .nop } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef :=
  [ASR_001, ASR_003, ASR_004, ASR_005, ASR_008_R, ASR_012_R, ASR_020_B, ASR_022_B, ASR_025_B, ASR_026_B]

/-- Logical cards first printed in Armory Deck - Ira. -/
def asrCards : List CardDef :=
  [
    ASR_001_meta, ASR_003_meta, ASR_004_meta, ASR_005_meta, ASR_008_R_meta, ASR_012_R_meta,
    ASR_020_B_meta, ASR_022_B_meta, ASR_025_B_meta, ASR_026_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.ASR

end
