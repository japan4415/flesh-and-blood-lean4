module

public import FabCards.SPW.Meta
public import FabCards.WTR

/-!
# Smash Palace - Chorus of Steel (SPW)

Handwritten effect IR transcriptions for the four logical cards first printed in the
Smash Palace - Chorus of Steel event product.
-/

@[expose] public section

namespace FabCards.SPW

open Fab FabCards.SPW.Meta

/-- Zane equips 2H swords as 1H and cheers on wager wins. -/
def SPW_003 : CardDef :=
  { WTR.draftCard SPW_003_meta [
      .static_ none .self_ .twoHandedSwordsAsOneHanded,
      .triggered .onWagerWin false none none {
        body := .prim (.crowdRespond (.player .controller) .cheer) },
      .triggered (.onCrowdResponse .cheer) true none none {
        body := .prim (.heroGroup (.draw true)) } ]
    with status := .full }

/-- Killjoy boos when stealing Gold and punishes higher-life heroes on the first boo. -/
def SPW_001 : CardDef :=
  { WTR.draftCard SPW_001_meta [
      .static_ none (.allMatchingCards .any) .attackAnyOpposingHero,
      .triggered .onStealGold false none none {
        body := .prim (.crowdRespond (.player .controller) .boo) },
      .triggered (.onCrowdResponse .boo) true none none {
        body := .prim (.heroGroup (.loseLifeAtHigherLife 1)) } ]
    with status := .full }

/-- Cutpurse Rapier steals a Gold token when it hits a hero. -/
def SPW_002 : CardDef :=
  { WTR.draftCard SPW_002_meta [
      WTR.weaponAttackAbility 1,
      .triggered .onHitHero false none none {
        body := .prim (.permanentControl (.stealGold .defendingHero)) } ]
    with status := .full }

/-- Celebrant Broadsword gains Go Again while its controller has been cheered this turn. -/
def SPW_004 : CardDef :=
  { WTR.draftCard SPW_004_meta [
      WTR.weaponAttackAbility 2,
      .static_ (some (.crowdResponseThisTurn .cheer)) .sourceWeaponAttacks
        (.grantKeyword .goAgain) ]
    with status := .full }

/-- Cards whose effect IR is transcribed. -/
def overrides : List CardDef := [SPW_001, SPW_002, SPW_003, SPW_004]

/-- Logical cards first printed in Smash Palace - Chorus of Steel. -/
def spwCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.SPW

end
