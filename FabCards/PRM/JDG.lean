module

public import FabCards.CRU
public import FabCards.OUT
public import FabCards.PRM.Meta
public import FabCards.WTR

/-!
# JDG judge promos (`JDG`)

Effect IR overrides for the logical cards first printed in JDG judge promos (promo release).
-/

@[expose] public section

namespace FabCards.PRM.JDG

open Fab FabCards.PRM.Meta

/-- Magrar destroys itself to create a Zen State and an Inertia token. -/
def JDG_038 : CardDef :=
  { WTR.draftCard JDG_038_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none false {
        body := .seqL [
          .prim (.createToken .controller CRU.CRU_075.id 1),
          .prim (.createToken .controller OUT.OUT_236.id 1) ] } ]
    with status := .full }

/-- Popped Collar Polo destroys itself for a resource with Go Again. -/
def JDG_060 : CardDef :=
  { WTR.draftCard JDG_060_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
        body := .prim (.gainResource .controller (.const 1)) } ]
    with status := .full }

/-- Brutus permits Clash cards of any class and chooses winners of fully failed Clashes. -/
def JDG_024 : CardDef :=
  { WTR.draftCard JDG_024_meta [] with
    front := { JDG_024_meta.front with
      deckAllowsAnyClassClash := true, choosesClashWinner := true }
    status := .full }

/-- Theryon punishes another hero destroying a card they do not control. -/
def JDG_006 : CardDef :=
  { WTR.draftCard JDG_006_meta [
      .triggered .onOtherHeroDestroysNotOwned true none none {
        body := .mayPayResources .controller 2
          (.prim (.heroGroup (.opposingHeroDestroysChosenPermanent { excludeTypes := [.hero] }))) } ]
    with status := .full }

/-- Proclamation of Production lets each hero search an item into the arena or discard. -/
def JDG_019 : CardDef :=
  { WTR.draftCard JDG_019_meta [
      .activated .action false {} [{ cost := .destroySelf }] none false {
        body := .prim (.heroGroup (.searchItemIntoArenaForEachHero
          { anySubtypes := [.item], maxCost := some 1 })) } ]
    with status := .full }

/-- Proclamation of Requisition trades a red card for an opponent's chosen item or landmark. -/
def JDG_003 : CardDef :=
  { WTR.draftCard JDG_003_meta [
      .activated .action false {}
        [{ cost := .discardChoice { color := some .red } 1 }, { cost := .destroySelf }]
        none false {
        body := .opponentsChoosePermanentToSteal { anySubtypes := [.item, .landmark] } } ]
    with status := .full }

/-- Gavel of Natural Order grows on an opponent's first off-turn action and resets at end phase. -/
def JDG_005 : CardDef :=
  { WTR.draftCard JDG_005_meta [
      WTR.weaponAttackAbility 2,
      .triggered .onOpponentFirstOffTurnPlay false none none {
        body := .prim (.addCounter .self_ .plusOnePower (.const 1)) },
      .triggered .onOpponentFirstOffTurnAbility false none none {
        body := .prim (.addCounter .self_ .plusOnePower (.const 1)) },
      .triggered .onStartOfEndPhase false none none {
        body := .prim (.removeAllCounters .self_ (some .plusOnePower)) } ]
    with status := .full }

/-- The Librarian permits Tome cards of any class and retrieves one from inventory. -/
def JDG_062 : CardDef :=
  { WTR.draftCard JDG_062_meta [
      .static_ none .self_ (.allowDeckCardsMatching { nameContains := some "Tome" }),
      .activated .action true { actionPoints := 1 } [{ cost := .tapSource }] none true {
        targets := [{ kind := .hero, excludeSource := true }]
        body := .seqL [
          .prim (.privateCardMove (.revealInventoryToHand { nameContains := some "Tome" })),
          .grant (.obj (.slot 0)) (.addIntellect 1) .untilEndOfNextTurn ] } ]
    with status := .full }

/-- Proclamation of Combat restricts all heroes to attack and weapon actions. -/
def JDG_025 : CardDef :=
  { WTR.draftCard JDG_025_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none false {
        body := .grant .allHeroes (.allowActionCategory .attackAndWeaponOnly) .untilStartOfNextTurn } ]
    with status := .full }

/-- Proclamation of Abundance refills each hero's hand up to their Intellect. -/
def JDG_009 : CardDef :=
  { WTR.draftCard JDG_009_meta [
      .activated .action false { actionPoints := 1, resources := 3 } [{ cost := .destroySelf }] none false {
        body := .prim (.heroGroup (.refillHand true)) } ]
    with status := .full }

/-- Brush of Heavenly Rites equips a Proclamation off-hand from inventory. -/
def JDG_030 : CardDef :=
  { WTR.draftCard JDG_030_meta [
      .activated .action true { resources := 2 } [] none true {
        body := .prim (.equipmentOperation (.equipFromInventoryMatching
          { subtypes := [.offHand], nameContains := some "Proclamation" } (some 1))) } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [JDG_009, JDG_025, JDG_030, JDG_038, JDG_060, JDG_062]

/-- Logical cards first printed in JDG judge promos. -/
def jdgCards : List CardDef :=
  [
    JDG_000_meta, JDG_001_meta, JDG_003_meta, JDG_005_meta, JDG_006_meta, JDG_009_meta,
    JDG_019_meta, JDG_024_meta, JDG_025_meta, JDG_030_meta, JDG_038_meta, JDG_060_meta,
    JDG_062_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PRM.JDG

end
