module

public import FabCards.ARD.Meta
public import FabCards.TCC
public import FabCards.WTR

/-!
# Armory Deck - Kayo (`AKO`)

Effect IR overrides for the logical cards first printed in Armory Deck - Kayo (2024-05-03).
-/

@[expose] public section

namespace FabCards.ARD.AKO

open Fab FabCards.ARD.Meta

/-- Savage Sash discounts expensive attack actions for the rest of the turn. -/
def AKO_004 : CardDef :=
  { WTR.draftCard AKO_004_meta [
      .activated .action false {} [{ cost := .destroySelf }] none true {
        body := .grant
          (.allMatching .controller { types := [.action], subtypes := [.attack], minPower := some 6 })
          (.modifyCost (-1)) .thisTurn } ]
    with status := .full }

/-- Hide Tanner turns a random six-power discard into two Might tokens. -/
def AKO_005 : CardDef :=
  { WTR.draftCard AKO_005_meta [
      .triggered (.onDiscardAtRandom { minPower := some 6 }) false none none {
        body := .may (.destroyThen .self_ (.prim (.createToken .controller TCC.TCC_105.id 2))) .nop } ]
    with status := .full }

/-- Run Roughshod can only be announced after discarding a six-power card this turn. -/
def AKO_024_B : CardDef :=
  let front := { AKO_024_B_meta.front with playRequirement := some .discardedSixPowerThisTurn }
  { AKO_024_B_meta with front, status := .full }

/-- Strength Rules All reveals an opponent's arsenal card and banishes a cheap attack. -/
def AKO_013_R : CardDef :=
  { WTR.draftCard AKO_013_R_meta [
      .triggered .onHitHero false none none {
        body := .prim (.arsenalEffect (.revealAndBanishOpposingBelowDamage .defendingHero)) } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [AKO_004, AKO_005, AKO_024_B, AKO_013_R]

/-- Logical cards first printed in Armory Deck - Kayo. -/
def akoCards : List CardDef :=
  [
    AKO_004_meta, AKO_005_meta, AKO_013_R_meta, AKO_024_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AKO

end
