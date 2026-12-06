module

public import FabCards.ARD.Meta
public import FabCards.WTR

/-!
# Armory Deck - Azalea (`AAZ`)

Effect IR overrides for the logical cards first printed in Armory Deck - Azalea (2024-08-02).
-/

@[expose] public section

namespace FabCards.ARD.AAZ

open Fab FabCards.ARD.Meta

/-- Target Totalizer rewards each aimed arrow hit for the rest of the turn. -/
def AAZ_004 : CardDef :=
  let aimed := Condition.not_ (.sourceCounterLt .aim 1)
  { WTR.draftCard AAZ_004_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
        body := .grant (.allAttacks { subtypes := [.arrow] })
          (.grantTrigger .onHitHero (some aimed) (.prim (.draw .controller (.const 1)))) .thisTurn } ]
    with status := .full }

/-- Hidden Agenda pays with a face-down arrow and destroys itself at the end phase. -/
def AAZ_005 : CardDef :=
  { WTR.draftCard AAZ_005_meta [
      .activated .instant false {} [{ cost := .turnMatchingArsenalFaceUp { subtypes := [.arrow] } }]
        none false {
        body := .seqL [
          .prim (.gainResource .controller (.const 1)),
          .prim .destroySelfAtEndPhase ] } ]
    with status := .full }

/-- Line It Up strengthens the next arrow and can mark a face-down arrow. -/
def AAZ_024_Y : CardDef :=
  { WTR.draftCard AAZ_024_Y_meta [] (some {
      body := .seqL [
        .grant (.nextAttack { subtypes := [.arrow] }) (.addPower (.const 3)) .thisTurn,
        .prim (.arsenalEffect .turnFaceUp) ] }) with status := .full }

/-- Sharp Shooters destroys itself to load an arrow with an aim counter. -/
def AAZ_006 : CardDef :=
  { WTR.draftCard AAZ_006_meta [
      .activated .action false {} [{ cost := .destroySelf }] none true {
        body := .prim (.arsenalEffect (.loadHandFaceUp { subtypes := [.arrow] } .aim)) } ]
    with status := .full }

/-- Stone Rain gains dominate and a banish-return hit clause while it has an aim counter. -/
def AAZ_016_R : CardDef :=
  { WTR.draftCard AAZ_016_R_meta [
      .static_ (some (.sourceCounterAtLeast .aim 1)) .self_ (.grantKeyword .dominate),
      .triggered .onHitHero false none (some (.sourceCounterAtLeast .aim 1)) {
        body := .banishChosenHandUntilEndPhase .defendingHero } ]
    with status := .full }

/-- Flight Path grants Go Again to an aim-bearing arrow attack. -/
def AAZ_007 : CardDef :=
  { WTR.draftCard AAZ_007_meta [
      .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
        targets := [{ kind := .attackOnChainOrQueue, filter := { subtypes := [.arrow] } }]
        body := .ifThen (.targetCounterGe (.slot 0) .aim 1)
          (.grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink) .nop } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [AAZ_004, AAZ_005, AAZ_006, AAZ_007, AAZ_016_R, AAZ_024_Y]

/-- Logical cards first printed in Armory Deck - Azalea. -/
def aazCards : List CardDef :=
  [
    AAZ_004_meta, AAZ_005_meta, AAZ_006_meta, AAZ_007_meta, AAZ_016_R_meta, AAZ_024_Y_meta,
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AAZ

end
