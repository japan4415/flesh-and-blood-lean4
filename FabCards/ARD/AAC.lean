module

public import FabCards.ARD.Meta
public import FabCards.WTR

/-!
# Armory Deck - Arakni (`AAC`)

Effect IR overrides for the logical cards first printed in Armory Deck - Arakni (2025-12-12).
-/

@[expose] public section

namespace FabCards.ARD.AAC

open Fab FabCards.ARD.Meta

/-- Prey Spotters marks an opposing hero. -/
def AAC_004 : CardDef :=
  { WTR.draftCard AAC_004_meta [
      .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
        targets := [{ kind := .opposingHero }]
        body := .prim (.markHero (.ownerOfSlot 0)) } ]
    with status := .full }

/-- Rage Baiters makes a stealth attack mark the hero it hits. -/
def AAC_006 : CardDef :=
  { WTR.draftCard AAC_006_meta [
      .activated .attackReaction false { resources := 1 } [{ cost := .tapSource }] none false {
        targets := [{ kind := .attackOnChainOrQueue, filter := { keywords := [.stealth] } }]
        body := .grant (.obj (.slot 0))
          (.grantTrigger .onHitHero none (.prim (.markHero .defendingHero))) .thisChainLink } ]
    with status := .full }

/-- Stalker's Steps gives a stealth attack Go Again. -/
def AAC_007 : CardDef :=
  { WTR.draftCard AAC_007_meta [
      .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
        targets := [{ kind := .attackOnChainOrQueue, filter := { keywords := [.stealth] } }]
        body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink } ]
    with status := .full }

/-- Creep gives the next stealth attack this chain Go Again. -/
def AAC_009_R : CardDef :=
  { WTR.draftCard AAC_009_R_meta [
      .triggered .onAttack false none none {
        body := .grant (.nextAttack { keywords := [.stealth] }) (.grantKeyword .goAgain) .thisCombatChain } ]
    with status := .full }

/-- Horrors of the Past copies the base abilities of the last stealth attack action. -/
def AAC_022_Y : CardDef :=
  let stealth : CardFilter :=
    { types := [.action], subtypes := [.attack], keywords := [.stealth] }
  let play : EffectDef := { replicateChainAbilities := some stealth }
  { AAC_022_Y_meta with
    front := { AAC_022_Y_meta.front with playEffect := some play }
    status := .full }

/-- Night's Embrace strengthens every stealth attack this turn. -/
def AAC_028_B : CardDef :=
  { WTR.draftCard AAC_028_B_meta [] (some {
      body := .grant (.allAttacks { keywords := [.stealth] }) (.addPower (.const 1)) .thisTurn })
    with status := .full }

/-- Inverter's Nightcowl turns each stealth play this turn into a resource. -/
def AAC_005 : CardDef :=
  { WTR.draftCard AAC_005_meta [
      .activated .action false {} [{ cost := .destroySelf }] none true {
        body := .onPlayCardThisTurn { keywords := [.stealth] }
          (.prim (.gainResource .controller (.const 1))) } ]
    with status := .full }

/-- Meet Madness randomly picks one of three disruptive outcomes on a hero hit. -/
def AAC_014_R : CardDef :=
  { WTR.draftCard AAC_014_R_meta [
      .triggered .onHitHero false none none {
        body := .randomOne (EffectList.ofList [
          .banishChosen .defendingHero .hand false .any .nop .nop,
          .banishChosen .defendingHero .arsenal false .any .nop .nop,
          .prim (.banishTopDeck .defendingHero 1 false) ]) } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef :=
  [AAC_004, AAC_005, AAC_006, AAC_007, AAC_009_R, AAC_014_R, AAC_022_Y, AAC_028_B]

/-- Logical cards first printed in Armory Deck - Arakni. -/
def aacCards : List CardDef :=
  [
    AAC_004_meta, AAC_005_meta, AAC_006_meta, AAC_007_meta, AAC_009_R_meta, AAC_014_R_meta,
    AAC_022_Y_meta, AAC_028_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AAC

end
