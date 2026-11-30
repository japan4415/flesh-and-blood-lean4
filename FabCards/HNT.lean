module

public import FabCards.HNT.Meta
public import FabCards.WTR

@[expose] public section

namespace FabCards.HNT

open Fab FabCards.HNT.Meta

/-- Apply Marked to the hero that this attack hit. -/
def markDefender : Effect := .prim (.markHero .defendingHero)

/-- Trigger Mark when the source hits a hero. -/
def markOnHit : Ability := .triggered .onHitHero false none none { body := markDefender }

/-- Hunter's Klaive marks a hero on hit and has Piercing 1. -/
def HNT_009 : CardDef := { WTR.draftCard HNT_009_meta [
    WTR.weaponAttackAbility 2, .static_ none .self_ (.grantKeyword .goAgain), markOnHit ]
  with status := .full }

/-- Mark of the Huntsman can be destroyed on hit to mark the hero it hit. -/
def HNT_010 : CardDef := { WTR.draftCard HNT_010_meta [
    WTR.weaponAttackAbility 2,
    .static_ none .self_ (.grantKeyword .goAgain),
    .static_ (some .attackingMarkedHero) .self_ (.addPower (.const 1)),
    .triggered .onHitHero false none none { body := .may (.prim (.destroy .self_)) markDefender } ]
  with status := .full }

/-- Kiss of Death causes additional loss of life when it hits a hero. -/
def HNT_012_R : CardDef := { WTR.draftCard HNT_012_R_meta [
    .triggered .onHitHero false none none { body := .prim (.loseLife .defendingHero (.const 1)) } ]
  with status := .full }

/-- Attach the Mark on hit trigger to an attack card. -/
def markingAttack (base : CardDef) : CardDef :=
  WTR.draftCard base [markOnHit]

/-- Increase the power of this card against a marked hero. -/
def strongerAgainstMarked (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .attackingMarkedHero) .self_ (.addPower (.const 1))]

/-- Trigger Go Again when this attacks a marked hero. -/
def scuttle (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none (some .attackingMarkedHero) {
      body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }]

/-- Increase the power of the next Dagger attack this turn. -/
def cutDeep (base : CardDef) (power : Nat) : CardDef :=
  WTR.nextMatchingAttackPower base { subtypes := [.dagger] } (Int.ofNat power)

/-- Tooth of the Dragon strengthens the next Draconic attack. -/
def HNT_166_R : CardDef :=
  { WTR.nextMatchingAttackPower HNT_166_R_meta { supertypes := [.talent .draconic] } 3
    with status := .full }

/-- Mark the Prey, red. -/
def HNT_038_R : CardDef := { markingAttack HNT_038_R_meta with status := .full }

/-- Mark the Prey, yellow. -/
def HNT_039_Y : CardDef := { markingAttack HNT_039_Y_meta with status := .full }

/-- Mark the Prey, blue. -/
def HNT_040_B : CardDef := { markingAttack HNT_040_B_meta with status := .full }

/-- Plunge the Prospect, red. -/
def HNT_041_R : CardDef := { strongerAgainstMarked HNT_041_R_meta with status := .full }

/-- Plunge the Prospect, yellow. -/
def HNT_042_Y : CardDef := { strongerAgainstMarked HNT_042_Y_meta with status := .full }

/-- Plunge the Prospect, blue. -/
def HNT_043_B : CardDef := { strongerAgainstMarked HNT_043_B_meta with status := .full }

/-- Scuttle the Canal, red. -/
def HNT_047_R : CardDef := { scuttle HNT_047_R_meta with status := .full }

/-- Scuttle the Canal, yellow. -/
def HNT_048_Y : CardDef := { scuttle HNT_048_Y_meta with status := .full }

/-- Scuttle the Canal, blue. -/
def HNT_049_B : CardDef := { scuttle HNT_049_B_meta with status := .full }

/-- Tag the Target, red. -/
def HNT_092_R : CardDef := { markingAttack HNT_092_R_meta with status := .full }

/-- Tag the Target, yellow. -/
def HNT_093_Y : CardDef := { markingAttack HNT_093_Y_meta with status := .full }

/-- Tag the Target, blue. -/
def HNT_094_B : CardDef := { markingAttack HNT_094_B_meta with status := .full }

/-- Trap and Release, red. -/
def HNT_095_R : CardDef := { markingAttack HNT_095_R_meta with status := .full }

/-- Trap and Release, yellow. -/
def HNT_096_Y : CardDef := { markingAttack HNT_096_Y_meta with status := .full }

/-- Trap and Release, blue. -/
def HNT_097_B : CardDef := { markingAttack HNT_097_B_meta with status := .full }

/-- Cut Deep, red. -/
def HNT_128_R : CardDef := { cutDeep HNT_128_R_meta 4 with status := .full }

/-- Cut Deep, yellow. -/
def HNT_129_Y : CardDef := { cutDeep HNT_129_Y_meta 3 with status := .full }

/-- Cut Deep, blue. -/
def HNT_130_B : CardDef := { cutDeep HNT_130_B_meta 2 with status := .full }

/-- Pursue to the Edge of Oblivion, red. -/
def HNT_224_R : CardDef := { markingAttack HNT_224_R_meta with status := .full }

/-- Pursue to the Pits of Despair, red. -/
def HNT_225_R : CardDef := { markingAttack HNT_225_R_meta with status := .full }

/-- Strengthen the next Dagger attack and make its hit mark the opposing hero. -/
def daggerMarks (card : CardDef) (bonus : Int) : CardDef :=
  let scope : ModScope := .nextAttack { subtypes := [.dagger] }
  WTR.draftCard card [] (some { body := .seqL [
    .grant scope (.addPower (.const bonus)) .thisTurn,
    .grant scope (.grantTrigger .onHitHero none markDefender) .thisTurn ] })

/-- Hunt a Killer, red. -/
def HNT_131_R : CardDef := { daggerMarks HNT_131_R_meta 4 with status := .full }

/-- Hunt a Killer, yellow. -/
def HNT_132_Y : CardDef := { daggerMarks HNT_132_Y_meta 3 with status := .full }

/-- Hunt a Killer, blue. -/
def HNT_133_B : CardDef := { daggerMarks HNT_133_B_meta 2 with status := .full }

/-- Sworn Vengeance, red. -/
def HNT_140_R : CardDef := { daggerMarks HNT_140_R_meta 3 with status := .full }

/-- Sworn Vengeance, yellow. -/
def HNT_141_Y : CardDef := { daggerMarks HNT_141_Y_meta 2 with status := .full }

/-- Sworn Vengeance, blue. -/
def HNT_142_B : CardDef := { daggerMarks HNT_142_B_meta 1 with status := .full }

/-- Strengthen the next dagger attack and allow its weapon to attack again on a hit. -/
def twistAndTurn (base : CardDef) (power : Int) : CardDef :=
  let scope := ModScope.nextAttack { CardFilter.weaponAttack with subtypes := [.dagger] }
  let hit := Effect.may (.grant (.obj .currentAttack) .additionalWeaponAttack .thisTurn) .nop
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.addPower (.const power)) .thisTurn,
    .grant scope (.grantTrigger .onHit none hit) .thisTurn ] })

/-- Twist and Turn, red. -/
def HNT_122_R : CardDef := { twistAndTurn HNT_122_R_meta 4 with status := .full }

/-- Twist and Turn, yellow. -/
def HNT_123_Y : CardDef := { twistAndTurn HNT_123_Y_meta 3 with status := .full }

/-- Twist and Turn, blue. -/
def HNT_124_B : CardDef := { twistAndTurn HNT_124_B_meta 2 with status := .full }

/-- Discard this card to mark a chosen opposing hero. -/
def discardToMark (base : CardDef) : CardDef :=
  WTR.draftCard base [.discardFromHand {
    targets := [{ kind := .opposingHero }]
    body := .prim (.markHero (.ownerOfSlot 0)) }]

/-- Reaper's Call, red. -/
def HNT_044_R : CardDef :=
  { discardToMark HNT_044_R_meta with status := .full }

/-- Reaper's Call, yellow. -/
def HNT_045_Y : CardDef :=
  { discardToMark HNT_045_Y_meta with status := .full }

/-- Reaper's Call, blue. -/
def HNT_046_B : CardDef :=
  { discardToMark HNT_046_B_meta with status := .full }

/-- Tip-Off, red. -/
def HNT_232_R : CardDef :=
  { discardToMark HNT_232_R_meta with status := .full }

/-- Tip-Off, yellow. -/
def HNT_233_Y : CardDef :=
  { discardToMark HNT_233_Y_meta with status := .full }

/-- Tip-Off, blue. -/
def HNT_234_B : CardDef :=
  { discardToMark HNT_234_B_meta with status := .full }

/-- The Hunted definitions with native effects. -/
def overrides : List CardDef := [
    HNT_044_R, HNT_045_Y, HNT_046_B, HNT_232_R, HNT_233_Y, HNT_234_B,
  HNT_122_R, HNT_123_Y, HNT_124_B, HNT_131_R, HNT_132_Y, HNT_133_B, HNT_140_R, HNT_141_Y, HNT_142_B,
  HNT_009, HNT_010, HNT_012_R, HNT_038_R, HNT_039_Y, HNT_040_B,
  HNT_041_R, HNT_042_Y, HNT_043_B, HNT_047_R, HNT_048_Y, HNT_049_B,
  HNT_092_R, HNT_093_Y, HNT_094_B, HNT_095_R, HNT_096_Y, HNT_097_B,
  HNT_128_R, HNT_129_Y, HNT_130_B, HNT_166_R, HNT_224_R, HNT_225_R]

/-- Logical cards first printed in The Hunted and its launch decks. -/
def hntCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.HNT

end
