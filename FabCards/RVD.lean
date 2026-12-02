module

public import FabCards.RVD.Meta
public import FabCards.MON

@[expose] public section

namespace FabCards.RVD

open Fab FabCards.RVD.Meta

/-- Bone Basher has the standard once-per-turn weapon attack. -/
def RVD_002 : CardDef :=
  { WTR.draftCard RVD_002_meta [WTR.weaponAttackAbility 2] with status := .full }

/-- Blossom of Spring is sacrificed before its resource effect resolves. -/
def RVD_004 : CardDef :=
  { WTR.draftCard RVD_004_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
      body := .prim (.gainResource .controller (.const 1)) }] with status := .full }

/-- Muscle Mutt uses the printed attack characteristics. -/
def RVD_018_Y : CardDef := { RVD_018_Y_meta with status := .full }

/-- Clearing Bellow intimidates a declared hero before returning the action point. -/
def RVD_025_B : CardDef :=
  { WTR.draftCard RVD_025_B_meta [] (some {
    targets := [{ kind := .hero }]
    body := .prim (.intimidate (.ownerOfSlot 0)) }) with status := .full }

/-- Dodge uses the standard defense reaction rules. -/
def RVD_026_B : CardDef := { RVD_026_B_meta with status := .full }

/-- Titanium Bauble pitches without an additional effect. -/
def RVD_027_B : CardDef := { RVD_027_B_meta with status := .full }

/-- En Garde strengthens the next weapon attack. -/
def DVR_009_R : CardDef :=
  { WTR.nextMatchingAttackPower DVR_009_R_meta CardFilter.weaponAttack 3 with status := .full }

/-- Visit the Blacksmith strengthens the next sword attack. -/
def DVR_022_B : CardDef :=
  { WTR.nextMatchingAttackPower DVR_022_B_meta { isWeaponAttack := true, subtypes := [.sword] } 1
    with status := .full }

/-- Toughen Up uses the standard defense reaction rules. -/
def DVR_024_B : CardDef := { DVR_024_B_meta with status := .full }

/-- On a Knife Edge gives the next sword attack Go Again. -/
def DVR_019_Y : CardDef :=
  let sword := { CardFilter.weaponAttack with subtypes := [.sword] }
  { WTR.draftCard DVR_019_Y_meta [] (some {
      body := .grant (.nextAttack sword) (.grantKeyword .goAgain) .thisTurn }) with status := .full }

/-- Bone Vizier. -/
def RVD_003 : CardDef :=
  { WTR.draftCard RVD_003_meta [.triggered .onDestroy false none none {
      body := .prim (.revealDeckTopOrBottom .controller { minPower := some 6 }) }] with status := .full }

/-- Pack Call, yellow. -/
def RVD_015_Y : CardDef :=
  { WTR.draftCard RVD_015_Y_meta [.triggered .onDefend false none none {
      body := .prim (.revealDeckTopOrBottom .controller { minPower := some 6 }) }] with status := .full }

/-- Run Through grants Go Again to the declared sword and strengthens the next sword attack. -/
def DVR_013_Y : CardDef :=
  let sword : CardFilter := { CardFilter.weaponAttack with subtypes := [.sword] }
  { WTR.weaponAttackFollowup DVR_013_Y_meta sword sword (.grantKeyword .goAgain) 2 with status := .full }

/-- Beast Mode, red. -/
def RVD_009_R : CardDef :=
  { WTR.draftCard RVD_009_R_meta
      [.static_ (some (.intimidatedOpponentThisTurn)) .self_ (.addPower (.const 2))] with status := .full }

/-- Wrecking Ball intimidates the declared hero after discarding a card with at least six power. -/
def RVD_013_R : CardDef :=
  { WTR.draftCard RVD_013_R_meta [
    .triggered .onAttack false none none {
      targets := [{ kind := .hero }]
      body := WTR.drawAndCheckRandomDiscard (.prim (.intimidate (.ownerOfSlot 0))) } ]
    with status := .full }

/-- Apply a reaction to one declared sword attack. -/
def swordReaction (card : CardDef) (mod : ContinuousMod) : CardDef :=
  WTR.draftCard card [] (some {
    targets := [{ kind := .anyAttack, filter := { subtypes := [.sword] } }]
    body := .grant (.obj (.slot 0)) mod .thisChainLink })

/-- Thrust increases the target sword attack's power. -/
def DVR_014_R : CardDef := { swordReaction DVR_014_R_meta (.addPower (.const 3)) with status := .full }

/-- Blade Flash grants Go Again to the target sword attack. -/
def DVR_023_B : CardDef := { swordReaction DVR_023_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Glistening Steelblade affects both Dawnblade weapons, including Resplendent. -/
def DVR_008_Y : CardDef :=
  let dawnblade : CardFilter := { CardFilter.weaponAttack with nameContains := some "Dawnblade" }
  let counter := Effect.prim (.addCounter .triggerAttackSource .plusOnePower (.const 1))
  { WTR.draftCard DVR_008_Y_meta [] (some { body := .seqL [
    .grant (.nextAttack dawnblade) (.grantKeyword .goAgain) .thisTurn,
    .onAttackHitThisTurn { filter := dawnblade, hitsHero := true, controllerOnly := false, once := false } counter ] })
    with status := .full }

/-- Chief Ruk'utan intimidates and awards a lesson for playing a card with at least six power. -/
def RVD_007 : CardDef :=
  { WTR.draftCard RVD_007_meta [
    MON.revealMentor,
    .triggered (.onPlayCardWithPowerAtLeast 6) false none none {
      targets := [{ kind := .hero }]
      body := .seqL [
        .prim (.intimidate (.ownerOfSlot 0)),
        MON.creditMentorLessons (.const 1) 2 { nameIn := ["Alpha Rampage"] } ] } ]
    with status := .full }

/-- Hala makes the sword attack that hit gain Go Again, then awards its lesson. -/
def DVR_007 : CardDef :=
  { WTR.draftCard DVR_007_meta [
    MON.revealMentor,
    .triggered (.onAttackHitWithSubtype .sword) false none none {
      body := .seqL [
        .grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink,
        MON.creditMentorLessons (.const 1) 2 { nameIn := ["Glistening Steelblade"] } ] } ]
    with status := .full }

/-- Dorinthea can attack with Resplendent again after its first Go Again gain each turn. -/
def DVR_001 : CardDef :=
  let resplendent : CardFilter := { CardFilter.weaponAttack with nameIn := ["Dawnblade, Resplendent"] }
  { WTR.draftCard DVR_001_meta [
    .triggered (.onWeaponAttackGainsKeyword resplendent .goAgain) true none none {
      body := .grant .triggerAttackSource .additionalWeaponAttack .thisTurn } ] with status := .full }

/-- Resplendent earns power when it attacks for the second time that turn. -/
def DVR_002 : CardDef :=
  { WTR.draftCard DVR_002_meta [
    WTR.weaponAttackAbility 1,
    .triggered .onAttack false none (some (.sourceWeaponAttackCount 2)) {
      body := .grant .self_ (.addPower (.const 1)) .thisTurn } ] with status := .full }

/-- Card definitions with behavior available in the simulation database. -/
def overrides : List CardDef := [
  DVR_001, DVR_002,
  RVD_013_R, DVR_008_Y, DVR_014_R, DVR_023_B,
  RVD_007, DVR_007,
  RVD_009_R,

  DVR_013_Y,
  RVD_003, RVD_015_Y,
  RVD_002, RVD_004, RVD_018_Y, RVD_025_B, RVD_026_B, RVD_027_B, DVR_009_R, DVR_019_Y, DVR_022_B, DVR_024_B]

/-- Logical cards first printed in the two Classic Battles decks. -/
def rvdCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.RVD

end
