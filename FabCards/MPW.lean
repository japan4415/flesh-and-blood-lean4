module

public import FabCards.MPW.Meta
public import FabCards.WTR

@[expose] public section

namespace FabCards.MPW

open Fab FabCards.MPW.Meta

/-- Match weapon attacks made with a sword. -/
def swordAttack : CardFilter := { CardFilter.weaponAttack with subtypes := [.sword] }

/-- Steel to the Dome strengthens the next sword attack and threatens a Warrior hero's hand. -/
def MPW_070_R : CardDef :=
  let scope := ModScope.nextAttack swordAttack
  let discard := Effect.prim (.discardChoice .defendingHero .any (.const 1))
  let hit := ContinuousMod.grantTrigger .onHitHero (some (.activeDefenderSupertype (.class_ .warrior))) discard
  { WTR.draftCard MPW_070_R_meta [] (some { body := .seqL [
      .grant scope (.addPower (.const 4)) .thisTurn, .grant scope hit .thisTurn ] }) with status := .full }

/-- Improve the printed defense only while this card defends a weapon attack. -/
def steelOnSteel (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .defendingWeaponAttack) .self_ (.addDefense (.const 1))]

/-- Steel on Steel, red. -/
def MPW_096_R : CardDef := { steelOnSteel MPW_096_R_meta with status := .full }

/-- Steel on Steel, yellow. -/
def MPW_097_Y : CardDef := { steelOnSteel MPW_097_Y_meta with status := .full }

/-- Steel on Steel, blue. -/
def MPW_098_B : CardDef := { steelOnSteel MPW_098_B_meta with status := .full }

/-- Heavy Swing trades itself for a bonus to the controller's first sword attack that turn. -/
def MPW_133_R : CardDef :=
  { WTR.draftCard MPW_133_R_meta [.triggered .onStartOfTurn false none none {
      body := .seqL [.prim (.destroy .self_), .grant (.nextAttack swordAttack) (.addPower (.const 3)) .thisTurn] }]
    with status := .full }

/-- Blade Dance gives Go Again to the weapon attack that consumed it. -/
def MPW_134 : CardDef :=
  { WTR.draftCard MPW_134_meta [.triggered .onActivateWeaponAttack false none none {
      body := .seqL [.prim (.destroy .self_), .grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink] }]
    with status := .full }

/-- Flurry permits two attacks this turn with the weapon that consumed it. -/
def MPW_135 : CardDef :=
  { WTR.draftCard MPW_135_meta [.triggered .onActivateWeaponAttack false none none {
      body := .seqL [.prim (.destroy .self_),
        .grant (.obj .currentAttack) .allowSecondWeaponAttack .thisTurn] }]
    with status := .full }

/-- Shuck creates Flurry. -/
def MPW_129_B : CardDef :=
  { WTR.draftCard MPW_129_B_meta [] (some { body := .prim (.createToken .controller MPW_135.id 1) })
    with status := .full }

/-- Longsword Leggings trades itself for the controller's choice of weapon aura. -/
def MPW_016 : CardDef :=
  let choices := EffectList.ofList ([MPW_134.id, MPW_135.id].map fun token =>
    .prim (.createToken .controller token 1))
  { WTR.draftCard MPW_016_meta [.activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
      none false { body := .chooseOne choices }] with status := .full }

/-- Sharpen a controlled sword, then evaluate its live power counter total. -/
def sharpenSword (base : CardDef) (minimum : Nat) (reward : Effect) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .weapon .controller, filter := { subtypes := [.sword] } }]
    body := .seqL [.prim (.sharpen (.slot 0)), .ifThen (.targetWeaponCounterGe .plusOnePower minimum) reward .nop]
  })

/-- Edict of Steel creates Flurry after reaching its pitch-dependent counter threshold. -/
def edictOfSteel (base : CardDef) (minimum : Nat) : CardDef :=
  sharpenSword base minimum (.prim (.createToken .controller MPW_135.id 1))

/-- Edict of Steel, red. -/
def MPW_103_R : CardDef := { edictOfSteel MPW_103_R_meta 1 with status := .full }

/-- Edict of Steel, yellow. -/
def MPW_104_Y : CardDef := { edictOfSteel MPW_104_Y_meta 2 with status := .full }

/-- Edict of Steel, blue. -/
def MPW_105_B : CardDef := { edictOfSteel MPW_105_B_meta 3 with status := .full }

/-- Jive creates Blade Dance. -/
def MPW_115_B : CardDef :=
  { WTR.draftCard MPW_115_B_meta [] (some { body := .prim (.createToken .controller MPW_134.id 1) })
    with status := .full }

/-- Sharp Incline discounts the next attack with the same sword if its counter threshold is met. -/
def sharpIncline (base : CardDef) (minimum : Nat) : CardDef :=
  sharpenSword base minimum (.grant .nextTargetedWeaponAttack (.modifyCost (-1)) .thisTurn)

/-- Sharp Incline, red. -/
def MPW_119_R : CardDef := { sharpIncline MPW_119_R_meta 1 with status := .full }

/-- Sharp Incline, yellow. -/
def MPW_120_Y : CardDef := { sharpIncline MPW_120_Y_meta 2 with status := .full }

/-- Sharp Incline, blue. -/
def MPW_121_B : CardDef := { sharpIncline MPW_121_B_meta 3 with status := .full }

/-- Sharp 'n Shine creates Blade Dance after reaching its pitch-dependent counter threshold. -/
def sharpAndShine (base : CardDef) (minimum : Nat) : CardDef :=
  sharpenSword base minimum (.prim (.createToken .controller MPW_134.id 1))

/-- Sharp 'n Shine, red. -/
def MPW_123_R : CardDef := { sharpAndShine MPW_123_R_meta 1 with status := .full }

/-- Sharp 'n Shine, yellow. -/
def MPW_124_Y : CardDef := { sharpAndShine MPW_124_Y_meta 2 with status := .full }

/-- Sharp 'n Shine, blue. -/
def MPW_125_B : CardDef := { sharpAndShine MPW_125_B_meta 3 with status := .full }

/-- Overbear grants Dominate to the next weapon attack. -/
def MPW_151_R : CardDef :=
  { WTR.draftCard MPW_151_R_meta [] (some {
      body := .grant (.nextAttack .weaponAttack) (.grantKeyword .dominate) .thisTurn }) with status := .full }

/-- Edge Laden Plate can be sacrificed for a resource after sharpening a sword. -/
def MPW_014 : CardDef :=
  { WTR.draftCard MPW_014_meta [.activated .instant false {} [{ cost := .destroySelf }]
      (some .controllerSharpenedSword) false { body := .prim (.gainResource .controller (.const 1)) }]
    with status := .full }

/-- Sharpening Sparks strengthens a sword attack and sharpens the same sword if it hits. -/
def MPW_026_R : CardDef :=
  let scope := ModScope.obj (.slot 0)
  let hit := ContinuousMod.grantTrigger .onHit none (.prim (.sharpen .currentAttack))
  { WTR.draftCard MPW_026_R_meta [] (some {
      targets := [{ kind := .weaponAttack, filter := swordAttack }]
      body := .seqL [
        .grant scope (.addPower (.const 2)) .thisChainLink,
        .grant scope hit .thisChainLink ] }) with status := .full }

/-- Strengthen the weapon attack and grant its hit trigger if that weapon was sharpened. -/
def deadlyDisplay (base : CardDef) (power : Nat) : CardDef :=
  let scope := ModScope.obj (.slot 0)
  let hit := ContinuousMod.grantTrigger .onHitHero none (.prim (.createToken .controller MPW_135.id 1))
  WTR.draftCard base [] (some {
    targets := [{ kind := .weaponAttack }]
    body := .seqL [
      .grant scope (.addPower (.const power)) .thisChainLink,
      .ifThen .attackSourceSharpened (.grant scope hit .thisChainLink) .nop ] })

/-- Deadly Display, red. -/
def MPW_080_R : CardDef := { deadlyDisplay MPW_080_R_meta 3 with status := .full }

/-- Deadly Display, yellow. -/
def MPW_081_Y : CardDef := { deadlyDisplay MPW_081_Y_meta 2 with status := .full }

/-- Deadly Display, blue. -/
def MPW_082_B : CardDef := { deadlyDisplay MPW_082_B_meta 1 with status := .full }

/-- Mastery Pack Warrior cards with native behavior. -/
def overrides : List CardDef := [MPW_014, MPW_016, MPW_026_R, MPW_070_R, MPW_080_R, MPW_081_Y, MPW_082_B,
  MPW_096_R, MPW_097_Y, MPW_098_B,
  MPW_103_R, MPW_104_Y, MPW_105_B, MPW_115_B, MPW_119_R, MPW_120_Y, MPW_121_B,
  MPW_123_R, MPW_124_Y, MPW_125_B, MPW_129_B, MPW_133_R, MPW_134, MPW_135, MPW_151_R]

/-- Logical cards first printed in the Warrior pack and its launch deck. -/
def mpwCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MPW

end
