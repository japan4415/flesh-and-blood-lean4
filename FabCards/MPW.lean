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

/-- Mastery Pack Warrior cards with native behavior. -/
def overrides : List CardDef := [MPW_016, MPW_070_R, MPW_096_R, MPW_097_Y, MPW_098_B,
  MPW_129_B, MPW_133_R, MPW_134, MPW_135]

/-- Logical cards first printed in the Warrior pack and its launch deck. -/
def mpwCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MPW

end
