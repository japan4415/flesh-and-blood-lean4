module

public import FabCards.ELE.Meta
public import FabCards.WTR

@[expose] public section

namespace FabCards.ELE

open Fab
open FabCards.ELE.Meta

/-- Attach the arsenal-dependent effect shared by the three print colors. -/
def lightningSurge (base : CardDef) : CardDef :=
  { base with
    front := { base.front with playEffect := some {
      body := .ifThen .playedFromArsenal (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) .nop } } }

/-- Red Lightning Surge. -/
def ELE_189_R : CardDef := { lightningSurge ELE_189_R_meta with status := .full }

/-- Yellow Lightning Surge. -/
def ELE_190_Y : CardDef := { lightningSurge ELE_190_Y_meta with status := .full }

/-- Blue Lightning Surge. -/
def ELE_191_B : CardDef := { lightningSurge ELE_191_B_meta with status := .full }

/-- Red Heaven's Claws. -/
def ELE_192_R : CardDef := { ELE_192_R_meta with status := .full }

/-- Yellow Heaven's Claws. -/
def ELE_193_Y : CardDef := { ELE_193_Y_meta with status := .full }

/-- Blue Heaven's Claws. -/
def ELE_194_B : CardDef := { ELE_194_B_meta with status := .full }

/-- Rotten Old Buckler uses the standard off-hand defense and Blade Break rules. -/
def ELE_204 : CardDef := { ELE_204_meta with status := .full }

/-- Cracker Jax boosts the next attack action card. -/
def ELE_235 : CardDef :=
  { ELE_235_meta with
    front := { ELE_235_meta.front with
      abilities := [.activated .action false {} [{ cost := .destroySelf }] none true {
        body := .grant (.nextCardPlayed .attackAction) (.addPower (.const 1)) .thisTurn }] }
    status := .full }

/-- Red Autumn's Touch. -/
def ELE_128_R : CardDef := { ELE_128_R_meta with status := .full }

/-- Yellow Autumn's Touch. -/
def ELE_129_Y : CardDef := { ELE_129_Y_meta with status := .full }

/-- Blue Autumn's Touch. -/
def ELE_130_B : CardDef := { ELE_130_B_meta with status := .full }

/-- Red Winter's Grasp. -/
def ELE_160_R : CardDef := { ELE_160_R_meta with status := .full }

/-- Yellow Winter's Grasp. -/
def ELE_161_Y : CardDef := { ELE_161_Y_meta with status := .full }

/-- Blue Winter's Grasp. -/
def ELE_162_B : CardDef := { ELE_162_B_meta with status := .full }

/-- Embodiment of Earth protects using non-attack actions until its controller's next action phase. -/
def ELE_109 : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  { WTR.draftCard ELE_109_meta [
      .static_ none (.allMatching .controller nonAttack) (.addDefense (.const 1)),
      .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) }]
    with status := .full }

/-- Embodiment of Lightning grants Go Again to the attack action that consumes it. -/
def ELE_110 : CardDef :=
  { WTR.draftCard ELE_110_meta [.triggered .onPlayAttackAction false none none { body := .seqL [
      .prim (.destroy .self_), .grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink ] }]
    with status := .full }

/-- Earthlore Surge, red. -/
def ELE_137_R : CardDef := { WTR.nextAttackCardPower ELE_137_R_meta .attackAction 5 with status := .full }

/-- Earthlore Surge, yellow. -/
def ELE_138_Y : CardDef := { WTR.nextAttackCardPower ELE_138_Y_meta .attackAction 4 with status := .full }

/-- Earthlore Surge, blue. -/
def ELE_139_B : CardDef := { WTR.nextAttackCardPower ELE_139_B_meta .attackAction 3 with status := .full }

/-- Burgeoning, red. -/
def ELE_134_R : CardDef :=
  { WTR.arsenalAttackPower ELE_134_R_meta 1 with status := .full }

/-- Burgeoning, yellow. -/
def ELE_135_Y : CardDef :=
  { WTR.arsenalAttackPower ELE_135_Y_meta 1 with status := .full }

/-- Burgeoning, blue. -/
def ELE_136_B : CardDef :=
  { WTR.arsenalAttackPower ELE_136_B_meta 1 with status := .full }

/-- Blink gains an action point when its controller is in their action phase. -/
def ELE_176_B : CardDef := { WTR.draftCard ELE_176_B_meta [] (some {
    body := .prim (.gainAP .controller (.const 1)) }) with status := .full }

/-- Titan's Fist checks the printed resource cost of each card in its controller's pitch. -/
def ELE_202 : CardDef := { WTR.draftCard ELE_202_meta [
    WTR.weaponAttackAbility 3,
    .static_ (some (.zoneCountGe .controller .pitch { minCost := some 3 } 1))
      .self_ (.addPower (.const 1)) ] with status := .full }

/-- Card definitions with behavior available in the simulation database. -/
def overrides : List CardDef :=
  [
   ELE_176_B, ELE_202,
   ELE_134_R, ELE_135_Y, ELE_136_B,ELE_109, ELE_110, ELE_128_R, ELE_129_Y, ELE_130_B, ELE_137_R, ELE_138_Y, ELE_139_B,
   ELE_160_R, ELE_161_Y, ELE_162_B,
   ELE_189_R, ELE_190_Y, ELE_191_B, ELE_192_R, ELE_193_Y, ELE_194_B, ELE_204, ELE_235]

/-- Logical cards first printed in the Tales of Aria release. -/
def eleCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ELE

end
