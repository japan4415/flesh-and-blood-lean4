module

public import FabCards.SUP.Meta
public import FabCards.TCC
public import FabCards.WTR

@[expose] public section

namespace FabCards.SUP

open Fab FabCards.SUP.Meta

/-- Cruel Ambition creates three Might tokens and has Go Again. -/
def SUP_118_R : CardDef := { WTR.draftCard SUP_118_R_meta [] (some {
  body := .prim (.createToken .controller TCC.TCC_105.id 3) }) with status := .full }

/-- Power Play, red. -/
def SUP_186_R : CardDef :=
  { WTR.arsenalAttackPower SUP_186_R_meta 5 with status := .full }

/-- Power Play, yellow. -/
def SUP_187_Y : CardDef :=
  { WTR.arsenalAttackPower SUP_187_Y_meta 5 with status := .full }

/-- Power Play, blue. -/
def SUP_188_B : CardDef :=
  { WTR.arsenalAttackPower SUP_188_B_meta 5 with status := .full }

/-- Asking for Trouble gives the attacking hero a Vigor token when it defends. -/
def SUP_140_Y : CardDef :=
  { WTR.draftCard SUP_140_Y_meta [.triggered .onDefend false none none {
    body := .prim (.createToken .attackingHero TCC.TCC_107.id 1) }]
    with status := .full }

/-- Create a Vigor if a six-power card is in the controller's pitch zone. -/
def highPitchedHowl (base : CardDef) : CardDef :=
  let pitched := Condition.zoneCountGe .controller .pitch WTR.power6Filter 1
  WTR.draftCard base [.triggered .onAttack false none (some pitched) {
    body := .ifThen pitched (.prim (.createToken .controller TCC.TCC_107.id 1)) .nop }]

/-- High Pitched Howl, red. -/
def SUP_155_R : CardDef := { highPitchedHowl SUP_155_R_meta with status := .full }

/-- High Pitched Howl, yellow. -/
def SUP_156_Y : CardDef := { highPitchedHowl SUP_156_Y_meta with status := .full }

/-- High Pitched Howl, blue. -/
def SUP_157_B : CardDef := { highPitchedHowl SUP_157_B_meta with status := .full }

/-- Garland of Spring turns the spent equipment into one resource. -/
def SUP_212 : CardDef := { WTR.draftCard SUP_212_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
      body := .prim (.gainResource .controller (.const 1)) }]
  with status := .full }

/-- Punching Gloves improves the next attack action card the controller plays this turn. -/
def SUP_213 : CardDef := { WTR.draftCard SUP_213_meta [
    .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .destroySelf }] none true {
      body := .grant (.nextCardPlayed .attackAction) (.addPower (.const 2)) .thisTurn }]
  with status := .full }

/-- Logical cards introduced with Super Slam. -/
def supCards : List CardDef :=
  let overrides := [SUP_155_R, SUP_156_Y, SUP_157_B, SUP_212, SUP_213, SUP_118_R, SUP_140_Y, SUP_186_R, SUP_187_Y, SUP_188_B]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.SUP

end
