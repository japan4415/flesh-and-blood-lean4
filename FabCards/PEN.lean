module

public import FabCards.PEN.Meta
public import FabCards.WTR
public import FabCards.ELE

@[expose] public section

namespace FabCards.PEN

open Fab FabCards.PEN.Meta

/-- Create the printed number of Embodiments of Earth. -/
def oathOfOak (card : CardDef) (count : Nat) : CardDef :=
  WTR.draftCard card [] (some { body := .prim (.createToken .controller ELE.ELE_109.id count) })

/-- Oath of Oak, red. -/
def PEN_219_R : CardDef := { oathOfOak PEN_219_R_meta 3 with status := .full }

/-- Oath of Oak, yellow. -/
def PEN_220_Y : CardDef := { oathOfOak PEN_220_Y_meta 2 with status := .full }

/-- Oath of Oak, blue. -/
def PEN_221_B : CardDef := { oathOfOak PEN_221_B_meta 1 with status := .full }

/-- Each part of Sprout Strength creates a separate bonus for the next attack. -/
def sproutStrength (card : CardDef) (count : Nat) : CardDef :=
  let grant := Effect.grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn
  WTR.draftCard card [] (some { body := .seqL (List.replicate count grant) })

/-- Sprout Strength, red. -/
def PEN_222_R : CardDef := { sproutStrength PEN_222_R_meta 3 with status := .full }

/-- Sprout Strength, yellow. -/
def PEN_223_Y : CardDef := { sproutStrength PEN_223_Y_meta 2 with status := .full }

/-- Sprout Strength, blue. -/
def PEN_224_B : CardDef := { sproutStrength PEN_224_B_meta 1 with status := .full }

/-- Shamanic Shinbones has Arcane Barrier 1. -/
def PEN_005 : CardDef := { PEN_005_meta with status := .full }

/-- Enclosed Firemind has Arcane Barrier 1. -/
def PEN_016 : CardDef := { PEN_016_meta with status := .full }

/-- Helm of Might and Magic has Blade Break and Spellvoid 1. -/
def PEN_093 : CardDef := { PEN_093_meta with status := .full }

/-- Aetherstorm Wellingtons has Arcane Barrier 2. -/
def PEN_110 : CardDef := { PEN_110_meta with status := .full }

/-- Logical cards first printed in Compendium of Rathe. -/
def penCards : List CardDef :=
  let overrides := [PEN_005, PEN_016, PEN_093, PEN_110, PEN_219_R, PEN_220_Y, PEN_221_B,
    PEN_222_R, PEN_223_Y, PEN_224_B]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PEN

end
