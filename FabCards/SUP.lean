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

/-- Logical cards introduced with Super Slam. -/
def supCards : List CardDef :=
  let overrides := [SUP_118_R, SUP_140_Y, SUP_186_R, SUP_187_Y, SUP_188_B]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.SUP

end
