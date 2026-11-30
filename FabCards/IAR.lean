module

public import FabCards.IAR.Meta
public import FabCards.WTR
public import FabCards.ARC

@[expose] public section

namespace FabCards.IAR

open Fab FabCards.IAR.Meta

/-- Hellbound Assault moves into banishment on hit and retains Blood Debt there. -/
def hellbound (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
      body := .prim (.banish .self_ false) }]

/-- Hellbound Assault, red. -/
def IAR_011_R : CardDef := { hellbound IAR_011_R_meta with status := .full }

/-- Hellbound Assault, yellow. -/
def IAR_012_Y : CardDef := { hellbound IAR_012_Y_meta with status := .full }

/-- Hellbound Assault, blue. -/
def IAR_013_B : CardDef := { hellbound IAR_013_B_meta with status := .full }

/-- Gorging Shadowbeast banishes the top card of its controller's deck on attack. -/
def gorging (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
      body := .prim (.banishTopDeck .controller 1 false) }]

/-- Gorging Shadowbeast, red. -/
def IAR_029_R : CardDef := { gorging IAR_029_R_meta with status := .full }

/-- Gorging Shadowbeast, yellow. -/
def IAR_030_Y : CardDef := { gorging IAR_030_Y_meta with status := .full }

/-- Gorging Shadowbeast, blue. -/
def IAR_031_B : CardDef := { gorging IAR_031_B_meta with status := .full }

/-- Whispers Within opts as a defense trigger. -/
def whispers (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
      body := .prim (.opt .controller 1) }]

/-- Whispers Within, red. -/
def IAR_239_R : CardDef := { whispers IAR_239_R_meta with status := .full }

/-- Whispers Within, yellow. -/
def IAR_240_Y : CardDef := { whispers IAR_240_Y_meta with status := .full }

/-- Whispers Within, blue. -/
def IAR_241_B : CardDef := { whispers IAR_241_B_meta with status := .full }

/-- The two separately selectable token faces represented by IAR158. -/
def twoTokenPrintingCardIds : List CardId := [ARC.runechantToken.id, ⟨"IAR_222"⟩]

/-- Create a Gate to I’arathael token on hit. -/
def breach (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onHit false none none {
    body := .prim (.createToken .controller IAR_222_meta.id 1) }]

/-- Breach Flesh, red. -/
def IAR_182_R : CardDef :=
  { breach IAR_182_R_meta with status := .full }

/-- Breach Flesh, yellow. -/
def IAR_183_Y : CardDef :=
  { breach IAR_183_Y_meta with status := .full }

/-- Breach Flesh, blue. -/
def IAR_184_B : CardDef :=
  { breach IAR_184_B_meta with status := .full }

/-- Corporeal Chasm, red. -/
def IAR_185_R : CardDef :=
  { breach IAR_185_R_meta with status := .full }

/-- Corporeal Chasm, yellow. -/
def IAR_186_Y : CardDef :=
  { breach IAR_186_Y_meta with status := .full }

/-- Corporeal Chasm, blue. -/
def IAR_187_B : CardDef :=
  { breach IAR_187_B_meta with status := .full }

/-- Battle Clearing Bellow strengthens the next attack whose base power is at least six. -/
def IAR_040_B : CardDef :=
  { WTR.nextMatchingAttackPower IAR_040_B_meta { minPower := some 6 } 6 with status := .full }

/-- Usurp the Shadow Throne cards with native effects. -/
def overrides : List CardDef := [
  IAR_182_R, IAR_183_Y, IAR_184_B, IAR_185_R, IAR_186_Y, IAR_187_B,
  IAR_011_R, IAR_012_Y, IAR_013_B, IAR_029_R, IAR_030_Y, IAR_031_B,
  IAR_040_B, IAR_239_R, IAR_240_Y, IAR_241_B]

/-- Logical cards first printed in Usurp the Shadow Throne. -/
def iarCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.IAR

end
