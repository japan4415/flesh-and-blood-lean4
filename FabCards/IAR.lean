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

/-- Reveal the top card on attack, adding the printed keyword on six or more base power. -/
def topPowerKeyword (base : CardDef) (keyword : KeywordInst) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .prim (.revealDeckTopForKeyword { minPower := some 6 } keyword) }]

/-- Peak Power, red. -/
def IAR_041_R : CardDef := { topPowerKeyword IAR_041_R_meta .overpower with status := .full }

/-- Peak Power, yellow. -/
def IAR_042_Y : CardDef := { topPowerKeyword IAR_042_Y_meta .overpower with status := .full }

/-- Peak Power, blue. -/
def IAR_043_B : CardDef := { topPowerKeyword IAR_043_B_meta .overpower with status := .full }

/-- Headstrong Stampede, red. -/
def IAR_047_R : CardDef := { topPowerKeyword IAR_047_R_meta .goAgain with status := .full }

/-- Headstrong Stampede, yellow. -/
def IAR_048_Y : CardDef := { topPowerKeyword IAR_048_Y_meta .goAgain with status := .full }

/-- Headstrong Stampede, blue. -/
def IAR_049_B : CardDef := { topPowerKeyword IAR_049_B_meta .goAgain with status := .full }

/-- Grasp of the Darknight opts before creating a Runechant. -/
def IAR_109 : CardDef := { WTR.draftCard IAR_109_meta [
    .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .destroySelf }] none true {
      body := .seqL [.prim (.opt .controller 1), .prim (.createToken .controller ARC.runechantToken.id 1)] }]
  with status := .full }

/-- Battle Prep opts in either case and registers a bonus when played from arsenal. -/
def battlePrep (base : CardDef) (bonus : Int) : CardDef :=
  WTR.draftCard base [] (some {
    body := .seqL [.prim (.opt .controller 2),
      .ifThen .playedFromArsenal (.grant (.nextAttack .any) (.addPower (.const bonus)) .thisTurn) .nop] })

/-- Battle Prep, red. -/
def IAR_233_R : CardDef := { battlePrep IAR_233_R_meta 3 with status := .full }

/-- Battle Prep, yellow. -/
def IAR_234_Y : CardDef := { battlePrep IAR_234_Y_meta 2 with status := .full }

/-- Battle Prep, blue. -/
def IAR_235_B : CardDef := { battlePrep IAR_235_B_meta 1 with status := .full }

/-- The defense checks the top card, while the hand ability improves the next attack. -/
def riseToTheChallenge (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onDefend false none none { body := .prim (.revealDeckTopForDefense WTR.power6Filter 2) },
    .discardFromHand { body := .grant (.nextAttack .any) (.addPower (.const 2)) .thisTurn } ]

/-- Rise to the Challenge, red. -/
def IAR_050_R : CardDef := { riseToTheChallenge IAR_050_R_meta with status := .full }

/-- Rise to the Challenge, yellow. -/
def IAR_051_Y : CardDef := { riseToTheChallenge IAR_051_Y_meta with status := .full }

/-- Rise to the Challenge, blue. -/
def IAR_052_B : CardDef := { riseToTheChallenge IAR_052_B_meta with status := .full }

/-- Create a Runechant and strengthen the next Runeblade or Shadow attack. -/
def otherworldlySins (base : CardDef) (bonus : Nat) : CardDef :=
  let matching : CardFilter := { anySupertypes := [.class_ .runeblade, .talent .shadow] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack matching) (.addPower (.const bonus)) .thisTurn,
    .prim (.createToken .controller ARC.runechantToken.id 1)] })

/-- Otherworldly Sins, red. -/
def IAR_141_R : CardDef :=
  { otherworldlySins IAR_141_R_meta 3 with status := .full }

/-- Otherworldly Sins, yellow. -/
def IAR_142_Y : CardDef :=
  { otherworldlySins IAR_142_Y_meta 2 with status := .full }

/-- Otherworldly Sins, blue. -/
def IAR_143_B : CardDef :=
  { otherworldlySins IAR_143_B_meta 1 with status := .full }

/-- Usurp the Shadow Throne cards with native effects. -/
def overrides : List CardDef := [
  IAR_141_R, IAR_142_Y, IAR_143_B,
  IAR_050_R, IAR_051_Y, IAR_052_B,
  IAR_109, IAR_233_R, IAR_234_Y, IAR_235_B, IAR_182_R, IAR_183_Y, IAR_184_B, IAR_185_R, IAR_186_Y, IAR_187_B,
  IAR_011_R, IAR_012_Y, IAR_013_B, IAR_029_R, IAR_030_Y, IAR_031_B,
  IAR_040_B, IAR_041_R, IAR_042_Y, IAR_043_B, IAR_047_R, IAR_048_Y, IAR_049_B,
  IAR_239_R, IAR_240_Y, IAR_241_B]

/-- Logical cards first printed in Usurp the Shadow Throne. -/
def iarCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.IAR

end
