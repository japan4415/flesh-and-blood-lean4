module

public import FabCards.HVY.Meta
public import FabCards.TCC
public import FabCards.DYN

@[expose] public section

namespace FabCards.HVY

open Fab FabCards.HVY.Meta

/-- Agility is consumed at the start of the controller's turn to give their next attack Go Again. -/
def HVY_240 : CardDef := { TCC.startToken HVY_240_meta
    (.grant (.nextAttack .any) (.grantKeyword .goAgain) .thisTurn) with status := .full }

/-- The collector number on the perforated sheet represents four independently usable tokens. -/
def perforatedTokenCardIds : List CardId := [HVY_240.id, TCC.TCC_105.id, TCC.TCC_107.id, DYN.DYN_243.id]

/-- Create two different tokens under the controller's control. -/
def tokenPair (base : CardDef) (first second : CardId) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .prim (.createToken .controller first 1),
    .prim (.createToken .controller second 1) ] })

/-- Smashback Alehorn creates Agility and Might. -/
def HVY_044_B : CardDef := { tokenPair HVY_044_B_meta HVY_240.id TCC.TCC_105.id with status := .full }

/-- Pint of Strong and Stout creates Might and Vigor. -/
def HVY_089_B : CardDef := { tokenPair HVY_089_B_meta TCC.TCC_105.id TCC.TCC_107.id with status := .full }

/-- Goblet of Bloodrun Wine creates Agility and Vigor. -/
def HVY_133_B : CardDef := { tokenPair HVY_133_B_meta HVY_240.id TCC.TCC_107.id with status := .full }

/-- Destroy the equipment to create a token and get Go Again. -/
def tokenEquipment (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
    none true { body := .prim (.createToken .controller token 1) }]

/-- Gauntlet of Might creates Might. -/
def HVY_135 : CardDef := { tokenEquipment HVY_135_meta TCC.TCC_105.id with status := .full }

/-- Flat Trackers creates Agility. -/
def HVY_155 : CardDef := { tokenEquipment HVY_155_meta HVY_240.id with status := .full }

/-- Vigor Girth creates Vigor. -/
def HVY_175 : CardDef := { tokenEquipment HVY_175_meta TCC.TCC_107.id with status := .full }

/-- Blade Flurry strengthens the targeted weapon attack and the next weapon attack. -/
def HVY_101_R : CardDef := { WTR.draftCard HVY_101_R_meta [] (some {
    targets := [WTR.targetWeaponAttack],
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const 2)) .thisChainLink,
      .grant (.nextAttack .weaponAttack) (.addPower (.const 2)) .thisTurn ] }) with status := .full }

/-- Strengthen the next Warrior attack and draw a card. -/
def drawSwords (base : CardDef) (power : Nat) : CardDef :=
  let warrior : CardFilter := { supertypes := [.class_ .warrior] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack warrior) (.addPower (.const power)) .thisTurn,
    .prim (.draw .controller (.const 1)) ] })

/-- Draw Swords, red. -/
def HVY_121_R : CardDef := { drawSwords HVY_121_R_meta 3 with status := .full }

/-- Draw Swords, yellow. -/
def HVY_122_Y : CardDef := { drawSwords HVY_122_Y_meta 2 with status := .full }

/-- Draw Swords, blue. -/
def HVY_123_B : CardDef := { drawSwords HVY_123_B_meta 1 with status := .full }

/-- Glory Seeker can be destroyed for a draw at instant speed. -/
def HVY_196 : CardDef := { WTR.draftCard HVY_196_meta [.activated .instant false { resources := 3 }
    [{ cost := .destroySelf }] none false { body := .prim (.draw .controller (.const 1)) }] with status := .full }

/-- Create Gold on hit, and gain Go Again if this attack was played from arsenal. -/
def performanceBonus (base : CardDef) : CardDef :=
  WTR.draftCard base
    [.static_ (some .playedFromArsenal) .self_ (.grantKeyword .goAgain),
      .triggered .onHit false none none { body := .prim (.createToken .controller DYN.DYN_243.id 1) }]

/-- Performance Bonus, red. -/
def HVY_225_R : CardDef := { performanceBonus HVY_225_R_meta with status := .full }

/-- Performance Bonus, yellow. -/
def HVY_226_Y : CardDef := { performanceBonus HVY_226_Y_meta with status := .full }

/-- Performance Bonus, blue. -/
def HVY_227_B : CardDef := { performanceBonus HVY_227_B_meta with status := .full }

/-- Card definitions with native behavior in the simulation database. -/
def overrides : List CardDef := [HVY_044_B, HVY_089_B, HVY_101_R, HVY_121_R, HVY_122_Y, HVY_123_B,
  HVY_133_B, HVY_135, HVY_155, HVY_175, HVY_196, HVY_225_R, HVY_226_Y, HVY_227_B, HVY_240]

/-- Logical cards first printed in Heavy Hitters and its launch decks. -/
def hvyCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.HVY

end
