module

public import FabCards.CRU.Meta
public import FabCards.WTR
public import FabCards.ARC

@[expose] public section

namespace FabCards.CRU

open Fab FabCards.CRU.Meta

/-- Red Brutal Assault. -/
def CRU_192_R : CardDef := { CRU_192_R_meta with status := .full }

/-- Yellow Brutal Assault. -/
def CRU_193_Y : CardDef := { CRU_193_Y_meta with status := .full }

/-- Sacrifice this Aura at the start of the action phase and strengthen the next Guardian attack action. -/
def guardianAura (card : CardDef) (power : Int) (dominate : Bool) : CardDef :=
  let scope : ModScope := .nextCardPlayed WTR.guardianAttackAction
  let buff := Effect.grant scope (.addPower (.const power)) .thisTurn
  let domination := if dominate then [.grant scope (.grantKeyword .dominate) .thisTurn] else []
  WTR.draftCard card [.triggered .onStartOfActionPhase false none none {
    body := .seqL ([.prim (.destroy .self_), buff] ++ domination) }]

/-- Give the next Runeblade attack action Go Again and a Runechant trigger on hit. -/
def mauvrion (card : CardDef) (count : Nat) : CardDef :=
  let filter := { CardFilter.attackAction with supertypes := [.class_ .runeblade] }
  let scope : ModScope := .nextAttack filter
  let create := Effect.prim (.createToken .controller ARC.runechantToken.id count)
  WTR.draftCard card [] (some { body := .seqL [
    .grant scope (.grantKeyword .goAgain) .thisTurn,
    .grant scope (.grantTrigger .onHit none create) .thisTurn ] })

/-- Towering Titan, red. -/
def CRU_029_R : CardDef :=
  { guardianAura CRU_029_R_meta 10 false with status := .full }

/-- Towering Titan, yellow. -/
def CRU_030_Y : CardDef :=
  { guardianAura CRU_030_Y_meta 9 false with status := .full }

/-- Towering Titan, blue. -/
def CRU_031_B : CardDef :=
  { guardianAura CRU_031_B_meta 8 false with status := .full }

/-- Emerging Dominance, red. -/
def CRU_038_R : CardDef :=
  { guardianAura CRU_038_R_meta 3 true with status := .full }

/-- Emerging Dominance, yellow. -/
def CRU_039_Y : CardDef :=
  { guardianAura CRU_039_Y_meta 2 true with status := .full }

/-- Emerging Dominance, blue. -/
def CRU_040_B : CardDef :=
  { guardianAura CRU_040_B_meta 1 true with status := .full }

/-- Mauvrion Skies, red. -/
def CRU_145_R : CardDef :=
  { mauvrion CRU_145_R_meta 3 with status := .full }

/-- Mauvrion Skies, yellow. -/
def CRU_146_Y : CardDef :=
  { mauvrion CRU_146_Y_meta 2 with status := .full }

/-- Mauvrion Skies, blue. -/
def CRU_147_B : CardDef :=
  { mauvrion CRU_147_B_meta 1 with status := .full }

/-- Rules-complete card definitions. -/
def overrides : List CardDef :=
  [
   CRU_029_R, CRU_030_Y, CRU_031_B, CRU_038_R, CRU_039_Y, CRU_040_B,
   CRU_145_R, CRU_146_Y, CRU_147_B,
   CRU_192_R, CRU_193_Y]

/-- Crucible of War cards with new logical IDs. Earlier printings retain their own IDs. -/
def cruCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.CRU

end
