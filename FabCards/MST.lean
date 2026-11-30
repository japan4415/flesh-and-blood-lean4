module

public import FabCards.MST.Meta
public import FabCards.WTR
public import FabCards.TCC
public import FabCards.MON

@[expose] public section

namespace FabCards.MST

open Fab FabCards.MST.Meta

/-- Tide has two additional power after its controller has transcended this turn. -/
def MST_082_B : CardDef := { WTR.draftCard MST_082_B_meta [
    .static_ (some .transcendedThisTurn) .self_ (.addPower (.const 2))] with status := .full }

/-- Wind gets Go Again after its controller has transcended this turn. -/
def MST_083_B : CardDef := { WTR.draftCard MST_083_B_meta [
    .static_ (some .transcendedThisTurn) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Enable the printed power bonus after a different blue card has been played. -/
def anotherBlue (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some (.playedOtherColorThisTurn .blue)) .self_ (.addPower (.const 2))]

/-- Droplet. -/
def MST_087_B : CardDef := { anotherBlue MST_087_B_meta with status := .full }

/-- Rising Tide. -/
def MST_088_B : CardDef := { anotherBlue MST_088_B_meta with status := .full }

/-- Spillover. -/
def MST_089_B : CardDef := { anotherBlue MST_089_B_meta with status := .full }

/-- Tidal Surge. -/
def MST_090_B : CardDef := { anotherBlue MST_090_B_meta with status := .full }

/-- The next blue attack draws a card on its attack trigger. -/
def MST_092_B : CardDef :=
  let blue : CardFilter := { color := some .blue }
  { WTR.draftCard MST_092_B_meta [] (some {
      body := .grant (.nextAttack blue)
        (.grantTrigger .onAttack none (.prim (.draw .controller (.const 1)))) .thisTurn }) with status := .full }

/-- The next blue attack gets two additional power. -/
def MST_093_B : CardDef := { WTR.draftCard MST_093_B_meta [] (some {
    body := .grant (.nextAttack { color := some .blue }) (.addPower (.const 2)) .thisTurn }) with status := .full }

/-- Perform the printed effect before checking whether a different blue card was played. -/
def withTranscend (base : CardDef) (effect : Effect) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [effect,
    .ifThen (.playedOtherColorThisTurn .blue) (.prim .transcendSelf) .nop] })

/-- Homage to Ancestors gains one life, then transcends if its printed condition is met. -/
def MST_096_B : CardDef := { withTranscend MST_096_B_meta
    (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Rising Sun, Setting Moon draws and returns a hand card before checking Transcend. -/
def MST_100_B : CardDef := { withTranscend MST_100_B_meta (Effect.seqL [
    .prim (.draw .controller (.const 1)), .prim (.putHandOnDeck .controller .bottom) ]) with status := .full }

/-- Stir the Pot shuffles the deck before checking Transcend. -/
def MST_101_B : CardDef := { withTranscend MST_101_B_meta
    (.prim (.shuffleZone .controller .deck)) with status := .full }

/-- Untamed, red, buffs the next Crouching Tiger on the same combat chain. -/
def MST_185_R : CardDef := { TCC.growl MST_185_R_meta with status := .full }

/-- Untamed, yellow, buffs the next Crouching Tiger on the same combat chain. -/
def MST_186_Y : CardDef := { TCC.growl MST_186_Y_meta with status := .full }

/-- Untamed, blue, buffs the next Crouching Tiger on the same combat chain. -/
def MST_187_B : CardDef := { TCC.growl MST_187_B_meta with status := .full }

/-- Water the Seeds grants a power bonus to the next low-base-power attack on this chain. -/
def waterSeeds (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .grant (.nextAttack { maxPower := some 1 }) (.addPower (.const 1)) .thisCombatChain }]

/-- Water the Seeds, red. -/
def MST_212_R : CardDef := { waterSeeds MST_212_R_meta with status := .full }

/-- Water the Seeds, yellow. -/
def MST_213_Y : CardDef := { waterSeeds MST_213_Y_meta with status := .full }

/-- Water the Seeds, blue. -/
def MST_214_B : CardDef := { waterSeeds MST_214_B_meta with status := .full }

/-- Evasive Leap, red, is a defense reaction with no additional effect. -/
def MST_218_R : CardDef := { MST_218_R_meta with status := .full }

/-- Evasive Leap, yellow, is a defense reaction with no additional effect. -/
def MST_219_Y : CardDef := { MST_219_Y_meta with status := .full }

/-- Evasive Leap, blue, is a defense reaction with no additional effect. -/
def MST_220_B : CardDef := { MST_220_B_meta with status := .full }

/-- Both checks include the source aura already in the arena. -/
def anotherIllusionistAura : Condition :=
  .zoneCountGe .controller .arena { subtypes := [.aura], supertypes := [.class_ .illusionist] } 2

/-- Sigil of Solitude clears itself while another Illusionist aura is present. -/
def sigilOfSolitude (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfTurn false none (some anotherIllusionistAura) {
    body := .ifThen anotherIllusionistAura (.prim (.destroy .self_)) .nop }]

/-- Solitary Companion creates a Spectral Shield while it is the only such aura. -/
def solitaryCompanion (base : CardDef) : CardDef :=
  let solitary := Condition.not_ anotherIllusionistAura
  WTR.draftCard base [.triggered .onEnterArena false none (some solitary) {
    body := .ifThen solitary (.prim (.createToken .controller MON.MON_104.id 1)) .nop }]

/-- Sigil of Solitude, red. -/
def MST_143_R : CardDef := { sigilOfSolitude MST_143_R_meta with status := .full }

/-- Sigil of Solitude, yellow. -/
def MST_144_Y : CardDef := { sigilOfSolitude MST_144_Y_meta with status := .full }

/-- Sigil of Solitude, blue. -/
def MST_145_B : CardDef := { sigilOfSolitude MST_145_B_meta with status := .full }

/-- Solitary Companion, red. -/
def MST_149_R : CardDef := { solitaryCompanion MST_149_R_meta with status := .full }

/-- Solitary Companion, yellow. -/
def MST_150_Y : CardDef := { solitaryCompanion MST_150_Y_meta with status := .full }

/-- Solitary Companion, blue. -/
def MST_151_B : CardDef := { solitaryCompanion MST_151_B_meta with status := .full }


/-- Emissary of Moon exchanges a chosen card from hand for a draw. -/
def MST_197_R : CardDef :=
  let exchange := Effect.may (.prim (.putHandOnDeck .controller .bottom))
    (.prim (.draw .controller (.const 1)))
  { WTR.draftCard MST_197_R_meta [.triggered .onAttack false none none {
      body := .ifThen (.zoneEmpty .controller .hand) .nop exchange }] with status := .full }

/-- A paid attack reaction enables both printed combat modifications. -/
def pickToPieces (base : CardDef) : CardDef :=
  let used := some Condition.attackReactionUsedOnLink
  WTR.draftCard base [.static_ used .self_ (.addPower (.const 1)),
    .static_ used .self_ .forbidDamagePrevention]

/-- Pick to Pieces, red. -/
def MST_127_R : CardDef := { pickToPieces MST_127_R_meta with status := .full }

/-- Pick to Pieces, yellow. -/
def MST_128_Y : CardDef := { pickToPieces MST_128_Y_meta with status := .full }

/-- Pick to Pieces, blue. -/
def MST_129_B : CardDef := { pickToPieces MST_129_B_meta with status := .full }

/-- Kindle amplifies the controller's next arcane event and draws if their hand is empty. -/
def MST_234_R : CardDef :=
  { WTR.draftCard MST_234_R_meta [] (some { body := .seqL [
    .prim (.amp .controller 1),
    .ifThen (.zoneEmpty .controller .hand) (.prim (.draw .controller (.const 1))) .nop ] })
    with status := .full }

/-- Card definitions with native behavior in the simulation database. -/
def overrides : List CardDef := [
  MST_234_R,
  MST_127_R, MST_128_Y, MST_129_B,
  MST_197_R, MST_143_R, MST_144_Y, MST_145_B, MST_149_R, MST_150_Y, MST_151_B, MST_082_B, MST_083_B, MST_087_B, MST_088_B, MST_089_B, MST_090_B,
  MST_092_B, MST_093_B, MST_096_B, MST_100_B, MST_101_B,
  MST_185_R, MST_186_Y, MST_187_B, MST_212_R, MST_213_Y, MST_214_B, MST_218_R, MST_219_Y, MST_220_B]

/-- Logical cards first printed in Part the Mistveil and its launch decks. -/
def mstCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MST

end
