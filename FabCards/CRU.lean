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

/-- Dread Triptych can make separate Runechants at attack declaration and on hit. -/
def CRU_142_B : CardDef :=
  let chant : EffectDef := { body := .prim (.createToken .controller ARC.runechantToken.id 1) }
  { WTR.draftCard CRU_142_B_meta [
      .triggered .onAttack false none (some .nonAttackActionPlayedThisTurn) chant,
      .triggered .onAttack false none (some (.dealtArcaneDamageThisTurn false)) chant,
      .triggered .onHit false none none chant ] with status := .full }

/-- Mauvrion Skies, red. -/
def CRU_145_R : CardDef :=
  { mauvrion CRU_145_R_meta 3 with status := .full }

/-- Mauvrion Skies, yellow. -/
def CRU_146_Y : CardDef :=
  { mauvrion CRU_146_Y_meta 2 with status := .full }

/-- Mauvrion Skies, blue. -/
def CRU_147_B : CardDef :=
  { mauvrion CRU_147_B_meta 1 with status := .full }

/-- When enabled by the attacker's arcane damage, make the hit hero discard a card. -/
def consumingVolition (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onHitHero false none (some (.dealtArcaneDamageThisTurn false))
    { body := .prim (.discardChoice .defendingHero .any (.const 1)) }]

/-- Consuming Volition, red. -/
def CRU_148_R : CardDef := { consumingVolition CRU_148_R_meta with status := .full }

/-- Consuming Volition, yellow. -/
def CRU_149_Y : CardDef := { consumingVolition CRU_149_Y_meta with status := .full }

/-- Consuming Volition, blue. -/
def CRU_150_B : CardDef := { consumingVolition CRU_150_B_meta with status := .full }

/-- Create a Runechant on hit and gain Go Again while opposing-hero arcane damage is recorded. -/
def meatAndGreet (card : CardDef) : CardDef :=
  WTR.draftCard card [
    .triggered .onHit false none none { body := .prim (.createToken .controller ARC.runechantToken.id 1) },
    .static_ (some (.dealtArcaneDamageThisTurn true)) .self_ (.grantKeyword .goAgain) ]

/-- Meat and Greet, red. -/
def CRU_151_R : CardDef := { meatAndGreet CRU_151_R_meta with status := .full }

/-- Meat and Greet, yellow. -/
def CRU_152_Y : CardDef := { meatAndGreet CRU_152_Y_meta with status := .full }

/-- Meat and Greet, blue. -/
def CRU_153_B : CardDef := { meatAndGreet CRU_153_B_meta with status := .full }

/-- Give the hitting attack Go Again for the remainder of its link. -/
def hittingGoAgain (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
    body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }]

/-- Suppress the hit hero's abilities until their next turn ends. -/
def sleepDart (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .grant (.hero .defendingHero) .loseAllAbilities .untilEndOfNextTurn }]

/-- Soulbead Strike, red. -/
def CRU_066_R : CardDef :=
  { hittingGoAgain CRU_066_R_meta with status := .full }

/-- Soulbead Strike, yellow. -/
def CRU_067_Y : CardDef :=
  { hittingGoAgain CRU_067_Y_meta with status := .full }

/-- Soulbead Strike, blue. -/
def CRU_068_B : CardDef :=
  { hittingGoAgain CRU_068_B_meta with status := .full }

/-- Torrent of Tempo, yellow. -/
def CRU_070_Y : CardDef :=
  { hittingGoAgain CRU_070_Y_meta with status := .full }

/-- Torrent of Tempo, blue. -/
def CRU_071_B : CardDef :=
  { hittingGoAgain CRU_071_B_meta with status := .full }

/-- Sleep Dart, red. -/
def CRU_132_R : CardDef :=
  { sleepDart CRU_132_R_meta with status := .full }

/-- Sleep Dart, yellow. -/
def CRU_133_Y : CardDef :=
  { sleepDart CRU_133_Y_meta with status := .full }

/-- Sleep Dart, blue. -/
def CRU_134_B : CardDef :=
  { sleepDart CRU_134_B_meta with status := .full }

/-- Pay a random discard as an additional cost while declaring the attack. -/
def swingFist (base : CardDef) : CardDef :=
  WTR.draftCard base [] (some { extraCosts := [{ cost := .discardRandom 1 }], body := .nop })

/-- Prevent physical damage at its next event, leaving other damage kinds alone. -/
def blessingOfSerenity (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    body := .prim (.preventNextDamage .controller (.const amount) .thisTurn (some .physical)) })

/-- Optionally load a card face down after a hit while the controller's arsenal is empty. -/
def pathingHelix (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none (some (.zoneEmpty .controller .arsenal)) {
    body := .prim (.reload .controller) }]

/-- Swing Fist, Think Later, red. -/
def CRU_019_R : CardDef :=
  { swingFist CRU_019_R_meta with status := .full }

/-- Swing Fist, Think Later, yellow. -/
def CRU_020_Y : CardDef :=
  { swingFist CRU_020_Y_meta with status := .full }

/-- Swing Fist, Think Later, blue. -/
def CRU_021_B : CardDef :=
  { swingFist CRU_021_B_meta with status := .full }

/-- Blessing of Serenity, red. -/
def CRU_041_R : CardDef :=
  { blessingOfSerenity CRU_041_R_meta 3 with status := .full }

/-- Blessing of Serenity, yellow. -/
def CRU_042_Y : CardDef :=
  { blessingOfSerenity CRU_042_Y_meta 2 with status := .full }

/-- Blessing of Serenity, blue. -/
def CRU_043_B : CardDef :=
  { blessingOfSerenity CRU_043_B_meta 1 with status := .full }

/-- Pathing Helix, red. -/
def CRU_129_R : CardDef :=
  { pathingHelix CRU_129_R_meta with status := .full }

/-- Pathing Helix, yellow. -/
def CRU_130_Y : CardDef :=
  { pathingHelix CRU_130_Y_meta with status := .full }

/-- Pathing Helix, blue. -/
def CRU_131_B : CardDef :=
  { pathingHelix CRU_131_B_meta with status := .full }

/-- Rules-complete card definitions. -/
def overrides : List CardDef :=
  [
   CRU_019_R, CRU_020_Y, CRU_021_B,
   CRU_041_R, CRU_042_Y, CRU_043_B,
   CRU_129_R, CRU_130_Y, CRU_131_B,
   CRU_066_R, CRU_067_Y, CRU_068_B,
   CRU_070_Y, CRU_071_B,
   CRU_132_R, CRU_133_Y, CRU_134_B,
   CRU_029_R, CRU_030_Y, CRU_031_B, CRU_038_R, CRU_039_Y, CRU_040_B,
   CRU_142_B, CRU_145_R, CRU_146_Y, CRU_147_B, CRU_148_R, CRU_149_Y, CRU_150_B,
   CRU_151_R, CRU_152_Y, CRU_153_B,
   CRU_192_R, CRU_193_Y]

/-- Crucible of War cards with new logical IDs. Earlier printings retain their own IDs. -/
def cruCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.CRU

end
