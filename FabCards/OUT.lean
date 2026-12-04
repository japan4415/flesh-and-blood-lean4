module

public import FabCards.OUT.Meta
public import FabCards.DYN

@[expose] public section

namespace FabCards.OUT

open Fab FabCards.OUT.Meta

/-- Reserve a hand card face down and substitute it for the active Stealth attack if eligible. -/
def swapStealthAttack (hero : CardDef) : CardDef :=
  WTR.draftCard hero [.activated .attackReaction true {} [{ cost := .banishHandCardFaceDown }]
    none false {
      targets := [{ kind := .activeAttackingCard, filter := { keywords := [.stealth] } }]
      body := .prim (.substituteAttack (.slot 0)) }]

/-- Adult Uzuri uses the same substitution ability as the young hero. -/
def OUT_001 : CardDef := { swapStealthAttack OUT_001_meta with status := .full }

/-- Young Uzuri's once-per-turn attack reaction. -/
def OUT_002 : CardDef := { swapStealthAttack OUT_002_meta with status := .full }

/-- Flick Knives targets a controlled dagger off this link and independently targets a hero. -/
def OUT_139 : CardDef :=
  { WTR.draftCard OUT_139_meta [.activated .attackReaction true {} [] none false {
      targets := [{ kind := .dagger .controller true }, { kind := .hero }]
      body := .prim (.flickDagger (.slot 0) (.ownerOfSlot 1)) }] with status := .full }

/-- Prevent defense reactions from being played to this attack. -/
def backStab (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ .forbidDefenseReactionsOnAttack]

/-- Back Stab, red. -/
def OUT_015_R : CardDef := { backStab OUT_015_R_meta with status := .full }

/-- Back Stab, yellow. -/
def OUT_016_Y : CardDef := { backStab OUT_016_Y_meta with status := .full }

/-- Back Stab, blue. -/
def OUT_017_B : CardDef := { backStab OUT_017_B_meta with status := .full }

/-- Red Isolate uses the standard Stealth and Dominate rules. -/
def OUT_027_R : CardDef := { OUT_027_R_meta with status := .full }

/-- Yellow Isolate uses the standard Stealth and Dominate rules. -/
def OUT_028_Y : CardDef := { OUT_028_Y_meta with status := .full }

/-- Blue Isolate uses the standard Stealth and Dominate rules. -/
def OUT_029_B : CardDef := { OUT_029_B_meta with status := .full }

/-- Give a targeted Stealth attack action a color-dependent power bonus. -/
def razorEdge (base : CardDef) (power : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .attackAction, filter := { keywords := [.stealth] } }]
    body := .grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink })

/-- Razor's Edge, red. -/
def OUT_042_R : CardDef := { razorEdge OUT_042_R_meta 3 with status := .full }

/-- Razor's Edge, yellow. -/
def OUT_043_Y : CardDef := { razorEdge OUT_043_Y_meta 2 with status := .full }

/-- Razor's Edge, blue. -/
def OUT_044_B : CardDef := { razorEdge OUT_044_B_meta 1 with status := .full }

/-- Silverwind Shuriken grants a bonus to a targeted Combo attack action. -/
def OUT_054_B : CardDef :=
  { WTR.draftCard OUT_054_B_meta [.activated .attackReaction false {} [{ cost := .destroySelf }]
      none false {
        targets := [{ kind := .attackAction, filter := WTR.comboFilter }]
        body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink }]
    with status := .full }

/-- On a hit, grant a bonus to one subsequent dagger attack. -/
def plunge (base : CardDef) : CardDef :=
  let dagger := { CardFilter.weaponAttack with subtypes := [.dagger] }
  WTR.draftCard base [.triggered .onHit false none none {
    body := .grant (.nextAttack dagger) (.addPower (.const 1)) .thisTurn }]

/-- A turn-long bonus on the controller's dagger weapons. -/
def daggerTurnPower : Effect :=
  .grant (.allMatching .controller { types := [.weapon], subtypes := [.dagger] }) (.addPower (.const 1)) .thisTurn

/-- Blade Cuff trades the equipment for a turn-long dagger bonus. -/
def OUT_141 : CardDef :=
  { WTR.draftCard OUT_141_meta [
    .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .destroySelf }]
      none true { body := daggerTurnPower }] with status := .full }

/-- Stab Wound counts each dagger hit on this chain, including individual flicks. -/
def OUT_142_B : CardDef :=
  { WTR.draftCard OUT_142_B_meta [.triggered .onHitHero false none none {
    body := .prim (.loseLife .defendingHero (.weaponHitsOnChain .dagger)) }] with status := .full }

/-- Knives Out strengthens daggers even if the current attack has a different source. -/
def OUT_144_B : CardDef :=
  { WTR.draftCard OUT_144_B_meta [] (some { body := daggerTurnPower }) with status := .full }

/-- Short and Sharp declares one of two distinct attack targets. -/
def shortAndSharp (base : CardDef) (power : Int) : CardDef :=
  let bonus := Effect.grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink
  WTR.draftCard base [] (some { modes := [
    { targets := [{ kind := .weaponAttack, filter := { subtypes := [.dagger] } }], body := bonus },
    { targets := [{ kind := .attackAction, filter := { maxPower := some 2 } }], body := bonus }] })

/-- Short and Sharp, red. -/
def OUT_154_R : CardDef := { shortAndSharp OUT_154_R_meta 3 with status := .full }

/-- Short and Sharp, yellow. -/
def OUT_155_Y : CardDef := { shortAndSharp OUT_155_Y_meta 2 with status := .full }

/-- Short and Sharp, blue. -/
def OUT_156_B : CardDef := { shortAndSharp OUT_156_B_meta 1 with status := .full }

/-- Plunge, red. -/
def OUT_151_R : CardDef := { plunge OUT_151_R_meta with status := .full }

/-- Plunge, yellow. -/
def OUT_152_Y : CardDef := { plunge OUT_152_Y_meta with status := .full }

/-- Plunge, blue. -/
def OUT_153_B : CardDef := { plunge OUT_153_B_meta with status := .full }

/-- Destroy the equipment to install a one-point prevention shield and opt. -/
def seeker (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant false { resources := 1 } [{ cost := .destroySelf }]
    none false { body := .seqL [
      .prim (.preventNextDamage .controller (.const 1) .thisTurn),
      .prim (.opt .controller 1) ] }]

/-- Vambrace weakens the next physical prevention and may pay for defense with Blade Break. -/
def OUT_174 : CardDef :=
  let card := WTR.draftCard OUT_174_meta [
    .activated .attackReaction true { resources := 1 } [] none false {
      body := .prim (.equipmentOperation .reduceNextPhysicalPrevention) },
    .triggered .onDefend false none none {
      body := .mayPayResources .controller 1 (.seqL [
        .grant .self_ (.addDefense (.const 1)) .thisCombatChain,
        .grant .self_ (.grantKeyword .bladeBreak) .thisCombatChain ]) } ]
  { card with front := { card.front with keywords := card.front.keywords.filter (· != .bladeBreak) }, status := .full }

/-- Seeker's Hood. -/
def OUT_175 : CardDef := { seeker OUT_175_meta with status := .full }

/-- Seeker's Gilet. -/
def OUT_176 : CardDef := { seeker OUT_176_meta with status := .full }

/-- Seeker's Mitts. -/
def OUT_177 : CardDef := { seeker OUT_177_meta with status := .full }

/-- Seeker's Leggings. -/
def OUT_178 : CardDef := { seeker OUT_178_meta with status := .full }

/-- Threadbare Tunic may be activated only while its controller's hand is empty. -/
def OUT_180 : CardDef :=
  { WTR.draftCard OUT_180_meta [.activated .instant false {} [{ cost := .destroySelf }]
      (some (.zoneEmpty .controller .hand)) false { body := .prim (.gainResource .controller (.const 1)) }]
    with status := .full }

/-- Fisticuffs boosts a targeted attack action. -/
def OUT_181 : CardDef :=
  { WTR.draftCard OUT_181_meta [.activated .attackReaction false { resources := 2 }
      [{ cost := .destroySelf }] none false {
        targets := [{ kind := .attackAction }]
        body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink }]
    with status := .full }

/-- On a hero hit, remove their abilities through the end of their next turn. -/
def humble (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .grant (.hero .defendingHero) .loseAllAbilities .untilEndOfNextTurn }]

/-- Humble, red. -/
def OUT_189_R : CardDef := { humble OUT_189_R_meta with status := .full }

/-- Humble, yellow. -/
def OUT_190_Y : CardDef := { humble OUT_190_Y_meta with status := .full }

/-- Humble, blue. -/
def OUT_191_B : CardDef := { humble OUT_191_B_meta with status := .full }

/-- On a hero hit, check their hand size before making them discard. -/
def cutDown (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .ifThen (.zoneCountGe .defendingHero .hand .any 4)
      (.prim (.discardChoice .defendingHero .any (.const 1))) .nop }]

/-- Cut Down to Size, red. -/
def OUT_201_R : CardDef := { cutDown OUT_201_R_meta with status := .full }

/-- Cut Down to Size, yellow. -/
def OUT_202_Y : CardDef := { cutDown OUT_202_Y_meta with status := .full }

/-- Cut Down to Size, blue. -/
def OUT_203_B : CardDef := { cutDown OUT_203_B_meta with status := .full }

/-- Create Ponder under the attacker's control when this hits a hero. -/
def deliberation (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .prim (.createToken .controller DYN.DYN_244.id 1) }]

/-- Destructive Deliberation, red. -/
def OUT_204_R : CardDef := { deliberation OUT_204_R_meta with status := .full }

/-- Destructive Deliberation, yellow. -/
def OUT_205_Y : CardDef := { deliberation OUT_205_Y_meta with status := .full }

/-- Destructive Deliberation, blue. -/
def OUT_206_B : CardDef := { deliberation OUT_206_B_meta with status := .full }

/-- When this attacks, grant the color-dependent bonus if its controller has no cards in hand. -/
def springLoad (base : CardDef) (power : Nat) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .ifThen (.zoneEmpty .controller .hand)
      (.grant .self_ (.addPower (.const power)) .thisChainLink) .nop }]

/-- Spring Load, red. -/
def OUT_219_R : CardDef := { springLoad OUT_219_R_meta 3 with status := .full }

/-- Spring Load, yellow. -/
def OUT_220_Y : CardDef := { springLoad OUT_220_Y_meta 2 with status := .full }

/-- Spring Load, blue. -/
def OUT_221_B : CardDef := { springLoad OUT_221_B_meta 1 with status := .full }

/-- Give the hero hit by this attack the printed Disease. -/
def diseaseOnHit (card : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard card [.triggered .onHitHero false none none {
    body := .prim (.createToken .defendingHero token 1) }]

/-- Infect, red. -/
def OUT_024_R : CardDef :=
  { diseaseOnHit OUT_024_R_meta OUT_234_meta.id with status := .full }

/-- Infect, yellow. -/
def OUT_025_Y : CardDef :=
  { diseaseOnHit OUT_025_Y_meta OUT_234_meta.id with status := .full }

/-- Infect, blue. -/
def OUT_026_B : CardDef :=
  { diseaseOnHit OUT_026_B_meta OUT_234_meta.id with status := .full }

/-- Sedate, red. -/
def OUT_036_R : CardDef :=
  { diseaseOnHit OUT_036_R_meta OUT_236_meta.id with status := .full }

/-- Sedate, yellow. -/
def OUT_037_Y : CardDef :=
  { diseaseOnHit OUT_037_Y_meta OUT_236_meta.id with status := .full }

/-- Sedate, blue. -/
def OUT_038_B : CardDef :=
  { diseaseOnHit OUT_038_B_meta OUT_236_meta.id with status := .full }

/-- Wither, red. -/
def OUT_039_R : CardDef :=
  { diseaseOnHit OUT_039_R_meta OUT_235_meta.id with status := .full }

/-- Wither, yellow. -/
def OUT_040_Y : CardDef :=
  { diseaseOnHit OUT_040_Y_meta OUT_235_meta.id with status := .full }

/-- Wither, blue. -/
def OUT_041_B : CardDef :=
  { diseaseOnHit OUT_041_B_meta OUT_235_meta.id with status := .full }

/-- Give the attacker a Disease if the Trap defends an attack meeting its condition. -/
def diseaseTrap (base : CardDef) (criterion : DefendCriterion) (disease : CardId) : CardDef :=
  WTR.draftCard base [.triggered (.onDefendAttack criterion) false none none {
    body := .prim (.createToken .attackingHero disease 1) }]

/-- Bloodrot Trap checks whether the attacker has used a reaction on this link. -/
def OUT_171_R : CardDef := { diseaseTrap OUT_171_R_meta .attackerUsedReaction OUT_234_meta.id with status := .full }

/-- Frailty Trap checks whether the attack has Go Again. -/
def OUT_172_R : CardDef := { diseaseTrap OUT_172_R_meta (.attackKeyword .goAgain) OUT_235_meta.id with status := .full }

/-- Inertia Trap checks whether the attack's power is above its base. -/
def OUT_173_R : CardDef := { diseaseTrap OUT_173_R_meta .attackAboveBasePower OUT_236_meta.id with status := .full }

/-- Bloodrot Pox destroys itself and deals damage unless its controller pays three resources. -/
def OUT_234 : CardDef :=
  { WTR.draftCard OUT_234_meta [.triggered .onStartOfEndPhase false none none {
    body := .seqL [.prim (.destroy .self_),
      .unlessPayResources .controller 3 (.prim (.dealDamage .generic .controller (.const 2)))] }]
    with status := .full }

/-- Frailty weakens the afflicted player's weapon and arsenal attacks until it is destroyed. -/
def OUT_235 : CardDef :=
  { WTR.draftCard OUT_235_meta [
    .static_ none .weaponAndArsenalAttacks (.addPower (.const (-1))),
    .triggered .onStartOfEndPhase false none none { body := .prim (.destroy .self_) }]
    with status := .full }

/-- Inertia destroys itself and moves the afflicted player's hand and arsenal to their deck. -/
def OUT_236 : CardDef :=
  { WTR.draftCard OUT_236_meta [.triggered .onStartOfEndPhase false none none {
    body := .seqL [.prim (.destroy .self_), .prim (.putHeldCardsOnDeckBottom .controller true)] }]
    with status := .full }

/-- Strengthen the next arrow and give the hero it hits the indicated Disease. -/
def laceArrow (base : CardDef) (disease : CardId) : CardDef :=
  let scope := ModScope.nextAttack { CardFilter.attackAction with subtypes := [.arrow, .attack] }
  let hit := Effect.prim (.createToken .defendingHero disease 1)
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.addPower (.const 3)) .thisTurn,
    .grant scope (.grantTrigger .onHitHero none hit) .thisTurn ] })

/-- Lace with Bloodrot. -/
def OUT_112_R : CardDef := { laceArrow OUT_112_R_meta OUT_234.id with status := .full }

/-- Lace with Frailty. -/
def OUT_113_R : CardDef := { laceArrow OUT_113_R_meta OUT_235.id with status := .full }

/-- Lace with Inertia. -/
def OUT_114_R : CardDef := { laceArrow OUT_114_R_meta OUT_236.id with status := .full }

/-- The next Assassin or Ranger attack action carries life loss if it hits a hero. -/
def toxicity (base : CardDef) (life : Nat) : CardDef :=
  let filter := { CardFilter.attackAction with anySupertypes := [.class_ .assassin, .class_ .ranger] }
  let hit := Effect.prim (.loseLife .defendingHero (.const life))
  WTR.draftCard base [] (some {
    body := .grant (.nextAttack filter) (.grantTrigger .onHitHero none hit) .thisTurn })

/-- Toxicity, red. -/
def OUT_165_R : CardDef := { toxicity OUT_165_R_meta 5 with status := .full }

/-- Toxicity, yellow. -/
def OUT_166_Y : CardDef := { toxicity OUT_166_Y_meta 4 with status := .full }

/-- Toxicity, blue. -/
def OUT_167_B : CardDef := { toxicity OUT_167_B_meta 3 with status := .full }

/-- Cyclone Roundhouse's Combo ability samples one defender from each link at reaction timing. -/
def OUT_050_Y : CardDef :=
  { WTR.draftCard OUT_050_Y_meta [
      .triggered .onStartOfOwnReactionStep false none (some (.prevChainLinkNamed "Spinning Wheel Kick")) {
        body := .prim (.banishedCardEffect .randomDefenderFromEachLink) }] with status := .full }

/-- The previous Head Jab enables this attack's hero-hit effect. -/
def headJabHit (base : CardDef) (effect : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none (some (.prevChainLinkNamed "Head Jab")) { body := effect }]

/-- A hit improves the next qualifying attack action card played on the same chain. -/
def deadlyDuo (base : CardDef) : CardDef :=
  let filter : CardFilter := { CardFilter.attackAction with maxPower := some 2 }
  WTR.draftCard base [.triggered .onHit false none none {
    body := .grant (.nextAttack filter) (.addPower (.const 2)) .thisCombatChain }]

/-- Recoil, red. -/
def OUT_059_R : CardDef := { headJabHit OUT_059_R_meta (.prim (.putHandOnDeck .defendingHero .top)) with status := .full }

/-- Recoil, yellow. -/
def OUT_060_Y : CardDef := { headJabHit OUT_060_Y_meta (.prim (.putHandOnDeck .defendingHero .top)) with status := .full }

/-- Recoil, blue. -/
def OUT_061_B : CardDef := { headJabHit OUT_061_B_meta (.prim (.putHandOnDeck .defendingHero .top)) with status := .full }

/-- Deadly Duo, red. -/
def OUT_071_R : CardDef := { deadlyDuo OUT_071_R_meta with status := .full }

/-- Deadly Duo, yellow. -/
def OUT_072_Y : CardDef := { deadlyDuo OUT_072_Y_meta with status := .full }

/-- Deadly Duo, blue. -/
def OUT_073_B : CardDef := { deadlyDuo OUT_073_B_meta with status := .full }

/-- One-Two Punch, red. -/
def OUT_080_R : CardDef := { headJabHit OUT_080_R_meta (.prim (.dealDamage .physical .defendingHero (.const 2))) with status := .full }

/-- One-Two Punch, yellow. -/
def OUT_081_Y : CardDef := { headJabHit OUT_081_Y_meta (.prim (.dealDamage .physical .defendingHero (.const 2))) with status := .full }

/-- One-Two Punch, blue. -/
def OUT_082_B : CardDef := { headJabHit OUT_082_B_meta (.prim (.dealDamage .physical .defendingHero (.const 2))) with status := .full }

/-- Falcon Wing, red. -/
def OUT_115_R : CardDef := { DYN.aimedArrow OUT_115_R_meta 1 with status := .full }

/-- Falcon Wing, yellow. -/
def OUT_116_Y : CardDef := { DYN.aimedArrow OUT_116_Y_meta 1 with status := .full }

/-- Falcon Wing, blue. -/
def OUT_117_B : CardDef := { DYN.aimedArrow OUT_117_B_meta 1 with status := .full }

/-- Infecting Shot, red. -/
def OUT_118_R : CardDef := { DYN.aimedArrow OUT_118_R_meta 1 (some OUT_234.id) with status := .full }

/-- Infecting Shot, yellow. -/
def OUT_119_Y : CardDef := { DYN.aimedArrow OUT_119_Y_meta 1 (some OUT_234.id) with status := .full }

/-- Infecting Shot, blue. -/
def OUT_120_B : CardDef := { DYN.aimedArrow OUT_120_B_meta 1 (some OUT_234.id) with status := .full }

/-- Sedation Shot, red. -/
def OUT_124_R : CardDef := { DYN.aimedArrow OUT_124_R_meta 1 (some OUT_236.id) with status := .full }

/-- Sedation Shot, yellow. -/
def OUT_125_Y : CardDef := { DYN.aimedArrow OUT_125_Y_meta 1 (some OUT_236.id) with status := .full }

/-- Sedation Shot, blue. -/
def OUT_126_B : CardDef := { DYN.aimedArrow OUT_126_B_meta 1 (some OUT_236.id) with status := .full }

/-- Skybound Shot, red. -/
def OUT_127_R : CardDef := { DYN.aimedArrow OUT_127_R_meta 1 with status := .full }

/-- Skybound Shot, yellow. -/
def OUT_128_Y : CardDef := { DYN.aimedArrow OUT_128_Y_meta 1 with status := .full }

/-- Skybound Shot, blue. -/
def OUT_129_B : CardDef := { DYN.aimedArrow OUT_129_B_meta 1 with status := .full }

/-- Withering Shot, red. -/
def OUT_136_R : CardDef := { DYN.aimedArrow OUT_136_R_meta 1 (some OUT_235.id) with status := .full }

/-- Withering Shot, yellow. -/
def OUT_137_Y : CardDef := { DYN.aimedArrow OUT_137_Y_meta 1 (some OUT_235.id) with status := .full }

/-- Withering Shot, blue. -/
def OUT_138_B : CardDef := { DYN.aimedArrow OUT_138_B_meta 1 (some OUT_235.id) with status := .full }

/-- This attack's damage cannot be reduced by prevention. -/
def implacableAttack (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ .forbidDamagePrevention]

/-- Murkmire has unpreventable damage and gets a power bonus from aim. -/
def murkmireGrapnel (base : CardDef) : CardDef :=
  let arrow := DYN.aimedArrow base 1
  WTR.draftCard arrow (arrow.front.abilities ++ [.static_ none .self_ .forbidDamagePrevention])

/-- Malign, red. -/
def OUT_030_R : CardDef := { implacableAttack OUT_030_R_meta with status := .full }

/-- Malign, yellow. -/
def OUT_031_Y : CardDef := { implacableAttack OUT_031_Y_meta with status := .full }

/-- Malign, blue. -/
def OUT_032_B : CardDef := { implacableAttack OUT_032_B_meta with status := .full }

/-- Murkmire Grapnel, red. -/
def OUT_121_R : CardDef := { murkmireGrapnel OUT_121_R_meta with status := .full }

/-- Murkmire Grapnel, yellow. -/
def OUT_122_Y : CardDef := { murkmireGrapnel OUT_122_Y_meta with status := .full }

/-- Murkmire Grapnel, blue. -/
def OUT_123_B : CardDef := { murkmireGrapnel OUT_123_B_meta with status := .full }

/-- Add signed power while an action card is defending this exact attack. -/
def powerAgainstActionDefense (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [.static_ (some .defendedByActionCard) .self_ (.addPower (.const power))]

/-- Feisty Locals, red. -/
def OUT_207_R : CardDef :=
  { powerAgainstActionDefense OUT_207_R_meta 2 with status := .full }

/-- Feisty Locals, yellow. -/
def OUT_208_Y : CardDef :=
  { powerAgainstActionDefense OUT_208_Y_meta 2 with status := .full }

/-- Feisty Locals, blue. -/
def OUT_209_B : CardDef :=
  { powerAgainstActionDefense OUT_209_B_meta 2 with status := .full }

/-- Freewheeling Renegades, red. -/
def OUT_210_R : CardDef :=
  { powerAgainstActionDefense OUT_210_R_meta (-2) with status := .full }

/-- Freewheeling Renegades, yellow. -/
def OUT_211_Y : CardDef :=
  { powerAgainstActionDefense OUT_211_Y_meta (-2) with status := .full }

/-- Freewheeling Renegades, blue. -/
def OUT_212_B : CardDef :=
  { powerAgainstActionDefense OUT_212_B_meta (-2) with status := .full }

/-- The next Stealth attack card played on this chain gains one power. -/
def prowl (base : CardDef) : CardDef :=
  let qualifying : CardFilter := { types := [.action], subtypes := [.attack], keywords := [.stealth] }
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .grant (.nextCardPlayed qualifying) (.addPower (.const 1)) .thisCombatChain }]

/-- Prowl, red. -/
def OUT_033_R : CardDef :=
  { prowl OUT_033_R_meta with status := .full }

/-- Prowl, yellow. -/
def OUT_034_Y : CardDef :=
  { prowl OUT_034_Y_meta with status := .full }

/-- Prowl, blue. -/
def OUT_035_B : CardDef :=
  { prowl OUT_035_B_meta with status := .full }

/-- Sneak Attack gets a bonus if its link has a paid attack reaction. -/
def sneakAttack (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .attackReactionUsedOnLink) .self_ (.addPower (.const 4))]

/-- Sneak Attack, red. -/
def OUT_018_R : CardDef := { sneakAttack OUT_018_R_meta with status := .full }

/-- Sneak Attack, yellow. -/
def OUT_019_Y : CardDef := { sneakAttack OUT_019_Y_meta with status := .full }

/-- Sneak Attack, blue. -/
def OUT_020_B : CardDef := { sneakAttack OUT_020_B_meta with status := .full }

/-- Strengthen the declared attack with stealth and give it the specified Disease on a hero hit. -/
def spikeWithDisease (base : CardDef) (disease : CardId) : CardDef :=
  let stealth := { CardFilter.attackAction with keywords := [.stealth] }
  let target := ModScope.obj (.slot 0)
  let reward := Effect.prim (.createToken .defendingHero disease 1)
  WTR.draftCard base [] (some {
    targets := [{ kind := .anyAttack, filter := stealth }]
    body := Effect.seqL [
      .grant target (.addPower (.const 3)) .thisChainLink,
      .grant target (.grantTrigger .onHitHero none reward) .thisChainLink ] })

/-- Spike with Bloodrot. -/
def OUT_021_R : CardDef := { spikeWithDisease OUT_021_R_meta OUT_234.id with status := .full }

/-- Spike with Frailty. -/
def OUT_022_R : CardDef := { spikeWithDisease OUT_022_R_meta OUT_235.id with status := .full }

/-- Spike with Inertia. -/
def OUT_023_R : CardDef := { spikeWithDisease OUT_023_R_meta OUT_236.id with status := .full }

/-- The attacker chooses one of the three Diseases to create for the hero they hit. -/
def chooseDiseaseForDefender : Effect :=
  Effect.chooseOneL ([OUT_235.id, OUT_236.id, OUT_234.id].map fun disease =>
    Effect.prim (.createToken .defendingHero disease 1))

/-- Toxic Tips lets the next attack action give its victim a Disease chosen on resolution. -/
def OUT_158 : CardDef :=
  { WTR.draftCard OUT_158_meta [
    .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .destroySelf }] none true {
      body := .grant (.nextCardPlayed .attackAction)
        (.grantTrigger .onHitHero none chooseDiseaseForDefender) .thisTurn }
    ] with status := .full }

/-- Give the attack its printed triggered ability and prohibit announcing it from hand. -/
def attackOutsideHand (base : CardDef) (trigger : Trigger) (body : Effect) : CardDef :=
  let card := WTR.draftCard base [.triggered trigger false none none { body }]
  { card with front := { card.front with playRequirement := some .outsideHand } }

/-- Death Touch, red. -/
def OUT_162_R : CardDef :=
  { attackOutsideHand OUT_162_R_meta .onHitHero chooseDiseaseForDefender with status := .full }

/-- Death Touch, yellow. -/
def OUT_163_Y : CardDef :=
  { attackOutsideHand OUT_163_Y_meta .onHitHero chooseDiseaseForDefender with status := .full }

/-- Death Touch, blue. -/
def OUT_164_B : CardDef :=
  { attackOutsideHand OUT_164_B_meta .onHitHero chooseDiseaseForDefender with status := .full }

/-- Virulent Touch checks whether a hand card still defends it at resolution. -/
def virulentTouch (base : CardDef) : CardDef :=
  let reward := Effect.prim (.createToken .defendingHero OUT_234.id 1)
  attackOutsideHand base .onChainLinkResolves (.ifThen .sourceDefendedByHandCard reward .nop)

/-- Virulent Touch, red. -/
def OUT_168_R : CardDef := { virulentTouch OUT_168_R_meta with status := .full }

/-- Virulent Touch, yellow. -/
def OUT_169_Y : CardDef := { virulentTouch OUT_169_Y_meta with status := .full }

/-- Virulent Touch, blue. -/
def OUT_170_B : CardDef := { virulentTouch OUT_170_B_meta with status := .full }

/-- Bonds of Ancestry follows a Gustwave, then may banish a Combo card to search for the same name. -/
def bondsOfAncestry (base : CardDef) : CardDef :=
  let combo := some (Condition.prevChainLinkNameContains "Gustwave")
  let search := Effect.prim (.banishedCardEffect (.searchDeckForSameName .thisCombatChain))
  WTR.draftCard base [
    .static_ combo .self_ (.modifyCost (-2)),
    .static_ combo .self_ (.grantKeyword .goAgain),
    .triggered .onAttack false none combo {
      body := .banishChosen .controller .graveyard true .any search .nop WTR.comboFilter } ]

/-- Bonds of Ancestry, red. -/
def OUT_056_R : CardDef := { bondsOfAncestry OUT_056_R_meta with status := .full }

/-- Bonds of Ancestry, yellow. -/
def OUT_057_Y : CardDef := { bondsOfAncestry OUT_057_Y_meta with status := .full }

/-- Bonds of Ancestry, blue. -/
def OUT_058_B : CardDef := { bondsOfAncestry OUT_058_B_meta with status := .full }

/-- Descendent Gustwave gets its Combo power and resource reduction after Surging Strike. -/
def descendentGustwave (base : CardDef) : CardDef :=
  let combo := some (Condition.prevChainLinkNamed "Surging Strike")
  WTR.draftCard base [
    .static_ combo .self_ (.modifyCost (-1)), .static_ combo .self_ (.addPower (.const 2)) ]

/-- Descendent Gustwave, red. -/
def OUT_074_R : CardDef := { descendentGustwave OUT_074_R_meta with status := .full }

/-- Descendent Gustwave, yellow. -/
def OUT_075_Y : CardDef := { descendentGustwave OUT_075_Y_meta with status := .full }

/-- Descendent Gustwave, blue. -/
def OUT_076_B : CardDef := { descendentGustwave OUT_076_B_meta with status := .full }

/-- Spreading Plague counts the live defending cards when the reaction resolves. -/
def OUT_014_Y : CardDef :=
  { WTR.draftCard OUT_014_Y_meta [] (some {
      body := .prim (.createTokenForDefendingCards OUT_234.id) }) with status := .full }

/-- Shake Down gains a hero-hit hand disruption trigger when an attack reaction was used. -/
def OUT_013_R : CardDef :=
  let choose := ([ColorStrip.red, .yellow, .blue]).map fun color =>
    Effect.prim (.revealHandThenMove .defendingHero { color := some color } .banished)
  { WTR.draftCard OUT_013_R_meta [
      .triggered .onHitHero false none (some .attackReactionUsedOnLink) { body := .chooseOneL choose }]
    with status := .full }

/-- Brush Off waits for a damage event at or below the card's threshold. -/
def brushOff (base : CardDef) (maximum : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.preventDamageAtMost .controller maximum) })

/-- Brush Off, red. -/
def OUT_228_R : CardDef := { brushOff OUT_228_R_meta 3 with status := .full }

/-- Brush Off, yellow. -/
def OUT_229_Y : CardDef := { brushOff OUT_229_Y_meta 2 with status := .full }

/-- Brush Off, blue. -/
def OUT_230_B : CardDef := { brushOff OUT_230_B_meta 1 with status := .full }

/-- Peace of Mind creates a Ponder and shields against one physical damage event. -/
def peaceOfMind (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .prim (.preventDamageOnce .controller (.const amount) (some .physical)),
    .prim (.createToken .controller DYN.DYN_244.id 1) ] })

/-- Peace of Mind, red. -/
def OUT_231_R : CardDef := { peaceOfMind OUT_231_R_meta 4 with status := .full }

/-- Peace of Mind, yellow. -/
def OUT_232_Y : CardDef := { peaceOfMind OUT_232_Y_meta 3 with status := .full }

/-- Peace of Mind, blue. -/
def OUT_233_B : CardDef := { peaceOfMind OUT_233_B_meta 2 with status := .full }

/-- Wreck Havoc forbids defense reaction cards and can expose one card before destroying a reaction. -/
def wreckHavoc (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ .forbidDefenseReactionsOnAttack,
    .triggered .onHitHero false none none { body := .seqL [
      .prim (.chooseArsenalToTurnFaceUp .defendingHero true),
      .prim (.destroyOneArsenal .defendingHero (some { types := [.defenseReaction] })) ] }]

/-- Wreck Havoc, red. -/
def OUT_198_R : CardDef := { wreckHavoc OUT_198_R_meta with status := .full }

/-- Wreck Havoc, yellow. -/
def OUT_199_Y : CardDef := { wreckHavoc OUT_199_Y_meta with status := .full }

/-- Wreck Havoc, blue. -/
def OUT_200_B : CardDef := { wreckHavoc OUT_200_B_meta with status := .full }

/-- Reorder the top two cards after Spire Sniping is placed or turned face-up in arsenal. -/
def spireSniping (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onArsenalFaceUp false none none {
    body := .prim (.orderDeckTop .controller 2) }]

/-- Spire Sniping, red. -/
def OUT_130_R : CardDef := { spireSniping OUT_130_R_meta with status := .full }

/-- Spire Sniping, yellow. -/
def OUT_131_Y : CardDef := { spireSniping OUT_131_Y_meta with status := .full }

/-- Spire Sniping, blue. -/
def OUT_132_B : CardDef := { spireSniping OUT_132_B_meta with status := .full }

/-- Widowmaker's bonus counts all defending cards, including equipment. -/
def widowmaker (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ .forbidDefenseReactionsOnAttack,
    .static_ (some (.not_ (.sourceDefendedByAtLeast 2))) .self_ (.addPower (.const 3)) ]

/-- Widowmaker, red. -/
def OUT_133_R : CardDef := { widowmaker OUT_133_R_meta with status := .full }

/-- Widowmaker, yellow. -/
def OUT_134_Y : CardDef := { widowmaker OUT_134_Y_meta with status := .full }

/-- Widowmaker, blue. -/
def OUT_135_B : CardDef := { widowmaker OUT_135_B_meta with status := .full }

/-- The next arrow gains power and weakens defending cards of the chosen color if aimed. -/
def fletchTail (base : CardDef) (color : ColorStrip) (power : Int) : CardDef :=
  let arrow := ModScope.nextAttack { subtypes := [.arrow] }
  let aimed := Condition.not_ (.sourceCounterLt .aim 1)
  WTR.draftCard base [] (some { body := .seqL [
    .grant arrow (.addPower (.const power)) .thisTurn,
    .grant arrow (.conditionalDefenderDefense aimed { color := some color } (-1)) .thisTurn ] })

/-- Fletch a Red Tail. -/
def OUT_109_R : CardDef := { fletchTail OUT_109_R_meta .red 4 with status := .full }

/-- Fletch a Yellow Tail. -/
def OUT_110_Y : CardDef := { fletchTail OUT_110_Y_meta .yellow 3 with status := .full }

/-- Fletch a Blue Tail. -/
def OUT_111_B : CardDef := { fletchTail OUT_111_B_meta .blue 2 with status := .full }

/-- Melting Point prepares a stronger arrow with an aimed hit effect against a one-handed weapon. -/
def OUT_105_R : CardDef :=
  let arrow := ModScope.nextAttack { subtypes := [.arrow] }
  let aimed := Condition.not_ (.sourceCounterLt .aim 1)
  let weapon : CardFilter := { types := [.weapon], subtypes := [.oneHanded], exactBasePower := some 1 }
  let onHit := Effect.destroyPermanentChoice .controller weapon false .nop .nop (some .defendingHero)
  { WTR.draftCard OUT_105_R_meta [] (some { body := .seqL [
    .grant arrow (.addPower (.const 4)) .thisTurn,
    .grant arrow (.grantTrigger .onHitHero (some aimed) onHit) .thisTurn ] }) with status := .full }

/-- Barbed Castaway has separate once-per-turn abilities for loading and turning an arrow. -/
def OUT_093 : CardDef :=
  { WTR.draftCard OUT_093_meta [
    .activated .instant true { resources := 1 } [] none false
      { body := .prim (.putHandArsenal .controller { subtypes := [.arrow] } false) },
    .activated .instant true { resources := 1 } [] none false
      { body := .prim (.arsenalEffect .turnFaceUp) } ] with status := .full }

/-- Crow's Nest can mark each face-up arrow loaded from the deck for one resource. -/
def OUT_097 : CardDef :=
  { WTR.draftCard OUT_097_meta [
    .triggered .onArrowLoadedFromDeck false none none
      { body := .mayPayResources .controller 1 (.prim (.arsenalEffect (.addAim none))) } ]
    with status := .full }

/-- Trench of Sunken Treasure pays with a face-down arsenal card to gain a resource. -/
def OUT_094 : CardDef :=
  { WTR.draftCard OUT_094_meta [
    .activated .instant true {} [{ cost := .putArsenalCardOnDeckBottom true }] none false
      { body := .prim (.gainResource .controller (.const 1)) } ] with status := .full }

/-- Quiver of Abyssal Depths shuffles up to three differently named arrows into the deck. -/
def OUT_095 : CardDef :=
  { WTR.draftCard OUT_095_meta [
    .activated .instant false { resources := 3 } [{ cost := .destroySelf }] none false
      { body := .prim (.shuffleZoneIntoDeck .controller .graveyard { subtypes := [.arrow] } (some 3) false true) } ]
    with status := .full }

/-- Quiver of Rustling Leaves reveals and loads an arrow, destroying itself on a match. -/
def OUT_096 : CardDef :=
  { WTR.draftCard OUT_096_meta [
    .activated .instant false { resources := 3 } [] none false
      { body := .prim (.revealDeckTop .loadArrowAndDestroySource) } ] with status := .full }

/-- Driftwood Quiver destroys itself to send an arsenal card to the bottom of the deck. -/
def OUT_098 : CardDef :=
  { WTR.draftCard OUT_098_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false
      { body := .prim (.arsenalEffect .bottomOneCard) } ] with status := .full }

/-- Wayfinder's Crest lets its controller look at a chosen hero's deck top when it defends. -/
def OUT_099 : CardDef :=
  { WTR.draftCard OUT_099_meta [
    .triggered .onDefend false none none {
      targets := [{ kind := .hero }]
      body := .prim (.lookAtDeckTop (.ownerOfSlot 0)) } ] with status := .full }

/-- Down and Dirty can itself defend from arsenal, including while it is face down there. -/
def OUT_184_R : CardDef :=
  { WTR.draftCard OUT_184_R_meta [.static_ none .self_ .mayDefendSelfFromArsenal] with status := .full }

/-- Premeditate prepares an arsenal attack and a Ponder for the first attack action hit. -/
def OUT_188_R : CardDef :=
  { WTR.draftCard OUT_188_R_meta [] (some { body := .seqL [
    .onAttackHitThisTurn { filter := .attackAction } (.prim (.createToken .controller DYN.DYN_244.id 1)),
    .grant (.nextAttackCardFromArsenal .attackAction) (.addPower (.const 3)) .thisTurn ] })
    with status := .full }

/-- Create each disease independently if the attacker controls a permanent of that name. -/
def infectiousHost (card : CardDef) : CardDef :=
  let transmit (disease : CardDef) :=
    Effect.ifThen (.zoneCountGe .controller .arena { types := [.token], nameIn := [disease.front.name] } 1)
      (.prim (.createToken .defendingHero disease.id 1)) .nop
  WTR.draftCard card [.triggered .onAttackHero false none none
    { body := .seqL ([OUT_235, OUT_236, OUT_234].map transmit) }]

/-- Infectious Host, red. -/
def OUT_192_R : CardDef := { infectiousHost OUT_192_R_meta with status := .full }

/-- Infectious Host, yellow. -/
def OUT_193_Y : CardDef := { infectiousHost OUT_193_Y_meta with status := .full }

/-- Infectious Host, blue. -/
def OUT_194_B : CardDef := { infectiousHost OUT_194_B_meta with status := .full }

/-- Privately inspect the declared hero's deck top and strengthen the next attack action from arsenal. -/
def scoutThePeriphery (card : CardDef) (power : Int) : CardDef :=
  WTR.draftCard card [] (some {
    targets := [{ kind := .hero }]
    body := .seqL [
      .prim (.lookAtDeckTop (.ownerOfSlot 0)),
      .grant (.nextAttackCardFromArsenal .attackAction) (.addPower (.const power)) .thisTurn ] })

/-- Scout the Periphery, red. -/
def OUT_225_R : CardDef := { scoutThePeriphery OUT_225_R_meta 3 with status := .full }

/-- Scout the Periphery, yellow. -/
def OUT_226_Y : CardDef := { scoutThePeriphery OUT_226_Y_meta 2 with status := .full }

/-- Scout the Periphery, blue. -/
def OUT_227_B : CardDef := { scoutThePeriphery OUT_227_B_meta 1 with status := .full }

/-- Amplifying Arrow replaces each positive power increase with one more power. -/
def OUT_100_Y : CardDef :=
  { WTR.draftCard OUT_100_Y_meta [.static_ none .self_ (.addToEachPowerGain 1)]
    with status := .partial }

/-- An aimed Barbed Undertow prohibits the chosen pitch color until the attacker's next turn. -/
def OUT_101_R : CardDef :=
  let aimed := Condition.not_ (.sourceCounterLt .aim 1)
  let deny (color : ColorStrip) :=
    Effect.grant (.player .defendingHero) (.cantPitchColor color) .untilStartOfNextTurn
  { WTR.draftCard OUT_101_R_meta [
    .triggered .onHitHero false none (some aimed) { body := .chooseOneL ([.red, .yellow, .blue].map deny) } ]
    with status := .full }

/-- Dishonor rewards its Combo and removes the hit hero's abilities if the three named cards remain controlled. -/
def OUT_051_B : CardDef :=
  let combo := Condition.prevChainLinkNamed "Bonds of Ancestry"
  let required := Condition.and_ (.controlledNamedCardsGe "Surging Strike" 1)
    (.and_ (.controlledNamedCardsGe "Descendent Gustwave" 1) (.controlledNamedCardsGe "Bonds of Ancestry" 1))
  let body := Effect.ifThen required (.grant (.hero .defendingHero) .loseAllAbilities .permanent) .nop
  { WTR.draftCard OUT_051_B_meta [
      .static_ (some combo) .self_ (.addPower (.const 2)),
      .triggered .onHitHero false none none { body } ] with status := .full }

/-- Nerve Scalpel lowers defense for the first matching group of reaction cards. -/
def OUT_005 : CardDef :=
  { DYN.defenseDebuffDagger OUT_005_meta { anyTypes := [.attackReaction, .defenseReaction] } with status := .full }

/-- Orbitoclast lowers defense for the first group of non-attack action cards. -/
def OUT_007 : CardDef :=
  { DYN.defenseDebuffDagger OUT_007_meta { types := [.action], excludeSubtypes := [.attack] } with status := .full }

/-- Scale Peeler lowers defense for the first group of defending equipment. -/
def OUT_009 : CardDef :=
  { DYN.defenseDebuffDagger OUT_009_meta { types := [.equipment] } with status := .full }

/-- Boulder Trap puts a defense counter on one equipment controlled by a buffed attacker. -/
def OUT_106_Y : CardDef :=
  { WTR.draftCard OUT_106_Y_meta [
    .triggered (.onDefendAttack .attackAboveBasePower) false none none {
      body := .prim (.addCounterToControlledPermanent { types := [.equipment] } .minusOneDefense
        1 false false .attackingHero) } ] with status := .full }

/-- Riptide loads a card after a play from hand and punishes the attacker when a Trap triggers. -/
def riptide (hero : CardDef) : CardDef :=
  WTR.draftCard hero [
    .triggered .onPlayCardFromHand false none none
      { body := .prim (.arsenalEffect .loadHandFaceDown) },
    .triggered .onControlledTrapTriggered false none none
      { body := .prim (.dealDamage .generic .attackingHero (.const 1)) } ]

/-- Riptide, Lurker of the Deep. -/
def OUT_091 : CardDef := { riptide OUT_091_meta with status := .full }

/-- Riptide. -/
def OUT_092 : CardDef := { riptide OUT_092_meta with status := .full }

/-- Collapsing Trap replaces the attacker's hand with one fewer card when the attack has Go Again. -/
def OUT_103_B : CardDef :=
  { WTR.draftCard OUT_103_B_meta [
    .triggered (.onDefendAttack (.attackKeyword .goAgain)) false none none
      { body := .prim (.discardHand .attackingHero (some 1)) } ] with status := .full }

/-- Spike Pit Trap puts the top card into the graveyard and counts cards there with its name. -/
def OUT_104_B : CardDef :=
  { WTR.draftCard OUT_104_B_meta [
    .triggered (.onDefendAttack .attackerUsedReaction) false none none
      { body := .prim (.deckTopToGraveyard .attackingHero 1 true) } ] with status := .full }

/-- Tarpit Trap suppresses the next attack-action hit after defending an attack with Go Again. -/
def OUT_108_Y : CardDef :=
  { WTR.draftCard OUT_108_Y_meta [
    .triggered (.onDefendAttack (.attackKeyword .goAgain)) false none none
      { body := .prim .suppressNextAttackActionHit } ] with status := .full }

/-- Pendulum Trap puts the attacker's top two cards into their graveyard after a reaction. -/
def OUT_107_Y : CardDef :=
  { WTR.draftCard OUT_107_Y_meta [
    .triggered (.onDefendAttack .attackerUsedReaction) false none none
      { body := .prim (.deckTopToGraveyard .attackingHero 2) } ] with status := .full }

/-- Head Leads the Tail strengthens attack action cards with the chosen name. -/
def OUT_052_R : CardDef :=
  { WTR.draftCard OUT_052_R_meta [.triggered .onAttack false none none {
      body := .prim (.modifyCardsByName .strengthenAttacks) }] with status := .full }

/-- Be Like Water may pay a resource after a hit to gain one of its three printed names. -/
def beLikeWater (base : CardDef) : CardDef :=
  let choices := ["Head Jab", "Surging Strike", "Twin Twisters"].map fun name =>
    Effect.grant .self_ (.addNames [name]) .thisCombatChain
  WTR.draftCard base [.triggered .onHit false none none {
    body := .mayPayResources .controller 1 (.chooseOneL choices) }]

/-- Back Heel Kick amplifies each gain when Twin Twisters precedes it. -/
def backHeelKick (base : CardDef) : CardDef :=
  { WTR.draftCard base [
    .static_ (some (.prevChainLinkNamed "Twin Twisters")) .self_ (.addToEachPowerGain 1) ]
    with status := .partial }

/-- Back Heel Kick, red. -/
def OUT_065_R : CardDef := { backHeelKick OUT_065_R_meta with status := .partial }
/-- Back Heel Kick, yellow. -/
def OUT_066_Y : CardDef := { backHeelKick OUT_066_Y_meta with status := .partial }
/-- Back Heel Kick, blue. -/
def OUT_067_B : CardDef := { backHeelKick OUT_067_B_meta with status := .partial }

/-- Be Like Water, red. -/
def OUT_068_R : CardDef := { beLikeWater OUT_068_R_meta with status := .full }

/-- Be Like Water, yellow. -/
def OUT_069_Y : CardDef := { beLikeWater OUT_069_Y_meta with status := .full }

/-- Be Like Water, blue. -/
def OUT_070_B : CardDef := { beLikeWater OUT_070_B_meta with status := .full }

/-- Mask of Many Faces prepares an additional name for the next played attack action. -/
def OUT_049 : CardDef :=
  { WTR.draftCard OUT_049_meta [.activated .instant false { resources := 1 } [{ cost := .destroySelf }]
      none false { body := .prim (.modifyCardsByName .nameNextAttackAction) }] with status := .full }

/-- Spinning Wheel Kick rewards either of its two preceding attack names. -/
def spinningWheelKick (base : CardDef) : CardDef :=
  let combo := some (Condition.or_ (.prevChainLinkNamed "Twin Twisters") (.prevChainLinkNamed "Spinning Wheel Kick"))
  WTR.draftCard base [
    .static_ combo .self_ (.addPower (.const 1)),
    .triggered .onHit false none combo { body := .prim (.moveCard .self_ .deck .bottom true) } ]

/-- Spinning Wheel Kick, red. -/
def OUT_062_R : CardDef := { spinningWheelKick OUT_062_R_meta with status := .full }

/-- Spinning Wheel Kick, yellow. -/
def OUT_063_Y : CardDef := { spinningWheelKick OUT_063_Y_meta with status := .full }

/-- Spinning Wheel Kick, blue. -/
def OUT_064_B : CardDef := { spinningWheelKick OUT_064_B_meta with status := .full }

/-- Looking for a Scrap rewards banishing a card with exactly one power as an additional cost. -/
def lookingForAScrap (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ (some .additionalCostPaid) .self_ (.addPower (.const 1)),
    .static_ (some .additionalCostPaid) .self_ (.grantKeyword .goAgain) ]
    (some { extraCosts := [{
      cost := .banishFromGraveyard { minPower := some 1, maxPower := some 1 } 1, optional := true }] })

/-- Looking for a Scrap, red. -/
def OUT_195_R : CardDef := { lookingForAScrap OUT_195_R_meta with status := .full }

/-- Looking for a Scrap, yellow. -/
def OUT_196_Y : CardDef := { lookingForAScrap OUT_196_Y_meta with status := .full }

/-- Looking for a Scrap, blue. -/
def OUT_197_B : CardDef := { lookingForAScrap OUT_197_B_meta with status := .full }

/-- Redback Shroud can return for two Silver and discount the next attack reaction card. -/
def OUT_011 : CardDef :=
  { WTR.draftCard OUT_011_meta [
    DYN.silverRecovery (.prim .equipSelfFromGraveyard),
    .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
      body := .grant (.nextCardCosts { types := [.attackReaction] } 1) (.modifyCost (-1)) .thisTurn } ]
    with status := .full }

/-- Wander With Purpose can exchange a zero-cost card in hand for a playable Combo card. -/
def OUT_053_Y : CardDef :=
  let zeroCost : CardFilter := { maxCost := some 0 }
  { WTR.draftCard OUT_053_Y_meta [.triggered .onHit false none none {
    body := .ifThen (.zoneCountGe .controller .hand zeroCost 1)
      (.may (.prim (.discardChoice .controller zeroCost (.const 1)))
        (.prim (.searchDeck .controller WTR.comboFilter (some 1) .banished true (some .thisTurn)))) .nop } ]
    with status := .full }

/-- Silken Gi trades one power on the next attack action for a one-resource discount. -/
def OUT_179 : CardDef :=
  { WTR.draftCard OUT_179_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .seqL [
        .grant (.nextCardPlayed .attackAction) (.addPower (.const (-1))) .thisTurn,
        .grant (.nextCardCosts .attackAction 1) (.modifyCost (-1)) .thisTurn ] } ] with status := .full }

/-- Infiltrate allows the attacker to play the exact top card banished from the damaged hero's deck. -/
def OUT_012_R : CardDef :=
  { WTR.draftCard OUT_012_R_meta [.triggered .onHitHero false none none {
    body := .prim (.banishTopWithPlayPermission .any .untilEndOfNextTurn (.top .defendingHero)) } ]
    with status := .full }

/-- Bleed Out discounts its resource cost by actual Dagger damage on the open chain. -/
def bleedOut (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ .discountByDaggerDamage]

/-- Bleed Out, red. -/
def OUT_145_R : CardDef := { bleedOut OUT_145_R_meta with status := .full }
/-- Bleed Out, yellow. -/
def OUT_146_Y : CardDef := { bleedOut OUT_146_Y_meta with status := .full }
/-- Bleed Out, blue. -/
def OUT_147_B : CardDef := { bleedOut OUT_147_B_meta with status := .full }

/-- Fleet Foot Sandals give an attack with at most one base power Go Again. -/
def OUT_182 : CardDef :=
  { WTR.draftCard OUT_182_meta [.activated .attackReaction false {} [{ cost := .destroySelf }] none false {
      targets := [{ kind := .anyAttack, filter := { maxPower := some 1 } }]
      body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink }]
    with status := .full }

/-- Arakni, Solitary Confinement, gives their first Stealth attack each turn Go Again. -/
def OUT_003 : CardDef :=
  { WTR.draftCard OUT_003_meta [.static_ none .self_ (.firstAttackWithKeywordGoAgain .stealth)]
    with status := .full }

/-- The Codices create their tokens after the group arsenal instruction resolves. -/
def codex (card : CardDef) (load : ArsenalEffect) (disease : CardId) : CardDef :=
  WTR.draftCard card [] (some { body := .seqL [
    .prim (.arsenalEffect load),
    .prim (.createToken .controller DYN.DYN_244.id 1),
    .prim (.createTokenForEachHero disease false) ] })

/-- Codex of Bloodrot requires a hand card where there is space. -/
def OUT_159_Y : CardDef :=
  { codex OUT_159_Y_meta .eachHeroLoadsHand OUT_234.id with status := .full }

/-- Codex of Frailty loads an attack from each graveyard, then those heroes discard. -/
def OUT_160_Y : CardDef :=
  { codex OUT_160_Y_meta (.loadForEachHero .attackFromGraveyard) OUT_235.id with status := .full }

/-- Codex of Inertia loads each deck top, then those heroes discard. -/
def OUT_161_Y : CardDef :=
  { codex OUT_161_Y_meta (.loadForEachHero (.deckTop none)) OUT_236.id with status := .full }

/-- Gore Belching reveals through an attack action and loses its power, or loses seven if none is found. -/
def OUT_186_R : CardDef :=
  { WTR.draftCard OUT_186_R_meta [.triggered .onAttack false none none {
      body := .prim (.banishedCardEffect (.revealAttackForPowerLoss 7)) }]
    with status := .full }

/-- Mask of Shifting Perspectives watches every Dagger hit for the rest of the turn. -/
def OUT_140 : CardDef :=
  let watch : DelayedAttackHit := {
    filter := { types := [.weapon], subtypes := [.dagger] }
    controllerOnly := false
    once := false
    includeFlickedDaggers := true }
  { WTR.draftCard OUT_140_meta [.activated .attackReaction false {} [{ cost := .destroySelf }] none false {
      body := .onAttackHitThisTurn watch (.prim (.cycleHandOnDeckBottom 1)) }]
    with status := .full }

/-- Visit the Floating Dojo recovers each available card and lets its controller order the placements. -/
def OUT_055_B : CardDef :=
  let strike : CardFilter := { nameIn := ["Surging Strike"] }
  let combo := WTR.comboFilter
  let hasCard (filter : CardFilter) := Condition.zoneCountGe .controller .graveyard filter 1
  let move (filter : CardFilter) := Effect.chooseOneL ([false, true].map fun bottom =>
    .prim (.putGraveyardCardOnDeck .controller filter bottom false (reveal := true)))
  let both := Effect.chooseOneL [.seqL [move strike, move combo], .seqL [move combo, move strike]]
  { WTR.draftCard OUT_055_B_meta [] (some {
      body := .ifThen (hasCard strike) (.ifThen (hasCard combo) both (move strike))
        (.ifThen (hasCard combo) (move combo) .nop) }) with status := .full }

/-- Give and Take offers one graveyard retrieval for each action card that defends it. -/
def OUT_185_R : CardDef :=
  let action : CardFilter := { types := [.action] }
  { WTR.draftCard OUT_185_R_meta [
      .triggered (.onEachDefendingCard action) false none none {
        body := .prim (.putGraveyardCardOnDeck .controller action
          (maxCostExclusive := some .sourceAttackPower) (reveal := true)) }]
    with status := .full }

/-- Mask of Malicious Manifestations pays its bottom-deck cost before revealing for an attack action. -/
def OUT_157 : CardDef :=
  { WTR.draftCard OUT_157_meta [
      .activated .action false { actionPoints := 1, resources := 1 }
        [{ cost := .putHeldCardOnDeckBottom }, { cost := .destroySelf }] none true {
          body := .prim (.revealDeckTop (.takeFirstMatchThenShuffle .attackAction)) }]
    with status := .full }

/-- Hurl's optional additional resource enables a targeted Dagger hit during the Attack Step. -/
def hurl (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onAttack false none (some .additionalCostPaid) {
      targets := [{ kind := .dagger .controller false }, { kind := .hero }]
      body := .prim (.flickDagger (.slot 0) (.ownerOfSlot 1) false) }]
    (some { extraCosts := [{ cost := .payResources 1, optional := true }] })

/-- Hurl, red. -/
def OUT_148_R : CardDef := { hurl OUT_148_R_meta with status := .full }

/-- Hurl, yellow. -/
def OUT_149_Y : CardDef := { hurl OUT_149_Y_meta with status := .full }

/-- Hurl, blue. -/
def OUT_150_B : CardDef := { hurl OUT_150_B_meta with status := .full }

/-- Burdens of the Past watches names in the chosen hero's public graveyard through this turn. -/
def OUT_187_B : CardDef :=
  let target := PlayerRef.ownerOfSlot 0
  let reactions : CardFilter := { types := [.defenseReaction] }
  { WTR.draftCard OUT_187_B_meta [] (some {
      targets := [{ kind := .hero }]
      body := .ifThen (.heroInGame target) (.seqL [
        .grant (.player target) .cantPlayGraveyardNamedDefenseReaction .thisTurn,
        .ifThen (.zoneCountGe target .graveyard reactions 10) (.prim (.draw .controller (.const 1))) .nop ]) .nop })
    with status := .full }

/-- Amnesia removes every name from the hit hero's cards and tokens until the attacker's next turn. -/
def OUT_183_R : CardDef :=
  { WTR.draftCard OUT_183_R_meta [.triggered .onHitHero false none none {
      body := .grant (.player .defendingHero) .loseOwnedNames .untilStartOfNextTurn }] with status := .full }

/-- Plague Hive gives each opposing hero an independently chosen disease when pitched. -/
def OUT_000_Y : CardDef :=
  { WTR.draftCard OUT_000_Y_meta [.triggered .onPitch false none none {
      body := .prim (.createTokensForHeroes OUT_234.id (.randomForOpponents [OUT_235.id, OUT_236.id])) }]
    with status := .full }

/-- Concealed Blade equips a Dagger from inventory when the chosen attack hits. -/
def OUT_143_B : CardDef :=
  let filter := { CardFilter.attackAction with anySupertypes := [.class_ .assassin, .class_ .ninja] }
  let target := ModScope.obj (.slot 0)
  let equip := Effect.prim (.retrieveWeapon { subtypes := [.dagger] } .inventory)
  { WTR.draftCard OUT_143_B_meta [] (some {
      targets := [{ kind := .anyAttack, filter }]
      body := .seqL [
        .grant target (.addPower (.const 1)) .thisChainLink,
        .grant target (.grantTrigger .onHit none equip) .thisChainLink ] }) with status := .full }

/-- Buzzsaw Trap stops the defended attack from gaining power if it was above base power. -/
def OUT_102_B : CardDef :=
  { WTR.draftCard OUT_102_B_meta [
      .triggered (.onDefendAttack .attackAboveBasePower) false none none {
        body := .grant (.obj .currentAttack) .cantGainPower .thisTurn }] with status := .full }

/-- Card definitions with behavior available in the simulation database. -/
def overrides : List CardDef := [OUT_000_Y, OUT_102_B, OUT_051_B, OUT_143_B, OUT_183_R, OUT_187_B, OUT_186_R, OUT_140, OUT_185_R, OUT_157, OUT_148_R, OUT_149_Y, OUT_150_B,
  OUT_159_Y, OUT_160_Y, OUT_161_Y,
  OUT_003,
  OUT_182,
  OUT_145_R, OUT_146_Y, OUT_147_B,
  OUT_012_R,
  OUT_179,
  OUT_053_Y,
  OUT_011,
  OUT_195_R, OUT_196_Y, OUT_197_B,
  OUT_062_R, OUT_063_Y, OUT_064_B, OUT_065_R, OUT_066_Y, OUT_067_B,
  OUT_049, OUT_068_R, OUT_069_Y, OUT_070_B,
  OUT_052_R, OUT_050_Y,
  OUT_005, OUT_007, OUT_009, OUT_100_Y, OUT_101_R, OUT_106_Y,
  OUT_091, OUT_092, OUT_103_B, OUT_104_B, OUT_107_Y, OUT_108_Y,
  OUT_184_R, OUT_188_R, OUT_192_R, OUT_193_Y, OUT_194_B, OUT_225_R, OUT_226_Y, OUT_227_B,
  OUT_093, OUT_094, OUT_095, OUT_096, OUT_097, OUT_098, OUT_099,
  OUT_105_R, OUT_109_R, OUT_110_Y, OUT_111_B,
  OUT_130_R, OUT_131_Y, OUT_132_B, OUT_133_R, OUT_134_Y, OUT_135_B,
  OUT_198_R, OUT_199_Y, OUT_200_B,
  OUT_228_R, OUT_229_Y, OUT_230_B, OUT_231_R, OUT_232_Y, OUT_233_B,
  OUT_013_R,
  OUT_001, OUT_002, OUT_014_Y, OUT_139,
  OUT_055_B, OUT_056_R, OUT_057_Y, OUT_058_B, OUT_074_R, OUT_075_Y, OUT_076_B,
  OUT_018_R, OUT_019_Y, OUT_020_B, OUT_021_R, OUT_022_R, OUT_023_R, OUT_158,
  OUT_162_R, OUT_163_Y, OUT_164_B, OUT_168_R, OUT_169_Y, OUT_170_B,
  OUT_033_R, OUT_034_Y, OUT_035_B,
  OUT_207_R, OUT_208_Y, OUT_209_B, OUT_210_R, OUT_211_Y, OUT_212_B,
  OUT_030_R, OUT_031_Y, OUT_032_B, OUT_121_R, OUT_122_Y, OUT_123_B,
  OUT_115_R, OUT_116_Y, OUT_117_B,
  OUT_118_R, OUT_119_Y, OUT_120_B,
  OUT_124_R, OUT_125_Y, OUT_126_B,
  OUT_127_R, OUT_128_Y, OUT_129_B,
  OUT_136_R, OUT_137_Y, OUT_138_B,
  OUT_059_R, OUT_060_Y, OUT_061_B, OUT_071_R, OUT_072_Y, OUT_073_B,
  OUT_080_R, OUT_081_Y, OUT_082_B,
  OUT_024_R, OUT_025_Y, OUT_026_B, OUT_036_R, OUT_037_Y, OUT_038_B, OUT_039_R, OUT_040_Y, OUT_041_B,
  OUT_015_R, OUT_016_Y, OUT_017_B, OUT_027_R, OUT_028_Y, OUT_029_B,
  OUT_042_R, OUT_043_Y, OUT_044_B, OUT_054_B, OUT_151_R, OUT_152_Y, OUT_153_B,
  OUT_141, OUT_142_B, OUT_144_B, OUT_154_R, OUT_155_Y, OUT_156_B,
  OUT_112_R, OUT_113_R, OUT_114_R, OUT_165_R, OUT_166_Y, OUT_167_B,
  OUT_171_R, OUT_172_R, OUT_173_R, OUT_174, OUT_175, OUT_176, OUT_177, OUT_178,
  OUT_180, OUT_181, OUT_189_R, OUT_190_Y, OUT_191_B,
  OUT_201_R, OUT_202_Y, OUT_203_B, OUT_204_R, OUT_205_Y, OUT_206_B,
  OUT_219_R, OUT_220_Y, OUT_221_B, OUT_234, OUT_235, OUT_236]

/-- Logical cards first printed in Outsiders and its launch decks. -/
def outCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.OUT

end
