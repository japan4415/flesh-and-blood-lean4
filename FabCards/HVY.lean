module

public import FabCards.HVY.Meta
public import FabCards.TCC
public import FabCards.DYN

@[expose] public section

namespace FabCards.HVY

open Fab FabCards.HVY.Meta

/-- Deathmatch Arena opens hero-only targeting and rewards each lethal damage dealer. -/
def HVY_000 : CardDef :=
  { WTR.draftCard HVY_000_meta [
    .static_ none (.allMatchingCards .any) .attackAnyOpposingHero,
    .triggered .onHeroDealsLethalDamage false none none {
      body := .prim (.createTokenAmount .attackingHero DYN.DYN_243.id .startingHeroCount) } ]
    with status := .full }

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

/-- Kayo reserves a single weapon slot and strengthens owned attack cards outside combat. -/
def kayo (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ (.weaponZoneCapacity 1),
    .static_ none .self_ (.ownedCardPowerOutsideCombat .attackAction 1),
    .triggered (.onDiscard WTR.power6Filter true) true none none {
      body := .prim (.createToken .controller TCC.TCC_105.id 1) } ]

/-- Kayo, Armed and Dangerous. -/
def HVY_001 : CardDef := { kayo HVY_001_meta with status := .full }

/-- Kayo, the young hero. -/
def HVY_002 : CardDef := { kayo HVY_002_meta with status := .full }

/-- Cast Bones reveals up to six cards and randomizes only that part of the deck. -/
def HVY_014_R : CardDef :=
  let matchCount : VarId := ⟨0⟩
  let sixMight : Condition := .controlledPermanentCountGe { types := [.token], nameIn := ["Might"] } 6
  let effect := Effect.bindRevealTopCount .controller 6 WTR.power6Filter matchCount (.seqL [
    .prim (.createTokenAmount .controller TCC.TCC_105.id (.varVal matchCount)),
    .prim (.shuffleZone .controller .deck (some 6)),
    .ifThen sixMight (.prim (.createToken .controller HVY_240.id 1)) .nop ])
  { WTR.draftCard HVY_014_R_meta [] (some { body := effect }) with status := .full }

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

/-- Wager on attack only after the attacking player accepts. -/
def optionalWager (prize : WagerPrize) : Effect :=
  .may (.prim (.wager .currentAttack prize)) .nop

/-- A single play or triggered effect strengthens the next matching attack and gives it a wager. -/
def nextWager (filter : CardFilter) (bonus : Nat) (prize : CardId) : List Effect :=
  let scope := ModScope.nextAttack filter
  [.grant scope (.addPower (.const bonus)) .thisTurn,
    .grant scope (.grantTrigger .onAttackHero none (optionalWager (.tokens [prize]))) .thisTurn]

/-- A wager printed on an attack offers the choice as it attacks a hero. -/
def printedWager (base : CardDef) (prize : WagerPrize) : CardDef :=
  WTR.draftCard base [.triggered .onAttackHero false none none { body := optionalWager prize }]

/-- A start-of-turn aura is used up before strengthening the next Guardian attack. -/
def wagerAura (base : CardDef) (bonus : Nat) (prize : CardId) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfTurn false none none
    { body := .seqL (.prim (.destroy .self_) :: nextWager { supertypes := [.class_ .guardian] } bonus prize) }]

/-- A non-attack action sets up one future wager. -/
def wagerAction (base : CardDef) (filter : CardFilter) (bonus : Nat) (prize : CardId) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL (nextWager filter bonus prize) })

/-- Bet Big offers one wager with three token prizes. -/
def HVY_057_R : CardDef :=
  { printedWager HVY_057_R_meta (.tokens [DYN.DYN_243.id, TCC.TCC_105.id, TCC.TCC_107.id])
    with status := .full }

/-- Big Bop, red. -/
def HVY_083_R : CardDef :=
  { wagerAura HVY_083_R_meta 5 TCC.TCC_107.id with status := .full }

/-- Big Bop, yellow. -/
def HVY_084_Y : CardDef :=
  { wagerAura HVY_084_Y_meta 4 TCC.TCC_107.id with status := .full }

/-- Big Bop, blue. -/
def HVY_085_B : CardDef :=
  { wagerAura HVY_085_B_meta 3 TCC.TCC_107.id with status := .full }

/-- Bigger Than Big, red. -/
def HVY_086_R : CardDef :=
  { wagerAura HVY_086_R_meta 5 TCC.TCC_105.id with status := .full }

/-- Bigger Than Big, yellow. -/
def HVY_087_Y : CardDef :=
  { wagerAura HVY_087_Y_meta 4 TCC.TCC_105.id with status := .full }

/-- Bigger Than Big, blue. -/
def HVY_088_B : CardDef :=
  { wagerAura HVY_088_B_meta 3 TCC.TCC_105.id with status := .full }

/-- Edge Ahead, red. -/
def HVY_124_R : CardDef :=
  { wagerAction HVY_124_R_meta { supertypes := [.class_ .warrior] } 3 HVY_240.id with status := .full }

/-- Edge Ahead, yellow. -/
def HVY_125_Y : CardDef :=
  { wagerAction HVY_125_Y_meta { supertypes := [.class_ .warrior] } 2 HVY_240.id with status := .full }

/-- Edge Ahead, blue. -/
def HVY_126_B : CardDef :=
  { wagerAction HVY_126_B_meta { supertypes := [.class_ .warrior] } 1 HVY_240.id with status := .full }

/-- Hold 'em, red. -/
def HVY_130_R : CardDef :=
  { wagerAction HVY_130_R_meta { supertypes := [.class_ .warrior] } 3 TCC.TCC_107.id with status := .full }

/-- Hold 'em, yellow. -/
def HVY_131_Y : CardDef :=
  { wagerAction HVY_131_Y_meta { supertypes := [.class_ .warrior] } 2 TCC.TCC_107.id with status := .full }

/-- Hold 'em, blue. -/
def HVY_132_B : CardDef :=
  { wagerAction HVY_132_B_meta { supertypes := [.class_ .warrior] } 1 TCC.TCC_107.id with status := .full }

/-- Wage Might, red. -/
def HVY_149_R : CardDef :=
  { printedWager HVY_149_R_meta (.tokens [TCC.TCC_105.id]) with status := .full }

/-- Wage Might, yellow. -/
def HVY_150_Y : CardDef :=
  { printedWager HVY_150_Y_meta (.tokens [TCC.TCC_105.id]) with status := .full }

/-- Wage Might, blue. -/
def HVY_151_B : CardDef :=
  { printedWager HVY_151_B_meta (.tokens [TCC.TCC_105.id]) with status := .full }

/-- Wage Agility, red. -/
def HVY_169_R : CardDef :=
  { printedWager HVY_169_R_meta (.tokens [HVY_240.id]) with status := .full }

/-- Wage Agility, yellow. -/
def HVY_170_Y : CardDef :=
  { printedWager HVY_170_Y_meta (.tokens [HVY_240.id]) with status := .full }

/-- Wage Agility, blue. -/
def HVY_171_B : CardDef :=
  { printedWager HVY_171_B_meta (.tokens [HVY_240.id]) with status := .full }

/-- Wage Vigor, red. -/
def HVY_189_R : CardDef :=
  { printedWager HVY_189_R_meta (.tokens [TCC.TCC_107.id]) with status := .full }

/-- Wage Vigor, yellow. -/
def HVY_190_Y : CardDef :=
  { printedWager HVY_190_Y_meta (.tokens [TCC.TCC_107.id]) with status := .full }

/-- Wage Vigor, blue. -/
def HVY_191_B : CardDef :=
  { printedWager HVY_191_B_meta (.tokens [TCC.TCC_107.id]) with status := .full }

/-- Money Where Ya Mouth Is, red. -/
def HVY_235_R : CardDef :=
  { wagerAction HVY_235_R_meta .any 3 DYN.DYN_243.id with status := .full }

/-- Money Where Ya Mouth Is, yellow. -/
def HVY_236_Y : CardDef :=
  { wagerAction HVY_236_Y_meta .any 2 DYN.DYN_243.id with status := .full }

/-- Money Where Ya Mouth Is, blue. -/
def HVY_237_B : CardDef :=
  { wagerAction HVY_237_B_meta .any 1 DYN.DYN_243.id with status := .full }

/-- Clash with the attacking hero when this card becomes a defender. -/
def defendAndClash (base : CardDef) (award : ClashAward) (trigger : Trigger := .onDefend) : CardDef :=
  WTR.draftCard base [.triggered trigger false none none {
    body := .prim (.clash .attackingHero award) }]

/-- Clash of Might, red. -/
def HVY_137_R : CardDef :=
  { defendAndClash HVY_137_R_meta (.winnerToken TCC.TCC_105.id) with status := .full }

/-- Clash of Might, yellow. -/
def HVY_138_Y : CardDef :=
  { defendAndClash HVY_138_Y_meta (.winnerToken TCC.TCC_105.id) with status := .full }

/-- Clash of Might, blue. -/
def HVY_139_B : CardDef :=
  { defendAndClash HVY_139_B_meta (.winnerToken TCC.TCC_105.id) with status := .full }

/-- Test of Might, red. -/
def HVY_141_R : CardDef :=
  { defendAndClash HVY_141_R_meta (.winnerToken TCC.TCC_105.id) with status := .full }

/-- Clash of Agility, red. -/
def HVY_157_R : CardDef :=
  { defendAndClash HVY_157_R_meta (.winnerToken HVY_240.id) with status := .full }

/-- Clash of Agility, yellow. -/
def HVY_158_Y : CardDef :=
  { defendAndClash HVY_158_Y_meta (.winnerToken HVY_240.id) with status := .full }

/-- Clash of Agility, blue. -/
def HVY_159_B : CardDef :=
  { defendAndClash HVY_159_B_meta (.winnerToken HVY_240.id) with status := .full }

/-- Test of Agility, red. -/
def HVY_162_R : CardDef :=
  { defendAndClash HVY_162_R_meta (.winnerToken HVY_240.id) with status := .full }

/-- Clash of Vigor, red. -/
def HVY_177_R : CardDef :=
  { defendAndClash HVY_177_R_meta (.winnerToken TCC.TCC_107.id) with status := .full }

/-- Clash of Vigor, yellow. -/
def HVY_178_Y : CardDef :=
  { defendAndClash HVY_178_Y_meta (.winnerToken TCC.TCC_107.id) with status := .full }

/-- Clash of Vigor, blue. -/
def HVY_179_B : CardDef :=
  { defendAndClash HVY_179_B_meta (.winnerToken TCC.TCC_107.id) with status := .full }

/-- Test of Vigor, red. -/
def HVY_182_R : CardDef :=
  { defendAndClash HVY_182_R_meta (.winnerToken TCC.TCC_107.id) with status := .full }

/-- Test of Strength, red. -/
def HVY_239_R : CardDef :=
  { defendAndClash HVY_239_R_meta (.winnerToken DYN.DYN_243.id) with status := .full }

/-- Spend a card from hand to create its corresponding aura token. -/
def auraWindup (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.discardFromHand { body := .prim (.createToken .controller token 1) }]

/-- Mighty Windup, red. -/
def HVY_143_R : CardDef :=
  { auraWindup HVY_143_R_meta TCC.TCC_105.id with status := .full }

/-- Mighty Windup, yellow. -/
def HVY_144_Y : CardDef :=
  { auraWindup HVY_144_Y_meta TCC.TCC_105.id with status := .full }

/-- Mighty Windup, blue. -/
def HVY_145_B : CardDef :=
  { auraWindup HVY_145_B_meta TCC.TCC_105.id with status := .full }

/-- Agile Windup, red. -/
def HVY_163_R : CardDef :=
  { auraWindup HVY_163_R_meta HVY_240.id with status := .full }

/-- Agile Windup, yellow. -/
def HVY_164_Y : CardDef :=
  { auraWindup HVY_164_Y_meta HVY_240.id with status := .full }

/-- Agile Windup, blue. -/
def HVY_165_B : CardDef :=
  { auraWindup HVY_165_B_meta HVY_240.id with status := .full }

/-- Vigorous Windup, red. -/
def HVY_186_R : CardDef :=
  { auraWindup HVY_186_R_meta TCC.TCC_107.id with status := .full }

/-- Vigorous Windup, yellow. -/
def HVY_187_Y : CardDef :=
  { auraWindup HVY_187_Y_meta TCC.TCC_107.id with status := .full }

/-- Vigorous Windup, blue. -/
def HVY_188_B : CardDef :=
  { auraWindup HVY_188_B_meta TCC.TCC_107.id with status := .full }

/-- Strengthen the controller's next attack of either printed class and create a token. -/
def leadWith (base : CardDef) (first second : ClassType) (bonus : Nat) (token : CardId) : CardDef :=
  let matching : CardFilter := { anySupertypes := [.class_ first, .class_ second] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack matching) (.addPower (.const bonus)) .thisTurn,
    .prim (.createToken .controller token 1)] })

/-- Lead with Power, red. -/
def HVY_152_R : CardDef :=
  { leadWith HVY_152_R_meta .brute .guardian 3 TCC.TCC_105.id with status := .full }

/-- Lead with Power, yellow. -/
def HVY_153_Y : CardDef :=
  { leadWith HVY_153_Y_meta .brute .guardian 2 TCC.TCC_105.id with status := .full }

/-- Lead with Power, blue. -/
def HVY_154_B : CardDef :=
  { leadWith HVY_154_B_meta .brute .guardian 1 TCC.TCC_105.id with status := .full }

/-- Lead with Speed, red. -/
def HVY_172_R : CardDef :=
  { leadWith HVY_172_R_meta .brute .warrior 3 HVY_240.id with status := .full }

/-- Lead with Speed, yellow. -/
def HVY_173_Y : CardDef :=
  { leadWith HVY_173_Y_meta .brute .warrior 2 HVY_240.id with status := .full }

/-- Lead with Speed, blue. -/
def HVY_174_B : CardDef :=
  { leadWith HVY_174_B_meta .brute .warrior 1 HVY_240.id with status := .full }

/-- Lead with Heart, red. -/
def HVY_192_R : CardDef :=
  { leadWith HVY_192_R_meta .guardian .warrior 3 TCC.TCC_107.id with status := .full }

/-- Lead with Heart, yellow. -/
def HVY_193_Y : CardDef :=
  { leadWith HVY_193_Y_meta .guardian .warrior 2 TCC.TCC_107.id with status := .full }

/-- Lead with Heart, blue. -/
def HVY_194_B : CardDef :=
  { leadWith HVY_194_B_meta .guardian .warrior 1 TCC.TCC_107.id with status := .full }


/-- Ball Breaker gains one power after a qualifying discard. -/
def HVY_006 : CardDef :=
  { WTR.draftCard HVY_006_meta [
      .activated .action true { actionPoints := 1, resources := 2 }
        [] none false { body := .prim .weaponAttack },
      .static_ (some .discardedSixPowerThisTurn) .self_ (.addPower (.const 1)) ] with status := .full }

/-- Rising Power, red. -/
def HVY_146_R : CardDef :=
  { WTR.draftCard HVY_146_R_meta [.static_ (some .drewCardThisTurn) .self_ (.addPower (.const 1))]
    with status := .full }

/-- Rising Power, yellow. -/
def HVY_147_Y : CardDef :=
  { WTR.draftCard HVY_147_Y_meta [.static_ (some .drewCardThisTurn) .self_ (.addPower (.const 1))]
    with status := .full }

/-- Rising Power, blue. -/
def HVY_148_B : CardDef :=
  { WTR.draftCard HVY_148_B_meta [.static_ (some .drewCardThisTurn) .self_ (.addPower (.const 1))]
    with status := .full }

/-- Rising Speed, red. -/
def HVY_166_R : CardDef :=
  { WTR.draftCard HVY_166_R_meta [.static_ (some .drewCardThisTurn) .self_ (.grantKeyword .goAgain)]
    with status := .full }

/-- Rising Speed, yellow. -/
def HVY_167_Y : CardDef :=
  { WTR.draftCard HVY_167_Y_meta [.static_ (some .drewCardThisTurn) .self_ (.grantKeyword .goAgain)]
    with status := .full }

/-- Rising Speed, blue. -/
def HVY_168_B : CardDef :=
  { WTR.draftCard HVY_168_B_meta [.static_ (some .drewCardThisTurn) .self_ (.grantKeyword .goAgain)]
    with status := .full }

/-- Rising Energy, red. -/
def HVY_183_R : CardDef :=
  { WTR.draftCard HVY_183_R_meta [.static_ (some .drewCardThisTurn) .self_ (.modifyCost (-1))]
    with status := .full }

/-- Rising Energy, yellow. -/
def HVY_184_Y : CardDef :=
  { WTR.draftCard HVY_184_Y_meta [.static_ (some .drewCardThisTurn) .self_ (.modifyCost (-1))]
    with status := .full }

/-- Rising Energy, blue. -/
def HVY_185_B : CardDef :=
  { WTR.draftCard HVY_185_B_meta [.static_ (some .drewCardThisTurn) .self_ (.modifyCost (-1))]
    with status := .full }

/-- High Riser gains power after its controller draws a card. -/
def HVY_049 : CardDef :=
  { WTR.draftCard HVY_049_meta [WTR.weaponAttackAbility 3,
      .static_ (some .drewCardThisTurn) .self_ (.addPower (.const 1))] with status := .full }

/-- Face Adversity can only defend an attacker who drew a card on this turn. -/
def HVY_198 : CardDef :=
  { WTR.draftCard HVY_198_meta [.static_ none .self_ .onlyDefendIfAttackerDrew] with status := .full }

/-- Hearty Block can gain life if its controller controls Vigor. -/
def HVY_181_R : CardDef :=
  { WTR.draftCard HVY_181_R_meta [.triggered .onDefend false none none {
    body := .ifThen (.controlledPermanentCountGe { nameIn := ["Vigor"] } 1)
      (.prim (.gainLife .controller (.const 1))) .nop }] with status := .full }

/-- No Fear temporarily banishes chosen six-power cards and prevents damage from one event. -/
def HVY_016_R : CardDef :=
  { WTR.draftCard HVY_016_R_meta [] (some {
      extraCosts := [{ cost := .banishMatchingHand { minPower := some 6 } true }]
      body := .prim (.preventDamageOnce .controller (.banishedForPlayCount .any 2)) }) with status := .full }

/-- Standing Order can bottom an arsenal card to improve both combat stats on attack or defense. -/
def HVY_210_R : CardDef :=
  let effect : EffectDef := { body := .prim (.arsenalEffect (.bottomForCombatStats 2 2)) }
  { WTR.draftCard HVY_210_R_meta [
      .triggered .onAttack false none none effect,
      .triggered .onDefend false none none effect ] with status := .full }

/-- Tenacity rewards the defending cards still present on the chain. -/
def HVY_211_Y : CardDef :=
  { WTR.draftCard HVY_211_Y_meta [.triggered .onAttack false none none {
    body := .grant .self_ (.addPower .defendingCardsOnChain) .thisChainLink }] with status := .full }

/-- Apex Bonebreaker creates Might when a six-power card defends at the same time. -/
def HVY_008 : CardDef :=
  { WTR.defendTogether HVY_008_meta [{ filter := WTR.power6Filter }]
    (.prim (.createToken .controller TCC.TCC_105.id 1)) with status := .full }

/-- Golden Glare awards Gold for two other simultaneous yellow defenders. -/
def HVY_054 : CardDef :=
  { WTR.defendTogether HVY_054_meta [{ filter := { color := some .yellow }, count := 2 }]
    (.prim (.createToken .controller DYN.DYN_243.id 1)) with status := .full }

/-- The equipment's base defense counts living opponents with strictly more life. -/
def higherLifeDefense (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.defineDefense .opposingHigherLife)]

/-- Equipment that can defend only after the attacker has destroyed the named token. -/
def adversityEquipment (base : CardDef) (name : String) : CardDef :=
  let choices : CardFilter := { types := [.token], nameIn := [name] }
  WTR.draftCard base [.static_ none .self_ (.onlyDefendIfAttackerDestroyed choices)]

/-- Confront Adversity requires a destroyed Vigor. -/
def HVY_199 : CardDef := { adversityEquipment HVY_199_meta "Vigor" with status := .full }

/-- Embrace Adversity requires a destroyed Might. -/
def HVY_200 : CardDef := { adversityEquipment HVY_200_meta "Might" with status := .full }

/-- Overcome Adversity requires a destroyed Agility. -/
def HVY_201 : CardDef := { adversityEquipment HVY_201_meta "Agility" with status := .full }

/-- Headliner Helm. -/
def HVY_202 : CardDef := { higherLifeDefense HVY_202_meta with status := .full }

/-- Stadium Centerpiece. -/
def HVY_203 : CardDef := { higherLifeDefense HVY_203_meta with status := .full }

/-- Ticket Puncher. -/
def HVY_204 : CardDef := { higherLifeDefense HVY_204_meta with status := .full }

/-- Grandstand Legplates. -/
def HVY_205 : CardDef := { higherLifeDefense HVY_205_meta with status := .full }

/-- Bloodied Oval. -/
def HVY_206 : CardDef := { higherLifeDefense HVY_206_meta with status := .full }

/-- Pack Call, red. -/
def HVY_020_R : CardDef :=
  { WTR.draftCard HVY_020_R_meta [.triggered .onDefend false none none {
      body := .prim (.revealDeckTopOrBottom .controller { minPower := some 6 }) }] with status := .full }

/-- Pack Call, blue. -/
def HVY_022_B : CardDef :=
  { WTR.draftCard HVY_022_B_meta [.triggered .onDefend false none none {
      body := .prim (.revealDeckTopOrBottom .controller { minPower := some 6 }) }] with status := .full }

/-- Raw Meat gains one defense for each token type its controller has. -/
def HVY_011 : CardDef :=
  { WTR.draftCard HVY_011_meta [
    WTR.tokenDefense (WTR.controlsNamedToken ["Agility"]) 1,
    WTR.tokenDefense (WTR.controlsNamedToken ["Might"]) 1 ] with status := .full }

/-- Stand Ground gains one defense for each token type its controller has. -/
def HVY_056 : CardDef :=
  { WTR.draftCard HVY_056_meta [
    WTR.tokenDefense (WTR.controlsNamedToken ["Might"]) 1,
    WTR.tokenDefense (WTR.controlsNamedToken ["Vigor"]) 1 ] with status := .full }

/-- Beckon Applause gains one defense for each token type its controller has. -/
def HVY_100 : CardDef :=
  { WTR.draftCard HVY_100_meta [
    WTR.tokenDefense (WTR.controlsNamedToken ["Agility"]) 1,
    WTR.tokenDefense (WTR.controlsNamedToken ["Vigor"]) 1 ] with status := .full }

/-- Starting Stake creates Gold if its controller has none when it resolves. -/
def HVY_238_Y : CardDef :=
  let gold : CardFilter := { types := [.token], nameIn := ["Gold"] }
  { WTR.draftCard HVY_238_Y_meta [] (some {
      body := .ifThen (.controlledPermanentCountGe gold 1) .nop
        (.prim (.createToken .controller DYN.DYN_243.id 1)) }) with status := .full }

/-- Aurum Aegis counts as Gold while its printed ability is functional. -/
def HVY_051 : CardDef :=
  { WTR.draftCard HVY_051_meta [.static_ none .self_ .countsAsGold] with status := .full }

/-- Betsy can pay to strengthen the exact attack that wagered. -/
def betsy (base : CardDef) : CardDef :=
  let attack := ModScope.obj .currentAttack
  WTR.draftCard base [.triggered .onControlledAttackWagers false none none {
    body := .mayPayResources .controller 2 (.seqL [
      .grant attack (.addPower (.const 1)) .thisChainLink,
      .grant attack (.grantKeyword .overpower) .thisChainLink ]) }]

/-- Betsy, Skin in the Game. -/
def HVY_045 : CardDef := { betsy HVY_045_meta with status := .full }

/-- Betsy, young. -/
def HVY_046 : CardDef := { betsy HVY_046_meta with status := .full }

/-- Olympia creates Gold for the first wager won by each controlled attack. -/
def olympia (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onControlledAttackFirstWagerWin false none none {
    body := .prim (.createToken .controller DYN.DYN_243.id 1) }]

/-- Olympia, Prized Fighter. -/
def HVY_092 : CardDef := { olympia HVY_092_meta with status := .full }

/-- Olympia, young. -/
def HVY_093 : CardDef := { olympia HVY_093_meta with status := .full }

/-- Stonewall Impasse gains defense when its controller wins the clash it starts. -/
def HVY_052 : CardDef :=
  { defendAndClash HVY_052_meta (.sourceDefenseOnWin 1) with status := .full }

/-- Reward a win by this exact card, without moving the card from the deck. -/
def winClashToken (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.triggered .onWinClashRevealing false none none {
      body := .prim (.createToken .controller token 1) }]

/-- Thunk, red. -/
def HVY_077_R : CardDef := { winClashToken HVY_077_R_meta TCC.TCC_105.id with status := .full }

/-- Thunk, yellow. -/
def HVY_078_Y : CardDef := { winClashToken HVY_078_Y_meta TCC.TCC_105.id with status := .full }

/-- Thunk, blue. -/
def HVY_079_B : CardDef := { winClashToken HVY_079_B_meta TCC.TCC_105.id with status := .full }

/-- Wallop, red. -/
def HVY_080_R : CardDef := { winClashToken HVY_080_R_meta TCC.TCC_107.id with status := .full }

/-- Wallop, yellow. -/
def HVY_081_Y : CardDef := { winClashToken HVY_081_Y_meta TCC.TCC_107.id with status := .full }

/-- Wallop, blue. -/
def HVY_082_B : CardDef := { winClashToken HVY_082_B_meta TCC.TCC_107.id with status := .full }

/-- Attack actions check the player's accumulated Beat Chest history when they attack. -/
def beatChestAttack (base : CardDef) (trigger : Trigger) (body : Effect) : CardDef :=
  WTR.draftCard base [.triggered trigger false none (some .beatenChestThisTurn) { body }]

/-- Strengthen the next Brute attack using the higher value after a successful Beat Chest. -/
def bonebreakerBellow (base : CardDef) (power : Nat) : CardDef :=
  let scope : ModScope := .nextAttack { supertypes := [.class_ .brute] }
  let bonus (amount : Nat) : Effect := .grant scope (.addPower (.const amount)) .thisTurn
  WTR.draftCard base [] (some { body := .ifThen .beatenChestThisTurn (bonus (power + 2)) (bonus power) })

/-- Rawhide Rumble, red. -/
def HVY_023_R : CardDef :=
  { beatChestAttack HVY_023_R_meta .onAttackHero (.prim (.intimidate .defendingHero)) with status := .full }

/-- Rawhide Rumble, yellow. -/
def HVY_024_Y : CardDef :=
  { beatChestAttack HVY_024_Y_meta .onAttackHero (.prim (.intimidate .defendingHero)) with status := .full }

/-- Rawhide Rumble, blue. -/
def HVY_025_B : CardDef :=
  { beatChestAttack HVY_025_B_meta .onAttackHero (.prim (.intimidate .defendingHero)) with status := .full }

/-- Assault and Battery, red. -/
def HVY_026_R : CardDef :=
  { beatChestAttack HVY_026_R_meta .onAttack (.prim (.createToken .controller HVY_240.id 1)) with status := .full }

/-- Assault and Battery, yellow. -/
def HVY_027_Y : CardDef :=
  { beatChestAttack HVY_027_Y_meta .onAttack (.prim (.createToken .controller HVY_240.id 1)) with status := .full }

/-- Assault and Battery, blue. -/
def HVY_028_B : CardDef :=
  { beatChestAttack HVY_028_B_meta .onAttack (.prim (.createToken .controller HVY_240.id 1)) with status := .full }

/-- Pound Town, red. -/
def HVY_035_R : CardDef :=
  { beatChestAttack HVY_035_R_meta .onAttack (.prim (.createToken .controller TCC.TCC_105.id 1)) with status := .full }

/-- Pound Town, yellow. -/
def HVY_036_Y : CardDef :=
  { beatChestAttack HVY_036_Y_meta .onAttack (.prim (.createToken .controller TCC.TCC_105.id 1)) with status := .full }

/-- Pound Town, blue. -/
def HVY_037_B : CardDef :=
  { beatChestAttack HVY_037_B_meta .onAttack (.prim (.createToken .controller TCC.TCC_105.id 1)) with status := .full }

/-- Bonebreaker Bellow, red. -/
def HVY_041_R : CardDef :=
  { bonebreakerBellow HVY_041_R_meta 3 with status := .full }

/-- Bonebreaker Bellow, yellow. -/
def HVY_042_Y : CardDef :=
  { bonebreakerBellow HVY_042_Y_meta 2 with status := .full }

/-- Bonebreaker Bellow, blue. -/
def HVY_043_B : CardDef :=
  { bonebreakerBellow HVY_043_B_meta 1 with status := .full }

/-- Cintari Sellsword attacks after its controller has attacked with a weapon this turn (CR 8.6.29). -/
def HVY_134 : CardDef :=
  { WTR.draftCard HVY_134_meta [
      .activated .action true { actionPoints := 1, resources := 1 } []
        (some .attackedWithWeaponThisTurn) true { body := .prim .allyAttack } ] with status := .full }

/-- The next Warrior attack receives power and gains Go Again only with an attack-action defender. -/
def engagedSwiftblade (base : CardDef) (power : Nat) : CardDef :=
  let attack : ModScope := .nextAttack { supertypes := [.class_ .warrior] }
  let again := ContinuousMod.conditionalKeyword (.defendedByMatching .attackAction) .goAgain
  WTR.draftCard base [] (some { body := .seqL [
    .grant attack (.addPower (.const power)) .thisTurn, .grant attack again .thisTurn ] })

/-- Runner Runner rewards an attack that already has Go Again at declaration. -/
def HVY_156_R : CardDef :=
  { WTR.draftCard HVY_156_R_meta [.triggered (.onAttackWithKeyword .goAgain) false none none {
      body := .prim (.createToken .controller HVY_240.id 1) }] with status := .full }

/-- Engaged Swiftblade, red. -/
def HVY_127_R : CardDef := { engagedSwiftblade HVY_127_R_meta 3 with status := .full }

/-- Engaged Swiftblade, yellow. -/
def HVY_128_Y : CardDef := { engagedSwiftblade HVY_128_Y_meta 2 with status := .full }

/-- Engaged Swiftblade, blue. -/
def HVY_129_B : CardDef := { engagedSwiftblade HVY_129_B_meta 1 with status := .full }

/-- Show No Mercy intimidates the defending hero and gains power while their hand is empty. -/
def HVY_013_R : CardDef := { WTR.draftCard HVY_013_R_meta [
    .triggered .onAttackHero false none none { body := .prim (.intimidate .defendingHero) },
    .static_ (some (.zoneEmpty .defendingHero .hand)) .self_ (.addPower (.const 3)) ]
  with status := .full }

/-- Beast Mode, yellow. -/
def HVY_018_Y : CardDef :=
  { WTR.draftCard HVY_018_Y_meta
      [.static_ (some (.intimidatedOpponentThisTurn)) .self_ (.addPower (.const 2))] with status := .full }

/-- Beast Mode, blue. -/
def HVY_019_B : CardDef :=
  { WTR.draftCard HVY_019_B_meta
      [.static_ (some (.intimidatedOpponentThisTurn)) .self_ (.addPower (.const 2))] with status := .full }

/-- Knucklehead sets the hero's base intellect to the settled roll result for this turn. -/
def HVY_009 : CardDef :=
  { WTR.draftCard HVY_009_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none false {
      body := .rollDie6 ⟨0⟩ .nil (.grant (.hero .controller) (.setBaseIntellect (.varVal ⟨0⟩)) .thisTurn) } ]
    with status := .full }

/-- Reckless Charge gains action points and checks all settled rolls this turn for a six. -/
def HVY_015_B : CardDef :=
  { WTR.draftCard HVY_015_B_meta [] (some {
    body := .rollDie6 ⟨0⟩ .nil (.seqL [
      .prim (.gainAP .controller (.halfRoundDown ⟨0⟩)),
      .ifThen (.rolledDieResult 6 6) (.prim (.draw .controller (.const 1))) .nop ]) })
    with status := .full }

/-- Over the Top has Overpower while its attack power exceeds its current base power. -/
def overTheTop (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.grantKeywordAboveBasePower .overpower)]

/-- Over the Top, red. -/
def HVY_065_R : CardDef := { overTheTop HVY_065_R_meta with status := .full }

/-- Over the Top, yellow. -/
def HVY_066_Y : CardDef := { overTheTop HVY_066_Y_meta with status := .full }

/-- Over the Top, blue. -/
def HVY_067_B : CardDef := { overTheTop HVY_067_B_meta with status := .full }

/-- These hero hits check the attack's power when the resulting ability resolves. -/
def heroHitAboveBaseAtResolution (base : CardDef) (body : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onHitHeroCheckPower false none none { body }]

/-- Command Respect chooses an arsenal card to destroy after its power condition is met. -/
def commandRespect (base : CardDef) : CardDef :=
  heroHitAboveBaseAtResolution base (.prim (.destroyOneArsenal .defendingHero))

/-- Command Respect, red. -/
def HVY_071_R : CardDef := { commandRespect HVY_071_R_meta with status := .full }

/-- Command Respect, yellow. -/
def HVY_072_Y : CardDef := { commandRespect HVY_072_Y_meta with status := .full }

/-- Command Respect, blue. -/
def HVY_073_B : CardDef := { commandRespect HVY_073_B_meta with status := .full }

/-- Concuss makes the hero choose a discard after its power condition is met. -/
def concuss (base : CardDef) : CardDef :=
  heroHitAboveBaseAtResolution base (.prim (.discardChoice .defendingHero .any (.const 1)))

/-- Concuss, red. -/
def HVY_074_R : CardDef := { concuss HVY_074_R_meta with status := .full }

/-- Concuss, yellow. -/
def HVY_075_Y : CardDef := { concuss HVY_075_Y_meta with status := .full }

/-- Concuss, blue. -/
def HVY_076_B : CardDef := { concuss HVY_076_B_meta with status := .full }

/-- Monstrous Veil draws before discarding a random card from the resulting hand. -/
def HVY_010 : CardDef :=
  { WTR.draftCard HVY_010_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
        body := .seqL [.prim (.draw .controller (.const 1)), .prim (.discardRandom .controller (.const 1))] }]
    with status := .full }

/-- Battered Not Broken produces Might if its prevention works. -/
def HVY_140_R : CardDef :=
  { WTR.preventionRewardCard HVY_140_R_meta 2 TCC.TCC_105.id with status := .full }

/-- Take it on the Chin produces Agility if its prevention works. -/
def HVY_160_R : CardDef :=
  { WTR.preventionRewardCard HVY_160_R_meta 2 HVY_240.id with status := .full }

/-- Slap-Happy produces Vigor if its prevention works. -/
def HVY_180_R : CardDef :=
  { WTR.preventionRewardCard HVY_180_R_meta 2 TCC.TCC_107.id with status := .full }

/-- Sheltered Cove is destroyed to prevent up to two damage from the next event. -/
def HVY_197 : CardDef :=
  { WTR.draftCard HVY_197_meta [
      .activated .instant false { resources := 3 } [{ cost := .destroySelf }] none false {
        body := .prim (.preventDamageOnce .controller (.const 2)) }] with status := .full }

/-- Add power to the declared attack on its current link. -/
def reactionPower (amount : Int) : Effect :=
  .grant (.obj (.slot 0)) (.addPower (.const amount)) .thisChainLink

/-- Modify a Warrior attack and apply an additional reward if an attack action card is defending it. -/
def engagement (base : CardDef) (power : Int) (reward : Effect) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .anyAttack, filter := { supertypes := [.class_ .warrior] } }]
    body := .seqL [reactionPower power, .ifThen (.targetAttackDefendedBy .attackAction) reward .nop] })

/-- After drawing, bottom a single card from either of the controller's held zones. -/
def cutTheDeck (base : CardDef) (power : Int) : CardDef :=
  engagement base power (.seqL [
    .prim (.draw .controller (.const 1)),
    .prim (.putHeldCardsOnDeckBottom .controller true (some 1)) ])

/-- The restriction is checked before announcing this reaction and does not govern resolution. -/
def situationalAttackReaction (base : CardDef) (power : Int) (requirement : PlayRequirement) : CardDef :=
  let targeted := WTR.draftCard base [] (some {
    targets := [{ kind := .anyAttack }], body := reactionPower power })
  { targeted with front := { targeted.front with playRequirement := some requirement } }

/-- Grant the printed token to the reaction's controller. -/
def engagementToken (base : CardDef) (power : Int) (token : CardId) : CardDef :=
  engagement base power (.prim (.createToken .controller token 1))

/-- Cut the Deck, red. -/
def HVY_106_R : CardDef := { cutTheDeck HVY_106_R_meta 3 with status := .full }

/-- Cut the Deck, yellow. -/
def HVY_107_Y : CardDef := { cutTheDeck HVY_107_Y_meta 2 with status := .full }

/-- Cut the Deck, blue. -/
def HVY_108_B : CardDef := { cutTheDeck HVY_108_B_meta 1 with status := .full }

/-- Fatal Engagement, red. -/
def HVY_109_R : CardDef := { situationalAttackReaction HVY_109_R_meta 5 (.activeLinkDefender .attackAction) with status := .full }

/-- Fatal Engagement, yellow. -/
def HVY_110_Y : CardDef := { situationalAttackReaction HVY_110_Y_meta 4 (.activeLinkDefender .attackAction) with status := .full }

/-- Fatal Engagement, blue. -/
def HVY_111_B : CardDef := { situationalAttackReaction HVY_111_B_meta 3 (.activeLinkDefender .attackAction) with status := .full }

/-- Take the Upper Hand, red. -/
def HVY_112_R : CardDef := { situationalAttackReaction HVY_112_R_meta 3 .wageredOnActiveLink with status := .full }

/-- Take the Upper Hand, yellow. -/
def HVY_113_Y : CardDef := { situationalAttackReaction HVY_113_Y_meta 2 .wageredOnActiveLink with status := .full }

/-- Take the Upper Hand, blue. -/
def HVY_114_B : CardDef := { situationalAttackReaction HVY_114_B_meta 1 .wageredOnActiveLink with status := .full }

/-- Agile Engagement, red. -/
def HVY_115_R : CardDef := { engagementToken HVY_115_R_meta 3 HVY_240.id with status := .full }

/-- Agile Engagement, yellow. -/
def HVY_116_Y : CardDef := { engagementToken HVY_116_Y_meta 2 HVY_240.id with status := .full }

/-- Agile Engagement, blue. -/
def HVY_117_B : CardDef := { engagementToken HVY_117_B_meta 1 HVY_240.id with status := .full }

/-- Vigorous Engagement, red. -/
def HVY_118_R : CardDef := { engagementToken HVY_118_R_meta 3 TCC.TCC_107.id with status := .full }

/-- Vigorous Engagement, yellow. -/
def HVY_119_Y : CardDef := { engagementToken HVY_119_Y_meta 2 TCC.TCC_107.id with status := .full }

/-- Vigorous Engagement, blue. -/
def HVY_120_B : CardDef := { engagementToken HVY_120_B_meta 1 TCC.TCC_107.id with status := .full }

/-- Double Down makes the next attack to wager stronger and increases token prizes this turn. -/
def HVY_176_R : CardDef :=
  { WTR.draftCard HVY_176_R_meta [] (some {
      permanentsInsteadOfResources := [(.gold, 1)]
      body := .seqL [
        .grant (.player .controller) (.nextWagerPower 3 true (some .overpower)) .thisTurn,
        .grant (.player .controller) (.wagerTokenBonus 1) .thisTurn ] })
    with status := .full }

/-- Wage Gold, red. -/
def HVY_216_R : CardDef := { printedWager HVY_216_R_meta (.tokens [DYN.DYN_243.id]) with status := .full }

/-- Wage Gold, yellow. -/
def HVY_217_Y : CardDef := { printedWager HVY_217_Y_meta (.tokens [DYN.DYN_243.id]) with status := .full }

/-- Wage Gold, blue. -/
def HVY_218_B : CardDef := { printedWager HVY_218_B_meta (.tokens [DYN.DYN_243.id]) with status := .full }

/-- Good Time Chapeau spends Gold to give the next attack a mandatory two-token wager. -/
def HVY_055 : CardDef :=
  let wager := Effect.prim (.wager .currentAttack (.tokens [TCC.TCC_105.id, TCC.TCC_107.id]))
  { WTR.draftCard HVY_055_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .destroyPermanent .gold 1 }] none true {
      body := .grant (.nextAttack .any) (.grantTrigger .onAttackHero none wager) .thisTurn }
    ] with status := .full }

/-- Mini Meataxe attacks for two resources and draws before discarding at random. -/
def HVY_007 : CardDef :=
  { WTR.draftCard HVY_007_meta [
    WTR.weaponAttackAbility 2,
    .triggered .onAttack false none none { body := .seqL [
      .prim (.draw .controller (.const 1)), .prim (.discardRandom .controller (.const 1)) ] } ] with status := .full }

/-- Parry Blade acts as either a sword or equipment, with more defense against weapons. -/
def HVY_096 : CardDef :=
  { WTR.draftCard HVY_096_meta [
    WTR.weaponAttackAbility 1,
    .static_ (some .defendingWeaponAttack) .self_ (.addDefense (.const 2)) ] with status := .full }

/-- Prized Galea sacrifices itself to wager a Gold on a controlled weapon attack. -/
def HVY_098 : CardDef :=
  { WTR.draftCard HVY_098_meta [
      .activated .attackReaction false { resources := 1 } [{ cost := .destroySelf }] none false {
        targets := [{ kind := .weaponAttack }]
        body := .prim (.wager (.slot 0) (.tokens [DYN.DYN_243.id])) } ] with status := .full }

/-- Stacked in Your Favor improves attack cards used for defense and cycles a card in upkeep. -/
def stackedInYourFavor (base : CardDef) (bonus : Int) : CardDef :=
  WTR.draftCard base [
    .static_ none (.allMatching .controller .attackAction) (.addDefenseWhileDefending bonus),
    .triggered .onStartOfTurn false none none { body := .seqL [
      .prim (.destroy .self_),
      .prim (.draw .controller (.const 1)),
      .prim (.putHandOnDeck .controller .top) ] } ]

/-- Stacked in Your Favor, red. -/
def HVY_068_R : CardDef := { stackedInYourFavor HVY_068_R_meta 3 with status := .full }

/-- Stacked in Your Favor, yellow. -/
def HVY_069_Y : CardDef := { stackedInYourFavor HVY_069_Y_meta 2 with status := .full }

/-- Stacked in Your Favor, blue. -/
def HVY_070_B : CardDef := { stackedInYourFavor HVY_070_B_meta 1 with status := .full }

/-- Ancestral Harmony strengthens live Combo attacks and banishes a potentially playable Combo card. -/
def HVY_247_B : CardDef :=
  { WTR.draftCard HVY_247_B_meta [] (some { body := .seqL [
    .grant (.liveAttacks WTR.comboFilter true) (.addPower (.const 1)) .thisTurn,
    .prim (.banishTopWithPlayPermission WTR.comboFilter .thisTurn) ] }) with status := .full }

/-- Miller's Grindstone clashes when it hits a hero. -/
def HVY_050 : CardDef :=
  { WTR.draftCard HVY_050_meta [
      WTR.weaponAttackAbility 3,
      .triggered .onHitHero false none none { body := .prim (.clash .defendingHero .grindstone) } ]
    with status := .full }

/-- Run into Trouble deals damage if its defender controls an Agility when the trigger resolves. -/
def HVY_161_R : CardDef :=
  { WTR.draftCard HVY_161_R_meta [.triggered .onDefend false none none {
    body := .ifThen (WTR.controlsNamedToken ["Agility"])
      (.prim (.dealDamage .physical .attackingHero (.const 1))) .nop }] with status := .full }

/-- Grains of Bloodspill may pay a resource for Vigor after a controlled weapon attack hits. -/
def HVY_097 : CardDef :=
  { WTR.draftCard HVY_097_meta [.triggered .onWeaponAttackHit false none none {
      body := .mayPayResources .controller 1 (.prim (.createToken .controller TCC.TCC_107.id 1)) }]
    with status := .full }

/-- On defend, Wall of Meat and Muscle can put an attack on top of the defender's deck while they control a Might. -/
def HVY_142_R : CardDef :=
  { WTR.draftCard HVY_142_R_meta [.triggered .onDefend false none none {
      body := .ifThen (WTR.controlsNamedToken ["Might"])
        (.prim (.putGraveyardCardOnDeck .controller .attackAction)) .nop }]
    with status := .full }

/-- Balance of Justice may be destroyed to draw once an opponent has drawn at least two cards. -/
def HVY_195 : CardDef :=
  { WTR.draftCard HVY_195_meta [.activated .instant false {} [{ cost := .destroySelf }]
      (some (.opponentDrewCards 2)) false { body := .prim (.draw .controller (.const 1)) }]
    with status := .full }

/-- Primed to Fight remembers Vigor for its cost and Might for its power. -/
def HVY_058_R : CardDef :=
  { WTR.draftCard HVY_058_R_meta [
      .static_ (some (.controlledTokenThisTurn TCC.TCC_107.id)) .self_ (.modifyCost (-1)),
      .static_ (some (.controlledTokenThisTurn TCC.TCC_105.id)) .self_ (.addPower (.const 1)) ]
    with status := .full }

/-- Commanding Performance strengthens the next Warrior attack and threatens opposing arsenals. -/
def HVY_104_R : CardDef :=
  let warrior : CardFilter := { supertypes := [.class_ .warrior] }
  let destroy := Effect.prim (.destroyOneArsenal .defendingHero)
  { WTR.draftCard HVY_104_R_meta [] (some { body := .seqL [
      .grant (.nextAttack warrior) (.addPower (.const 3)) .thisTurn,
      .grant (.allAttacks warrior) (.grantTrigger (.onDefendedBy .attackAction) none destroy) .thisTurn ] })
    with status := .full }

/-- Down But Not Out checks the defender's life, equipment and tokens when its ability resolves. -/
def downButNotOut (base : CardDef) : CardDef :=
  let behind := Condition.and_ (.compareLifeToDefendingHero .lt)
    (.and_ (.compareEquipmentToDefendingHero .lt) (.compareTokensToDefendingHero .lt))
  let tokens := Effect.seqL ([HVY_240.id, TCC.TCC_105.id, TCC.TCC_107.id].map fun token =>
    .prim (.createToken .controller token 1))
  let bonus := Effect.seqL [
    .grant .self_ (.addPower (.const 3)) .thisChainLink,
    .grant .self_ (.grantKeyword .overpower) .thisChainLink,
    .grant .self_ (.grantTrigger .onHit none tokens) .thisChainLink ]
  WTR.draftCard base [.triggered .onAttackHero false none none { body := .ifThen behind bonus .nop }]

/-- Down But Not Out, red. -/
def HVY_213_R : CardDef := { downButNotOut HVY_213_R_meta with status := .full }

/-- Down But Not Out, yellow. -/
def HVY_214_Y : CardDef := { downButNotOut HVY_214_Y_meta with status := .full }

/-- Down But Not Out, blue. -/
def HVY_215_B : CardDef := { downButNotOut HVY_215_B_meta with status := .full }

/-- Seduce Secrets privately shows the chosen hand and deck top, then rewards an arsenal play. -/
def HVY_212_Y : CardDef :=
  { WTR.draftCard HVY_212_Y_meta [] (some {
      targets := [{ kind := .hero }]
      body := .seqL [
        .prim (.lookAtHand (.ownerOfSlot 0)), .prim (.lookAtDeckTop (.ownerOfSlot 0)),
        .ifThen .playedFromArsenal (.prim (.draw .controller (.const 1))) .nop ] })
    with status := .full }

/-- Boast has two additional defense per clash its controller has won this turn. -/
def HVY_060_B : CardDef :=
  { WTR.draftCard HVY_060_B_meta [
    .static_ (some .sourceDefending) .self_ (.addDefense (.clashWinsThisTurn 2)) ] with status := .full }

/-- Aether Arc rewards the caster once for each opposing hero actually dealt damage. -/
def HVY_252_B : CardDef :=
  { WTR.draftCard HVY_252_B_meta [] (some {
      body := .bindNumber ⟨0⟩ .sourceArcaneHeroHits (.seqL [
        .prim (.dealArcaneDamageToOpponents 1),
        .prim (.createTokenAmount .controller DYN.DYN_244.id (.sourceArcaneHeroHits (some ⟨0⟩))) ]) })
    with status := .full }

/-- Dissolve Reality clears each hero's arsenal and gives each hero a Ponder. -/
def HVY_253_Y : CardDef :=
  { WTR.draftCard HVY_253_Y_meta [] (some {
      body := .prim (.arsenalEffect (.bottomEachArsenal (some DYN.DYN_244.id))) }) with status := .full }

/-- Hot Streak grants Go Again to attacks from this sword when an attack action card defends it. -/
def HVY_095 : CardDef :=
  { WTR.draftCard HVY_095_meta [
      WTR.weaponAttackAbility 1,
      .triggered (.onDefendedBy .attackAction) false none none {
        body := .grant .sourceWeaponAttacks (.grantKeyword .goAgain) .thisTurn } ]
    with status := .full }

/-- Raise an Army declares X Gold to destroy and creates one Cintari Sellsword for each. -/
def HVY_105_Y : CardDef :=
  let gold : CardFilter := { nameIn := ["Gold"] }
  { WTR.draftCard HVY_105_Y_meta [] (some {
      extraCosts := [{ cost := .destroyVariablePermanents gold }]
      body := .prim (.createTokenAmount .controller HVY_134.id .xValue) })
    with status := .full }

/-- Reel In looks at X plus one cards, reveals up to four chosen Traps, then shuffles and Reloads. -/
def HVY_250_B : CardDef :=
  { WTR.draftCard HVY_250_B_meta [] (some {
      body := .seqL [
        .prim (.searchDeck .controller { subtypes := [.trap] } (some 4) .hand true none
          (topCount := some (.xValuePlus 1))),
        .prim (.reload .controller) ] })
    with status := .full }

/-- Sonata Galaxia discounts XX by the controlled Runechants and places a qualifying Aura. -/
def HVY_251_R : CardDef :=
  { WTR.draftCard HVY_251_R_meta [
      .static_ none .self_ (.modifyPlayCostPerRunechant (-1)),
      .static_ (some (.xValueAtLeast 2)) .self_ (.grantKeyword .goAgain) ] (some {
        body := .prim (.searchDeck .controller { supertypes := [.class_ .runeblade], subtypes := [.aura] }
          (some 1) .arena true none (maxCost := some .xValue)) })
    with status := .full }

/-- The Golden Son gains power and Overpower for paid Gold, and rewards a clash win. -/
def HVY_059_Y : CardDef :=
  let gold : CardFilter := CardFilter.gold
  { WTR.draftCard HVY_059_Y_meta [
    .static_ (some .additionalCostPaid) .self_ (.addPower (.const 3)),
    .static_ (some .additionalCostPaid) .self_ (.grantKeyword .overpower),
    .triggered .onWinClashRevealing false none none { body := .prim (.createToken .controller DYN.DYN_243.id 1) } ]
    (some { extraCosts := [{ cost := .destroyPermanent gold 1, optional := true }] })
    with status := .full }

/-- Pay Up has Overpower against a Gold holder and takes a Gold token or deals damage on hit. -/
def HVY_208_R : CardDef :=
  { WTR.draftCard HVY_208_R_meta [
    .static_ (some (.defendingHeroControlsPermanent CardFilter.gold)) .self_ (.grantKeyword .overpower),
    .triggered .onHitHero false none none {
      body := .prim (.permanentControl (.stealGold .defendingHero (damageIfUnchanged := 1))) } ]
    with status := .full }

/-- Send Packing banishes an arsenal card face up and returns it when the attack misses. -/
def HVY_012_Y : CardDef :=
  { WTR.draftCard HVY_012_Y_meta [.triggered .onAttackHero false none none {
      body := .prim (.arsenalEffect (.banishUntilLinkMisses .defendingHero)) }]
    with status := .full }

/-- Graven Call can be equipped from its graveyard for two Silver and attacks with Go Again. -/
def HVY_245 : CardDef :=
  let silver : CardFilter := { nameIn := ["Silver"] }
  { WTR.draftCard HVY_245_meta [
    .activated .action true { actionPoints := 1, resources := 2 } [] none true {
      body := .prim .weaponAttack },
    .activated .instant false {} [{ cost := .destroyPermanent silver 2 }] (some .sourceInGraveyard) false {
      body := .prim (.equipmentOperation (.restoreGraveyardWeapon .plusOnePower)) } ]
    with status := .full }

/-- Evo Magneto can destroy a sub-card to take the low-cost item it targeted on defense. -/
def HVY_248_B : CardDef :=
  { WTR.draftCard HVY_248_B_meta [
    .triggered .onDefend false none none {
      targets := [{ kind := .permanent .attackingHero, filter := .lowCostItem }]
      body := .prim (.equipmentOperation (.destroyEvoMaterial (.gainLowCostItem .attackingHero (.slot 0)))) } ]
    (some { body := .prim (.equipEvo .arms) }) with status := .full }

/-- An aimed Judge, Jury, Executioner leaves the hero it hit with at most one card in hand. -/
def HVY_249_R : CardDef :=
  { WTR.draftCard HVY_249_R_meta [
      .triggered .onHitHero false none (some (.not_ (.sourceCounterLt .aim 1))) {
        body := .prim (.discardChoice .defendingHero .any (.zoneCountPlus .defendingHero .hand .any (-1))) } ]
    with status := .full }

/-- Coercive Tendency orders the defending hero's top cards and rewards a Contract completed by the banish. -/
def HVY_246_B : CardDef :=
  { WTR.draftCard HVY_246_B_meta [] (some {
      body := .prim (.lookAtDeckTop .defendingHero
        (.reorderThenBanishForContract 3 { supertypes := [.class_ .assassin] })) })
    with status := .full }

/-- Shift the Tide grants Go Again to a strengthened Warrior attack and watches the next opposing hero damage. -/
def HVY_102_Y : CardDef :=
  let warrior : CardFilter := { supertypes := [.class_ .warrior] }
  let base := { HVY_102_Y_meta with
    front := { HVY_102_Y_meta.front with playRequirement := some .activeHeroAttack } }
  { WTR.draftCard base [] (some {
      targets := [{ kind := .attackAboveBasePower, filter := warrior }]
      requiresValidObjectTarget := true
      body := .seqL [
        .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink,
        .onHeroDamageThisTurn .firstOpposing (.prim (.createToken .controller HVY_240.id 1)) ] })
    with status := .full }

/-- Kassai discounts swords after a draw and creates a Gold on the next weapon hit. -/
def kassaiOfTheGoldenSand (base : CardDef) : CardDef :=
  let swords := ModScope.allAttacks { CardFilter.weaponAttack with subtypes := [.sword] }
  WTR.draftCard base [
    .static_ (some .drewCardThisTurn) swords (.modifyCost (-1)),
    .activated .action true { actionPoints := 1 } [
      { cost := .banishGraveyardColors [(.red, 2), (.yellow, 2)] } ] none true {
      body := .onAttackHitThisTurn {
        filter := { CardFilter.weaponAttack with types := [.weapon] }, hitsHero := true,
        includeFlickedDaggers := true }
        (.prim (.createToken .controller DYN.DYN_243.id 1)) } ]

/-- Kassai of the Golden Sand. -/
def HVY_090 : CardDef := { kassaiOfTheGoldenSand HVY_090_meta with status := .full }

/-- Kassai. -/
def HVY_091 : CardDef := { kassaiOfTheGoldenSand HVY_091_meta with status := .full }

/-- Hood of Red Sand grants a draw-on-hit ability to the targeted sword attack. -/
def HVY_099 : CardDef :=
  { WTR.draftCard HVY_099_meta [
    .activated .attackReaction false { resources := 1 } [
      { cost := .banishGraveyardColors [(.red, 1), (.yellow, 1)] }, { cost := .destroySelf } ] none false {
      targets := [{ kind := .weaponAttack, filter := { subtypes := [.sword] } }]
      body := .grant (.obj (.slot 0)) (.grantTrigger .onHit none (.prim (.draw .controller (.const 1)))) .thisChainLink } ]
    with status := .full }

/-- Trounce bottoms both reveals and rewards the hero who wins both clashes. -/
def HVY_061_R : CardDef :=
  { defendAndClash HVY_061_R_meta (.repeatAfterBottom [DYN.DYN_243.id, TCC.TCC_105.id, TCC.TCC_107.id])
    with status := .full }

/-- Luminaris grants Go Again independently to the first Herald played and first Angel attack. -/
def HVY_254 : CardDef :=
  { WTR.draftCard HVY_254_meta [
    .static_ none .self_ (.firstNamedAttackCardGoAgain "Herald" .yellow),
    .static_ none .self_ (.firstAttackSubtypeGoAgain .angel .yellow) ] with status := .full }

/-- Both Victors draw on their first Gold from their own effect and may replace a failed Clash. -/
def victorGoldmane (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onFirstGoldFromOwnEffect false none none { body := .prim (.draw .controller (.const 1)) },
    .static_ none .self_ .goldToRepeatFirstFailedClash ] none

/-- Victor Goldmane, High and Mighty. -/
def HVY_047 : CardDef := { victorGoldmane HVY_047_meta with status := .full }

/-- Victor Goldmane. -/
def HVY_048 : CardDef := { victorGoldmane HVY_048_meta with status := .full }

/-- Nasty Surprise rewards its owner when an opposing effect moves it to their graveyard. -/
def HVY_207_B : CardDef :=
  { WTR.draftCard HVY_207_B_meta [
    .triggered .onEnterGraveyardByOpponentEffect false none none {
      body := .seqL ([HVY_240.id, TCC.TCC_105.id, TCC.TCC_107.id].map fun id =>
        .prim (.createToken .controller id 1)) } ] with status := .full }

/-- Talk a Big Game awards the declared number of Might tokens for the next qualifying damage. -/
def HVY_136_B : CardDef :=
  { WTR.draftCard HVY_136_B_meta [] (some {
      body := .prim (.heroGroup (.declarePhysicalDamageThreshold TCC.TCC_105.id)) }) with status := .full }

/-- Up the Ante declares ordered wager modes and counts their wagers when resolving its power mode. -/
def HVY_103_B : CardDef :=
  let target : TargetSpec := { kind := .anyAttack, filter := { excludeSubtypes := [.ally] } }
  let wager (label : String) (token : CardId) : ModeSpec :=
    { label := some label, targets := [target], body := .prim (.wager (.slot 0) (.tokens [token])) }
  { WTR.draftCard HVY_103_B_meta [] (some {
      playModesXPlusOne := true
      modes := [
        wager "Wager Agility" HVY_240.id, wager "Wager Gold" DYN.DYN_243.id,
        wager "Wager Vigor" TCC.TCC_107.id,
        { label := some "Power for wagers", targets := [target]
          body := .grant (.obj (.slot 0)) (.addPower .activeAttackWagers) .thisChainLink }] })
    with status := .full }

/-- Ripple Away discards from hand and reduces tokens created by action-card effects.
General ordering against competing token creation replacements outside wagers remains pending. -/
def HVY_209_B : CardDef :=
  { WTR.draftCard HVY_209_B_meta [
      .activated .instant false {} [{ cost := .discardSelf }] none false {
        body := .grant (.player .controller) .reduceTokensFromActionEffects .thisTurn } ]
    with status := .«partial» }

/-- Gauntlets of Iron Will reduces the active attack's next positive power gain.
Specialized live attack modifiers and ordering of competing continuous replacements remain pending. -/
def HVY_053 : CardDef :=
  { WTR.draftCard HVY_053_meta [
      .triggered .onDefend false none none {
        body := .grant .self_ (.reduceNextAttackPowerGain 1) .thisChainLink } ]
    with status := .«partial» }

/-- Implemented Heavy Hitters card rules over the generated metadata. -/
def overrides : List CardDef := [
  HVY_000,
  HVY_053, HVY_103_B, HVY_136_B, HVY_209_B,
  HVY_207_B, HVY_047, HVY_048, HVY_061_R, HVY_254, HVY_090, HVY_091, HVY_099,
  HVY_102_Y,
  HVY_012_Y, HVY_059_Y, HVY_105_Y, HVY_208_R, HVY_245, HVY_246_B, HVY_248_B, HVY_249_R, HVY_250_B, HVY_251_R,
  HVY_001, HVY_002, HVY_014_R, HVY_016_R,
  HVY_060_B, HVY_212_Y, HVY_252_B, HVY_253_Y,
  HVY_058_R, HVY_104_R, HVY_213_R, HVY_214_Y, HVY_215_B,
  HVY_195,
  HVY_097, HVY_142_R,
  HVY_050,
  HVY_161_R,
  HVY_247_B,
  HVY_068_R, HVY_069_Y, HVY_070_B,
  HVY_007, HVY_045, HVY_046, HVY_055, HVY_095, HVY_096, HVY_098,
  HVY_106_R, HVY_107_Y, HVY_108_B, HVY_109_R, HVY_110_Y, HVY_111_B, HVY_112_R, HVY_113_Y, HVY_114_B, HVY_115_R, HVY_116_Y, HVY_117_B, HVY_118_R, HVY_119_Y, HVY_120_B, HVY_216_R, HVY_217_Y, HVY_218_B,
  HVY_140_R, HVY_160_R, HVY_180_R, HVY_197,
  HVY_010,
  HVY_071_R, HVY_072_Y, HVY_073_B, HVY_074_R, HVY_075_Y, HVY_076_B,
  HVY_065_R, HVY_066_Y, HVY_067_B,
  HVY_009, HVY_015_B,
  HVY_018_Y, HVY_019_B,

  HVY_013_R,
  HVY_156_R, HVY_127_R, HVY_128_Y, HVY_129_B,
  HVY_023_R, HVY_024_Y, HVY_025_B, HVY_026_R, HVY_027_Y, HVY_028_B, HVY_035_R, HVY_036_Y, HVY_037_B, HVY_041_R, HVY_042_Y, HVY_043_B,
  HVY_051, HVY_052, HVY_077_R, HVY_078_Y, HVY_079_B, HVY_080_R, HVY_081_Y, HVY_082_B,
  HVY_238_Y, HVY_092, HVY_093,
  HVY_011, HVY_056, HVY_100,
  HVY_020_R, HVY_022_B,
  HVY_199, HVY_200, HVY_201, HVY_202, HVY_203, HVY_204, HVY_205, HVY_206,
  HVY_008, HVY_054,
  HVY_210_R, HVY_211_Y,
  HVY_181_R,
  HVY_049, HVY_198,
  HVY_146_R, HVY_147_Y, HVY_148_B, HVY_166_R, HVY_167_Y, HVY_168_B,
  HVY_183_R, HVY_184_Y, HVY_185_B,

  HVY_006,
  HVY_152_R, HVY_153_Y, HVY_154_B, HVY_172_R, HVY_173_Y, HVY_174_B,
  HVY_192_R, HVY_193_Y, HVY_194_B,
    HVY_143_R, HVY_144_Y, HVY_145_B, HVY_163_R, HVY_164_Y, HVY_165_B,
    HVY_186_R, HVY_187_Y, HVY_188_B,
  HVY_137_R, HVY_138_Y, HVY_139_B,
  HVY_141_R, HVY_157_R, HVY_158_Y,
  HVY_159_B, HVY_162_R, HVY_177_R,
  HVY_178_Y, HVY_179_B, HVY_182_R,
  HVY_239_R,
  HVY_044_B, HVY_089_B, HVY_101_R, HVY_121_R, HVY_122_Y, HVY_123_B,
  HVY_133_B, HVY_134, HVY_135, HVY_155, HVY_175, HVY_176_R, HVY_196, HVY_225_R, HVY_226_Y, HVY_227_B, HVY_240,
  HVY_057_R, HVY_083_R, HVY_084_Y, HVY_085_B, HVY_086_R, HVY_087_Y,
  HVY_088_B, HVY_124_R, HVY_125_Y, HVY_126_B, HVY_130_R, HVY_131_Y,
  HVY_132_B, HVY_149_R, HVY_150_Y, HVY_151_B, HVY_169_R, HVY_170_Y,
  HVY_171_B, HVY_189_R, HVY_190_Y, HVY_191_B, HVY_235_R, HVY_236_Y,
  HVY_237_B]

/-- Logical cards first printed in Heavy Hitters and its launch decks. -/
def hvyCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.HVY

end
