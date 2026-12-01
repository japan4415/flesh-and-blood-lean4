module

public import FabCards.CRU.Meta
public import FabCards.WTR
public import FabCards.ARC

@[expose] public section

namespace FabCards.CRU

open Fab FabCards.CRU.Meta

/-- Kayo scales the base power of the exact attack action card that caused the die roll. -/
def CRU_002 : CardDef :=
  let halve := Effect.prim (.scalePlayedAttackBasePower none 1 2)
  let double := Effect.prim (.scalePlayedAttackBasePower none 2 1)
  let outcomes := DieBranchList.cons 1 4 halve (.cons 5 6 double .nil)
  { WTR.draftCard CRU_002_meta [.triggered (.onPlayAttackWithBasePower 6) false none none
      { body := .rollDie6 ⟨0⟩ outcomes .nop }] with status := .full }

/-- Argh... Smash! lets its controller choose up to half the die result in public Items. -/
def CRU_009_Y : CardDef :=
  { WTR.draftCard CRU_009_Y_meta [] (some {
      body := .rollDie6 ⟨0⟩ .nil (.prim (.choosePermanentsToDestroy { subtypes := [.item] } (.halfRoundDown ⟨0⟩))) })
    with status := .full }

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

/-- Mangle's Crush destroys a declared equipment carrying a defense counter. -/
def CRU_026_R : CardDef :=
  { WTR.draftCard CRU_026_R_meta [.triggered .onCrush false none none {
      targets := [{ kind := .equipmentWithCounter .defendingHero .minusOneDefense }]
      body := .prim (.destroy (.slot 0)) }] with status := .full }

/-- Righteous Cleansing's Crush looks at the damaged hero's deck. -/
def CRU_027_Y : CardDef :=
  { WTR.draftCard CRU_027_Y_meta [.triggered .onCrush false none none {
      body := .prim (.banishSameNameFromDeckTop .defendingHero 5) }] with status := .full }

/-- Stamp Authority suppresses attack-action hit effects while it remains in the arena. -/
def CRU_028_B : CardDef :=
  { WTR.draftCard CRU_028_B_meta [
      .triggered .onEnterArena false none none {
        body := .ifThen (.zoneCountGe .controller .pitch { minCost := some 3 } 2)
          (.grant (.hero .controller) (.addIntellect 1) .thisTurn) .nop },
      .static_ none .self_ .suppressAttackActionHitTriggers,
      .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) }]
    with status := .full }

/-- Towering Titan, red. -/
def CRU_029_R : CardDef :=
  { guardianAura CRU_029_R_meta 10 false with status := .full }

/-- Towering Titan, yellow. -/
def CRU_030_Y : CardDef :=
  { guardianAura CRU_030_Y_meta 9 false with status := .full }

/-- Towering Titan, blue. -/
def CRU_031_B : CardDef :=
  { guardianAura CRU_031_B_meta 8 false with status := .full }

/-- Apply a restriction to the damaged hero's next action phase on a Crush. -/
def crushActionPhaseRestriction (card : CardDef) (restriction : ContinuousMod) : CardDef :=
  WTR.draftCard card [.triggered .onCrush false none none
    { body := .grant (.playerActionsAndAttacks .defendingHero) restriction .nextActionPhase }]

/-- Crush the Weak, red. -/
def CRU_032_R : CardDef :=
  { crushActionPhaseRestriction CRU_032_R_meta (.prohibitAttackActionBasePowerLE 3) with status := .full }

/-- Crush the Weak, yellow. -/
def CRU_033_Y : CardDef :=
  { crushActionPhaseRestriction CRU_033_Y_meta (.prohibitAttackActionBasePowerLE 3) with status := .full }

/-- Crush the Weak, blue. -/
def CRU_034_B : CardDef :=
  { crushActionPhaseRestriction CRU_034_B_meta (.prohibitAttackActionBasePowerLE 3) with status := .full }

/-- Chokeslam, red. -/
def CRU_035_R : CardDef :=
  { crushActionPhaseRestriction CRU_035_R_meta .cantGainAttackActionPower with status := .full }

/-- Chokeslam, yellow. -/
def CRU_036_Y : CardDef :=
  { crushActionPhaseRestriction CRU_036_Y_meta .cantGainAttackActionPower with status := .full }

/-- Chokeslam, blue. -/
def CRU_037_B : CardDef :=
  { crushActionPhaseRestriction CRU_037_B_meta .cantGainAttackActionPower with status := .full }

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

/-- Target a Runeblade attack in the graveyard, with instant timing after opposing arcane damage. -/
def CRU_143_R : CardDef :=
  let filter := { CardFilter.attackAction with supertypes := [.class_ .runeblade] }
  let card := WTR.draftCard CRU_143_R_meta [] (some {
    targets := [{ kind := .cardInZone .controller .graveyard, filter }]
    body := .prim (.banishCardToPlay (.slot 0)) })
  { card with status := .full, front := { card.front with instantTiming := some .afterArcaneDamageToOpponent } }

/-- Runeblood Barrier creates four Runechants and spends controlled Runechants to prevent damage. -/
def CRU_144_Y : CardDef :=
  { WTR.draftCard CRU_144_Y_meta [
      .triggered .onEnterArena false none none
        { body := .prim (.createToken .controller ARC.runechantToken.id 4) },
      .static_ none .self_ .destroyRunechantsToPreventDamage,
      .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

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

/-- Reveal a deck prefix, mint one Runechant per Runeblade attack action, and allow reordering. -/
def sutcliffesResearchNotes (base : CardDef) (count : Nat) : CardDef :=
  let eligible : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .runeblade] }
  let matched : VarId := ⟨0⟩
  let reward := Effect.prim (.createTokenAmount .controller ARC.ARC_112.id (.varVal matched))
  WTR.draftCard base [] (some {
    body := .seqL [.bindRevealTopCount .controller count eligible matched reward,
      .prim (.orderDeckTop .controller count)] })

/-- Red Sutcliffe's Research Notes. -/
def CRU_154_R : CardDef := { sutcliffesResearchNotes CRU_154_R_meta 3 with status := .full }

/-- Yellow Sutcliffe's Research Notes. -/
def CRU_155_Y : CardDef := { sutcliffesResearchNotes CRU_155_Y_meta 2 with status := .full }

/-- Blue Sutcliffe's Research Notes. -/
def CRU_156_B : CardDef := { sutcliffesResearchNotes CRU_156_B_meta 1 with status := .full }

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

/-- Benji restricts hand defense and strengthens the next attack after the first attack action hits. -/
def CRU_047 : CardDef :=
  { WTR.draftCard CRU_047_meta [
      .static_ none .self_ (.forbidHandDefenseAtPowerAtMost 2),
      .triggered .onAttackActionHit false (some 1) none {
        body := .grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn }]
    with status := .full }

/-- Zephyr Needle attacks once per turn and schedules its destruction when a stronger card defends. -/
def CRU_051 : CardDef :=
  let card := WTR.draftCard CRU_051_meta [
    WTR.weaponAttackAbility 1,
    .static_ none .self_ (.grantKeyword .goAgain),
    .triggered .onDefendedAbovePower false none none {
      body := .onCombatClose (.prim (.destroy .self_)) }]
  { card with status := .full }

/-- Breeze Rider Boots can trade itself for Go Again on Combo attacks this turn. -/
def CRU_053 : CardDef :=
  let combo : CardFilter := { CardFilter.attackAction with keywords := [.combo] }
  let reward := Effect.grant (.allMatchingCards combo) (.grantKeyword .goAgain) .thisTurn
  let body := Effect.ifThen .sourceInArena (.may (.destroyThen .self_ reward) .nop) .nop
  { WTR.draftCard CRU_053_meta [.triggered (.onAttackActionHitWithSupertype (.class_ .ninja))
      false none none { body }] with status := .full }

/-- Find Center restricts costed defenders after Crane Dance and makes Zen State when it hits. -/
def CRU_054_B : CardDef :=
  let combo := some (Condition.prevChainLinkNamed "Crane Dance")
  let summon := Effect.prim (.createToken .controller CRU_075_meta.id 1)
  { WTR.draftCard CRU_054_B_meta [
      .static_ combo .self_ .minimumDefenderCostByChainLinks,
      .triggered .onHit false none combo { body := summon }] with status := .full }

/-- Flood of Force reveals a Combo card after either qualifying preceding attack. -/
def CRU_055_Y : CardDef :=
  let combo := Condition.or_ (.prevChainLinkNamed "Rushing River") (.prevChainLinkNamed "Flood of Force")
  { WTR.draftCard CRU_055_Y_meta [.triggered .onAttack false none (some combo) {
      body := .prim (.revealTopToHandIf .controller WTR.comboFilter (some (3, .goAgain))) }]
    with status := .full }

/-- Heron's Flight chooses which type of action card can defend its Combo attack. -/
def CRU_056_R : CardDef :=
  let defends (attack : Bool) := Effect.grant .self_ (.onlyActionDefenders attack) .thisChainLink
  { WTR.draftCard CRU_056_R_meta [.triggered .onAttack false none (some (.prevChainLinkNamed "Crane Dance")) {
      body := .seqL [.grant .self_ (.addPower (.const 2)) .thisChainLink,
        .chooseOneL [defends true, defends false]] }] with status := .full }

/-- Power and Go Again granted while the indicated card precedes this Combo attack. -/
def comboPowerAndGoAgain (condition : Condition) : List Ability :=
  [.static_ (some condition) .self_ (.addPower (.const 1)),
   .static_ (some condition) .self_ (.grantKeyword .goAgain)]

/-- Crane Dance limits which attack actions can defend it when preceded by Soulbead Strike. -/
def craneDance (card : CardDef) : CardDef :=
  let combo := Condition.prevChainLinkNamed "Soulbead Strike"
  WTR.draftCard card (comboPowerAndGoAgain combo ++
    [.static_ (some combo) .self_ .capDefenderBasePowerByChainLinks])

/-- Crane Dance, red. -/
def CRU_057_R : CardDef := { craneDance CRU_057_R_meta with status := .full }

/-- Crane Dance, yellow. -/
def CRU_058_Y : CardDef := { craneDance CRU_058_Y_meta with status := .full }

/-- Crane Dance, blue. -/
def CRU_059_B : CardDef := { craneDance CRU_059_B_meta with status := .full }

/-- Rushing River exchanges hand cards based on the number of hits on the open chain. -/
def rushingRiver (card : CardDef) : CardDef :=
  let combo := Condition.prevChainLinkNamed "Torrent of Tempo"
  WTR.draftCard card (comboPowerAndGoAgain combo ++ [.triggered .onHit false none (some combo) {
    body := .seqL [.prim (.draw .controller .attackHitsOnChain),
      .prim (.putHandOnTop .controller .attackHitsOnChain)] }])

/-- Rushing River, red. -/
def CRU_060_R : CardDef := { rushingRiver CRU_060_R_meta with status := .full }

/-- Rushing River, yellow. -/
def CRU_061_Y : CardDef := { rushingRiver CRU_061_Y_meta with status := .full }

/-- Rushing River, blue. -/
def CRU_062_B : CardDef := { rushingRiver CRU_062_B_meta with status := .full }

/-- Zen State prevents damage while its balance counter delays destruction for one action phase. -/
def CRU_075 : CardDef :=
  let balance := CounterKind.named "balance"
  let card := WTR.draftCard CRU_075_meta [
    .static_ none .self_ (.preventDamagePerEvent 1),
    .triggered .onStartOfActionPhase false none none {
      body := .ifThen (.sourceCounterLt balance 1) (.prim (.destroy .self_))
        (.prim (.removeCounter .self_ balance (.const 1))) }]
  { card with front := { card.front with entryCounters := [(balance, 1)] }, status := .full }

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

/-- Arknight Shard creates a Runechant when pitched. -/
def CRU_000_B : CardDef :=
  { WTR.draftCard CRU_000_B_meta [.triggered .onPitch false none none {
    body := .prim (.createToken .controller ARC.runechantToken.id 1) }] with status := .full }

/-- Skullhorn is destroyed to draw, then immediately discard a random card. -/
def CRU_006 : CardDef :=
  let effect := Effect.seqL [
    .prim (.draw .controller (.const 1)),
    .prim (.discardRandom .controller (.const 1)) ]
  { WTR.draftCard CRU_006_meta [.activated .action false { actionPoints := 1 }
      [{ cost := .destroySelf }] none true { body := effect }] with status := .full }

/-- Sledge of Anvilheim can attack again if its controller has another action point. -/
def CRU_024 : CardDef :=
  { WTR.draftCard CRU_024_meta [.activated .action false { actionPoints := 1, resources := 4 }
      [] none false { body := .prim .weaponAttack }] with status := .full }

/-- Crater Fist strengthens every Crush attack for the turn. -/
def CRU_025 : CardDef :=
  let crush : CardFilter := { keywords := [.crush] }
  { WTR.draftCard CRU_025_meta [.activated .action false { actionPoints := 1, resources := 3 }
      [{ cost := .destroySelf }] none true {
        body := .grant (.allAttacks crush) (.addPower (.const 2)) .thisTurn }] with status := .full }

/-- Red Liner loads a selected arrow face up if the arsenal is empty. -/
def CRU_121 : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  let effect := Effect.ifThen (.zoneEmpty .controller .arsenal)
    (.prim (.putRequiredHandArsenal .controller arrow)) .nop
  { WTR.draftCard CRU_121_meta [.activated .action true { actionPoints := 1 }
      [] none true { body := effect }] with status := .full }

/-- Perch Grapplers rewards arrows announced face up from the arsenal this turn. -/
def CRU_122 : CardDef :=
  let arrow : CardFilter := { CardFilter.attackAction with subtypes := [.attack, .arrow] }
  { WTR.draftCard CRU_122_meta [.activated .action false { actionPoints := 1, resources := 2 }
      [{ cost := .destroySelf }] none true {
        body := .grant (.allFaceUpArsenalAttacks arrow) (.grantKeyword .goAgain) .thisTurn }]
    with status := .full }

/-- Remorseless tracks its face-up arsenal entry and penalizes the hero it hits for action plays. -/
def CRU_123_R : CardDef :=
  { WTR.draftCard CRU_123_R_meta [
    .triggered .onArsenalFaceUp false none none {
      body := .grant .self_ (.forbidDefenseReactionsFrom .arsenal) .thisTurn },
    .triggered .onHitHero false none none {
      body := .prim (.loseLifeForActionPlays .defendingHero 1) }] with status := .full }

/-- Poison the Tips grants controlled arrows a discard trigger and then offers Reload. -/
def CRU_124_Y : CardDef :=
  let arrow : CardFilter := { CardFilter.attackAction with subtypes := [.attack, .arrow] }
  let discard := Effect.prim (.discardChoice .defendingHero .any (.const 1))
  { WTR.draftCard CRU_124_Y_meta [] (some { body := .seqL [
    .grant (.allMatching .controller arrow) (.grantTrigger .onHitHero none discard) .thisTurn,
    .prim (.reload .controller)] }) with status := .full }

/-- Feign Death prevents the next event after the hero has already been dealt damage. -/
def CRU_125_Y : CardDef :=
  let card := WTR.draftCard CRU_125_Y_meta [] (some { body := .prim (.preventAllDamageOnce .controller) })
  { card with front := { card.front with playRequirement := some .damagedThisTurn }, status := .full }

/-- Arsenal-only traps offer the attacking hero a resource payment when they defend. -/
def arsenalTrap (base : CardDef) (penalty : Effect) (targets : List TargetSpec := []) : CardDef :=
  let card := WTR.draftCard base [.triggered .onDefend false none none {
    targets, body := .unlessPayResources .attackingHero 1 penalty }]
  { card with front := { card.front with playRequirement := some .arsenalOnly } }

/-- Tripwire Trap suppresses hit effects on this link if the attacking hero declines to pay. -/
def CRU_126_R : CardDef :=
  { arsenalTrap CRU_126_R_meta (.grant (.obj .currentAttack) .suppressHitTriggers .thisChainLink)
    with status := .full }

/-- Pitfall Trap deals damage to the attacking hero if they decline to pay. -/
def CRU_127_Y : CardDef :=
  { arsenalTrap CRU_127_Y_meta (.prim (.dealDamage .generic .attackingHero (.const 2)))
    with status := .full }

/-- Rockslide Trap reduces the targeted attack's power if the attacking hero declines to pay. -/
def CRU_128_B : CardDef :=
  { arsenalTrap CRU_128_B_meta (.grant (.obj (.slot 0)) (.addPower (.const (-2))) .thisChainLink)
      [{ kind := .anyAttack }] with status := .full }

/-- Aether Conduit is a once-per-turn targeted arcane action. -/
def CRU_160 : CardDef :=
  { WTR.draftCard CRU_160_meta [.activated .action true { actionPoints := 1, resources := 2 }
      [] none false {
        targets := [{ kind := .hero }]
        body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 2)) }] with status := .full }

/-- Metacarpus Node may enhance each qualifying played card, while keeping Arcane Barrier until destroyed. -/
def CRU_161 : CardDef :=
  { WTR.draftCard CRU_161_meta [.triggered .onPlayArcaneCard false none none {
      body := .prim (.offerArcaneDamageIncrease none 1 1) }] with status := .full }

/-- Deal targeted arcane damage before resolving the remaining printed spell. -/
def targetedArcaneAction (base : CardDef) (amount : Int) (after : Effect) : CardDef :=
  let damage := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const amount))
  WTR.draftCard base [] (some { targets := [{ kind := .hero }], body := .seqL [damage, after] })

/-- Chain Lightning grants instant timing and deals conditional arcane damage to opponents. -/
def CRU_162_Y : CardDef :=
  { WTR.draftCard CRU_162_Y_meta [] (some { body := .seqL [
      .grant (.player .controller) (.nextCardAsInstant ARC.wizardNonAttackAction) .thisTurn,
      .ifThen (.playedOtherNonAttackActionThisTurn (.class_ .wizard))
        (.prim (.dealArcaneDamageToOpponents 3)) .nop ] }) with status := .full }

/-- Gaze the Ages opts first, then returns to hand if another Wizard action was played. -/
def CRU_163_B : CardDef :=
  { WTR.draftCard CRU_163_B_meta [] (some { body := .seqL [
      .prim (.opt .controller 2),
      .ifThen (.playedOtherNonAttackActionThisTurn (.class_ .wizard))
        (.prim (.moveCard .self_ .hand .top false)) .nop ] }) with status := .full }

/-- Aetherize removes a cheap instant card from the stack before it can resolve. -/
def CRU_164_B : CardDef :=
  { WTR.draftCard CRU_164_B_meta [] (some {
      targets := [{ kind := .stackCard, filter := { types := [.instant], maxCost := some 1 } }]
      body := .prim (.moveCard (.slot 0) .graveyard .top false) }) with status := .full }

/-- Cindering Foresight trades the color's Opt count for information at either speed. -/
def cinderingForesight (base : CardDef) (count : Nat) : CardDef :=
  let card := WTR.draftCard base [] (some { body := .seqL [
    .grant (.player .controller) (.addToNextArcaneCard (.const 1)) .thisTurn,
    .prim (.opt .controller count) ] })
  { card with front := { card.front with instantTiming := some .offTurn } }

/-- Cindering Foresight, red. -/
def CRU_165_R : CardDef := { cinderingForesight CRU_165_R_meta 3 with status := .full }

/-- Cindering Foresight, yellow. -/
def CRU_166_Y : CardDef := { cinderingForesight CRU_166_Y_meta 2 with status := .full }

/-- Cindering Foresight, blue. -/
def CRU_167_B : CardDef := { cinderingForesight CRU_167_B_meta 1 with status := .full }

/-- Foreboding Bolt, red. -/
def CRU_168_R : CardDef :=
  { targetedArcaneAction CRU_168_R_meta 3 (.prim (.opt .controller 1)) with status := .full }

/-- Foreboding Bolt, yellow. -/
def CRU_169_Y : CardDef :=
  { targetedArcaneAction CRU_169_Y_meta 2 (.prim (.opt .controller 1)) with status := .full }

/-- Foreboding Bolt, blue. -/
def CRU_170_B : CardDef :=
  { targetedArcaneAction CRU_170_B_meta 1 (.prim (.opt .controller 1)) with status := .full }

/-- Rousing Aether adds one to the next card's arcane damage effect. -/
def rousingAether (base : CardDef) (amount : Int) : CardDef :=
  let boost := Effect.grant (.player .controller) (.addToNextArcaneCard (.const 1)) .thisTurn
  targetedArcaneAction base amount boost

/-- Rousing Aether, red. -/
def CRU_171_R : CardDef := { rousingAether CRU_171_R_meta 4 with status := .full }

/-- Rousing Aether, yellow. -/
def CRU_172_Y : CardDef := { rousingAether CRU_172_Y_meta 3 with status := .full }

/-- Rousing Aether, blue. -/
def CRU_173_B : CardDef := { rousingAether CRU_173_B_meta 2 with status := .full }

/-- Snapback can be played at instant timing after another Wizard non-attack action. -/
def snapback (base : CardDef) (amount : Int) : CardDef :=
  let card := targetedArcaneAction base amount .nop
  { card with front := { card.front with
    instantTiming := some (.afterOtherNonAttackAction (.class_ .wizard)) } }

/-- Snapback, red. -/
def CRU_174_R : CardDef := { snapback CRU_174_R_meta 3 with status := .full }

/-- Snapback, yellow. -/
def CRU_175_Y : CardDef := { snapback CRU_175_Y_meta 2 with status := .full }

/-- Snapback, blue. -/
def CRU_176_B : CardDef := { snapback CRU_176_B_meta 1 with status := .full }

/-- Gorganian Tome draws one card plus one for each copy across all graveyards. -/
def CRU_181 : CardDef :=
  let count : NumExpr := .allGraveyardsCountPlus { nameIn := [CRU_181_meta.front.name] } 1
  { WTR.draftCard CRU_181_meta [] (some { body := .prim (.draw .controller count) })
    with status := .full }

/-- Promise of Plenty loads empty arsenals on hit and gains Go Again if played from arsenal. -/
def promiseOfPlenty (card : CardDef) : CardDef :=
  WTR.draftCard card [
    .triggered .onHit false none none { body := .prim .loadEmptyArsenals },
    .static_ (some .playedFromArsenal) .self_ (.grantKeyword .goAgain) ]

/-- Promise of Plenty, red. -/
def CRU_183_R : CardDef := { promiseOfPlenty CRU_183_R_meta with status := .full }

/-- Promise of Plenty, yellow. -/
def CRU_184_Y : CardDef := { promiseOfPlenty CRU_184_Y_meta with status := .full }

/-- Promise of Plenty, blue. -/
def CRU_185_B : CardDef := { promiseOfPlenty CRU_185_B_meta with status := .full }

/-- A Copper can be destroyed for one draw at action speed. -/
def CRU_197 : CardDef :=
  { WTR.draftCard CRU_197_meta [.activated .action false { actionPoints := 1, resources := 4 }
      [{ cost := .destroySelf }] none true { body := .prim (.draw .controller (.const 1)) }]
    with status := .full }


/-- Mandible Claw's attacks gain Go Again after a qualifying discard. -/
def CRU_004 : CardDef :=
  { WTR.draftCard CRU_004_meta [
      .activated .action true { actionPoints := 1, resources := 2 }
        [] none false { body := .prim .weaponAttack },
      .static_ (some .discardedSixPowerThisTurn) .self_ (.grantKeyword .goAgain) ] with status := .full }

/-- Beast Within repeats its deck banish and life loss when it enters the graveyard outside combat. -/
def CRU_007_Y : CardDef :=
  { WTR.draftCard CRU_007_Y_meta [
      .triggered .onEnterGraveyardOutsideCombat false none none {
        body := .prim (.banishUntilPowerOrDefeat 6) }] with status := .full }

/-- Massacre intimidates on a Brute attack payment and rewards earlier high-power discards when attacking. -/
def CRU_008_R : CardDef :=
  let intimidate := Effect.prim (.intimidate (.ownerOfSlot 0))
  let bruteAttack := { CardFilter.attackAction with supertypes := [.class_ .brute] }
  { WTR.draftCard CRU_008_R_meta [
      .triggered .onAttack false none (some .discardedSixPowerThisTurn) {
        targets := [{ kind := .hero }]
        body := .seqL [.grant .self_ (.addPower (.const 2)) .thisChainLink, intimidate] },
      .triggered (.onSelfDiscardToPayFor bruteAttack) false none none {
        targets := [{ kind := .hero }], body := intimidate }] with status := .full }

/-- Mandate a random discard and give the attack Go Again against at most one non-equipment card. -/
def barragingBigHorn (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some (.defendedByFewerNonEquip 2)) .self_ (.grantKeyword .goAgain)]
    (some { extraCosts := [{ cost := .discardRandom 1 }] })

/-- Predatory Assault gains Dominate while its controller has discarded a qualifying card. -/
def predatoryAssault (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .discardedSixPowerThisTurn) .self_ (.grantKeyword .dominate)]

/-- Riled Up is strengthened after a qualifying discard. -/
def riledUp (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .discardedSixPowerThisTurn) .self_ (.addPower (.const 1))]

/-- Barraging Big Horn, red. -/
def CRU_010_R : CardDef :=
  { barragingBigHorn CRU_010_R_meta with status := .full }

/-- Barraging Big Horn, yellow. -/
def CRU_011_Y : CardDef :=
  { barragingBigHorn CRU_011_Y_meta with status := .full }

/-- Barraging Big Horn, blue. -/
def CRU_012_B : CardDef :=
  { barragingBigHorn CRU_012_B_meta with status := .full }

/-- Predatory Assault, red. -/
def CRU_013_R : CardDef :=
  { predatoryAssault CRU_013_R_meta with status := .full }

/-- Predatory Assault, yellow. -/
def CRU_014_Y : CardDef :=
  { predatoryAssault CRU_014_Y_meta with status := .full }

/-- Predatory Assault, blue. -/
def CRU_015_B : CardDef :=
  { predatoryAssault CRU_015_B_meta with status := .full }

/-- Riled Up, red. -/
def CRU_016_R : CardDef :=
  { riledUp CRU_016_R_meta with status := .full }

/-- Riled Up, yellow. -/
def CRU_017_Y : CardDef :=
  { riledUp CRU_017_Y_meta with status := .full }

/-- Riled Up, blue. -/
def CRU_018_B : CardDef :=
  { riledUp CRU_018_B_meta with status := .full }

/-- Yellow Flying Kick is stronger on link three and later. -/
def CRU_064_Y : CardDef :=
  { WTR.draftCard CRU_064_Y_meta [.static_ (some (.chainLinkAtLeast 3)) .self_ (.addPower (.const 2))]
    with status := .full }

/-- Blue Flying Kick is stronger on link three and later. -/
def CRU_065_B : CardDef :=
  { WTR.draftCard CRU_065_B_meta [.static_ (some (.chainLinkAtLeast 3)) .self_ (.addPower (.const 2))]
    with status := .full }

/-- Kavdaen reevaluates the sole lowest-life hero after the leader loses life and creates Copper. -/
def CRU_118 : CardDef :=
  { WTR.draftCard CRU_118_meta [
      .activated .action true { actionPoints := 1, resources := 3 } [] none true {
        body := .seqL [.prim (.adjustExtremeHeroLife true (-1) (some CRU_197.id)),
          .prim (.adjustExtremeHeroLife false 1)] }] with status := .full }

/-- Allow one extra attack with the declared sword before the turn ends. -/
def CRU_082_Y : CardDef :=
  { WTR.draftCard CRU_082_Y_meta [] (some {
    targets := [{ kind := .anyWeapon, filter := { subtypes := [.sword] } }]
    body := .grant (.obj (.slot 0)) .additionalWeaponAttack .thisTurn }) with status := .full }

/-- Kassai discounts the second sword attack and pays out Copper for weapon hits. -/
def CRU_077 : CardDef :=
  let swords := ModScope.allAttacks { CardFilter.weaponAttack with subtypes := [.sword] }
  let beforeSecond := Condition.and_ (.weaponAttacksThisTurn 1 (some .sword))
    (.not_ (.weaponAttacksThisTurn 2 (some .sword)))
  { WTR.draftCard CRU_077_meta [
      .static_ (some beforeSecond) swords (.modifyCost (-1)),
      .triggered .onStartOfEndPhase false none (some (.weaponAttacksThisTurn 2)) {
        body := .prim (.createTokenAmount .controller CRU_197.id .weaponAttackHitsThisTurn) }]
    with status := .full }

/-- Cintari Saber gains power when a group of defenders includes an attack action. -/
def CRU_079 : CardDef :=
  { WTR.draftCard CRU_079_meta [WTR.weaponAttackAbility 1,
      .triggered (.onDefendedBy .attackAction) false none none {
        body := .grant .self_ (.addPower (.const 1)) .thisTurn }]
    with status := .full }

/-- Destroy Courage of Bladehold to discount sword attacks for the rest of the turn. -/
def CRU_081 : CardDef :=
  let swords := ModScope.allAttacks { CardFilter.weaponAttack with subtypes := [.sword] }
  { WTR.draftCard CRU_081_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
        body := .grant swords (.modifyCost (-1)) .thisTurn }]
    with status := .full }

/-- Strengthen the target weapon attack, then reward a hand defense on that link. -/
def outForBlood (base : CardDef) (power : Int) : CardDef :=
  let next := Effect.grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn
  WTR.draftCard base [] (some {
    targets := [WTR.targetWeaponAttack]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink,
      .ifThen .defendedFromHandThisLink next .nop ] })

/-- Out for Blood, red. -/
def CRU_088_R : CardDef := { outForBlood CRU_088_R_meta 3 with status := .full }

/-- Out for Blood, yellow. -/
def CRU_089_Y : CardDef := { outForBlood CRU_089_Y_meta 2 with status := .full }

/-- Out for Blood, blue. -/
def CRU_090_B : CardDef := { outForBlood CRU_090_B_meta 1 with status := .full }

/-- Boost the next arrow and bar defense reactions played from hand. -/
def increaseTheTension (base : CardDef) (bonus : Int) : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack arrow) (.addPower (.const bonus)) .thisTurn,
    .grant (.nextAttack arrow) (.forbidDefenseReactionsFrom .hand) .thisTurn ] })

/-- Increase the Tension, red. -/
def CRU_135_R : CardDef :=
  { increaseTheTension CRU_135_R_meta 3 with status := .full }

/-- Increase the Tension, yellow. -/
def CRU_136_Y : CardDef :=
  { increaseTheTension CRU_136_Y_meta 2 with status := .full }

/-- Increase the Tension, blue. -/
def CRU_137_B : CardDef :=
  { increaseTheTension CRU_137_B_meta 1 with status := .full }

/-- Hit and Run prepares a weapon; an earlier weapon attack also prepares extra power. -/
def hitAndRun (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack .weaponAttack) (.grantKeyword .goAgain) .thisTurn,
    .ifThen .attackedWithWeaponThisTurn (.grant (.nextAttack .any) (.addPower (.const power)) .thisTurn) .nop ] })

/-- Push Forward prepares weapon power and, after an earlier weapon attack, Dominate. -/
def pushForward (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack .weaponAttack) (.addPower (.const power)) .thisTurn,
    .ifThen .attackedWithWeaponThisTurn (.grant (.nextAttack .any) (.grantKeyword .dominate) .thisTurn) .nop ] })

/-- Hit and Run, red. -/
def CRU_091_R : CardDef := { hitAndRun CRU_091_R_meta 3 with status := .full }

/-- Hit and Run, yellow. -/
def CRU_092_Y : CardDef := { hitAndRun CRU_092_Y_meta 2 with status := .full }

/-- Hit and Run, blue. -/
def CRU_093_B : CardDef := { hitAndRun CRU_093_B_meta 1 with status := .full }

/-- Push Forward, red. -/
def CRU_094_R : CardDef := { pushForward CRU_094_R_meta 3 with status := .full }

/-- Push Forward, yellow. -/
def CRU_095_Y : CardDef := { pushForward CRU_095_Y_meta 2 with status := .full }

/-- Push Forward, blue. -/
def CRU_096_B : CardDef := { pushForward CRU_096_B_meta 1 with status := .full }

/-- Overblast, red. Its power scales with the controller's Boosts on this chain. -/
def CRU_112_R : CardDef :=
  { WTR.draftCard CRU_112_R_meta [.static_ none .self_ (.addPower .chainBoostCount)]
    with status := .full }

/-- Overblast, yellow. Its power scales with the controller's Boosts on this chain. -/
def CRU_113_Y : CardDef :=
  { WTR.draftCard CRU_113_Y_meta [.static_ none .self_ (.addPower .chainBoostCount)]
    with status := .full }

/-- Overblast, blue. Its power scales with the controller's Boosts on this chain. -/
def CRU_114_B : CardDef :=
  { WTR.draftCard CRU_114_B_meta [.static_ none .self_ (.addPower .chainBoostCount)]
    with status := .full }

/-- Data Doll puts the exact eligible card banished from its deck into the arena. -/
def CRU_099 : CardDef :=
  let filter : CardFilter := { supertypes := [.class_ .mechanologist], subtypes := [.item], maxCost := some 2 }
  { WTR.draftCard CRU_099_meta [.triggered (.onDeckCardBanished filter) false none none {
      body := .prim (.installBanishedEventCard) }] with status := .full }

/-- Viziertronic Model i draws and returns a hand card each time its controller boosts this turn. -/
def CRU_102 : CardDef :=
  let loot := Effect.seqL [.prim (.draw .controller (.const 1)), .prim (.putHandOnDeck .controller .top)]
  { WTR.draftCard CRU_102_meta [.activated .action false { actionPoints := 1 }
      [{ cost := .destroySelf }] none true { body := .onBoostThisTurn loot }] with status := .full }

/-- Meganetic Shockwave requires equipment defense for Boosts on the current chain. -/
def CRU_103_B : CardDef :=
  { WTR.draftCard CRU_103_B_meta [.static_ none .self_ .requireEquipmentDefenseForBoosts]
    with status := .full }

/-- Absorption Dome enters charged by Boost and spends steam on each incoming damage event. -/
def CRU_104_Y : CardDef :=
  { WTR.draftCard CRU_104_Y_meta [
      .static_ none .self_ (.entersWithTurnBoostCounters .steam),
      .static_ none .self_ (.removeCountersToPreventDamage .steam),
      .triggered (.onCountersEmptied .steam) false none none { body := .prim (.destroy .self_) }]
    with status := .full }

/-- Plasma Purifier loads steam and spends it to strengthen a controlled Mechanologist pistol. -/
def CRU_105_R : CardDef :=
  let load := Effect.ifThen (.sourceCounterLt .steam 1) (.prim (.addCounter .self_ .steam (.const 1))) .nop
  let pistol : CardFilter := { supertypes := [.class_ .mechanologist], subtypes := [.pistol] }
  { WTR.draftCard CRU_105_R_meta [
      .activated .action false { actionPoints := 1, resources := 1 } [] none true { body := load },
      .activated .action true { actionPoints := 1 } [{ cost := .removeCounters .steam 1 }] none true {
        targets := [{ kind := .weapon .controller, filter := pistol }]
        body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisTurn }]
    with status := .full }

/-- Reaping Blade prevents each current unique life leader from gaining life. -/
def CRU_140 : CardDef :=
  { WTR.draftCard CRU_140_meta [WTR.weaponAttackAbility 1,
      .static_ none .self_ .preventLifeGainOfLeader] with status := .full }

/-- Talishar rusts when its attack is paid for and breaks at its controller's end phase. -/
def CRU_177 : CardDef :=
  let rust := CounterKind.named "rust"
  { WTR.draftCard CRU_177_meta [
      .activated .action true { actionPoints := 1, resources := 2 } [{ cost := .addCounters rust 1 }] none false
        { body := .prim .weaponAttack },
      .triggered .onStartOfEndPhase false none (some (.not_ (.sourceCounterLt rust 3))) {
        body := .prim (.destroy .self_) }]
    with status := .full }

/-- Opt for the turn's paid Boost costs, then install an eligible item from the top of the deck. -/
def teklovossensWorkshop (base : CardDef) : CardDef :=
  let item : CardFilter := {
    types := [.action], supertypes := [.class_ .mechanologist], subtypes := [.item], maxCost := some 2 }
  WTR.draftCard base [] (some { body := .seqL [
    .prim (.optValue .controller .turnBoostCount), .prim (.revealTopToArenaIf .controller item)] })

/-- Red Teklovossen's Workshop. -/
def CRU_115_R : CardDef := { teklovossensWorkshop CRU_115_R_meta with status := .full }

/-- Yellow Teklovossen's Workshop. -/
def CRU_116_Y : CardDef := { teklovossensWorkshop CRU_116_Y_meta with status := .full }

/-- Blue Teklovossen's Workshop. -/
def CRU_117_B : CardDef := { teklovossensWorkshop CRU_117_B_meta with status := .full }

/-- Unified Decree bolsters a weapon attack and uses Reprise to offer a banished attack reaction. -/
def CRU_083_Y : CardDef :=
  let look := Effect.prim (.lookDeckToBanish .controller 1 { types := [.attackReaction] } true
    (some { duration := .thisCombatChain }))
  { WTR.draftCard CRU_083_Y_meta [] (some {
      targets := [{ kind := .weaponAttack }]
      body := .seqL [
        .grant (.obj (.slot 0)) (.addPower (.const 3)) .thisChainLink,
        .ifThen .defendedFromHandThisLink look .nop ] }) with status := .full }

/-- Plasma Barrel Shot pays a steam counter to attack and defines power from the open chain's Boosts. -/
def CRU_101 : CardDef :=
  let load := Effect.ifThen (.sourceCounterLt .steam 1)
    (.prim (.addCounter .self_ .steam (.const 1))) .nop
  { WTR.draftCard CRU_101_meta [
      .static_ none .self_ (.definePower (.boostCountPlus 1)),
      .activated .action true { actionPoints := 1 }
        [{ cost := .removeCounters .steam 1 }] none false { body := .prim .weaponAttack },
      .activated .action false { actionPoints := 1, resources := 2 } [] none true { body := load } ]
    with status := .full }

/-- Spoils of War strengthens one weapon attack and rewards every hit by a controlled weapon. -/
def CRU_084_R : CardDef :=
  let weapon := CardFilter.weaponAttack
  let cop := Effect.prim (.createToken .controller CRU_197.id 2)
  { WTR.draftCard CRU_084_R_meta [] (some { body := .seqL [
      .grant (.nextAttack weapon) (.addPower (.const 2)) .thisTurn,
      .grant (.nextAttack weapon) (.grantKeyword .goAgain) .thisTurn,
      .onAttackHitThisTurn { filter := weapon, once := false } cop ] }) with status := .full }

/-- Bloodsheath Skeleta discounts the next attack and non-attack action independently. -/
def CRU_141 : CardDef :=
  let discount := ContinuousMod.modifyPlayCostPerRunechant (-1)
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  { WTR.draftCard CRU_141_meta [.activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .seqL [
        .grant (.nextCardPlayed .attackAction) discount .thisTurn,
        .grant (.nextCardPlayed nonAttack) discount .thisTurn ] }]
    with status := .full }

/-- Strengthen the next attack with a paid Boost on the hit card’s chain. -/
def nextBoostOnHit (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
    body := .grant (.nextAttackWithCost .boost) modifier .thisCombatChain }]

/-- High Speed Impact, red. -/
def CRU_106_R : CardDef :=
  { nextBoostOnHit CRU_106_R_meta (.grantKeyword .dominate) with status := .full }

/-- High Speed Impact, yellow. -/
def CRU_107_Y : CardDef :=
  { nextBoostOnHit CRU_107_Y_meta (.grantKeyword .dominate) with status := .full }

/-- High Speed Impact, blue. -/
def CRU_108_B : CardDef :=
  { nextBoostOnHit CRU_108_B_meta (.grantKeyword .dominate) with status := .full }

/-- Combustible Courier, red. -/
def CRU_109_R : CardDef :=
  { nextBoostOnHit CRU_109_R_meta (.addPower (.const 3)) with status := .full }

/-- Combustible Courier, yellow. -/
def CRU_110_Y : CardDef :=
  { nextBoostOnHit CRU_110_Y_meta (.addPower (.const 3)) with status := .full }

/-- Combustible Courier, blue. -/
def CRU_111_B : CardDef :=
  { nextBoostOnHit CRU_111_B_meta (.addPower (.const 3)) with status := .full }

/-- Cash In can replace its base resource cost with one complete set of controlled treasure. -/
def CRU_188_Y : CardDef :=
  { WTR.draftCard CRU_188_Y_meta [] (some {
      permanentsInsteadOfResources :=
        [({ nameIn := ["Copper"] }, 4), ({ nameIn := ["Silver"] }, 2), ({ nameIn := ["Gold"] }, 1)]
      body := .prim (.draw .controller (.const 2)) }) with status := .full }

/-- Gambler's Gloves may be destroyed to replace the result of a six-sided roll. -/
def CRU_179 : CardDef :=
  { WTR.draftCard CRU_179_meta [
      .replacement .outcome .wouldRollDie6 { body := .prim (.destroy .self_) }]
    with status := .full }

/-- Coax a Commotion chooses any subset of its three hit modes in printed order. -/
def CRU_180_R : CardDef :=
  let effects : List Effect := [
    .prim (.eachHeroCreatesToken WTR.WTR_225.id),
    .prim .drawForEachHero,
    .prim .gainLifeForEachHero ]
  let modes := (List.range 8).map fun mask =>
    let selected := effects.zipIdx.filterMap fun (effect, idx) =>
      if mask.testBit idx then some effect else none
    { body := .seqL selected : ModeSpec }
  { WTR.draftCard CRU_180_R_meta [.triggered .onHit false none none { modes }] with status := .full }

/-- Strengthen a specific defending attack action card, even if it belongs to another player. -/
def reinforceTheLine (card : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard card [] (some {
    targets := [{ kind := .cardDefendingAttack .any, filter := .attackAction }]
    body := .grant (.obj (.slot 0)) (.addDefense (.const amount)) .thisTurn })

/-- Reinforce the Line, red. -/
def CRU_189_R : CardDef := { reinforceTheLine CRU_189_R_meta 4 with status := .full }

/-- Reinforce the Line, yellow. -/
def CRU_190_Y : CardDef := { reinforceTheLine CRU_190_Y_meta 3 with status := .full }

/-- Reinforce the Line, blue. -/
def CRU_191_B : CardDef := { reinforceTheLine CRU_191_B_meta 2 with status := .full }

/-- Prepare the next weapon attack and raise the defending hero's next defense-reaction cost. -/
def dauntless (card : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard card [] (some { body := .seqL [
    .grant (.nextAttack .weaponAttack) (.addPower (.const amount)) .thisTurn,
    .prim (.taxNextDefendingHeroPlay { types := [.defenseReaction] } 1) ] })

/-- Dauntless, red. -/
def CRU_085_R : CardDef := { dauntless CRU_085_R_meta 3 with status := .full }

/-- Dauntless, yellow. -/
def CRU_086_Y : CardDef := { dauntless CRU_086_Y_meta 2 with status := .full }

/-- Dauntless, blue. -/
def CRU_087_B : CardDef := { dauntless CRU_087_B_meta 1 with status := .full }

/-- Shiyana can include any Specialization and copies her chosen hero at the action phase start. -/
def CRU_097 : CardDef :=
  { WTR.draftCard CRU_097_meta [
      .static_ none .self_ .allowAnyHeroSpecialization,
      .triggered .onStartOfActionPhase false none none {
        targets := [{ kind := .hero }]
        body := .prim (.copyHeroUntilNextTurn (.slot 0)) }]
    with status := .full }

/-- Snag suppresses attack action power gained from the card itself or Attack Reaction cards. -/
def CRU_182_B : CardDef :=
  { WTR.draftCard CRU_182_B_meta [] (some {
      body := .grant (.allMatchingCards .attackAction) .cantGainOwnOrReactionPower .thisTurn })
    with status := .full }

/-- Rules-complete card definitions. -/
def overrides : List CardDef :=
  [
   CRU_002, CRU_007_Y, CRU_008_R, CRU_009_Y,
   CRU_143_R, CRU_144_Y, CRU_161,
   CRU_026_R, CRU_027_Y, CRU_028_B, CRU_118,
   CRU_077, CRU_079, CRU_081, CRU_177,
   CRU_097, CRU_099, CRU_102, CRU_103_B, CRU_104_Y, CRU_105_R, CRU_140,
   CRU_122, CRU_123_R, CRU_124_Y, CRU_125_Y, CRU_126_R, CRU_127_Y, CRU_128_B,
   CRU_047, CRU_051, CRU_053, CRU_115_R, CRU_116_Y, CRU_117_B, CRU_154_R, CRU_155_Y, CRU_156_B,
   CRU_054_B, CRU_055_Y, CRU_056_R, CRU_057_R, CRU_058_Y, CRU_059_B, CRU_060_R, CRU_061_Y, CRU_062_B, CRU_075,
  CRU_189_R, CRU_190_Y, CRU_191_B,
  CRU_141,
  CRU_084_R,
  CRU_101,
  CRU_085_R, CRU_086_Y, CRU_087_B,
  CRU_106_R, CRU_107_Y, CRU_108_B, CRU_109_R, CRU_110_Y, CRU_111_B,
  CRU_112_R, CRU_113_Y, CRU_114_B,
  CRU_032_R, CRU_033_Y, CRU_034_B, CRU_035_R, CRU_036_Y, CRU_037_B,
  CRU_162_Y, CRU_163_B, CRU_164_B, CRU_165_R, CRU_166_Y, CRU_167_B, CRU_174_R, CRU_175_Y, CRU_176_B,
   CRU_179, CRU_180_R, CRU_181, CRU_182_B, CRU_183_R, CRU_184_Y, CRU_185_B, CRU_188_Y,

  CRU_083_Y,
  CRU_091_R, CRU_092_Y, CRU_093_B, CRU_094_R, CRU_095_Y, CRU_096_B,
   CRU_135_R, CRU_136_Y, CRU_137_B,
   CRU_082_Y, CRU_088_R, CRU_089_Y, CRU_090_B,
   CRU_064_Y, CRU_065_B,
   CRU_004, CRU_010_R, CRU_011_Y, CRU_012_B, CRU_013_R, CRU_014_Y, CRU_015_B,
   CRU_016_R, CRU_017_Y, CRU_018_B,
   CRU_000_B, CRU_006, CRU_024, CRU_025, CRU_121, CRU_160, CRU_168_R, CRU_169_Y, CRU_170_B,
   CRU_171_R, CRU_172_Y, CRU_173_B, CRU_197,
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
