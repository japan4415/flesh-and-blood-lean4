module

public import FabCards.EVR.Meta
public import FabCards.CRU
public import FabCards.MON.Meta
public import FabCards.WTR
public import FabCards.ELE.Meta
public import FabCards.ARC

@[expose] public section

namespace FabCards.EVR

open Fab FabCards.EVR.Meta

/-- The pitched resource creates a Seismic Surge while the paid card is on the stack. -/
def EVR_000_B : CardDef :=
  { WTR.draftCard EVR_000_B_meta [
    .triggered .onPitch false none none {
      body := .prim (.createToken .controller WTR.WTR_075.id 1) }] with status := .full }

/-- Swing Big gives its defender a Quicken when its chain closes without a hit. -/
def EVR_002_R : CardDef :=
  { WTR.draftCard EVR_002_R_meta [.triggered .onChainClose false none (some .missedDefendingHeroOnChain) {
      body := .prim (.createToken .defendingHero WTR.WTR_225.id 1) }] with status := .full }

/-- Ready to Roll adds one die to each of the controller's rolls this turn. -/
def EVR_003_B : CardDef :=
  { WTR.draftCard EVR_003_B_meta [] (some {
    body := .grant (.player .controller) .extraDieIgnoreLowest .thisTurn }) with status := .full }

/-- Rolling Thunder grants its die result to the next Brute attack. -/
def EVR_004_R : CardDef :=
  { WTR.draftCard EVR_004_R_meta [] (some {
    body := .rollDie6 ⟨0⟩ .nil
      (.grant (.nextAttack { supertypes := [.class_ .brute] }) (.addPower (.varVal ⟨0⟩)) .thisTurn) })
    with status := .full }

/-- Draw before randomly discarding. The continuation runs for a discarded card with power at least six. -/
def withBruteDiscardTrigger (base : CardDef) (reward : ContinuousMod) : CardDef :=
  WTR.draftCard base [
    .triggered .onAttack false none none {
      body := WTR.drawAndCheckRandomDiscard (.grant .self_ reward .thisChainLink) } ]

/-- Red Bare Fangs. -/
def EVR_008_R : CardDef := { withBruteDiscardTrigger EVR_008_R_meta (.addPower (.const 2)) with status := .full }

/-- Yellow Bare Fangs. -/
def EVR_009_Y : CardDef := { withBruteDiscardTrigger EVR_009_Y_meta (.addPower (.const 2)) with status := .full }

/-- Blue Bare Fangs. -/
def EVR_010_B : CardDef := { withBruteDiscardTrigger EVR_010_B_meta (.addPower (.const 2)) with status := .full }

/-- Red Wild Ride. -/
def EVR_011_R : CardDef := { withBruteDiscardTrigger EVR_011_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Yellow Wild Ride. -/
def EVR_012_Y : CardDef := { withBruteDiscardTrigger EVR_012_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Blue Wild Ride. -/
def EVR_013_B : CardDef := { withBruteDiscardTrigger EVR_013_B_meta (.grantKeyword .goAgain) with status := .full }

/-- On a successful roll, boost one future Brute attack action card. -/
def badBeats (base : CardDef) (threshold : Nat) : CardDef :=
  let bruteAttack := { CardFilter.attackAction with supertypes := [.class_ .brute] }
  let reward := Effect.grant (.nextCardPlayed bruteAttack) (.addPower (.const 5)) .thisTurn
  WTR.draftCard base [] (some { body := .rollDie6 ⟨0⟩ (.cons threshold 6 reward .nil) .nop })

/-- Red Bad Beats. -/
def EVR_014_R : CardDef := { badBeats EVR_014_R_meta 4 with status := .full }

/-- Yellow Bad Beats. -/
def EVR_015_Y : CardDef := { badBeats EVR_015_Y_meta 5 with status := .full }

/-- Blue Bad Beats. -/
def EVR_016_B : CardDef := { badBeats EVR_016_B_meta 6 with status := .full }

/-- Pulverize reduces the next turn's first attack by the hero it hits. -/
def EVR_021_R : CardDef :=
  { WTR.draftCard EVR_021_R_meta [
    .triggered .onHitHero false none none {
      body := .grant (.firstAttackNextTurn .defendingHero) (.addPower (.const (-4))) .untilEndOfNextTurn } ]
    with status := .full }

/-- Imposing Visage uses the declared X to qualify aura cards for placement into the arena. -/
def EVR_022_B : CardDef :=
  { WTR.draftCard EVR_022_B_meta [] (some {
    body := .prim (.searchDeck .controller { subtypes := [.aura] } (some 1) .arena false none
      (maxCost := some .xValue)) }) with status := .full }

/-- Thunder Quake, red, uses the standard hidden Heave ability. -/
def EVR_024_R : CardDef := { EVR_024_R_meta with status := .full }

/-- Thunder Quake, yellow. -/
def EVR_025_Y : CardDef := { EVR_025_Y_meta with status := .full }

/-- Thunder Quake, blue. -/
def EVR_026_B : CardDef := { EVR_026_B_meta with status := .full }

/-- Red Macho Grande uses the standard Dominate rule. -/
def EVR_027_R : CardDef := { EVR_027_R_meta with status := .full }

/-- Yellow Macho Grande uses the standard Dominate rule. -/
def EVR_028_Y : CardDef := { EVR_028_Y_meta with status := .full }

/-- Blue Macho Grande uses the standard Dominate rule. -/
def EVR_029_B : CardDef := { EVR_029_B_meta with status := .full }

/-- The colored variants create a different number of Seismic Surges. -/
def seismicStir (base : CardDef) (count : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.createToken .controller WTR.WTR_075.id count) })

/-- Red Seismic Stir. -/
def EVR_030_R : CardDef := { seismicStir EVR_030_R_meta 3 with status := .full }

/-- Yellow Seismic Stir. -/
def EVR_031_Y : CardDef := { seismicStir EVR_031_Y_meta 2 with status := .full }

/-- Blue Seismic Stir. -/
def EVR_032_B : CardDef := { seismicStir EVR_032_B_meta 1 with status := .full }

/-- On hit, grant Go Again to the next attack action of base power at most two on this chain. -/
def rideTheTailwind (base : CardDef) : CardDef :=
  let qualifying := { CardFilter.attackAction with maxPower := some 2 }
  WTR.draftCard base [
    .triggered .onHit false none none {
      body := .grant (.nextCardPlayed qualifying) (.grantKeyword .goAgain) .thisCombatChain } ]

/-- Red Ride the Tailwind. -/
def EVR_044_R : CardDef := { rideTheTailwind EVR_044_R_meta with status := .full }

/-- Yellow Ride the Tailwind. -/
def EVR_045_Y : CardDef := { rideTheTailwind EVR_045_Y_meta with status := .full }

/-- Blue Ride the Tailwind. -/
def EVR_046_B : CardDef := { rideTheTailwind EVR_046_B_meta with status := .full }

/-- Wax On checks the cost property of the attack action it defends (CR 2.2). -/
def waxOn (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some (.defendingAttackActionCost 0)) .self_ (.addDefense (.const 2))]

/-- Wax On, red. -/
def EVR_050_R : CardDef := { waxOn EVR_050_R_meta with status := .full }

/-- Wax On, yellow. -/
def EVR_051_Y : CardDef := { waxOn EVR_051_Y_meta with status := .full }

/-- Wax On, blue. -/
def EVR_052_B : CardDef := { waxOn EVR_052_B_meta with status := .full }

/-- Arcane Lantern is off-hand equipment with Arcane Barrier. -/
def EVR_155 : CardDef := { EVR_155_meta with status := .full }

/-- Silver pays three resources and leaves the arena as the cost of drawing one card. -/
def EVR_195 : CardDef :=
  { WTR.draftCard EVR_195_meta [
      .activated .action false { actionPoints := 1, resources := 3 } [{ cost := .destroySelf }]
        none true { body := .prim (.draw .controller (.const 1)) }] with status := .full }

/-- Stalagmite gives the attacking hero Frostbite when it becomes a defending card. -/
def EVR_018 : CardDef :=
  { WTR.draftCard EVR_018_meta [.triggered .onDefend false none none {
      body := .prim (.createToken .attackingHero FabCards.ELE.Meta.ELE_111_meta.id 1) }]
    with status := .full }

/-- Improve the next arrow attack and let the controller inspect their top card. -/
def readTheGlidePath (base : CardDef) (bonus : Nat) : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack arrow) (.addPower (.const bonus)) .thisTurn,
    .prim (.opt .controller 1)] })

/-- Read the Glide Path, red. -/
def EVR_100_R : CardDef :=
  { readTheGlidePath EVR_100_R_meta 3 with status := .full }

/-- Read the Glide Path, yellow. -/
def EVR_101_Y : CardDef :=
  { readTheGlidePath EVR_101_Y_meta 2 with status := .full }

/-- Read the Glide Path, blue. -/
def EVR_102_B : CardDef :=
  { readTheGlidePath EVR_102_B_meta 1 with status := .full }

/-- Boost the next arrow and bar defense reactions played from arsenal. -/
def releaseTheTension (base : CardDef) (bonus : Int) : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack arrow) (.addPower (.const bonus)) .thisTurn,
    .grant (.nextAttack arrow) (.forbidDefenseReactionsFrom .arsenal) .thisTurn ] })

/-- Release the Tension, red. -/
def EVR_091_R : CardDef :=
  { releaseTheTension EVR_091_R_meta 3 with status := .full }

/-- Release the Tension, yellow. -/
def EVR_092_Y : CardDef :=
  { releaseTheTension EVR_092_Y_meta 2 with status := .full }

/-- Release the Tension, blue. -/
def EVR_093_B : CardDef :=
  { releaseTheTension EVR_093_B_meta 1 with status := .full }

/-- Enter with verse counters, then spend a verse for a Runechant at each action phase. -/
def runebloodIncantation (base : CardDef) (count : Nat) : CardDef :=
  let verse := CounterKind.named "verse"
  let spend := Effect.prim (.removeCounter .self_ verse (.const 1))
  let reward := Effect.prim (.createToken .controller ARC.ARC_112.id 1)
  let aura := WTR.draftCard base [.triggered .onStartOfActionPhase false none none {
    body := .ifThen (.sourceCounterLt verse 1) (.prim (.destroy .self_)) (.seqL [spend, reward]) }]
  { aura with front := { aura.front with entryCounters := [(verse, count)] } }

/-- Runeblood Incantation, red. -/
def EVR_107_R : CardDef := { runebloodIncantation EVR_107_R_meta 3 with status := .full }

/-- Runeblood Incantation, yellow. -/
def EVR_108_Y : CardDef := { runebloodIncantation EVR_108_Y_meta 2 with status := .full }

/-- Runeblood Incantation, blue. -/
def EVR_109_B : CardDef := { runebloodIncantation EVR_109_B_meta 1 with status := .full }

/-- Drowning Dire benefits from Aura activity and can recover a non-attack action on hit. -/
def drowningDire (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ (some .auraActivityThisTurn) .self_ (.grantKeyword .dominate),
    .triggered .onHit false none none {
      body := .prim (.putGraveyardCardOnDeck .controller { types := [.action], excludeSubtypes := [.attack] } true)
    } ]

/-- Reek of Corruption gains its discard trigger after the controller plays or creates an Aura. -/
def reekOfCorruption (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none (some .auraActivityThisTurn) {
    body := .prim (.discardChoice .defendingHero .any (.const 1))
  }]

/-- Give this attack the specified live modifier after the controller plays or creates an Aura. -/
def auraActivityAttack (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.static_ (some .auraActivityThisTurn) .self_ modifier]

/-- Drowning Dire, red. -/
def EVR_110_R : CardDef :=
  { drowningDire EVR_110_R_meta with status := .full }

/-- Drowning Dire, yellow. -/
def EVR_111_Y : CardDef :=
  { drowningDire EVR_111_Y_meta with status := .full }

/-- Drowning Dire, blue. -/
def EVR_112_B : CardDef :=
  { drowningDire EVR_112_B_meta with status := .full }

/-- Reek of Corruption, red. -/
def EVR_113_R : CardDef :=
  { reekOfCorruption EVR_113_R_meta with status := .full }

/-- Reek of Corruption, yellow. -/
def EVR_114_Y : CardDef :=
  { reekOfCorruption EVR_114_Y_meta with status := .full }

/-- Reek of Corruption, blue. -/
def EVR_115_B : CardDef :=
  { reekOfCorruption EVR_115_B_meta with status := .full }

/-- Shrill of Skullform, red. -/
def EVR_116_R : CardDef :=
  { auraActivityAttack EVR_116_R_meta (.addPower (.const 3)) with status := .full }

/-- Shrill of Skullform, yellow. -/
def EVR_117_Y : CardDef :=
  { auraActivityAttack EVR_117_Y_meta (.addPower (.const 3)) with status := .full }

/-- Shrill of Skullform, blue. -/
def EVR_118_B : CardDef :=
  { auraActivityAttack EVR_118_B_meta (.addPower (.const 3)) with status := .full }

/-- Deal targeted arcane damage, increasing it if an opponent is the turn player. -/
def emeritusScolding (base : CardDef) (amount : Int) : CardDef :=
  let damage (x : Int) := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const x))
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .ifThen .opposingTurn (damage (amount + 2)) (damage amount) })

/-- Emeritus Scolding, red. -/
def EVR_125_R : CardDef := { emeritusScolding EVR_125_R_meta 4 with status := .full }

/-- Emeritus Scolding, yellow. -/
def EVR_126_Y : CardDef := { emeritusScolding EVR_126_Y_meta 3 with status := .full }

/-- Emeritus Scolding, blue. -/
def EVR_127_B : CardDef := { emeritusScolding EVR_127_B_meta 2 with status := .full }

/-- Prevent an amount of arcane damage from each event until the next action phase. -/
def pyroglyphicProtection (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ (.preventDamagePerEvent amount (some .arcane)),
    .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ]

/-- Pyroglyphic Protection, red. -/
def EVR_131_R : CardDef := { pyroglyphicProtection EVR_131_R_meta 3 with status := .full }

/-- Pyroglyphic Protection, yellow. -/
def EVR_132_Y : CardDef := { pyroglyphicProtection EVR_132_Y_meta 2 with status := .full }

/-- Pyroglyphic Protection, blue. -/
def EVR_133_B : CardDef := { pyroglyphicProtection EVR_133_B_meta 1 with status := .full }

/-- Deal arcane damage, then return the resolving card to its owner's deck on an opponent's turn. -/
def timekeepersWhim (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .seqL [
      .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const amount)),
      .ifThen .opposingTurn (.prim (.moveCard .self_ .deck .bottom true)) .nop ] })

/-- Timekeeper's Whim, red. -/
def EVR_134_R : CardDef := { timekeepersWhim EVR_134_R_meta 5 with status := .full }

/-- Timekeeper's Whim, yellow. -/
def EVR_135_Y : CardDef := { timekeepersWhim EVR_135_Y_meta 4 with status := .full }

/-- Timekeeper's Whim, blue. -/
def EVR_136_B : CardDef := { timekeepersWhim EVR_136_B_meta 3 with status := .full }

/-- Fractal Replication gains base abilities from the Illusionist attacks present on the chain. -/
def EVR_138_R : CardDef :=
  let illusionist : CardFilter := { supertypes := [.class_ .illusionist], types := [.action], subtypes := [.attack] }
  { WTR.draftCard EVR_138_R_meta [
    .static_ none .self_ (.definePower (.maximumMatchingChainBaseStat illusionist .power)),
    .static_ none .self_ (.defineDefense (.maximumMatchingChainBaseStat illusionist .defense)) ]
    (some { replicateChainAbilities := some illusionist }) with status := .partial }

/-- Miraging Metamorph creates a token copy of a controlled Aura when destroyed. -/
def EVR_139_R : CardDef :=
  { WTR.draftCard EVR_139_R_meta [
    .triggered .onDestroy false none none {
      body := .prim (.transform (.copyPermanentAsToken { subtypes := [.aura] })) } ] with status := .full }

/-- Create a Spectral Shield when a Phantasmal Haze is destroyed. -/
def phantasmalHaze (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onDestroy false none none {
      body := .prim (.createToken .controller FabCards.MON.Meta.MON_104_meta.id 1) }]

/-- Phantasmal Haze, red. -/
def EVR_147_R : CardDef :=
  { phantasmalHaze EVR_147_R_meta with status := .full }

/-- Phantasmal Haze, yellow. -/
def EVR_148_Y : CardDef :=
  { phantasmalHaze EVR_148_Y_meta with status := .full }

/-- Phantasmal Haze, blue. -/
def EVR_149_B : CardDef :=
  { phantasmalHaze EVR_149_B_meta with status := .full }

/-- Strengthen one Mechanologist attack action and recycle this after a paid Boost. -/
def rotaryRam (base : CardDef) (power : Nat) : CardDef :=
  let attack : CardFilter := { types := [.action], subtypes := [.attack], supertypes := [.class_ .mechanologist] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextCardPlayed attack) (.addPower (.const power)) .thisTurn,
    .ifThen (.boostedThisTurn 1) (.prim (.moveCard .self_ .deck .bottom true)) .nop ] })

/-- Rotary Ram, red. -/
def EVR_082_R : CardDef :=
  { rotaryRam EVR_082_R_meta 1 with status := .full }

/-- Rotary Ram, yellow. -/
def EVR_083_Y : CardDef :=
  { rotaryRam EVR_083_Y_meta 2 with status := .full }

/-- Rotary Ram, blue. -/
def EVR_084_B : CardDef :=
  { rotaryRam EVR_084_B_meta 3 with status := .full }

/-- Vexing Quillhand sacrifices itself to create two Runechants. -/
def EVR_103 : CardDef :=
  { WTR.draftCard EVR_103_meta [.activated .action false { actionPoints := 1, resources := 0 }
    [{ cost := .destroySelf }] none true { body := .prim (.createToken .controller ARC.ARC_112.id 2) }] with status := .full }

/-- Clarity Potion can be destroyed at instant speed to Opt 2. -/
def EVR_182_B : CardDef :=
  { WTR.draftCard EVR_182_B_meta [
    .activated .instant false {} [{ cost := .destroySelf }]
      none false { body := .prim (.opt .controller 2) } ] with status := .full }

/-- Healing Potion sacrifices itself to gain two life. -/
def EVR_183_B : CardDef :=
  { WTR.draftCard EVR_183_B_meta [.activated .action false { actionPoints := 1, resources := 0 }
    [{ cost := .destroySelf }] none true { body := .prim (.gainLife .controller (.const 2)) }] with status := .full }

/-- Payload, red. -/
def EVR_076_R : CardDef :=
  { WTR.draftCard EVR_076_R_meta [.static_ (some .boostedOnChain) .self_ (.grantKeyword .dominate)] with status := .full }

/-- Payload, yellow. -/
def EVR_077_Y : CardDef :=
  { WTR.draftCard EVR_077_Y_meta [.static_ (some .boostedOnChain) .self_ (.grantKeyword .dominate)] with status := .full }

/-- Payload, blue. -/
def EVR_078_B : CardDef :=
  { WTR.draftCard EVR_078_B_meta [.static_ (some .boostedOnChain) .self_ (.grantKeyword .dominate)] with status := .full }

/-- Zoom In, red. -/
def EVR_079_R : CardDef :=
  { WTR.draftCard EVR_079_R_meta [.triggered .onAttack false none none {
      body := .prim (.optValue .controller .chainBoostCount) }] with status := .full }

/-- Zoom In, yellow. -/
def EVR_080_Y : CardDef :=
  { WTR.draftCard EVR_080_Y_meta [.triggered .onAttack false none none {
      body := .prim (.optValue .controller .chainBoostCount) }] with status := .full }

/-- Zoom In, blue. -/
def EVR_081_B : CardDef :=
  { WTR.draftCard EVR_081_B_meta [.triggered .onAttack false none none {
      body := .prim (.optValue .controller .chainBoostCount) }] with status := .full }

/-- Strengthen a one-handed weapon and reward the first hit by a weapon of either size. -/
def outlandSkirmish (base : CardDef) (power : Nat) : CardDef :=
  let oneHand := { CardFilter.weaponAttack with subtypes := [.oneHanded] }
  let copper := Effect.prim (.createToken .controller CRU.CRU_197.id 1)
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack oneHand) (.addPower (.const power)) .thisTurn,
    .onAttackHitThisTurn { filter := .weaponAttack, controllerOnly := false } copper ] })

/-- High Striker rewards the controller's next actual hit. -/
def highStriker (base : CardDef) (amount : Nat) : CardDef :=
  let reward := Effect.prim (.createToken .controller CRU.CRU_197.id amount)
  WTR.draftCard base [] (some { body := .onAttackHitThisTurn {} reward })

/-- Offer destruction at the next attack action's hero hit and strengthen the next attack if played from arsenal. -/
def delayedHitDestruction (base : CardDef) (filter : CardFilter) (power : Nat) : CardDef :=
  let destroy := Effect.destroyPermanentChoice .controller filter true .nop .nop (some .defendingHero)
  let watch : DelayedAttackHit := { filter := .attackAction, hitsHero := true, controllerOnly := false }
  WTR.draftCard base [] (some { body := .seqL [
    .onAttackHitThisTurn watch destroy,
    .ifThen .playedFromArsenal (.grant (.nextCardPlayed .attackAction) (.addPower (.const power)) .thisTurn) .nop ] })

/-- Outland Skirmish, red. -/
def EVR_066_R : CardDef := { outlandSkirmish EVR_066_R_meta 3 with status := .full }

/-- Outland Skirmish, yellow. -/
def EVR_067_Y : CardDef := { outlandSkirmish EVR_067_Y_meta 2 with status := .full }

/-- Outland Skirmish, blue. -/
def EVR_068_B : CardDef := { outlandSkirmish EVR_068_B_meta 1 with status := .full }

/-- Strengthen the first two sword or dagger attacks the hero makes this turn. -/
def sliceAndDice (base : CardDef) (power : Int) : CardDef :=
  let qualifying := [Subtype.sword, .dagger]
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.attackSubtypeOrdinal 1 qualifying) (.addPower (.const 1)) .thisTurn,
    .grant (.attackSubtypeOrdinal 2 qualifying) (.addPower (.const power)) .thisTurn ] })

/-- Slice and Dice, red. -/
def EVR_057_R : CardDef := { sliceAndDice EVR_057_R_meta 3 with status := .full }

/-- Slice and Dice, yellow. -/
def EVR_058_Y : CardDef := { sliceAndDice EVR_058_Y_meta 2 with status := .full }

/-- Slice and Dice, blue. -/
def EVR_059_B : CardDef := { sliceAndDice EVR_059_B_meta 1 with status := .full }

/-- In the Swing can be played once two actual weapon attacks have occurred. -/
def inTheSwing (base : CardDef) (power : Int) : CardDef :=
  let face := { base.front with playRequirement := some (.weaponAttacksAtLeast 2) }
  let restricted := { base with front := face }
  WTR.draftCard restricted [] (some {
    targets := [WTR.targetWeaponAttack]
    body := .grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink })

/-- In the Swing, red. -/
def EVR_063_R : CardDef := { inTheSwing EVR_063_R_meta 3 with status := .full }

/-- In the Swing, yellow. -/
def EVR_064_Y : CardDef := { inTheSwing EVR_064_Y_meta 2 with status := .full }

/-- In the Swing, blue. -/
def EVR_065_B : CardDef := { inTheSwing EVR_065_B_meta 1 with status := .full }

/-- T-Bone requires one piece of equipment when a controlled boosted card is still on the chain. -/
def tBone (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ .requireEquipmentDefenseAfterBoost]

/-- T-Bone, red. -/
def EVR_073_R : CardDef := { tBone EVR_073_R_meta with status := .full }

/-- T-Bone, yellow. -/
def EVR_074_Y : CardDef := { tBone EVR_074_Y_meta with status := .full }

/-- T-Bone, blue. -/
def EVR_075_B : CardDef := { tBone EVR_075_B_meta with status := .full }

/-- Firebreathing can spend one resource per power gained while it is attacking. -/
def EVR_157_R : CardDef :=
  { WTR.draftCard EVR_157_R_meta [
    .activated .instant false { resources := 1 } [] (some .sourceAttacking) false {
      body := .grant .self_ (.addPower (.const 1)) .thisCombatChain } ] with status := .full }

/-- Potion of Seeing gives its controller a private look at the chosen hero's hand. -/
def EVR_184_B : CardDef :=
  { WTR.draftCard EVR_184_B_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      targets := [{ kind := .hero }], body := .prim (.lookAtHand (.ownerOfSlot 0)) } ]
    with status := .full }

/-- Dreadbore loads an arrow and grants arrows a live restriction on defense reactions from hand. -/
def EVR_087 : CardDef :=
  let arrows : CardFilter := { subtypes := [.arrow] }
  { WTR.draftCard EVR_087_meta [
    .activated .action true { resources := 1, actionPoints := 1 } [] none true {
      body := .prim (.putHandArsenal .controller arrows false) },
    .static_ none (.allAttacks arrows) (.forbidDefenseReactionsFrom .hand) ]
    with status := .full }

/-- Tri-shot grants two additional activations shared across the target bow's abilities. -/
def EVR_089_B : CardDef :=
  { WTR.draftCard EVR_089_B_meta [] (some {
    targets := [{ kind := .weapon .controller, filter := { subtypes := [.bow] } }]
    body := .grant (.obj (.slot 0)) (.extraBowActivations 2) .thisTurn })
    with status := .full }

/-- Rain Razors affects every arrow while it is attacking. -/
def EVR_090_Y : CardDef :=
  { WTR.draftCard EVR_090_Y_meta [] (some {
    body := .grant (.attackingCards { subtypes := [.arrow] } false) (.addPower (.const 2)) .thisTurn })
    with status := .full }

/-- Fatigue Shot halves the base power of the first attack action card the hero plays on their next turn. -/
def fatigueShot (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onHitHero false none none {
      body := .grant (.firstAttackActionNextTurn .defendingHero) .halveBasePowerRoundedUp .untilEndOfNextTurn } ]

/-- Fatigue Shot, red. -/
def EVR_094_R : CardDef := { fatigueShot EVR_094_R_meta with status := .full }

/-- Fatigue Shot, yellow. -/
def EVR_095_Y : CardDef := { fatigueShot EVR_095_Y_meta with status := .full }

/-- Fatigue Shot, blue. -/
def EVR_096_B : CardDef := { fatigueShot EVR_096_B_meta with status := .full }

/-- Timidity Point removes Dominate from the hero's attacks during their next turn. -/
def timidityPoint (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onHitHero false none none {
      body := .grant (.player .defendingHero) (.denyAttackKeyword .dominate) .untilEndOfNextTurn } ]

/-- Timidity Point, red. -/
def EVR_097_R : CardDef := { timidityPoint EVR_097_R_meta with status := .full }

/-- Timidity Point, yellow. -/
def EVR_098_Y : CardDef := { timidityPoint EVR_098_Y_meta with status := .full }

/-- Timidity Point, blue. -/
def EVR_099_B : CardDef := { timidityPoint EVR_099_B_meta with status := .full }

/-- High Striker, red. -/
def EVR_164_R : CardDef := { highStriker EVR_164_R_meta 6 with status := .full }

/-- High Striker, yellow. -/
def EVR_165_Y : CardDef := { highStriker EVR_165_Y_meta 4 with status := .full }

/-- High Striker, blue. -/
def EVR_166_B : CardDef := { highStriker EVR_166_B_meta 2 with status := .full }

/-- Smashing Good Time, red. -/
def EVR_170_R : CardDef := { delayedHitDestruction EVR_170_R_meta { subtypes := [.item], maxCost := some 2 } 3 with status := .full }

/-- Smashing Good Time, yellow. -/
def EVR_171_Y : CardDef := { delayedHitDestruction EVR_171_Y_meta { subtypes := [.item], maxCost := some 2 } 2 with status := .full }

/-- Smashing Good Time, blue. -/
def EVR_172_B : CardDef := { delayedHitDestruction EVR_172_B_meta { subtypes := [.item], maxCost := some 2 } 1 with status := .full }

/-- Grant the current one-handed weapon Go Again and strengthen the next weapon attack. -/
def bladeRunner (base : CardDef) (power : Int) : CardDef :=
  WTR.weaponAttackFollowup base { subtypes := [.oneHanded] } .weaponAttack (.grantKeyword .goAgain) power

/-- Blade Runner, red. -/
def EVR_060_R : CardDef := { bladeRunner EVR_060_R_meta 3 with status := .full }

/-- Blade Runner, yellow. -/
def EVR_061_Y : CardDef := { bladeRunner EVR_061_Y_meta 2 with status := .full }

/-- Blade Runner, blue. -/
def EVR_062_B : CardDef := { bladeRunner EVR_062_B_meta 1 with status := .full }

/-- Battering Bolt publicly reveals the hit hero's hand and causes life loss per actual discard. -/
def EVR_088_R : CardDef := { WTR.draftCard EVR_088_R_meta [
    .triggered .onHitHero false none none {
      body := .prim (.revealAndDiscardHand .defendingHero { excludeTypes := [.action] } false) } ]
  with status := .full }

/-- Veiled Intentions, red. -/
def EVR_150_R : CardDef :=
  { WTR.illusionistAttackPreparation EVR_150_R_meta (.addPower (.const 4)) (some (.prim (.draw .controller (.const 1)))) with status := .full }

/-- Veiled Intentions, yellow. -/
def EVR_151_Y : CardDef :=
  { WTR.illusionistAttackPreparation EVR_151_Y_meta (.addPower (.const 3)) (some (.prim (.draw .controller (.const 1)))) with status := .full }

/-- Veiled Intentions, blue. -/
def EVR_152_B : CardDef :=
  { WTR.illusionistAttackPreparation EVR_152_B_meta (.addPower (.const 2)) (some (.prim (.draw .controller (.const 1)))) with status := .full }

/-- Skull Crushers reacts only to the final outcome of each die roll. -/
def EVR_001 : CardDef :=
  let brute : CardFilter := { supertypes := [.class_ .brute] }
  { WTR.draftCard EVR_001_meta [
    .triggered (.onDieResult 5 6) false none none {
      body := .grant (.liveAttacks brute) (.addPower (.const 1)) .thisTurn },
    .triggered (.onDieResult 1 1) false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- High Roller applies Intimidate twice to the declared hero if a settled roll met its threshold. -/
def highRoller (base : CardDef) (minimum : Nat) : CardDef :=
  let intimidate := Effect.prim (.intimidate (.ownerOfSlot 0))
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .ifThen (.rolledDieResult minimum 6) (.seqL [intimidate, intimidate]) intimidate })

/-- High Roller, red. -/
def EVR_005_R : CardDef := { highRoller EVR_005_R_meta 4 with status := .full }

/-- High Roller, yellow. -/
def EVR_006_Y : CardDef := { highRoller EVR_006_Y_meta 5 with status := .full }

/-- High Roller, blue. -/
def EVR_007_B : CardDef := { highRoller EVR_007_B_meta 6 with status := .full }

/-- Spring Tidings draws for other small attack action cards still on the chain. -/
def EVR_039_Y : CardDef :=
  let small : CardFilter := { CardFilter.attackAction with maxPower := some 2 }
  { WTR.draftCard EVR_039_Y_meta [.triggered .onHit false none none {
      body := .prim (.draw .controller (.otherMatchingChainCards small)) }] with status := .full }

/-- Count all other Hundred Winds still on the chain when the previous attack shares its name. -/
def hundredWinds (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some (.prevChainLinkNamed "Hundred Winds")) .self_
    (.addPower (.otherMatchingChainCards { nameIn := ["Hundred Winds"] }))]

/-- Hundred Winds, red. -/
def EVR_041_R : CardDef := { hundredWinds EVR_041_R_meta with status := .full }
/-- Hundred Winds, yellow. -/
def EVR_042_Y : CardDef := { hundredWinds EVR_042_Y_meta with status := .full }
/-- Hundred Winds, blue. -/
def EVR_043_B : CardDef := { hundredWinds EVR_043_B_meta with status := .full }

/-- On destruction, optionally put a zero-cost Illusionist aura from hand into the arena. -/
def coalescenceMirage (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDestroy false none none {
    body := .prim (.putHandPermanent .controller {
      subtypes := [.aura], supertypes := [.class_ .illusionist], maxCost := some 0 }) }]

/-- Coalescence Mirage, red. -/
def EVR_144_R : CardDef := { coalescenceMirage EVR_144_R_meta with status := .full }
/-- Coalescence Mirage, yellow. -/
def EVR_145_Y : CardDef := { coalescenceMirage EVR_145_Y_meta with status := .full }
/-- Coalescence Mirage, blue. -/
def EVR_146_B : CardDef := { coalescenceMirage EVR_146_B_meta with status := .full }

/-- Break Tide's Combo buffs its attack and grants play of the card it banishes on hit. -/
def EVR_038_Y : CardDef :=
  let combo := Condition.or_ (.prevChainLinkNamed "Rushing River") (.prevChainLinkNamed "Flood of Force")
  { WTR.draftCard EVR_038_Y_meta [
    .triggered .onHit false none (some combo) { body := .prim (.banishTopWithPlayPermission .any .untilEndOfNextTurn) } ]
    (some { body := .ifThen combo (.seqL [
      .grant .self_ (.addPower (.const 3)) .thisChainLink,
      .grant .self_ (.grantKeyword .dominate) .thisChainLink ]) .nop })
    with status := .full }

/-- Winds of Eternity can return every owned Hundred Winds from the combat chain on a Combo hit. -/
def EVR_040_B : CardDef :=
  let combo := some (Condition.prevChainLinkNamed "Hundred Winds")
  { WTR.draftCard EVR_040_B_meta [
    .static_ combo .self_ (.addPower (.const 2)),
    .triggered .onHit false none combo {
      body := .prim (.shuffleOwnedCardsOnChain { nameIn := ["Hundred Winds"] }) } ]
    with status := .full }

/-- Choose Twin Twisters' power bonus or the hit effect when playing the card. -/
def twinTwisters (base : CardDef) : CardDef :=
  let next := Effect.grant (.nextAttack .any) (.addPower (.const 1)) .thisCombatChain
  WTR.draftCard base [] (some { modes := [
    { body := .grant .self_ (.grantTrigger .onHit none next) .thisChainLink },
    { body := .grant .self_ (.addPower (.const 1)) .thisChainLink } ] })

/-- Twin Twisters, red. -/
def EVR_047_R : CardDef := { twinTwisters EVR_047_R_meta with status := .full }
/-- Twin Twisters, yellow. -/
def EVR_048_Y : CardDef := { twinTwisters EVR_048_Y_meta with status := .full }
/-- Twin Twisters, blue. -/
def EVR_049_B : CardDef := { twinTwisters EVR_049_B_meta with status := .full }

/-- Potion of Déjà Vu puts all pitched cards on top of the deck in the chosen order. -/
def EVR_185_B : CardDef :=
  { WTR.draftCard EVR_185_B_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .prim .putPitchOnTop } ] with status := .full }

/-- Potion of Luck shuffles hand and arsenal into the deck before the replacement draw. -/
def EVR_187_B : CardDef :=
  { WTR.draftCard EVR_187_B_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .prim .shuffleHandAndArsenalThenDraw } ] with status := .full }

/-- Mask of the Pouncing Lynx may give itself up to banish a small attack and let the player play it. -/
def EVR_037 : CardDef :=
  let filter : CardFilter := { CardFilter.attackAction with maxPower := some 2 }
  let search := Effect.prim (.searchDeck .controller filter (some 1) .banished true (some .thisTurn))
  { WTR.draftCard EVR_037_meta [
    .triggered .onAttackActionHit false none none {
      body := .ifThen .sourceInArena (.may (.destroyThen .self_ search) .nop) .nop } ] with status := .full }

/-- Runic Reclamation rewards destroying its declared aura target. -/
def EVR_104_R : CardDef :=
  { WTR.draftCard EVR_104_R_meta [.triggered .onHitHero false none none {
    targets := [{ kind := .aura .defendingHero }]
    body := .destroyThen (.slot 0) (.prim (.createToken .controller ARC.ARC_112.id 1)) }] with status := .full }

/-- Revel in Runeblood checks other plays, then schedules destruction of all controlled Runechants. -/
def EVR_106_R : CardDef :=
  let runechant := ARC.ARC_112.id
  let cleanup := Effect.prim .destroyControlledRunechants
  { WTR.draftCard EVR_106_R_meta [] (some {
    body := .seqL [
      .ifThen .attackAndOtherNonAttackActionPlayedThisTurn (.prim (.createToken .controller runechant 4)) .nop,
      .onPlayerEndPhase .controller cleanup ] }) with status := .full }

/-- Haze Bending creates a Spectral Shield on the first qualifying destruction that it sees each turn. -/
def EVR_141_B : CardDef :=
  let aura : CardFilter := { subtypes := [.aura], supertypes := [.class_ .illusionist], excludeTypes := [.token] }
  { WTR.draftCard EVR_141_B_meta [
    .triggered (.onSelfOrControlledDestroyed aura) true none none {
      body := .prim (.createToken .controller FabCards.MON.Meta.MON_104_meta.id 1) } ] with status := .full }

/-- Potion of Ironhide improves the defense of attack action cards its controller owns. -/
def EVR_186_B : CardDef :=
  { WTR.draftCard EVR_186_B_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .grant (.allOwnedMatchingCards .controller .attackAction) (.addDefense (.const 1)) .thisTurn } ]
    with status := .full }

/-- Talisman of Balance fills an available arsenal slot when the controller is behind. -/
def EVR_188_B : CardDef :=
  { WTR.draftCard EVR_188_B_meta [
    .triggered .onStartOfEndPhase false none none {
      body := .ifThen .fewerCardsInArsenalThanAnOpponent
        (.seqL [.prim (.destroy .self_), .prim .putTopIntoArsenal]) .nop } ] with status := .full }

/-- Blood on Her Hands declares up to two of each mode, paid for with one Copper per mode. -/
def EVR_055_Y : CardDef :=
  let target := [{ kind := TargetKind.anyWeapon, filter := { subtypes := [.oneHanded] } }]
  let copper : CardFilter := { nameIn := ["Copper"] }
  let attack := ModScope.attacksWithWeapon (.slot 0)
  let play : EffectDef := {
    countedModes := some { payment := .destroyPermanents copper, repeatLimit := 2 }
    modes := [
      { label := some "Power", targets := target, body := .grant attack (.addPower (.const 1)) .thisTurn },
      { label := some "Go Again", targets := target, body := .grant attack (.grantKeyword .goAgain) .thisTurn },
      { label := some "Attack twice", targets := target, body := .grant (.obj (.slot 0)) .allowSecondWeaponAttack .thisTurn } ] }
  let front := { EVR_055_Y_meta.front with
    keywords := .goAgain :: EVR_055_Y_meta.front.keywords
    playEffect := some play }
  { EVR_055_Y_meta with front, status := .partial }

/-- Shatter gives the targeted two-handed weapon an optional equipment destruction replacement. -/
def EVR_054_Y : CardDef :=
  { WTR.draftCard EVR_054_Y_meta [] (some {
    targets := [{ kind := .anyWeapon, filter := { subtypes := [.twoHanded] } }]
    body := .grant .targetedWeaponAttacks .weaponDamageMayShatter .thisTurn })
    with status := .partial }

/-- Oath of Steel puts a counter on each attacking weapon and clears the counters at end phase. -/
def EVR_056_R : CardDef :=
  let counter := Effect.prim (.addCounter .triggerAttackSource .plusOnePower (.const 1))
  { WTR.draftCard EVR_056_R_meta [] (some { body := .seqL [
      .onWeaponAttackThisTurn counter,
      .prim (.clearWeaponCounters .plusOnePower true) ] }) with status := .full }

/-- Shimmers of Silver improves the first qualifying Illusionist aura weapon attack it observes. -/
def EVR_140_B : CardDef :=
  let auraWeapon : CardFilter :=
    { types := [.weapon], subtypes := [.aura], supertypes := [.class_ .illusionist] }
  { WTR.draftCard EVR_140_B_meta [.triggered (.onWeaponAttack auraWeapon) true none none {
    body := .prim (.addCounter .triggerAttackSource .plusOnePower (.const 1)) }] with status := .full }

/-- Amulet of Assertiveness grants a hit ability to the declared attack when activated with four cards. -/
def EVR_176_Y : CardDef :=
  let reward := Effect.prim (.banishTopWithPlayPermission .attackAction .thisTurn)
  { WTR.draftCard EVR_176_Y_meta [
    .activated .attackReaction false {} [{ cost := .destroySelf }] (some (.handCountAtLeast 4)) false {
      targets := [{ kind := .anyAttack }]
      body := .grant (.obj (.slot 0)) (.grantTrigger .onHit none reward) .thisChainLink } ]
    with status := .full }

/-- Talisman of Warfare destroys all arsenals after its controller deals exactly two damage. -/
def EVR_193_Y : CardDef :=
  { WTR.draftCard EVR_193_Y_meta [.triggered (.onControlledSourceDamagesOpponentFor 2) false none none {
      body := .seqL [.prim (.destroy .self_), .prim .destroyAllArsenals] }] with status := .full }

/-- Valda turns opposing draws into Seismic Surges and rewards three at her turn start. -/
def valdaSeismicSurges (base : CardDef) : CardDef :=
  let surge := WTR.WTR_075.id
  let condition := Condition.controlledPermanentCountGe { nameIn := ["Seismic Surge"] } 3
  WTR.draftCard base [
      .triggered .onOpponentDrawsInActionPhase false none none { body := .prim (.createToken .controller surge 1) },
      .triggered .onStartOfTurn false none none {
        body := .ifThen condition
          (.grant (.allOwnedMatchingCards .controller { keywords := [.crush] }) (.grantKeyword .dominate) .thisTurn)
          .nop } ]

/-- Valda Brightaxe. -/
def EVR_019 : CardDef := { valdaSeismicSurges EVR_019_meta with status := .full }

/-- Earthlore Bounty gains Seismic Surges for the cards actually drawn from an action card effect. -/
def EVR_020 : CardDef :=
  { WTR.draftCard EVR_020_meta [
    .triggered .onDrawFromActionCard false none none { body := .prim (.createToken .controller WTR.WTR_075.id 1) } ]
    with status := .full }

/-- Amulet of Echoes makes a hero discard after repeated card names have been played. -/
def EVR_177_B : CardDef :=
  { WTR.draftCard EVR_177_B_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      targets := [{ kind := .heroWithRepeatedCardPlay }]
      body := .prim (.discardChoice (.ownerOfSlot 0) .any (.const 2)) } ] with status := .full }

/-- Cash Out creates one Silver for each permanent destroyed as its optional additional cost. -/
def EVR_158_B : CardDef :=
  let equipment : PermanentCostFilter := { filter := { anyTypes := [.weapon, .equipment] } }
  let item : PermanentCostFilter := { filter := { subtypes := [.item] }, requiresCardObject := true }
  { WTR.draftCard EVR_158_B_meta [] (some {
    extraCosts := [{ cost := .destroyAnyPermanents [equipment, item], optional := true }]
    body := .prim (.createTokenAmount .controller EVR_195.id .permanentsDestroyedForPlay) }) with status := .full }

/-- Knick Knack searches once plus one time for each complete group of destroyed treasure. -/
def EVR_159_R : CardDef :=
  let groups : List (CardFilter × Nat) :=
    [({ nameIn := ["Copper"] }, 4), ({ nameIn := ["Silver"] }, 2), (.gold, 1)]
  let treasure := groups.map fun (filter, _) => ({ filter } : PermanentCostFilter)
  let deckFilter : CardFilter := { anyNameContains := ["Amulet", "Potion", "Talisman"] }
  let searches := NumExpr.destroyedPermanentGroupsForPlay groups 1
  { WTR.draftCard EVR_159_R_meta [] (some {
    extraCosts := [{ cost := .destroyAnyPermanents treasure, optional := true }]
    body := .prim (.searchDeck .controller deckFilter (some 1) .arena false none (repetitions := some searches)) })
    with status := .full }

/-- Crown of Reflection can replace a destroyed Illusionist Aura with a cheaper one from hand. -/
def EVR_137 : CardDef :=
  let aura : CardFilter := { subtypes := [.aura], supertypes := [.class_ .illusionist] }
  { WTR.draftCard EVR_137_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some .controllerActionPhase) false {
      targets := [{ kind := .permanent .controller, filter := aura }]
      body := .prim (.destroyCards .controller (.replaceFromHand (.slot 0) aura)) } ] with status := .full }

/-- Scour targets a hero and exactly X of their Aura tokens or Auras with printed cost zero. -/
def EVR_124_B : CardDef :=
  { WTR.draftCard EVR_124_B_meta [] (some {
    targets := [{ kind := .hero }]
    variablePlayTargets := some .zeroCostAurasOfTargetHero
    body := .prim (.arcaneDamageToMany .afterDestroyingDeclaredAuras) }) with status := .full }

/-- Amulet of Ignition reduces the next ability cost if used before any card play or activation. -/
def EVR_179_Y : CardDef :=
  { WTR.draftCard EVR_179_Y_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some .noCardPlayOrActivationThisTurn) false {
      body := .grant (.player .controller) (.discountNextActivation 1) .thisTurn } ] with status := .full }

/-- Destroy the amulet in response to a public lethal threat and prevent the next point of damage. -/
def EVR_180_B : CardDef :=
  { WTR.draftCard EVR_180_B_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some .controllerThreatenedWithLethalDamage) false {
      body := .prim (.preventNextDamage .controller (.const 1) .thisTurn) } ] with status := .partial }

/-- Amulet of Oblation grants a replacement for the next graveyard move of the target card. -/
def EVR_181_B : CardDef :=
  { WTR.draftCard EVR_181_B_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some .cardEnteredGraveyardThisTurn) false {
      targets := [{ kind := .attackAction }]
      body := .grant (.obj (.slot 0)) .putOnDeckBottomInsteadOfGraveyard .thisTurn } ] with status := .full }

/-- Life of the Party receives every mode if its Crazy Brew alternative cost was paid. -/
def lifeOfTheParty (base : CardDef) : CardDef :=
  let brew : CardFilter := { nameIn := ["Crazy Brew"] }
  let modes := EffectList.ofList [
    .grant .self_ (.grantTrigger .onHit none (.prim (.gainLife .controller (.const 2)))) .thisChainLink,
    .grant .self_ (.addPower (.const 2)) .thisChainLink,
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink ]
  WTR.draftCard base [
    .triggered .onPlay false none none {
      body := .ifThen .resourceAlternativePaid (.seq modes) (.randomOne modes) }
  ] (some { discardInsteadOfResources := some brew, permanentsInsteadOfResources := [(brew, 1)] })

/-- Red Life of the Party. -/
def EVR_161_R : CardDef := { lifeOfTheParty EVR_161_R_meta with status := .full }

/-- Yellow Life of the Party. -/
def EVR_162_Y : CardDef := { lifeOfTheParty EVR_162_Y_meta with status := .full }

/-- Blue Life of the Party. -/
def EVR_163_B : CardDef := { lifeOfTheParty EVR_163_B_meta with status := .full }

/-- Talisman of Featherfoot rewards an exact one-power gain during the Reaction Step. -/
def EVR_190_Y : CardDef :=
  { WTR.draftCard EVR_190_Y_meta [
      .triggered .onControlledAttackGainsOnePowerInReaction false none none {
        body := .seqL [
          .prim (.destroy .self_),
          .grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink ] }] with status := .full }

/-- A one-resource pitch destroys the Talisman and produces three resources. -/
def EVR_191_Y : CardDef :=
  { WTR.draftCard EVR_191_Y_meta [
    .static_ none .self_ .replaceOneResourcePitch ] with status := .partial }

/-- Talisman of Cremation names a card when its controller pays to play from their banished zone. -/
def EVR_189_B : CardDef :=
  { WTR.draftCard EVR_189_B_meta [.triggered .onPlayCardFromBanished false none none {
    body := .seqL [.prim (.destroy .self_), .prim (.banishNamedOpposingGraveyardCards none)] }] with status := .full }

/-- This Round's on Me draws for each hero and weakens attacks targeting its controller. -/
def EVR_160_B : CardDef :=
  { WTR.draftCard EVR_160_B_meta [] (some { body := .seqL [
      .prim .drawForEachHero,
      .grant (.attacksTargetingHero .controller) (.addPower (.const (-1))) .untilStartOfNextTurn ] })
    with status := .full }

/-- Talisman of Tithes replaces a draw for an opponent during its controller's action phase. -/
def EVR_192_B : CardDef :=
  { WTR.draftCard EVR_192_B_meta [
    .static_ none .self_ (.reduceOpposingActionPhaseDraw 1) ] with status := .full }

/-- The controller may remove a steam counter at the start of their action phase to keep the item. -/
def maintainSteamItem : Ability :=
  let destroy := Effect.prim (.destroy .self_)
  let remove := Effect.prim (.removeCounter .self_ .steam (.const 1))
  .triggered .onStartOfActionPhase false none none {
    body := .ifThen (.sourceCounterLt .steam 1) destroy (.chooseOneL [remove, destroy]) }

/-- Dissolution Sphere prevents an event that would deal exactly one damage to its controller. -/
def EVR_069_Y : CardDef :=
  { EVR_069_Y_meta with
    front := { EVR_069_Y_meta.front with entryCounters := [(.steam, 1)], abilities :=
      [maintainSteamItem, .static_ none .self_ (.preventExactDamage 1)] }
    status := .full }

/-- Micro-processor tracks each activation separately and restores the first action point spent each turn. -/
def EVR_070_B : CardDef :=
  let action (body : Effect) := Ability.activated .action true { actionPoints := 1 } [] none false { body }
  { WTR.draftCard EVR_070_B_meta [
      action (.prim (.opt .controller 1)),
      action (.seqL [.prim (.draw .controller (.const 1)), .prim (.putHandOnDeck .controller .top)]),
      action (.prim (.banishTopDeck .controller 1 false)),
      .triggered .onSelfActivateAbility true none none { body := .prim (.gainAP .controller (.const 1)) }] with
    status := .full }

/-- Signal Jammer applies the same non-attack action card limit to each hero. -/
def EVR_071_B : CardDef :=
  { EVR_071_B_meta with
    front := { EVR_071_B_meta.front with entryCounters := [(.steam, 1)], abilities :=
      [maintainSteamItem, .static_ none .self_ (.limitNonAttackActionCards 1)] }
    status := .full }

/-- Teklo Pounder spends at most one steam counter per turn on the exact boosted attack action. -/
def EVR_072_B : CardDef :=
  let empower := Effect.seqL [
    .prim (.removeCounter .self_ .steam (.const 1)),
    .grant .playedCard (.addPower (.const 2)) .thisChainLink ]
  { EVR_072_B_meta with
    front := { EVR_072_B_meta.front with entryCounters := [(.steam, 3)], abilities :=
      [ .triggered (.onCountersEmptied .steam) false none none { body := .prim (.destroy .self_) },
        .triggered .onBoostAttack true none none {
          body := .ifThen .sourceInArena (.ifThen (.sourceCounterLt .steam 1) .nop empower) .nop } ] }
    status := .full }

/-- Play Pry on any hero, who chooses which cards to reveal during the caster's turn. -/
def pry (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .prim (.revealHandSubset (.ownerOfSlot 0) amount true .bottomAndRedraw) })

/-- Pry, red. -/
def EVR_128_R : CardDef := { pry EVR_128_R_meta 3 with status := .full }

/-- Pry, yellow. -/
def EVR_129_Y : CardDef := { pry EVR_129_Y_meta 2 with status := .full }

/-- Pry, blue. -/
def EVR_130_B : CardDef := { pry EVR_130_B_meta 1 with status := .full }

/-- Bingo's hit reward depends on the single card the defending hero reveals. -/
def EVR_156_R : CardDef :=
  { WTR.draftCard EVR_156_R_meta [.triggered .onHitHero false none none {
    body := .prim (.revealHandSubset .defendingHero 1 false .attackOrNonAttack) }] with status := .full }

/-- Helm of Sharp Eye opens the banished top card as a play option for the current chain. -/
def EVR_053 : CardDef :=
  { WTR.draftCard EVR_053_meta [
    .activated .attackReaction false { resources := 1 } [{ cost := .destroySelf }]
      (some .weaponAttackAboveDoubleBase) false { body := .prim (.banishTopWithPlayPermission .any .thisCombatChain) }] with
    status := .full }

/-- Sigil of Parapets observes every Wizard card its controller plays while it is defending. -/
def EVR_122_B : CardDef :=
  { WTR.draftCard EVR_122_B_meta [
    .triggered (.onPlayCardWhileDefending { supertypes := [.class_ .wizard] }) false none none {
      body := .grant .self_ (.addDefense (.const 2)) .thisCombatChain }] with status := .full }

/-- Amulet of Havencall can add a Rally the Rearguard from the deck to the active chain link. -/
def EVR_178_B : CardDef :=
  { WTR.draftCard EVR_178_B_meta [
    .activated .defenseReaction false {} [{ cost := .destroySelf }] (some (.handCountEq 0)) false {
      body := .prim (.searchDeck .controller { nameIn := ["Rally the Rearguard"] }
        (some 1) .combatChain false none) }] with status := .full }

/-- Kraken's Aethervein draws according to the damage dealt by this use of its ability. -/
def EVR_121 : CardDef :=
  let previous : VarId := ⟨0⟩
  { WTR.draftCard EVR_121_meta [
    .activated .instant true { resources := 3 } [] none false {
      targets := [{ kind := .opposingHero }]
      body := .bindNumber previous .sourceArcaneDamage (.seqL [
        .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)),
        .prim (.draw .controller (.sourceArcaneDamageSince previous)) ]) }] with status := .full }

/-- Aether Wildfire's off-turn damage increases arcane damage from either player's action cards. -/
def EVR_123_R : CardDef :=
  let previous : VarId := ⟨0⟩
  let bonus := Effect.grant (.allMatchingCards { types := [.action] })
    (.addArcaneDamageFromMatching (.sourceArcaneDamageSince previous)) .thisTurn
  { WTR.draftCard EVR_123_R_meta [] (some {
      targets := [{ kind := .opposingHero }]
      body := .bindNumber previous .sourceArcaneDamage (.seqL [
        .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 4)),
        .ifThen .opposingTurn bonus .nop ]) }) with status := .full }

/-- Shared rules for Iyslander's young and adult hero cards. -/
def iyslander (base : CardDef) : CardDef :=
  let blueAction : CardFilter := { types := [.action], excludeSubtypes := [.attack], color := some .blue }
  let ice : CardFilter := { supertypes := [.talent .ice] }
  WTR.draftCard base [
    .static_ none .self_ (.playArsenalAsInstantOffTurn blueAction),
    .triggered (.onPlayCard ice) false none (some .opposingTurn) {
      body := .prim (.createToken .turnPlayer FabCards.ELE.Meta.ELE_111_meta.id 1) } ]

/-- The young Iyslander from Everfest. -/
def EVR_120 : CardDef := { iyslander EVR_120_meta with status := .full }

/-- Steadfast wards off damage from one chosen source for the rest of the turn. -/
def steadfast (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.shieldDamageFromChosenSource .controller amount) })

/-- Steadfast, red. -/
def EVR_033_R : CardDef := { steadfast EVR_033_R_meta 6 with status := .full }

/-- Steadfast, yellow. -/
def EVR_034_Y : CardDef := { steadfast EVR_034_Y_meta 5 with status := .full }

/-- Steadfast, blue. -/
def EVR_035_B : CardDef := { steadfast EVR_035_B_meta 4 with status := .full }

/-- Even Bigger Than That! checks combat damage to play and total damage to resolve. -/
def evenBiggerThanThat (base : CardDef) (opt : Nat) : CardDef :=
  let card := WTR.draftCard base [] (some { body := .seqL [
    .prim (.opt .controller opt), .prim (.revealTopForDamageReward WTR.WTR_225.id)] })
  { card with front := { card.front with playRequirement := some .dealtPhysicalDamageThisTurn } }

/-- Even Bigger Than That!, red. -/
def EVR_173_R : CardDef := { evenBiggerThanThat EVR_173_R_meta 3 with status := .full }

/-- Even Bigger Than That!, yellow. -/
def EVR_174_Y : CardDef := { evenBiggerThanThat EVR_174_Y_meta 2 with status := .full }

/-- Even Bigger Than That!, blue. -/
def EVR_175_B : CardDef := { evenBiggerThanThat EVR_175_B_meta 1 with status := .full }

/-- A live Passing Mirage suppresses Phantasm on the controller's first Illusionist attack. -/
def EVR_142_B : CardDef :=
  { WTR.draftCard EVR_142_B_meta [
      .static_ none .self_ (.suppressPhantasmOnFirstAttackSupertype (.class_ .illusionist)) ]
    with status := .full }

/-- Pierce Reality gives the first Illusionist attack action its bonus while this aura is active. -/
def EVR_143_B : CardDef :=
  { WTR.draftCard EVR_143_B_meta [
    .static_ none .self_ (.firstAttackActionOfSupertypePower (.class_ .illusionist) 2) ] with status := .full }

/-- Look at the chosen opponent's hand, name a card, and sample with replacement. -/
def pickACard (base : CardDef) (reveals : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .opposingHero }]
    body := .prim (.randomHandMove (.ownerOfSlot 0) reveals (.guessNamedCard EVR_195.id)) })

/-- Pick a Card, Any Card, red. -/
def EVR_167_R : CardDef := { pickACard EVR_167_R_meta 4 with status := .full }

/-- Pick a Card, Any Card, yellow. -/
def EVR_168_Y : CardDef := { pickACard EVR_168_Y_meta 3 with status := .full }

/-- Pick a Card, Any Card, blue. -/
def EVR_169_B : CardDef := { pickACard EVR_169_B_meta 2 with status := .full }

/-- Nerves of Steel restores chest armor and protects equipment defending small attacks. -/
def EVR_023_B : CardDef :=
  let chest : CardFilter := { types := [.equipment], subtypes := [.chest] }
  { WTR.draftCard EVR_023_B_meta [
      .triggered .onEnterArena false none none {
        body := .prim (.choosePermanentCounterRemoval .controller .minusOneDefense chest (optional := false)) },
      .static_ none .self_ (.suppressEquipmentWearAtAttackPower 2),
      .triggered .onControllerDamaged false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Genis offers the other heroes a hand exchange, earning Silver or a card. -/
def EVR_085 : CardDef :=
  { WTR.draftCard EVR_085_meta [
      .activated .action true { actionPoints := 1, resources := 2 } [] none true {
        body := .prim (.privateCardMove (.cycleOtherHeroes EVR_195.id)) } ]
    with status := .full }

/-- Silver Palms lets a lower-life turn player draw and creates Silver if they do. -/
def EVR_086 : CardDef :=
  { WTR.draftCard EVR_086_meta [
      .triggered .onOpponentStartOfTurn false none none {
        body := .ifThen (.compareLifeToHero .turnPlayer .gt)
          (.prim (.privateCardMove (.offerDrawForToken .turnPlayer EVR_195.id))) .nop } ]
    with status := .full }

/-- Swarming Gloomveil gains effects for the auras its controller played or created this turn. -/
def EVR_105_R : CardDef :=
  { WTR.draftCard EVR_105_R_meta [
      .static_ (some (.auraActivityAtLeast 1)) .self_ (.grantKeyword .goAgain),
      .static_ (some (.auraActivityAtLeast 2)) .self_ (.addPower (.const 1)),
      .triggered .onHitHero false none (some (.auraActivityAtLeast 3)) {
        body := .grant (.player .defendingHero) .denyArcanePreventionFromController .thisTurn } ]
    with status := .full }

/-- Bravo can reveal all three elemental talents to prepare the next high-cost attack. -/
def EVR_017 : CardDef :=
  let attack := { CardFilter.attackAction with minCost := some 3 }
  let reward := HandRevealFollowUp.talentCoverageAttackBonus [.earth, .ice, .lightning] attack 2 [.dominate, .goAgain]
  { WTR.draftCard EVR_017_meta [
      .triggered .onStartOfTurn false none none {
        body := .prim (.revealHandSubset .controller 3 false reward) } ] with status := .full }

/-- Implemented Everfest card rules over the generated metadata. -/
def overrides : List CardDef :=
  [EVR_017, EVR_105_R, EVR_124_B, EVR_137, EVR_158_B, EVR_159_R, EVR_179_Y,
  EVR_023_B, EVR_085, EVR_086,
  EVR_167_R, EVR_168_Y, EVR_169_B,
  EVR_142_B, EVR_143_B,
  EVR_033_R, EVR_034_Y, EVR_035_B,
  EVR_173_R, EVR_174_Y, EVR_175_B,
  EVR_104_R,
  EVR_069_Y, EVR_070_B, EVR_071_B, EVR_072_B,
  EVR_128_R, EVR_129_Y, EVR_130_B, EVR_156_R,
  EVR_053, EVR_122_B, EVR_178_B,
  EVR_121, EVR_123_R,
  EVR_120,
  EVR_161_R, EVR_162_Y, EVR_163_B, EVR_177_B, EVR_180_B, EVR_181_B, EVR_189_B, EVR_190_Y, EVR_191_Y,
  EVR_160_B, EVR_192_B,
  EVR_019, EVR_020, EVR_037, EVR_106_R, EVR_141_B, EVR_186_B, EVR_188_B,
  EVR_055_Y, EVR_054_Y, EVR_056_R, EVR_140_B, EVR_176_Y, EVR_193_Y,
  EVR_038_Y, EVR_040_B, EVR_047_R, EVR_048_Y, EVR_049_B, EVR_185_B, EVR_187_B,
  EVR_002_R, EVR_039_Y, EVR_041_R, EVR_042_Y, EVR_043_B, EVR_144_R, EVR_145_Y, EVR_146_B,
  EVR_001, EVR_005_R, EVR_006_Y, EVR_007_B, EVR_022_B,
  EVR_073_R, EVR_074_Y, EVR_075_B, EVR_157_R, EVR_184_B,
  EVR_050_R, EVR_051_Y, EVR_052_B, EVR_057_R, EVR_058_Y, EVR_059_B,
  EVR_063_R, EVR_064_Y, EVR_065_B, EVR_090_Y,
  EVR_087, EVR_089_B, EVR_094_R, EVR_095_Y, EVR_096_B, EVR_097_R, EVR_098_Y, EVR_099_B,
  EVR_150_R, EVR_151_Y, EVR_152_B,
  EVR_088_R,
  EVR_060_R, EVR_061_Y, EVR_062_B,
  EVR_066_R,EVR_067_Y,EVR_068_B,EVR_164_R,EVR_165_Y,EVR_166_B,EVR_170_R,EVR_171_Y,EVR_172_B,
  EVR_076_R, EVR_077_Y, EVR_078_B, EVR_079_R, EVR_080_Y, EVR_081_B,
  EVR_103, EVR_107_R, EVR_108_Y, EVR_109_B, EVR_131_R, EVR_132_Y, EVR_133_B,
  EVR_134_R, EVR_135_Y, EVR_136_B, EVR_138_R, EVR_139_R, EVR_182_B, EVR_183_B,
  EVR_082_R, EVR_083_Y, EVR_084_B,
  EVR_147_R, EVR_148_Y, EVR_149_B,
  EVR_125_R, EVR_126_Y, EVR_127_B,
  EVR_110_R, EVR_111_Y, EVR_112_B, EVR_113_R, EVR_114_Y, EVR_115_B,
  EVR_116_R, EVR_117_Y, EVR_118_B,
  EVR_091_R, EVR_092_Y, EVR_093_B,
  EVR_100_R, EVR_101_Y, EVR_102_B,
  EVR_000_B, EVR_003_B, EVR_004_R, EVR_008_R, EVR_009_Y, EVR_010_B, EVR_011_R, EVR_012_Y, EVR_013_B,
   EVR_014_R, EVR_015_Y, EVR_016_B, EVR_018, EVR_021_R, EVR_024_R, EVR_025_Y, EVR_026_B,
   EVR_027_R, EVR_028_Y, EVR_029_B,
   EVR_030_R, EVR_031_Y, EVR_032_B, EVR_044_R, EVR_045_Y, EVR_046_B, EVR_155, EVR_195]

/-- Logical cards first printed in Everfest. -/
def evrCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.EVR

end
