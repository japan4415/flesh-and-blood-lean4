module

public import FabCards.DYN.Meta
public import FabCards.WTR
public import FabCards.ARC
public import FabCards.CRU
public import FabCards.EVR
public import FabCards.MON
public import FabCards.UPR

@[expose] public section

namespace FabCards.DYN

open Fab FabCards.DYN.Meta

/-- Steelbraid Buckler uses the standard off-hand defense and Temper rules. -/
def DYN_027 : CardDef := { DYN_027_meta with status := .full }

/-- Felling Swing increases one future axe attack. -/
def fellingSwing (base : CardDef) (power : Nat) : CardDef :=
  let axe := { CardFilter.weaponAttack with subtypes := [.axe] }
  WTR.draftCard base [] (some { body := .grant (.nextAttack axe) (.addPower (.const power)) .thisTurn })

/-- Red Felling Swing. -/
def DYN_082_R : CardDef := { fellingSwing DYN_082_R_meta 6 with status := .full }

/-- Yellow Felling Swing. -/
def DYN_083_Y : CardDef := { fellingSwing DYN_083_Y_meta 5 with status := .full }

/-- Blue Felling Swing. -/
def DYN_084_B : CardDef := { fellingSwing DYN_084_B_meta 4 with status := .full }

/-- Spell Fray Tiara uses the standard Spellvoid rule. -/
def DYN_236 : CardDef := { DYN_236_meta with status := .full }

/-- Destroy the blessing when its controller's turn begins, then resolve its reward. -/
def blessing (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfTurn false none none {
    body := .seqL [.prim (.destroy .self_), reward] }]

/-- A blessing grants power to the next qualifying attack, including weapon attacks. -/
def attackBlessing (base : CardDef) (filter : CardFilter) (power : Nat) : CardDef :=
  blessing base (.grant (.nextAttack filter) (.addPower (.const power)) .thisTurn)

/-- A blessing creates the stated number of tokens as its reward. -/
def tokenBlessing (base : CardDef) (token : CardId) (amount : Nat) : CardDef :=
  blessing base (.prim (.createToken .controller token amount))

/-- Grant power when the random discard paid for this attack meets the threshold. -/
def madcapMuscle (base : CardDef) : CardDef :=
  WTR.draftCard base [] (some {
    extraCosts := [{ cost := .discardRandom 1 }]
    body := .ifThen (.lastDiscardedMatches WTR.power6Filter)
      (.grant .self_ (.addPower (.const 3)) .thisChainLink) .nop })

/-- Use the previous attack's name to determine the bonus on this chain link. -/
def tigerCombo (base : CardDef) (power : Nat) (goAgain : Bool) : CardDef :=
  let powerBonus := Effect.grant .self_ (.addPower (.const power)) .thisChainLink
  let effect := if goAgain then
    Effect.seqL [powerBonus, .grant .self_ (.grantKeyword .goAgain) .thisChainLink]
    else powerBonus
  WTR.comboAttack base "Crouching Tiger" effect

/-- Red Blessing of Savagery. -/
def DYN_013_R : CardDef := { attackBlessing DYN_013_R_meta WTR.power6Filter 3 with status := .full }

/-- Yellow Blessing of Savagery. -/
def DYN_014_Y : CardDef := { attackBlessing DYN_014_Y_meta WTR.power6Filter 2 with status := .full }

/-- Blue Blessing of Savagery. -/
def DYN_015_B : CardDef := { attackBlessing DYN_015_B_meta WTR.power6Filter 1 with status := .full }

/-- Red Madcap Charger. -/
def DYN_016_R : CardDef := { WTR.breakneckBattery DYN_016_R_meta with status := .full }

/-- Yellow Madcap Charger. -/
def DYN_017_Y : CardDef := { WTR.breakneckBattery DYN_017_Y_meta with status := .full }

/-- Blue Madcap Charger. -/
def DYN_018_B : CardDef := { WTR.breakneckBattery DYN_018_B_meta with status := .full }

/-- Red Madcap Muscle. -/
def DYN_019_R : CardDef := { madcapMuscle DYN_019_R_meta with status := .full }

/-- Yellow Madcap Muscle. -/
def DYN_020_Y : CardDef := { madcapMuscle DYN_020_Y_meta with status := .full }

/-- Blue Madcap Muscle. -/
def DYN_021_B : CardDef := { madcapMuscle DYN_021_B_meta with status := .full }

/-- Red Pouncing Qi. -/
def DYN_056_R : CardDef := { tigerCombo DYN_056_R_meta 1 true with status := .full }

/-- Yellow Pouncing Qi. -/
def DYN_057_Y : CardDef := { tigerCombo DYN_057_Y_meta 1 true with status := .full }

/-- Blue Pouncing Qi. -/
def DYN_058_B : CardDef := { tigerCombo DYN_058_B_meta 1 true with status := .full }

/-- Red Qi Unleashed. -/
def DYN_059_R : CardDef := { tigerCombo DYN_059_R_meta 4 false with status := .full }

/-- Yellow Qi Unleashed. -/
def DYN_060_Y : CardDef := { tigerCombo DYN_060_Y_meta 4 false with status := .full }

/-- Blue Qi Unleashed. -/
def DYN_061_B : CardDef := { tigerCombo DYN_061_B_meta 4 false with status := .full }

/-- Red Blessing of Steel. -/
def DYN_073_R : CardDef := { attackBlessing DYN_073_R_meta .weaponAttack 3 with status := .full }

/-- Yellow Blessing of Steel. -/
def DYN_074_Y : CardDef := { attackBlessing DYN_074_Y_meta .weaponAttack 2 with status := .full }

/-- Blue Blessing of Steel. -/
def DYN_075_B : CardDef := { attackBlessing DYN_075_B_meta .weaponAttack 1 with status := .full }

/-- Red Blessing of Occult. -/
def DYN_179_R : CardDef := { tokenBlessing DYN_179_R_meta ⟨"ARC_112"⟩ 3 with status := .full }

/-- Yellow Blessing of Occult. -/
def DYN_180_Y : CardDef := { tokenBlessing DYN_180_Y_meta ⟨"ARC_112"⟩ 2 with status := .full }

/-- Blue Blessing of Occult. -/
def DYN_181_B : CardDef := { tokenBlessing DYN_181_B_meta ⟨"ARC_112"⟩ 1 with status := .full }

/-- Red Blessing of Spirits. -/
def DYN_218_R : CardDef := { tokenBlessing DYN_218_R_meta ⟨"MON_104"⟩ 3 with status := .full }

/-- Yellow Blessing of Spirits. -/
def DYN_219_Y : CardDef := { tokenBlessing DYN_219_Y_meta ⟨"MON_104"⟩ 2 with status := .full }

/-- Blue Blessing of Spirits. -/
def DYN_220_B : CardDef := { tokenBlessing DYN_220_B_meta ⟨"MON_104"⟩ 1 with status := .full }

/-- On entry, optionally banish an opposing Aura for this permanent's stay in the arena. -/
def tranquilPassing (base : CardDef) (maximumCost : Nat) : CardDef :=
  let target : TargetSpec := {
    kind := .anyAura
    filter := { maxCost := some maximumCost, tokensIgnoreMaxCost := true }
    minCount := 0 }
  WTR.draftCard base [
    .triggered .onEnterArena false none none {
      targets := [target]
      body := .prim (.banishedCardEffect (.untilAuraLeaves (.slot 0) maximumCost)) }]

/-- Red Tranquil Passing. -/
def DYN_221_R : CardDef := { tranquilPassing DYN_221_R_meta 3 with status := .full }

/-- Yellow Tranquil Passing. -/
def DYN_222_Y : CardDef := { tranquilPassing DYN_222_Y_meta 2 with status := .full }

/-- Blue Tranquil Passing. -/
def DYN_223_B : CardDef := { tranquilPassing DYN_223_B_meta 1 with status := .full }

/-- Imperial Ledger shuffles into the owner's deck as its activation cost. -/
def DYN_241_R : CardDef :=
  { WTR.draftCard DYN_241_R_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .putSelfOnDeckBottom true }] none false {
        body := .ifThen (.controllerHasTalent .royal)
          (.prim (.createToken .controller DYN_243_meta.id 1))
          (.prim (.createToken .controller CRU.CRU_197.id 1)) }]
    with status := .full }

/-- Gold is spent before its draw effect resolves. -/
def DYN_243 : CardDef := { WTR.draftCard DYN_243_meta [
    .activated .action false { actionPoints := 1, resources := 2 }
      [{ cost := .destroySelf }] none true { body := .prim (.draw .controller (.const 1) .goldTokenAbility) }]
  with status := .full }

/-- Ponder destroys itself and draws a card at the start of its controller's end phase. -/
def DYN_244 : CardDef := { WTR.draftCard DYN_244_meta [
    .triggered .onStartOfEndPhase false none none { body := .seqL [
      .prim (.destroy .self_), .prim (.draw .controller (.const 1)) ] }] with status := .full }

/-- Spellbane Aegis uses printed Spellvoid. -/
def DYN_246 : CardDef := { DYN_246_meta with status := .full }

/-- Puncture gives a qualifying weapon attack both power and Piercing 1. -/
def puncture (base : CardDef) (power : Int) : CardDef :=
  let target := ModScope.obj (.slot 0)
  WTR.draftCard base [] (some {
    targets := [{ kind := .weaponAttack, filter := { anySubtypes := [.sword, .dagger] } }]
    body := .seqL [.grant target (.addPower (.const power)) .thisChainLink,
      .grant target (.grantKeyword (.piercing 1)) .thisChainLink] })

/-- Puncture, red. -/
def DYN_079_R : CardDef := { puncture DYN_079_R_meta 3 with status := .full }

/-- Puncture, yellow. -/
def DYN_080_Y : CardDef := { puncture DYN_080_Y_meta 2 with status := .full }

/-- Puncture, blue. -/
def DYN_081_B : CardDef := { puncture DYN_081_B_meta 1 with status := .full }

/-- Tearing Shuko boosts the next Crouching Tiger its controller plays this turn. -/
def DYN_046 : CardDef :=
  { WTR.draftCard DYN_046_meta [.activated .instant false {} [{ cost := .destroySelf }] none false {
    body := .grant (.nextCardPlayed { nameIn := ["Crouching Tiger"] }) (.addPower (.const 2)) .thisTurn }] with status := .full }

/-- Pay Day checks contract completions when it resolves. -/
def DYN_123_B : CardDef :=
  { WTR.draftCard DYN_123_B_meta [] (some {
    body := .ifThen .completedContractThisTurn (.prim (.createToken .controller FabCards.EVR.EVR_195.id 4)) .nop }) with status := .full }

/-- Grant Go Again and the color-specific Piercing value to the next sword or dagger attack. -/
def precisionPress (base : CardDef) (piercing : Nat) : CardDef :=
  let scope := ModScope.nextAttack { CardFilter.weaponAttack with anySubtypes := [.sword, .dagger] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.grantKeyword .goAgain) .thisTurn,
    .grant scope (.grantKeyword (.piercing piercing)) .thisTurn ] })

/-- Precision Press, red. -/
def DYN_076_R : CardDef := { precisionPress DYN_076_R_meta 3 with status := .full }

/-- Precision Press, yellow. -/
def DYN_077_Y : CardDef := { precisionPress DYN_077_Y_meta 2 with status := .full }

/-- Precision Press, blue. -/
def DYN_078_B : CardDef := { precisionPress DYN_078_B_meta 1 with status := .full }

/-- A Contract creates Silver per qualifying banish while this attack remains on the chain. -/
def banishContract (base : CardDef) (filter : ContractBanishFilter) (onHit : Prim) : CardDef :=
  WTR.draftCard base [
    .triggered (.onCompleteBanishContract filter) false none none {
      body := .prim (.createToken .controller FabCards.EVR.EVR_195.id 1) },
    .triggered .onHitHero false none none { body := .prim onHit } ]

/-- Common Contract attacks banish one card from the deck of the hero they hit. -/
def contractAttack (base : CardDef) (filter : ContractBanishFilter) : CardDef :=
  banishContract base filter (.banishTopDeck .defendingHero 1 false)

/-- Leave No Witnesses banishes the hit hero's deck top and up to one card from their arsenal. -/
def DYN_120_R : CardDef :=
  { banishContract DYN_120_R_meta (.matching { color := some .red })
    (.arsenalEffect (.banishWithDeckTop .defendingHero)) with status := .full }

/-- Eradicate banishes as many cards as its attack damage, rewarding each yellow card. -/
def DYN_119_Y : CardDef :=
  { banishContract DYN_119_Y_meta (.matching { color := some .yellow }) .banishTopDeckForAttackDamage
    with status := .full }

/-- Plunder the Poor, red. -/
def DYN_124_R : CardDef :=
  { contractAttack DYN_124_R_meta (.matching { maxCost := some 1 }) with status := .full }

/-- Plunder the Poor, yellow. -/
def DYN_125_Y : CardDef :=
  { contractAttack DYN_125_Y_meta (.matching { maxCost := some 1 }) with status := .full }

/-- Plunder the Poor, blue. -/
def DYN_126_B : CardDef :=
  { contractAttack DYN_126_B_meta (.matching { maxCost := some 1 }) with status := .full }

/-- Rob the Rich, red. -/
def DYN_127_R : CardDef :=
  { contractAttack DYN_127_R_meta (.matching { minCost := some 2 }) with status := .full }

/-- Rob the Rich, yellow. -/
def DYN_128_Y : CardDef :=
  { contractAttack DYN_128_Y_meta (.matching { minCost := some 2 }) with status := .full }

/-- Rob the Rich, blue. -/
def DYN_129_B : CardDef :=
  { contractAttack DYN_129_B_meta (.matching { minCost := some 2 }) with status := .full }

/-- Annihilate the Armed, red. -/
def DYN_133_R : CardDef :=
  { contractAttack DYN_133_R_meta (.matching .attackAction) with status := .full }

/-- Annihilate the Armed, yellow. -/
def DYN_134_Y : CardDef :=
  { contractAttack DYN_134_Y_meta (.matching .attackAction) with status := .full }

/-- Annihilate the Armed, blue. -/
def DYN_135_B : CardDef :=
  { contractAttack DYN_135_B_meta (.matching .attackAction) with status := .full }

/-- Fleece the Frail, red. -/
def DYN_136_R : CardDef :=
  { contractAttack DYN_136_R_meta (.defenseAtMost 2) with status := .full }

/-- Fleece the Frail, yellow. -/
def DYN_137_Y : CardDef :=
  { contractAttack DYN_137_Y_meta (.defenseAtMost 2) with status := .full }

/-- Fleece the Frail, blue. -/
def DYN_138_B : CardDef :=
  { contractAttack DYN_138_B_meta (.defenseAtMost 2) with status := .full }

/-- Nix the Nimble, red. -/
def DYN_139_R : CardDef :=
  { contractAttack DYN_139_R_meta (.reaction) with status := .full }

/-- Nix the Nimble, yellow. -/
def DYN_140_Y : CardDef :=
  { contractAttack DYN_140_Y_meta (.reaction) with status := .full }

/-- Nix the Nimble, blue. -/
def DYN_141_B : CardDef :=
  { contractAttack DYN_141_B_meta (.reaction) with status := .full }

/-- Sack the Shifty, red. -/
def DYN_142_R : CardDef :=
  { contractAttack DYN_142_R_meta (.matching { keywords := [.goAgain] }) with status := .full }

/-- Sack the Shifty, yellow. -/
def DYN_143_Y : CardDef :=
  { contractAttack DYN_143_Y_meta (.matching { keywords := [.goAgain] }) with status := .full }

/-- Sack the Shifty, blue. -/
def DYN_144_B : CardDef :=
  { contractAttack DYN_144_B_meta (.matching { keywords := [.goAgain] }) with status := .full }

/-- Slay the Scholars, red. -/
def DYN_145_R : CardDef :=
  { contractAttack DYN_145_R_meta (.matching { types := [.action], excludeSubtypes := [.attack] }) with status := .full }

/-- Slay the Scholars, yellow. -/
def DYN_146_Y : CardDef :=
  { contractAttack DYN_146_Y_meta (.matching { types := [.action], excludeSubtypes := [.attack] }) with status := .full }

/-- Slay the Scholars, blue. -/
def DYN_147_B : CardDef :=
  { contractAttack DYN_147_B_meta (.matching { types := [.action], excludeSubtypes := [.attack] }) with status := .full }

/-- Tome of Aeo is spent at the start of the action phase and draws a card. -/
def DYN_217_B : CardDef := { WTR.draftCard DYN_217_B_meta [
    .triggered .onStartOfActionPhase false none none { body := .seqL [
      .prim (.destroy .self_), .prim (.draw .controller (.const 1)) ] }]
  with status := .full }

/-- Require a live Hyper Driver regardless of printing or token identity. -/
def controlsHyperDriver : Condition := .controlledPermanentCountGe { nameIn := ["Hyper Driver"] } 1

/-- Restore a steam counter when this card is banished as Boost payment. -/
def boostBanishedLoadDriver (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onBanishedForBoost false none none {
    body := .prim (.addCounterToControlledPermanent { nameIn := ["Hyper Driver"] } .steam 1 true) }]

/-- Crankshaft, red. -/
def DYN_101_R : CardDef := { boostBanishedLoadDriver DYN_101_R_meta with status := .full }
/-- Crankshaft, yellow. -/
def DYN_102_Y : CardDef := { boostBanishedLoadDriver DYN_102_Y_meta with status := .full }
/-- Crankshaft, blue. -/
def DYN_103_B : CardDef := { boostBanishedLoadDriver DYN_103_B_meta with status := .full }

/-- Apply a single resource reduction while a Hyper Driver is controlled. -/
def controlledDriverDiscount (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some controlsHyperDriver) .self_ (.modifyCost (-1))]

/-- Jump Start, red. -/
def DYN_104_R : CardDef := { controlledDriverDiscount DYN_104_R_meta with status := .full }

/-- Jump Start, yellow. -/
def DYN_105_Y : CardDef := { controlledDriverDiscount DYN_105_Y_meta with status := .full }

/-- Jump Start, blue. -/
def DYN_106_B : CardDef := { controlledDriverDiscount DYN_106_B_meta with status := .full }

/-- Add printed power while this arrow has an aim counter. -/
def aimedArrow (base : CardDef) (power : Nat) (disease : Option CardId := none) : CardDef :=
  let bonus := Ability.static_ (some (.not_ (.sourceCounterLt .aim 1))) .self_ (.addPower (.const power))
  let hit := disease.toList.map fun id => Ability.triggered .onHitHero false none none {
    body := .prim (.createToken .defendingHero id 1) }
  WTR.draftCard base (bonus :: hit)

/-- At the start of turn, opt and load the revealed arrow face up with aim if possible. -/
def focusBlessing (base : CardDef) (count : Nat) : CardDef :=
  blessing base (.seqL [.prim (.opt .controller count),
    .prim (.revealTopToArsenalIf .controller { subtypes := [.arrow] } true)])

/-- Blessing of Focus, red. -/
def DYN_159_R : CardDef := { focusBlessing DYN_159_R_meta 3 with status := .full }

/-- Blessing of Focus, yellow. -/
def DYN_160_Y : CardDef := { focusBlessing DYN_160_Y_meta 2 with status := .full }

/-- Blessing of Focus, blue. -/
def DYN_161_B : CardDef := { focusBlessing DYN_161_B_meta 1 with status := .full }

/-- Long Shot, red. -/
def DYN_165_R : CardDef := { aimedArrow DYN_165_R_meta 2 with status := .full }

/-- Long Shot, yellow. -/
def DYN_166_Y : CardDef := { aimedArrow DYN_166_Y_meta 2 with status := .full }

/-- Long Shot, blue. -/
def DYN_167_B : CardDef := { aimedArrow DYN_167_B_meta 2 with status := .full }


/-- Drill Shot gains Piercing only with aim, and puts a defense counter on targeted armor on hit. -/
def drillShot (base : CardDef) : CardDef :=
  let face := { base.front with keywords := base.front.keywords.filter (· != .piercing 1) }
  WTR.draftCard { base with front := face } [
    .static_ (some (.not_ (.sourceCounterLt .aim 1))) .self_ (.grantKeyword (.piercing 1)),
    .triggered .onHitHero false none none {
      targets := [{ kind := .equipment .defendingHero }]
      body := .prim (.addCounter (.slot 0) .minusOneDefense (.const 1)) }]

/-- Drill Shot, red. -/
def DYN_156_R : CardDef := { drillShot DYN_156_R_meta with status := .full }

/-- Drill Shot, yellow. -/
def DYN_157_Y : CardDef := { drillShot DYN_157_Y_meta with status := .full }

/-- Drill Shot, blue. -/
def DYN_158_B : CardDef := { drillShot DYN_158_B_meta with status := .full }


/-- Savage Beatdown requires a previous qualifying discard and checks its own payment separately. -/
def DYN_007_R : CardDef :=
  let base := WTR.draftCard DYN_007_R_meta [
    .static_ (some (.lastDiscardedMatches WTR.power6Filter)) .self_ (.addPower (.const 6)) ]
    (some { extraCosts := [{ cost := .discardRandom 1 }] })
  { base with
    front := { base.front with playRequirement := some .discardedSixPowerThisTurn }
    status := .full }

/-- Beaten Trackers can be sacrificed after a random six-power discard. -/
def DYN_006 : CardDef :=
  { WTR.draftCard DYN_006_meta [.triggered (.onDiscardAtRandom WTR.power6Filter) false none none {
    body := .ifThen .sourceInArena
      (.may (.destroyThen .self_ (.prim (.gainAP .controller (.const 1)))) .nop) .nop }] with status := .full }

/-- Skull Crack awards a resource after it was actually discarded at random. -/
def DYN_008_R : CardDef :=
  { WTR.draftCard DYN_008_R_meta [.triggered .onSelfDiscardAtRandom false none none {
    body := .prim (.gainResource .controller (.const 1)) }] with status := .full }

/-- Berserk watches for qualifying random discards through the end of the turn. -/
def DYN_009_Y : CardDef :=
  { WTR.draftCard DYN_009_Y_meta [] (some {
    body := .prim (.watchRandomDiscardsForReveal WTR.power6Filter) }) with status := .full }

/-- Reincarnate returns the original discarded object while it still exists in the graveyard. -/
def reincarnate (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onSelfDiscardAtRandom false none none {
    body := .prim (.moveCard .self_ .deck .bottom false) }]

/-- Reincarnate, red. -/
def DYN_010_R : CardDef := { reincarnate DYN_010_R_meta with status := .full }

/-- Reincarnate, yellow. -/
def DYN_011_Y : CardDef := { reincarnate DYN_011_Y_meta with status := .full }

/-- Reincarnate, blue. -/
def DYN_012_B : CardDef := { reincarnate DYN_012_B_meta with status := .full }

/-- Strengthen the next Brute attack only after the controller has discarded six or more power. -/
def brutesRage (base : CardDef) (amount : Int) : CardDef :=
  let scope := ModScope.nextAttack { supertypes := [.class_ .brute] }
  let card := WTR.draftCard base [] (some { body := .grant scope (.addPower (.const amount)) .thisTurn })
  { card with
    front := { card.front with
      playRequirement := some .discardedSixPowerThisTurn
      keywords := (.goAgain :: card.front.keywords).eraseDups } }

/-- Rumble Grunting, red. -/
def DYN_022_R : CardDef := { brutesRage DYN_022_R_meta 4 with status := .full }

/-- Rumble Grunting, yellow. -/
def DYN_023_Y : CardDef := { brutesRage DYN_023_Y_meta 3 with status := .full }

/-- Rumble Grunting, blue. -/
def DYN_024_B : CardDef := { brutesRage DYN_024_B_meta 2 with status := .full }

/-- Crouching Tiger uses Ephemeral and the printed Go Again. -/
def DYN_065 : CardDef := { DYN_065_meta with status := .full }

/-- Produce Crouching Tigers in hand or banished, with the specified permissions. -/
def createTiger (amount : Int) (destination : CreatedCardDestination) : Effect :=
  .prim (.createCard .controller DYN_065.id (.const amount) destination)

/-- Tiger Swipe's trained attack creates a playable copy for each Tiger controlled when it hits. -/
def DYN_047_R : CardDef :=
  let combo := Condition.prevChainLinkNamed "Crouching Tiger"
  let reward := Effect.prim (.createCard .controller DYN_065.id
    (.controlledCardsNamed "Crouching Tiger") (.banished .thisTurn))
  let modifiers := Effect.seqL [
    .grant .self_ (.addPower (.const 2)) .thisChainLink,
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink ]
  { WTR.draftCard DYN_047_R_meta [.triggered .onHit false none (some combo) { body := reward }]
      (some { body := .ifThen combo modifiers .nop }) with status := .full }

/-- Mindstate of Tiger supplies one Tiger at the start of the controller's turn. -/
def DYN_048_B : CardDef := { blessing DYN_048_B_meta (createTiger 1 .hand) with status := .full }

/-- Roar of the Tiger strengthens all Tigers controlled for the turn. -/
def DYN_049_Y : CardDef :=
  let tiger : CardFilter := { nameIn := ["Crouching Tiger"] }
  { WTR.draftCard DYN_049_Y_meta [] (some { body := .seqL [
    createTiger 1 .hand,
    .grant (.allMatching .controller tiger) (.addPower (.const 1)) .thisTurn ] }) with status := .full }

/-- Flex Claws supplies one playable Tiger when the attack hits. -/
def flexClaws (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
    body := createTiger 1 (.banished .thisTurn) }]

/-- Blessing of Qi creates one playable Tiger with a temporary power modifier. -/
def blessingOfQi (base : CardDef) (power : Int) : CardDef :=
  blessing base (createTiger 1 (.banished .thisTurn power))

/-- Predatory Streak produces the printed number of playable Tigers in banished. -/
def predatoryStreak (base : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard base [] (some { body := createTiger amount (.banished .thisTurn) })

/-- Flex Claws, red. -/
def DYN_050_R : CardDef := { flexClaws DYN_050_R_meta with status := .full }

/-- Flex Claws, yellow. -/
def DYN_051_Y : CardDef := { flexClaws DYN_051_Y_meta with status := .full }

/-- Flex Claws, blue. -/
def DYN_052_B : CardDef := { flexClaws DYN_052_B_meta with status := .full }

/-- Blessing of Qi, red. -/
def DYN_053_R : CardDef := { blessingOfQi DYN_053_R_meta 3 with status := .full }

/-- Blessing of Qi, yellow. -/
def DYN_054_Y : CardDef := { blessingOfQi DYN_054_Y_meta 2 with status := .full }

/-- Blessing of Qi, blue. -/
def DYN_055_B : CardDef := { blessingOfQi DYN_055_B_meta 1 with status := .full }

/-- Predatory Streak, red. -/
def DYN_062_R : CardDef := { predatoryStreak DYN_062_R_meta 3 with status := .full }

/-- Predatory Streak, yellow. -/
def DYN_063_Y : CardDef := { predatoryStreak DYN_063_Y_meta 2 with status := .full }

/-- Predatory Streak, blue. -/
def DYN_064_B : CardDef := { predatoryStreak DYN_064_B_meta 1 with status := .full }

/-- Increase the next arcane card that satisfies the printed resource-cost limit. -/
def tempestAurora (base : CardDef) (maximum : Nat) : CardDef :=
  let eligible : CardFilter := { maxCost := some maximum }
  WTR.draftCard base [] (some {
    body := .grant (.player .controller) (.addToNextArcaneCard (.const 1) eligible) .thisTurn })

/-- Reveal the top card and create a token when its color matches. -/
def coloredLanterns (base : CardDef) (color : ColorStrip) (token : CardId) : CardDef :=
  let matchesColor : VarId := ⟨0⟩
  WTR.draftCard base [] (some {
    body := .bindRevealTopCount .controller 1 { color := some color } matchesColor
      (.prim (.createTokenAmount .controller token (.varVal matchesColor))) })

/-- Resolve the reward only after this spell has dealt more arcane damage than printed. -/
def surgeReward (base : CardDef) (amount : Nat) (reward : Effect) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .seqL [
      .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const (Int.ofNat amount))),
      .ifThen (.sourceDealtArcaneAtLeast (amount + 1)) reward .nop ] })

/-- Swell Tidings creates a Ponder when its damage exceeds five. -/
def DYN_195_R : CardDef :=
  { surgeReward DYN_195_R_meta 5 (.prim (.createToken .controller DYN_244.id 1)) with status := .full }

/-- Mind Warp reshuffles the hit hero's hand and reduces the redraw by one. -/
def DYN_194_Y : CardDef :=
  { surgeReward DYN_194_Y_meta 2 (.prim (.shuffleHandThenDrawFewer (.ownerOfSlot 0) 1)) with status := .full }

/-- Sap can take one energy counter from a permanent the hit hero controls. -/
def sap (base : CardDef) (amount : Nat) : CardDef :=
  surgeReward base amount (.prim (.choosePermanentCounterRemoval (.ownerOfSlot 0) .energy))

/-- Sap, red. -/
def DYN_206_R : CardDef := { sap DYN_206_R_meta 3 with status := .full }

/-- Sap, yellow. -/
def DYN_207_Y : CardDef := { sap DYN_207_Y_meta 2 with status := .full }

/-- Sap, blue. -/
def DYN_208_B : CardDef := { sap DYN_208_B_meta 1 with status := .full }

/-- Spectral Prowler and Spectral Rider check for a controlled Spectral Shield at trigger resolution. -/
def spectralPlayKeyword (base : CardDef) (keyword : KeywordInst) : CardDef :=
  WTR.draftCard base [.triggered .onPlay false none none {
    body := .ifThen (.hasDestructionChoice { nameIn := ["Spectral Shield"] })
      (.grant .self_ (.grantKeyword keyword) .thisChainLink) .nop }]

/-- Sky Fire Lanterns, red. -/
def DYN_188_R : CardDef :=
  { coloredLanterns DYN_188_R_meta .red ARC.ARC_112.id with status := .full }

/-- Sky Fire Lanterns, yellow. -/
def DYN_189_Y : CardDef :=
  { coloredLanterns DYN_189_Y_meta .yellow ARC.ARC_112.id with status := .full }

/-- Sky Fire Lanterns, blue. -/
def DYN_190_B : CardDef :=
  { coloredLanterns DYN_190_B_meta .blue ARC.ARC_112.id with status := .full }

/-- Water Glow Lanterns, red. -/
def DYN_230_R : CardDef :=
  { coloredLanterns DYN_230_R_meta .red MON.MON_104.id with status := .full }

/-- Water Glow Lanterns, yellow. -/
def DYN_231_Y : CardDef :=
  { coloredLanterns DYN_231_Y_meta .yellow MON.MON_104.id with status := .full }

/-- Water Glow Lanterns, blue. -/
def DYN_232_B : CardDef :=
  { coloredLanterns DYN_232_B_meta .blue MON.MON_104.id with status := .full }

/-- Prognosticate, red. -/
def DYN_203_R : CardDef :=
  { surgeReward DYN_203_R_meta 3 (.prim (.opt .controller 1)) with status := .full }

/-- Prognosticate, yellow. -/
def DYN_204_Y : CardDef :=
  { surgeReward DYN_204_Y_meta 2 (.prim (.opt .controller 1)) with status := .full }

/-- Prognosticate, blue. -/
def DYN_205_B : CardDef :=
  { surgeReward DYN_205_B_meta 1 (.prim (.opt .controller 1)) with status := .full }

/-- Spectral Prowler, red. -/
def DYN_224_R : CardDef :=
  { spectralPlayKeyword DYN_224_R_meta .goAgain with status := .full }

/-- Spectral Prowler, yellow. -/
def DYN_225_Y : CardDef :=
  { spectralPlayKeyword DYN_225_Y_meta .goAgain with status := .full }

/-- Spectral Prowler, blue. -/
def DYN_226_B : CardDef :=
  { spectralPlayKeyword DYN_226_B_meta .goAgain with status := .full }

/-- Spectral Rider, red. -/
def DYN_227_R : CardDef :=
  { spectralPlayKeyword DYN_227_R_meta .overpower with status := .full }

/-- Spectral Rider, yellow. -/
def DYN_228_Y : CardDef :=
  { spectralPlayKeyword DYN_228_Y_meta .overpower with status := .full }

/-- Spectral Rider, blue. -/
def DYN_229_B : CardDef :=
  { spectralPlayKeyword DYN_229_B_meta .overpower with status := .full }

/-- Brainstorm gives the hero a separately targeted arcane trigger for each draw during the action phase. -/
def DYN_196_B : CardDef :=
  let damage : Effect := .prim (.dealDamageToLiving .arcane (.slot 0) (.const 1))
  let ability := ContinuousMod.grantTrigger .onDrawDuringActionPhase none damage [{ kind := .livingCard }]
  { WTR.draftCard DYN_196_B_meta []
      (some { body := .grant (.hero .controller) ability .thisTurn }) with status := .full }

/-- Aether Quickening, red. -/
def DYN_197_R : CardDef :=
  { ARC.surgeGoAgain DYN_197_R_meta 4 with status := .full }

/-- Aether Quickening, yellow. -/
def DYN_198_Y : CardDef :=
  { ARC.surgeGoAgain DYN_198_Y_meta 3 with status := .full }

/-- Aether Quickening, blue. -/
def DYN_199_B : CardDef :=
  { ARC.surgeGoAgain DYN_199_B_meta 2 with status := .full }

/-- Tempest Aurora, red. -/
def DYN_209_R : CardDef :=
  { tempestAurora DYN_209_R_meta 2 with status := .full }

/-- Tempest Aurora, yellow. -/
def DYN_210_Y : CardDef :=
  { tempestAurora DYN_210_Y_meta 1 with status := .full }

/-- Tempest Aurora, blue. -/
def DYN_211_B : CardDef :=
  { tempestAurora DYN_211_B_meta 0 with status := .full }

/-- Destroy the aura at turn start and let its declared hero gain life. -/
def blessingOfPatience (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfTurn false none none {
    targets := [{ kind := .hero }]
    body := .seqL [.prim (.destroy .self_),
      .prim (.gainLife (.ownerOfSlot 0) (.const amount))] }]

/-- Blessing of Patience, red. -/
def DYN_033_R : CardDef := { blessingOfPatience DYN_033_R_meta 3 with status := .full }

/-- Blessing of Patience, yellow. -/
def DYN_034_Y : CardDef := { blessingOfPatience DYN_034_Y_meta 2 with status := .full }

/-- Blessing of Patience, blue. -/
def DYN_035_B : CardDef := { blessingOfPatience DYN_035_B_meta 1 with status := .full }

/-- Spectral Procession's base power equals the controller's live Spectral Shield count. -/
def DYN_216_R : CardDef :=
  { WTR.draftCard DYN_216_R_meta [
      .static_ none .self_ (.definePower (.controlledPermanentNames "Spectral Shield")) ]
    with status := .full }

/-- Wave of Reality replaces itself with a Spectral Shield when destroyed. -/
def DYN_214 : CardDef :=
  { WTR.draftCard DYN_214_meta [.triggered .onDestroy false none none { body := .prim (.createToken .controller MON.MON_104.id 1) }] with status := .full }

/-- Surgical Extraction credits each qualifying banish and chooses from the attacked hero's hand privately. -/
def DYN_122_B : CardDef := { WTR.draftCard DYN_122_B_meta [
    .triggered (.onCompleteBanishContract (.matching { color := some .blue })) false none none {
      body := .prim (.createToken .controller FabCards.EVR.EVR_195.id 1) },
    .triggered .onHitHero false none none { body := .seqL [
      .prim (.banishTopDeck .defendingHero 1 false),
      .prim (.inspectAndBanishFromHand .defendingHero false) ] } ]
  with status := .full }

/-- Dead Eye powers the next arrow and grants a private discard trigger while it has Aim. -/
def DYN_155_Y : CardDef :=
  let arrow : ModScope := .nextAttack { subtypes := [.arrow] }
  let aimed := Condition.not_ (.sourceCounterLt .aim 1)
  let discard := Effect.prim (.inspectAndDiscardFromHand .defendingHero .any)
  { WTR.draftCard DYN_155_Y_meta [] (some { body := .seqL [
      .grant arrow (.addPower (.const 3)) .thisTurn,
      .grant arrow (.grantTrigger .onHitHero (some aimed) discard) .thisTurn ] })
    with status := .full }

/-- Resources paid with these cards are treated as pitched attack and non-attack actions independently. -/
def pitchedAttackAction : Condition := .pitchedForCurrentPlay .attackAction

/-- Check payment by a non-attack action card on this layer. -/
def pitchedNonAttackAction : Condition :=
  .pitchedForCurrentPlay { types := [.action], excludeSubtypes := [.attack] }

/-- Diabolic Ultimatum resolves the pitched attack and non-attack instructions in order. -/
def DYN_174_R : CardDef :=
  let destroy (subtype : Subtype) := Effect.prim (.destroyCards .controller (.eachHeroChooses { subtypes := [subtype] }))
  { WTR.draftCard DYN_174_R_meta [] (some { body := .seqL [
      .ifThen pitchedAttackAction (destroy .ally) .nop,
      .ifThen pitchedNonAttackAction (destroy .aura) .nop ] }) with status := .full }

/-- Deathly Duet can earn both the attack bonus and the Runechants from one payment. -/
def deathlyDuet (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none { body := .seqL [
    .ifThen pitchedAttackAction (.grant .self_ (.addPower (.const 2)) .thisChainLink) .nop,
    .ifThen pitchedNonAttackAction (.prim (.createToken .controller ARC.runechantToken.id 2)) .nop ] }]

/-- Deathly Duet, red. -/
def DYN_176_R : CardDef := { deathlyDuet DYN_176_R_meta with status := .full }
/-- Deathly Duet, yellow. -/
def DYN_177_Y : CardDef := { deathlyDuet DYN_177_Y_meta with status := .full }
/-- Deathly Duet, blue. -/
def DYN_178_B : CardDef := { deathlyDuet DYN_178_B_meta with status := .full }

/-- A qualifying actual non-attack pitch enables the declared arcane target. -/
def aetherSlash (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none (some pitchedNonAttackAction) {
    targets := [{ kind := .livingCard }]
    body := .prim (.dealDamageToLiving .arcane (.slot 0) (.const 1)) }]

/-- Aether Slash, red. -/
def DYN_182_R : CardDef := { aetherSlash DYN_182_R_meta with status := .full }
/-- Aether Slash, yellow. -/
def DYN_183_Y : CardDef := { aetherSlash DYN_183_Y_meta with status := .full }
/-- Aether Slash, blue. -/
def DYN_184_B : CardDef := { aetherSlash DYN_184_B_meta with status := .full }

/-- Runic Reaping grants the next Runeblade attack a hit trigger and an independent paid pitch bonus. -/
def runicReaping (base : CardDef) (runes : Nat) : CardDef :=
  let scope : ModScope := .nextCardPlayed { CardFilter.attackAction with supertypes := [.class_ .runeblade] }
  let reward := Effect.prim (.createToken .controller ARC.runechantToken.id runes)
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.grantTrigger .onHit none reward) .thisTurn,
    .ifThen pitchedAttackAction (.grant scope (.addPower (.const 1)) .thisTurn) .nop ] })

/-- Runic Reaping, red. -/
def DYN_185_R : CardDef := { runicReaping DYN_185_R_meta 3 with status := .full }
/-- Runic Reaping, yellow. -/
def DYN_186_Y : CardDef := { runicReaping DYN_186_Y_meta 2 with status := .full }
/-- Runic Reaping, blue. -/
def DYN_187_B : CardDef := { runicReaping DYN_187_B_meta 1 with status := .full }

/-- Imperial Edict forbids plays of the named card until the activator's next turn. -/
def DYN_240_R : CardDef :=
  { WTR.draftCard DYN_240_R_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
        body := .seqL [
          .ifThen (.controllerHasTalent .royal) (.prim .revealOpposingHands) .nop,
          .prim (.restrictNamedCard none .playUntilNextTurn) ] }]
    with status := .full }

/-- Imperial Warhorn collects one permanent from each chosen hero before destroying them. -/
def DYN_242_R : CardDef :=
  let filter : CardFilter := { anySubtypes := [.ally, .aura, .item, .landmark] }
  let destroy (royal : Bool) := Effect.prim (.destroyCards .controller (.chooseHeroes filter royal))
  { WTR.draftCard DYN_242_R_meta [
      .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .destroySelf }] none false {
        body := .ifThen (.controllerHasTalent .royal) (destroy true) (destroy false) }] with status := .full }

/-- Reduce equipment defense while the source is attacking on any link of this combat chain. -/
def scramblePulse (base : CardDef) : CardDef :=
  let equipment : CardFilter := { types := [.equipment] }
  WTR.draftCard base [.static_ (some .sourceAttacking) (.matchingDefenders equipment) (.addDefense (.const (-1)))]

/-- Give a card defending an Assassin attack a defense penalty for this combat chain. -/
def shred (base : CardDef) (amount : Int) : CardDef :=
  let assassin : CardFilter := { supertypes := [.class_ .assassin] }
  WTR.draftCard base [] (some {
    targets := [{ kind := .cardDefendingAttack assassin }]
    body := .grant (.obj (.slot 0)) (.addDefense (.const (-amount))) .thisCombatChain })

/-- Scramble Pulse, red. -/
def DYN_095_R : CardDef := { scramblePulse DYN_095_R_meta with status := .full }

/-- Scramble Pulse, yellow. -/
def DYN_096_Y : CardDef := { scramblePulse DYN_096_Y_meta with status := .full }

/-- Scramble Pulse, blue. -/
def DYN_097_B : CardDef := { scramblePulse DYN_097_B_meta with status := .full }

/-- Shred, red. -/
def DYN_130_R : CardDef := { shred DYN_130_R_meta 4 with status := .full }

/-- Shred, yellow. -/
def DYN_131_Y : CardDef := { shred DYN_131_Y_meta 3 with status := .full }

/-- Shred, blue. -/
def DYN_132_B : CardDef := { shred DYN_132_B_meta 2 with status := .full }

/-- A Guardian off-hand supplies four additional defense to Shield Wall. -/
def shieldWall (base : CardDef) : CardDef :=
  let offHand : CardFilter := { supertypes := [.class_ .guardian], subtypes := [.offHand] }
  WTR.draftCard base [.static_ (some (.equippedCountGe offHand 1)) .self_ (.addDefense (.const 4))]

/-- Shield Wall, red. -/
def DYN_036_R : CardDef := { shieldWall DYN_036_R_meta with status := .full }

/-- Shield Wall, yellow. -/
def DYN_037_Y : CardDef := { shieldWall DYN_037_Y_meta with status := .full }

/-- Shield Wall, blue. -/
def DYN_038_B : CardDef := { shieldWall DYN_038_B_meta with status := .full }

/-- Equipping Seasoned Saviour adds two permanent defense counters. -/
def DYN_026 : CardDef :=
  { WTR.draftCard DYN_026_meta [.triggered .onEquipped false none none {
      body := .prim (.addCounter .self_ .minusOneDefense (.const 2)) }] with status := .full }

/-- Crown of Dominion grants Royal and creates one Gold when equipped. -/
def DYN_234 : CardDef :=
  { WTR.draftCard DYN_234_meta [
      .static_ none (.hero .controller) (.addSupertype (.talent .royal)),
      .triggered .onEquipped false none none { body := .prim (.createToken .controller DYN_243.id 1) }]
    with status := .full }

/-- Ornate Tessen exchanges a card in hand for a draw after its destruction cost is paid. -/
def DYN_235 : CardDef :=
  { WTR.draftCard DYN_235_meta [
      .activated .instant false { resources := 1 } [{ cost := .destroySelf }] none false {
        body := .prim (.privateCardMove .cycleHand) }] with status := .full }

/-- Sword and dagger attacks of any controller gain Piercing for the turn. -/
def visitImperialForge (base : CardDef) (piercing : Nat) : CardDef :=
  let blades : CardFilter := { CardFilter.weaponAttack with anySubtypes := [.sword, .dagger] }
  WTR.draftCard base [] (some {
    body := .grant (.liveAttacks blades false) (.grantKeyword (.piercing piercing)) .thisTurn })

/-- Visit the Imperial Forge, red. -/
def DYN_085_R : CardDef := { visitImperialForge DYN_085_R_meta 3 with status := .full }

/-- Visit the Imperial Forge, yellow. -/
def DYN_086_Y : CardDef := { visitImperialForge DYN_086_Y_meta 2 with status := .full }

/-- Visit the Imperial Forge, blue. -/
def DYN_087_B : CardDef := { visitImperialForge DYN_087_B_meta 1 with status := .full }

/-- Aimed Hemorrhage Bore destroys one card in the hit hero's arsenal. -/
def hemorrhageBore (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none (some (.not_ (.sourceCounterLt .aim 1))) {
    body := .prim (.destroyOneArsenal .defendingHero) }]

/-- Hemorrhage Bore, red. -/
def DYN_162_R : CardDef := { hemorrhageBore DYN_162_R_meta with status := .full }

/-- Hemorrhage Bore, yellow. -/
def DYN_163_Y : CardDef := { hemorrhageBore DYN_163_Y_meta with status := .full }

/-- Hemorrhage Bore, blue. -/
def DYN_164_B : CardDef := { hemorrhageBore DYN_164_B_meta with status := .full }

/-- Spend two Silver when the controller starts a turn with this card in their graveyard. -/
def silverRecovery (continuation : Effect) : Ability :=
  .triggered .onStartOfTurnInGraveyard false none none {
    body := .mayDestroyPermanentsToPay .controller { types := [.token], nameIn := ["Silver"] } 2 continuation }

/-- An Assassin attack reaction grants an effect when the selected Assassin attack hits a hero. -/
def returningAssassinEquipment (base : CardDef) (onHit : Effect) : CardDef :=
  WTR.draftCard base [
    silverRecovery (.prim .equipSelfFromGraveyard),
    .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
      targets := [{ kind := .attackAction, filter := { supertypes := [.class_ .assassin] } }]
      body := .grant (.obj (.slot 0)) (.grantTrigger .onHitHero none onHit) .thisChainLink } ]

/-- Blacktek Whisperers grants Go Again after the selected Assassin attack hits a hero. -/
def DYN_117 : CardDef :=
  { returningAssassinEquipment DYN_117_meta (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) with
    status := .full }

/-- Mask of Perdition lets the selected attack banish the defending hero's deck top on a hit. -/
def DYN_118 : CardDef :=
  { returningAssassinEquipment DYN_118_meta (.prim (.banishTopDeck .defendingHero 1 false)) with
    status := .full }

/-- Sandscour Greatbow loads arrows from hand or deck and marks arrows loaded from the deck. -/
def DYN_151 : CardDef :=
  { WTR.draftCard DYN_151_meta [
    .activated .action true { actionPoints := 1, resources := 1 } [] none true
      { body := .prim (.arsenalEffect .loadFromHandOrDeck) },
    .triggered .onArrowLoadedFromDeck false none none
      { body := .prim (.arsenalEffect (.addAim none)) } ] with status := .full }

/-- Hornet's Sting reveals the deck top when defending and damages the attacker on an arrow. -/
def DYN_152 : CardDef :=
  { WTR.draftCard DYN_152_meta [
    .triggered .onDefend false none none
      { body := .prim (.revealDeckTop (.damageAttackerOrBottom { subtypes := [.arrow] } 1)) } ]
    with status := .full }

/-- Heat Seeker loads the top card of the deck at the controller's end phase after a hit. -/
def DYN_153_R : CardDef :=
  { WTR.draftCard DYN_153_R_meta [
    .triggered .onHit false none none
      { body := .onPlayerEndPhase .controller (.prim (.arsenalEffect .loadDeckTopFaceUp)) } ]
    with status := .full }

/-- An aimed Immobilizing Shot restricts both kinds of action card in the hit hero's next action phase. -/
def DYN_154_R : CardDef :=
  let aimed := Condition.not_ (.sourceCounterLt .aim 1)
  { WTR.draftCard DYN_154_R_meta [
    .triggered .onHitHero false none (some aimed)
      { body := .grant (.playerActionsAndAttacks .defendingHero) (.limitEachActionCardKind 1) .nextActionPhase } ]
    with status := .full }

/-- Point the Tip strengthens a single declared face-up arsenal arrow for the turn. -/
def pointTheTip (card : CardDef) (power : Int) : CardDef :=
  WTR.draftCard card [] (some {
    targets := [{ kind := .cardInZone .controller .arsenal, filter := { subtypes := [.arrow] } }]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const power)) .thisTurn,
      .prim (.addCounter (.slot 0) .aim (.const 1)) ] })

/-- Point the Tip, red. -/
def DYN_168_R : CardDef := { pointTheTip DYN_168_R_meta 3 with status := .full }

/-- Point the Tip, yellow. -/
def DYN_169_Y : CardDef := { pointTheTip DYN_169_Y_meta 2 with status := .full }

/-- Point the Tip, blue. -/
def DYN_170_B : CardDef := { pointTheTip DYN_170_B_meta 1 with status := .full }

/-- Guardian off-hands shared by Shield Bash, Reinforce Steel, and Withstand. -/
def guardianOffhand : CardFilter :=
  { supertypes := [.class_ .guardian], types := [.equipment], subtypes := [.offHand] }

/-- Shield Bash deals damage unless the attacker discards, while a defending shield qualifies. -/
def shieldBash (card : CardDef) : CardDef :=
  let damage := Effect.prim (.dealDamage .generic .attackingHero (.const 1))
  let discard := Effect.discardChosen .attackingHero .any .any .nop damage
  let unlessDiscard := Effect.ifThen (.zoneEmpty .attackingHero .hand) damage
    (.chooseOneL [damage, discard] .attackingHero)
  WTR.draftCard card [] (some { body := .ifThen (.defendedByDefenseAtLeast guardianOffhand 1) unlessDiscard .nop })

/-- Shield Bash, red. -/
def DYN_030_R : CardDef := { shieldBash DYN_030_R_meta with status := .full }

/-- Shield Bash, yellow. -/
def DYN_031_Y : CardDef := { shieldBash DYN_031_Y_meta with status := .full }

/-- Shield Bash, blue. -/
def DYN_032_B : CardDef := { shieldBash DYN_032_B_meta with status := .full }

/-- Reinforce Steel removes a counter from a suitable Guardian off-hand that its controller controls. -/
def reinforceSteel (card : CardDef) (maximum : Int) : CardDef :=
  WTR.draftCard card [] (some { body := .prim (.choosePermanentCounterRemoval .controller
    .minusOneDefense guardianOffhand (some maximum) false) })

/-- Reinforce Steel, red. -/
def DYN_039_R : CardDef := { reinforceSteel DYN_039_R_meta 3 with status := .full }

/-- Reinforce Steel, yellow. -/
def DYN_040_Y : CardDef := { reinforceSteel DYN_040_Y_meta 2 with status := .full }

/-- Reinforce Steel, blue. -/
def DYN_041_B : CardDef := { reinforceSteel DYN_041_B_meta 1 with status := .full }

/-- Withstand marks a chosen Guardian off-hand for its next defense this turn. -/
def withstand (card : CardDef) (power : Int) : CardDef :=
  WTR.draftCard card [] (some {
    targets := [{ kind := .anyEquipment, filter := guardianOffhand }]
    body := .grant (.obj (.slot 0)) (.addDefenseOnNextDefend (.const power)) .thisTurn })

/-- Withstand, red. -/
def DYN_042_R : CardDef := { withstand DYN_042_R_meta 6 with status := .full }

/-- Withstand, yellow. -/
def DYN_043_Y : CardDef := { withstand DYN_043_Y_meta 5 with status := .full }

/-- Withstand, blue. -/
def DYN_044_B : CardDef := { withstand DYN_044_B_meta 4 with status := .full }

/-- Rok cannot be activated with a card in hand, and its attack damage is unpreventable. -/
def DYN_005 : CardDef :=
  { WTR.draftCard DYN_005_meta [
    .activated .action true { actionPoints := 1, resources := 3 } [] (some (.handCountEq 0)) false
      { body := .prim .weaponAttack },
    .static_ none .self_ .forbidDamagePrevention ] with status := .full }

/-- Blazen Yoroi has four more defense when defending on chain link four or later. -/
def DYN_045 : CardDef :=
  { WTR.draftCard DYN_045_meta [.static_ (some (.chainLinkAtLeast 4)) .self_ (.addDefense (.const 4))]
    with status := .full }

/-- Spirit of Eirina redirects its own soul entry and enables instant Lumina Ascension plays. -/
def DYN_066_Y : CardDef :=
  { WTR.draftCard DYN_066_Y_meta [
    .static_ none .self_ .enterArenaInsteadOfSoul,
    .static_ none .self_ (.playMatchingCardsAsInstant { nameIn := ["Lumina Ascension"] })
  ] none with status := .full }

/-- Jubeel creates a Spellbane Aegis on a hit if its controller has none at that time. -/
def DYN_067 : CardDef :=
  let hasAegis := Condition.zoneCountGe .controller .arena { types := [.token], nameIn := [DYN_246.front.name] } 1
  { WTR.draftCard DYN_067_meta [
    WTR.weaponAttackAbility 1,
    .triggered .onHitHero false none (some (.not_ hasAegis))
      { body := .prim (.createToken .controller DYN_246.id 1) } ] with status := .full }

/-- Merciless Battleaxe checks its attack's power when its Overpower ability resolves. -/
def DYN_068 : CardDef :=
  { WTR.draftCard DYN_068_meta [
    WTR.weaponAttackAbility 3,
    .triggered .onAttack false none none
      { body := .ifThen .sourceAttackAboveDoubleBase
          (.grant (.obj .currentAttack) (.grantKeyword .overpower) .thisChainLink) .nop } ] with status := .full }

/-- Quicksilver Dagger has Go Again after another controlled weapon gains it this turn. -/
def DYN_069 : CardDef :=
  { WTR.draftCard DYN_069_meta [
    WTR.weaponAttackAbility 1,
    .static_ (some .anotherWeaponGainedGoAgain) .self_ (.grantKeyword .goAgain) ] with status := .full }

/-- A dagger attack weakens the next matching group of its hit hero's defenders. -/
def defenseDebuffDagger (card : CardDef) (filter : CardFilter) : CardDef :=
  WTR.draftCard card [
    .activated .action true { actionPoints := 1, resources := 2 } [] none true
      { body := .prim .weaponAttack },
    .triggered .onHitHero false none none
      { body := .grant (.nextDefendGroup .defendingHero filter) (.addDefense (.const (-1))) .thisTurn } ]

/-- Spider's Bite weakens the first group of attack action cards the hit hero defends with. -/
def DYN_115 : CardDef := { defenseDebuffDagger DYN_115_meta .attackAction with status := .full }

/-- Arakni observes paid plays with Contract and may inspect an opposing deck. -/
def arakniContractHero (hero : CardDef) : CardDef :=
  WTR.draftCard hero [.triggered .onPlayContractCard false none none {
    targets := [{ kind := .opposingHero }]
    body := .prim (.lookAtDeckTop (.ownerOfSlot 0) .mayLookAndMayBottom) }]

/-- Arakni, Huntsman. -/
def DYN_113 : CardDef := { arakniContractHero DYN_113_meta with status := .full }

/-- Arakni. -/
def DYN_114 : CardDef := { arakniContractHero DYN_114_meta with status := .full }

/-- Cut to the Chase strengthens a Contract attack and inspects the defending hero's deck. -/
def cutToTheChase (card : CardDef) (power : Int) : CardDef :=
  let contractAttack := { CardFilter.attackAction with supertypes := [.class_ .assassin], requiresContract := true }
  WTR.draftCard card [] (some {
    targets := [{ kind := .attackOnChainOrQueue, filter := contractAttack }]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const power)) .thisTurn,
      .prim (.lookAtDeckTop .defendingHero .lookThenMayBottom) ] })

/-- Cut to the Chase, red. -/
def DYN_148_R : CardDef := { cutToTheChase DYN_148_R_meta 3 with status := .full }

/-- Cut to the Chase, yellow. -/
def DYN_149_Y : CardDef := { cutToTheChase DYN_149_Y_meta 2 with status := .full }

/-- Cut to the Chase, blue. -/
def DYN_150_B : CardDef := { cutToTheChase DYN_150_B_meta 1 with status := .full }

/-- Surgent Aethertide boosts the first arcane damage card using the staff's actual damage dealt. -/
def DYN_192 : CardDef :=
  { WTR.draftCard DYN_192_meta [
      .activated .action true { actionPoints := 1, resources := 2 } [] none true {
        body := .prim (.arcaneDamageToMany (.chosenOpponent 1)) },
      .static_ none .self_ .firstArcaneCardBonusFromSourceDamage ]
    with status := .full }

/-- Seerstone lets its controller inspect and optionally bottom the top card before Ponder. -/
def DYN_193 : CardDef :=
  { WTR.draftCard DYN_193_meta [
    .activated .action false { actionPoints := 1, resources := 3 } [] none false
      { body := .seqL [
        .prim (.lookAtDeckTop .controller .lookThenMayBottom),
        .prim (.createToken .controller DYN_244.id 1) ] } ] with status := .full }

/-- Buckle boosts the next Guardian attack and gives it a hero-hit reward. -/
def DYN_028_B : CardDef :=
  let scope := ModScope.nextAttack { supertypes := [.class_ .guardian] }
  { WTR.draftCard DYN_028_B_meta [] (some { body := .seqL [
      .grant scope (.addPower (.const 1)) .thisTurn,
      .grant scope (.grantKeyword .dominate) .thisTurn,
      .grant scope (.grantTrigger .onHitHero none
        (.prim (.attackHitReward (.destroyEquipmentWithDefenseCounter .defendingHero)))) .thisTurn ] })
    with status := .full }

/-- Cleave boosts the next axe attack and may repeat its hit damage to another ally. -/
def DYN_071_R : CardDef :=
  let scope := ModScope.nextAttack { CardFilter.weaponAttack with subtypes := [.axe] }
  { WTR.draftCard DYN_071_R_meta [] (some { body := .seqL [
      .grant scope (.addPower (.const 4)) .thisTurn,
      .grant scope (.grantTrigger .onHit none (.prim (.attackHitReward (.damageAnotherAlly none)))) .thisTurn ] })
    with status := .full }

/-- Blessing of Ingenuity recovers any mix of public Hyper Drivers from the two zones. -/
def blessingOfIngenuity (base : CardDef) (maximum : Nat) : CardDef :=
  blessing base (.prim (.putPublicPermanents .controller { nameIn := ["Hyper Driver"] } maximum))

/-- Blessing of Ingenuity, red. -/
def DYN_098_R : CardDef := { blessingOfIngenuity DYN_098_R_meta 3 with status := .full }

/-- Blessing of Ingenuity, yellow. -/
def DYN_099_Y : CardDef := { blessingOfIngenuity DYN_099_Y_meta 2 with status := .full }

/-- Blessing of Ingenuity, blue. -/
def DYN_100_B : CardDef := { blessingOfIngenuity DYN_100_B_meta 1 with status := .full }

/-- A hit lets Urgent Delivery deploy an item limited by paid Boosts on the open chain. -/
def urgentDelivery (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
    body := .prim (.putHandPermanent .controller
      { subtypes := [.item], supertypes := [.class_ .mechanologist] } none (some .chainBoostCount)) }]

/-- Urgent Delivery, red. -/
def DYN_107_R : CardDef := { urgentDelivery DYN_107_R_meta with status := .full }

/-- Urgent Delivery, yellow. -/
def DYN_108_Y : CardDef := { urgentDelivery DYN_108_Y_meta with status := .full }

/-- Urgent Delivery, blue. -/
def DYN_109_B : CardDef := { urgentDelivery DYN_109_B_meta with status := .full }

/-- Yellow Hyper Driver enters with two steam counters. -/
def DYN_111_Y : CardDef := { ARC.hyperDriver DYN_111_Y_meta 2 with status := .full }

/-- Blue Hyper Driver enters with one steam counter. -/
def DYN_112_B : CardDef := { ARC.hyperDriver DYN_112_B_meta 1 with status := .full }

/-- Hanabi Blaster loads on the third card played with Boost and spends two steam to attack. -/
def DYN_088 : CardDef :=
  { WTR.draftCard DYN_088_meta [
      .activated .action true { actionPoints := 1 }
        [{ cost := .removeCounters .steam 2 }] none false { body := .prim .weaponAttack },
      .triggered (.onPlayNthBoostCard 3) false none none
        { body := .prim (.addCounter .self_ .steam (.const 1)) } ] with status := .full }

/-- Pulsewave Harpoon adds a revealed action with defense at most the number of paid Boosts. -/
def DYN_090_R : CardDef :=
  { WTR.draftCard DYN_090_R_meta [
      .triggered .onAttackHero false none none {
        body := .prim (.revealHandSubset .defendingHero 0 false .defendActionAfterBoost) }
    ] with status := .full }

/-- Bios Update boosts one paid-Boost attack and recovers the first suitable Boost banishment. -/
def DYN_091_R : CardDef :=
  { WTR.draftCard DYN_091_R_meta [] (some { body := .seqL [
      .grant (.nextAttackWithCost .boost) (.addPower (.const 3)) .thisTurn,
      .installNextBoostBanishThisTurn {
        supertypes := [.class_ .mechanologist], subtypes := [.item], maxCost := some 2 } ] })
    with status := .full }

/-- Plasma Mainline can move one steam to each eligible entry and is destroyed at zero. -/
def DYN_093_R : CardDef :=
  let filter : CardFilter := { subtypes := [.item], supertypes := [.class_ .mechanologist], maxCost := some 2 }
  let card := WTR.draftCard DYN_093_R_meta [
    .triggered (.onCountersEmptied .steam) false none none { body := .prim (.destroy .self_) },
    .triggered (.onControlledPermanentEnters filter) false none none
      { body := .prim (.moveCounterToEnteringPermanent .steam) } ]
  { card with front := { card.front with entryCounters := [(.steam, 5)] }, status := .full }

/-- A Mechanologist gun hit can expend Powder Keg to destroy equipment defending anywhere on the chain. -/
def DYN_094_B : CardDef :=
  let filter : CardFilter := { types := [.weapon], subtypes := [.gun], supertypes := [.class_ .mechanologist] }
  { WTR.draftCard DYN_094_B_meta [.triggered (.onControlledWeaponHitMatching filter) false none none
    { body := .prim (.attackHitReward (.destroySourceAndDefendingEquipment none)) }] with status := .full }

/-- Blessing of Aether is consumed by the next card even if that card deals no arcane damage. -/
def blessingOfAether (base : CardDef) (amount : Int) : CardDef :=
  blessing base (.grant (.player .controller) (.addToNextArcaneCard (.const amount) .any true) .thisTurn)

/-- Blessing of Aether, red. -/
def DYN_200_R : CardDef := { blessingOfAether DYN_200_R_meta 3 with status := .full }

/-- Blessing of Aether, yellow. -/
def DYN_201_Y : CardDef := { blessingOfAether DYN_201_Y_meta 2 with status := .full }

/-- Blessing of Aether, blue. -/
def DYN_202_B : CardDef := { blessingOfAether DYN_202_B_meta 1 with status := .full }

/-- Dust from the Golden Plains is the Ash associated with Themai. -/
def DYN_002_R : CardDef := { UPR.ashMaterial DYN_002_R_meta "Themai" with status := .full }

/-- Dust from the Red Desert is the Ash associated with Vynserakai. -/
def DYN_003_R : CardDef := { UPR.ashMaterial DYN_003_R_meta "Vynserakai" with status := .full }

/-- Dust from the Shadow Crypts is the Ash associated with Nekria. -/
def DYN_004_R : CardDef := { UPR.ashMaterial DYN_004_R_meta "Nekria" with status := .full }

/-- Galvanic Bender increases its top-card's power while used as material. -/
def DYN_089 : CardDef :=
  { WTR.draftCard DYN_089_meta [.static_ none .self_ (.materialPower 1)] with status := .full }

/-- Phantasmal Symbiosis adds Illusionist to cards with the chosen name. -/
def DYN_215_Y : CardDef :=
  { WTR.draftCard DYN_215_Y_meta [.triggered .onAttack false none none {
      body := .prim (.modifyCardsByName .grantIllusionist) }] with status := .full }

/-- Amethyst Tiara gives the controller's Runechants Spellvoid for the turn. -/
def DYN_171 : CardDef :=
  { WTR.draftCard DYN_171_meta [.activated .instant false {} [{ cost := .destroySelf }] none false {
    body := .grant (.allMatching .controller { nameIn := ["Runechant"] }) (.grantKeyword (.spellvoid 1)) .thisTurn }]
    with status := .full }

/-- Celestial Kimono grants one resource on its first qualifying destruction each turn. -/
def DYN_213 : CardDef :=
  let wardPermanent : CardFilter := { requiresWard := true, excludeTypes := [.token] }
  { WTR.draftCard DYN_213_meta [.triggered (.onSelfOrControlledDestroyed wardPermanent) true none none {
      body := .prim (.gainResource .controller (.const 1)) }]
    with status := .full }

/-- Never Yield separately checks hand, life, and equipment after destroying itself. -/
def DYN_029_B : CardDef :=
  let equipment : CardFilter := { types := [.equipment] }
  { WTR.draftCard DYN_029_B_meta [.triggered .onStartOfTurn false none none {
    body := .seqL [
      .prim (.destroy .self_),
      .ifThen (.handCountEq 0) (.prim (.draw .controller (.const 1))) .nop,
      .ifThen (.compareLifeToOtherHeroes .lt) (.prim (.gainLife .controller (.const 2))) .nop,
      .ifThen (.compareEquipmentToOtherHeroes .lt)
        (.prim (.choosePermanentCounterRemoval .controller .minusOneDefense equipment (optional := false))) .nop
    ] } ] with status := .full }

/-- Annals and Cryptic Crossing distinguish the two kinds of action cards pitched for their payment. -/
def pitchedBothActionKinds : Condition :=
  .and_ (.pitchedForCurrentPlay .attackAction)
    (.pitchedForCurrentPlay { types := [.action], excludeSubtypes := [.attack] })

/-- Annals of Sutcliffe draws and rewards a mixed payment with a Runechant. -/
def DYN_172 : CardDef :=
  { WTR.draftCard DYN_172_meta [
      .activated .action true { actionPoints := 1, resources := 3 } [] none false {
        body := .seqL [
          .prim (.draw .controller (.const 1)),
          .ifThen pitchedBothActionKinds (.prim (.createToken .controller ARC.ARC_112.id 1)) .nop ] } ]
    with status := .full }

/-- Cryptic Crossing gains a one-shot discard and draw when both action kinds pay for it. -/
def DYN_173_Y : CardDef :=
  let reward := Effect.seqL [
    .prim (.discardChoice .defendingHero .any (.const 1)),
    .prim (.draw .controller (.const 1)) ]
  { WTR.draftCard DYN_173_Y_meta [
      .static_ (some pitchedBothActionKinds) .self_
        (.grantTrigger .onFirstDamageToDefendingHero none reward []) ] with status := .full }

/-- Looming Doom turns its controller's Runechants into a countdown for end-phase arcane damage. -/
def DYN_175_B : CardDef :=
  let doom := CounterKind.named "doom"
  let remove := Effect.prim (.removeCounter .self_ doom (.const 1))
  let damage := Effect.prim (.dealDamageToLiving .arcane (.slot 0) (.const 2))
  { WTR.draftCard DYN_175_B_meta [
      .triggered .onEnterArena false none none {
        body := .prim (.destroyControlledRunechants (some doom)) },
      .triggered .onStartOfEndPhase false none none {
        targets := [{ kind := .livingCard, resolveUntargetedEffects := true }]
        body := .ifThen .sourceInArena
          (.ifThen (.sourceCounterLt doom 1) (.prim (.destroy .self_)) (.seqL [remove, damage])) .nop } ]
    with status := .full }

/-- Invoke Suraya transforms a controlled Spectral Shield into the Archangel of Knowledge. -/
def DYN_212_Y : CardDef :=
  let shield : CardFilter := { nameIn := ["Spectral Shield"], types := [.token], subtypes := [.aura] }
  let light : CardFilter := { supertypes := [.talent .light] }
  let arcane := Effect.prim (.dealDamageToLiving .arcane (.slot 0) (.const 1))
  let payment := Effect.banishChosen .controller .soul true light arcane .nop light
  { UPR.invokeWithMaterial DYN_212_Y_meta shield [
      .activated .action true { resources := 2, actionPoints := 1 } [] none false { body := .prim .allyAttack },
      .triggered .onAttack false none none {
        targets := [{ kind := .livingCard }]
        body := payment },
      .triggered (.onDealDamage 1 false) false none none { body := .prim (.gainLifeForAttackDamage .controller) } ]
    with status := .full }

/-- Ironsong Pride adds a sword counter, survives a sword hit, and clears sword counters when it leaves. -/
def DYN_072_R : CardDef :=
  { WTR.draftCard DYN_072_R_meta [
      .triggered .onLeaveArena false none none {
        body := .prim (.clearWeaponCounters .plusOnePower false (some .sword)) },
      .triggered .onStartOfEndPhase false none (some (.not_ (.weaponSubtypeHitThisTurn .sword))) {
        body := .ifThen (.weaponSubtypeHitThisTurn .sword) .nop (.prim (.destroy .self_)) } ]
      (some {
        targets := [{ kind := .permanent .controller, filter := { types := [.weapon], subtypes := [.sword] } }]
        body := .prim (.addCounter (.slot 0) .plusOnePower (.const 1)) })
    with status := .full }

/-- Regicide defeats the Royal hero it hits and its own controller when the chain closes. -/
def DYN_121_B : CardDef :=
  { WTR.draftCard DYN_121_B_meta [
    .static_ none .self_ .forbidDefendersNamedInBanishment,
    .triggered .onHitHero false none (some (.defendingHeroHasTalent .royal)) {
      body := .prim (.heroGroup (.defeatHero .defendingHero)) },
    .triggered .onChainClose false none (some .sourceAttacking) {
      body := .prim (.heroGroup (.defeatHero .controller)) } ] with status := .full }

/-- Emperor can only include red deck cards and can seek out Command and Conquer to attack. -/
def DYN_001 : CardDef :=
  let attack : CardFilter := { CardFilter.attackAction with nameIn := ["Command and Conquer"] }
  { WTR.draftCard DYN_001_meta [
    .static_ none .self_ (.deckCardsMustBeColor .red),
    .activated .action false { actionPoints := 1, resources := 3 } [] none false {
      body := .prim (.heroGroup (.attackWithSearchedCard attack)) } ] with status := .full }

/-- Yoji redirects the next damage for a different hero to himself and prevents one point. -/
def DYN_025 : CardDef :=
  { WTR.draftCard DYN_025_meta [
    .activated .instant true { resources := 3 } [] none false {
      targets := [{ kind := .opposingHero }]
      body := .prim (.heroGroup (.redirectNextDamageToSource (.ownerOfSlot 0) 1)) } ] with status := .full }

/-- Build Nitro Mechanoid from eight distinct declared materials and spend a sub-card to attack. -/
def DYN_092_Y : CardDef :=
  let types := [Supertype.class_ .mechanologist]
  let armor (slot : Subtype) : CardFilter := { supertypes := types, types := [.equipment], subtypes := [slot] }
  let weapon : CardFilter := { supertypes := types, types := [.weapon] }
  let driver : CardFilter := { nameIn := ["Hyper Driver"] }
  let requirements := ([.head, .chest, .arms, .legs].map fun slot => (armor slot, 1)) ++ [(weapon, 1), (driver, 3)]
  let back := DYN_092_Y_meta.back.map fun face => { face with abilities := [
    .activated .action false { actionPoints := 1 } [{ cost := .banishSubcard }] none false {
      body := .prim (.arenaAttack .item) } ] }
  { DYN_092_Y_meta with back, front := { DYN_092_Y_meta.front with
      playEffect := some { body := .prim (.transform (.construct requirements)) } }, status := .full }

/-- Card definitions with behavior available in the simulation database. -/
def overrides : List CardDef := [
  DYN_001, DYN_025, DYN_121_B, DYN_172, DYN_173_Y, DYN_174_R, DYN_175_B, DYN_212_Y, DYN_242_R,
  DYN_029_B,
  DYN_213,
  DYN_171,
  DYN_215_Y,
  DYN_002_R, DYN_003_R, DYN_004_R, DYN_089,
  DYN_005, DYN_030_R, DYN_031_Y, DYN_032_B,
  DYN_039_R, DYN_040_Y, DYN_041_B, DYN_042_R, DYN_043_Y, DYN_044_B,
  DYN_028_B, DYN_045, DYN_066_Y, DYN_067, DYN_068, DYN_069, DYN_071_R, DYN_072_R,
  DYN_088, DYN_090_R, DYN_091_R, DYN_092_Y, DYN_093_R, DYN_094_B, DYN_098_R, DYN_099_Y, DYN_100_B, DYN_107_R, DYN_108_Y, DYN_109_B, DYN_111_Y, DYN_112_B,
  DYN_113, DYN_114, DYN_115, DYN_148_R, DYN_149_Y, DYN_150_B, DYN_192, DYN_193,
  DYN_120_R, DYN_151, DYN_152, DYN_153_R, DYN_154_R, DYN_168_R, DYN_169_Y, DYN_170_B,
  DYN_117, DYN_118,
  DYN_162_R, DYN_163_Y, DYN_164_B,
  DYN_085_R, DYN_086_Y, DYN_087_B,
  DYN_026, DYN_234, DYN_235,
  DYN_036_R, DYN_037_Y, DYN_038_B,
  DYN_240_R,
  DYN_095_R, DYN_096_Y, DYN_097_B, DYN_130_R, DYN_131_Y, DYN_132_B,
  DYN_176_R, DYN_177_Y, DYN_178_B, DYN_182_R, DYN_183_Y, DYN_184_B, DYN_185_R, DYN_186_Y, DYN_187_B,
  DYN_122_B, DYN_155_Y,
  DYN_214,
  DYN_216_R,
  DYN_033_R, DYN_034_Y, DYN_035_B,
  DYN_195_R, DYN_188_R, DYN_189_Y, DYN_190_B,
  DYN_230_R, DYN_231_Y, DYN_232_B, DYN_203_R,
  DYN_204_Y, DYN_205_B, DYN_224_R, DYN_225_Y,
  DYN_226_B, DYN_227_R, DYN_228_Y, DYN_229_B,
  DYN_079_R, DYN_080_Y, DYN_081_B, DYN_046, DYN_123_B,
  DYN_194_Y, DYN_206_R, DYN_207_Y, DYN_208_B,
  DYN_196_B, DYN_197_R, DYN_198_Y, DYN_199_B,
  DYN_200_R, DYN_201_Y, DYN_202_B, DYN_209_R, DYN_210_Y, DYN_211_B,
  DYN_047_R, DYN_065, DYN_048_B, DYN_049_Y, DYN_050_R, DYN_051_Y, DYN_052_B, DYN_053_R, DYN_054_Y, DYN_055_B, DYN_062_R, DYN_063_Y, DYN_064_B,
  DYN_006, DYN_007_R, DYN_008_R, DYN_009_Y, DYN_010_R, DYN_011_Y, DYN_012_B,
  DYN_022_R, DYN_023_Y, DYN_024_B,
  DYN_156_R, DYN_157_Y, DYN_158_B,
  DYN_159_R, DYN_160_Y, DYN_161_B,
  DYN_165_R, DYN_166_Y, DYN_167_B,
  DYN_101_R, DYN_102_Y, DYN_103_B, DYN_104_R, DYN_105_Y, DYN_106_B,
  DYN_217_B, DYN_027, DYN_082_R, DYN_083_Y, DYN_084_B, DYN_236,
   DYN_013_R, DYN_014_Y, DYN_015_B, DYN_016_R, DYN_017_Y,
   DYN_018_B, DYN_019_R, DYN_020_Y, DYN_021_B, DYN_056_R,
   DYN_057_Y, DYN_058_B, DYN_059_R, DYN_060_Y, DYN_061_B,
   DYN_073_R, DYN_074_Y, DYN_075_B, DYN_076_R, DYN_077_Y, DYN_078_B,
   DYN_179_R, DYN_180_Y,
   DYN_181_B, DYN_218_R, DYN_219_Y, DYN_220_B, DYN_221_R, DYN_222_Y, DYN_223_B, DYN_241_R, DYN_243, DYN_244,
   DYN_246, DYN_119_Y,
   DYN_124_R, DYN_125_Y, DYN_126_B, DYN_127_R, DYN_128_Y, DYN_129_B,
   DYN_133_R, DYN_134_Y, DYN_135_B, DYN_136_R, DYN_137_Y, DYN_138_B,
   DYN_139_R, DYN_140_Y, DYN_141_B, DYN_142_R, DYN_143_Y, DYN_144_B,
   DYN_145_R, DYN_146_Y, DYN_147_B]

/-- Logical cards first printed in the Dynasty booster. -/
def dynCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.DYN

end
