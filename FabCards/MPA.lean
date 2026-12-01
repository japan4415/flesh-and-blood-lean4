module

public import FabCards.MPA.Meta
public import FabCards.DYN
public import FabCards.OUT.Meta

@[expose] public section

namespace FabCards.MPA

open Fab FabCards.MPA.Meta

/-- Tap to attack with Humour Plunge. The power bonus follows the current defender's infection. -/
def AMO_002 : CardDef :=
  { WTR.draftCard AMO_002_meta [
      .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .tapSource }]
        none false { body := .prim .weaponAttack },
      .static_ none .self_ (.grantKeyword .goAgain),
      .static_ (some .attackingInfectedHero) .self_ (.addPower (.const 1)) ]
    with status := .full }

/-- Plague Mask protects its controller against Disease creation for the rest of the turn. -/
def AMO_003 : CardDef :=
  { WTR.draftCard AMO_003_meta [.activated .instant false {} [{ cost := .destroySelf }]
      none false { body := .grant (.player .controller) .cantCreateDiseaseTokens .thisTurn }]
    with status := .full }

/-- Apply the printed power or Go Again modifier while the corresponding hero is infected. -/
def infectionModifier (base : CardDef) (condition : Condition) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.static_ (some condition) .self_ modifier]

/-- Generate Bloodrot Pox under the controller of this attack. -/
def hotZone (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
      body := .prim (.createToken .controller ⟨"OUT_234"⟩ 1) }]

/-- Feverish Strike, red. -/
def MPA_036_R : CardDef :=
  { infectionModifier MPA_036_R_meta .controllerInfected (.addPower (.const 1)) with status := .full }

/-- Feverish Strike, yellow. -/
def MPA_037_Y : CardDef :=
  { infectionModifier MPA_037_Y_meta .controllerInfected (.addPower (.const 1)) with status := .full }

/-- Feverish Strike, blue. -/
def MPA_038_B : CardDef :=
  { infectionModifier MPA_038_B_meta .controllerInfected (.addPower (.const 1)) with status := .full }

/-- Lab Rat, red. -/
def MPA_040_R : CardDef :=
  { infectionModifier MPA_040_R_meta .activeDefenderInfected (.addPower (.const 1)) with status := .full }

/-- Lab Rat, yellow. -/
def MPA_041_Y : CardDef :=
  { infectionModifier MPA_041_Y_meta .activeDefenderInfected (.addPower (.const 1)) with status := .full }

/-- Lab Rat, blue. -/
def MPA_042_B : CardDef :=
  { infectionModifier MPA_042_B_meta .activeDefenderInfected (.addPower (.const 1)) with status := .full }

/-- Desperate Drive, red. -/
def MPA_073_R : CardDef :=
  { infectionModifier MPA_073_R_meta .controllerInfected (.grantKeyword .goAgain) with status := .full }

/-- Desperate Drive, yellow. -/
def MPA_074_Y : CardDef :=
  { infectionModifier MPA_074_Y_meta .controllerInfected (.grantKeyword .goAgain) with status := .full }

/-- Desperate Drive, blue. -/
def MPA_075_B : CardDef :=
  { infectionModifier MPA_075_B_meta .controllerInfected (.grantKeyword .goAgain) with status := .full }

/-- Escaped Subject, red. -/
def MPA_076_R : CardDef :=
  { infectionModifier MPA_076_R_meta .activeDefenderInfected (.grantKeyword .goAgain) with status := .full }

/-- Escaped Subject, yellow. -/
def MPA_077_Y : CardDef :=
  { infectionModifier MPA_077_Y_meta .activeDefenderInfected (.grantKeyword .goAgain) with status := .full }

/-- Escaped Subject, blue. -/
def MPA_078_B : CardDef :=
  { infectionModifier MPA_078_B_meta .activeDefenderInfected (.grantKeyword .goAgain) with status := .full }

/-- In the Hot Zone, red. -/
def MPA_082_R : CardDef :=
  { hotZone MPA_082_R_meta with status := .full }

/-- In the Hot Zone, yellow. -/
def MPA_083_Y : CardDef :=
  { hotZone MPA_083_Y_meta with status := .full }

/-- In the Hot Zone, blue. -/
def MPA_084_B : CardDef :=
  { hotZone MPA_084_B_meta with status := .full }

/-- Send the infected defender's arsenal to the bottom of their deck. -/
def MPA_057_B : CardDef :=
  { WTR.draftCard MPA_057_B_meta [] (some {
      body := .ifThen .activeDefenderInfected
        (.prim (.putHeldCardsOnDeckBottom .defendingHero)) .nop }) with status := .full }

/-- Give the infected defender a resource payment that avoids the reaction's damage. -/
def MPA_058_B : CardDef :=
  { WTR.draftCard MPA_058_B_meta [] (some {
      body := .ifThen .activeDefenderInfected
        (.unlessPayResources .defendingHero 3 (.prim (.dealDamage .generic .defendingHero (.const 2)))) .nop })
    with status := .full }

/-- Weaken the infected defender's defending cards for the current attack. -/
def MPA_059_B : CardDef :=
  { WTR.draftCard MPA_059_B_meta [] (some {
      body := .ifThen .activeDefenderInfected
        (.grant .defendingCards (.addDefense (.const (-1))) .thisChainLink) .nop }) with status := .full }

/-- Viral Accelerant copies one of each Disease name to the defending hero. -/
def MPA_063_B : CardDef :=
  { WTR.draftCard MPA_063_B_meta [] (some {
      body := .prim (.createDistinctTokenCopies .controller .defendingHero .disease) }) with status := .full }

/-- If the attacker used an attack reaction, infect the hero hit by the attack. -/
def sneakingDisease (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none (some .attackReactionUsedOnLink) {
    body := .prim (.createToken .defendingHero token 1) }]

/-- Sneaking Exhaustion gives the defender Inertia after a paid attack reaction. -/
def MPA_043_R : CardDef := { sneakingDisease MPA_043_R_meta OUT.Meta.OUT_236_meta.id with status := .full }

/-- Sneaking Rot gives the defender Bloodrot Pox after a paid attack reaction. -/
def MPA_044_R : CardDef := { sneakingDisease MPA_044_R_meta OUT.Meta.OUT_234_meta.id with status := .full }

/-- Sneaking Weakness gives the defender Frailty after a paid attack reaction. -/
def MPA_045_R : CardDef := { sneakingDisease MPA_045_R_meta OUT.Meta.OUT_235_meta.id with status := .full }

/-- A hit on an Assassin hero creates the specified Disease under that hero's control. -/
def spawnDisease (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none (some (.activeDefenderSupertype (.class_ .assassin))) {
    body := .prim (.createToken .defendingHero token 1) }]

/-- Spawn Bloodrot. -/
def MPA_100_R : CardDef := { spawnDisease MPA_100_R_meta OUT.Meta.OUT_234_meta.id with status := .full }

/-- Spawn Frailty. -/
def MPA_101_R : CardDef := { spawnDisease MPA_101_R_meta OUT.Meta.OUT_235_meta.id with status := .full }

/-- Spawn Inertia. -/
def MPA_102_R : CardDef := { spawnDisease MPA_102_R_meta OUT.Meta.OUT_236_meta.id with status := .full }

/-- Gain one defense for the rest of the link when defending a Dagger. -/
def needlebane (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none (some (.defendingAttackSubtype .dagger)) {
    body := .grant .self_ (.addDefense (.const 1)) .thisChainLink }]

/-- Needlebane Cowl. -/
def MPA_137 : CardDef := { needlebane MPA_137_meta with status := .full }

/-- Needlebane Coat. -/
def MPA_138 : CardDef := { needlebane MPA_138_meta with status := .full }

/-- Needlebane Gauntlets. -/
def MPA_139 : CardDef := { needlebane MPA_139_meta with status := .full }

/-- Needlebane Steppers. -/
def MPA_140 : CardDef := { needlebane MPA_140_meta with status := .full }

/-- Viral Diffusion gives the attacking hero one of each Disease as it becomes a defender. -/
def AMO_019_R : CardDef :=
  let tokens := [OUT.Meta.OUT_235_meta.id, OUT.Meta.OUT_236_meta.id, OUT.Meta.OUT_234_meta.id]
  let effects := tokens.map fun token => Effect.prim (.createToken .attackingHero token 1)
  { WTR.draftCard AMO_019_R_meta [
    .triggered .onDefend false none none { body := .seqL effects }] with status := .full }

/-- Create Inertia for each hero when this card attacks or becomes a defender. -/
def AMO_025_B : CardDef :=
  let body := Effect.prim (.createTokenForEachHero OUT.Meta.OUT_236_meta.id)
  { WTR.draftCard AMO_025_B_meta [
      .triggered .onAttack false none none { body },
      .triggered .onDefend false none none { body }]
    with status := .full }

/-- Give a targeted Assassin attack a modifier and a separate hero-hit trigger. -/
def assassinHitReaction (base : CardDef) (modifier : ContinuousMod) (hit : Effect)
    (requiresContract : Bool := false) : CardDef :=
  let attack := ModScope.obj (.slot 0)
  let filter : CardFilter :=
    { supertypes := [.class_ .assassin], keywords := if requiresContract then [.contract] else [] }
  WTR.draftCard base [] (some {
    targets := [{ kind := .attackAction, filter }]
    body := .seqL [
      .grant attack modifier .thisChainLink,
      .grant attack (.grantTrigger .onHitHero none hit) .thisChainLink ] })

/-- Spend two controlled Silver tokens to strengthen the chosen Assassin attack. -/
def MPA_030_Y : CardDef :=
  let silver : CardFilter := { types := [.token], nameIn := ["Silver"] }
  { WTR.draftCard MPA_030_Y_meta [] (some {
    extraCosts := [{ cost := .destroyPermanent silver 2 }]
    targets := [{ kind := .attackAction, filter := { supertypes := [.class_ .assassin] } }]
    body := .grant (.obj (.slot 0)) (.addPower (.const 5)) .thisChainLink }) with status := .full }

/-- Act on Intel strengthens an Assassin Contract and adds its own hero-hit ability. -/
def actOnIntel (base : CardDef) (hit : Effect) : CardDef :=
  assassinHitReaction base (.addPower (.const 1)) hit true

/-- Act on Intel: Haunts banishes the top card of the hit hero's deck. -/
def MPA_052_B : CardDef :=
  { actOnIntel MPA_052_B_meta (.prim (.banishTopDeck .defendingHero 1 false)) with status := .full }

/-- Act on Intel: Plans lets the hit hero choose a card to banish from their arsenal. -/
def MPA_053_Y : CardDef :=
  { actOnIntel MPA_053_Y_meta (.banishChosen .defendingHero .arsenal false .any .nop .nop)
    with status := .full }

/-- Act on Intel: Whereabouts lets the hit hero choose a card to banish from their hand. -/
def MPA_054_R : CardDef :=
  { actOnIntel MPA_054_R_meta (.banishChosen .defendingHero .hand false .any .nop .nop)
    with status := .full }

/-- Add power and give the hero hit by this attack each standard Disease. -/
def MPA_031_B : CardDef :=
  let tokens := [OUT.Meta.OUT_235_meta.id, OUT.Meta.OUT_236_meta.id, OUT.Meta.OUT_234_meta.id]
  let hit := Effect.seqL (tokens.map fun token => .prim (.createToken .defendingHero token 1))
  { assassinHitReaction MPA_031_B_meta (.addPower (.const 3)) hit with status := .full }

/-- Complete a Contract when the attacker hits a hero matching its criterion. -/
def heroHitContract (base : CardDef) (criterion : ContractHitFilter) : CardDef :=
  WTR.draftCard base [.triggered (.onCompleteHitContract criterion) false none none {
    body := .prim (.createToken .controller EVR.EVR_195.id 1) }]

/-- Professional Rivalry rewards a hit against an Assassin hero. -/
def MPA_089_B : CardDef :=
  { heroHitContract MPA_089_B_meta (.hasSupertype (.class_ .assassin)) with status := .full }

/-- Give a targeted Assassin attack Go Again and one Disease on a hero hit. -/
def festering (base : CardDef) (token : CardId) : CardDef :=
  assassinHitReaction base (.grantKeyword .goAgain) (.prim (.createToken .defendingHero token 1))

/-- Festering Exhaustion creates Inertia. -/
def MPA_118_Y : CardDef := { festering MPA_118_Y_meta OUT.Meta.OUT_236_meta.id with status := .full }

/-- Festering Rot creates Bloodrot Pox. -/
def MPA_119_Y : CardDef := { festering MPA_119_Y_meta OUT.Meta.OUT_234_meta.id with status := .full }

/-- Festering Weakness creates Frailty. -/
def MPA_120_Y : CardDef := { festering MPA_120_Y_meta OUT.Meta.OUT_235_meta.id with status := .full }

/-- Create the named Disease for each hero. -/
def seedDisease (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.createTokenForEachHero token) })

/-- Seed Bloodrot. -/
def MPA_125_B : CardDef := { seedDisease MPA_125_B_meta OUT.Meta.OUT_234_meta.id with status := .full }

/-- Seed Frailty. -/
def MPA_126_B : CardDef := { seedDisease MPA_126_B_meta OUT.Meta.OUT_235_meta.id with status := .full }

/-- Seed Inertia. -/
def MPA_127_B : CardDef := { seedDisease MPA_127_B_meta OUT.Meta.OUT_236_meta.id with status := .full }

/-- Decapitate the Disloyal, red. -/
def MPA_033_R : CardDef :=
  { DYN.contractAttack MPA_033_R_meta .noClassOrTalent with status := .full }

/-- Decapitate the Disloyal, yellow. -/
def MPA_034_Y : CardDef :=
  { DYN.contractAttack MPA_034_Y_meta .noClassOrTalent with status := .full }

/-- Decapitate the Disloyal, blue. -/
def MPA_035_B : CardDef :=
  { DYN.contractAttack MPA_035_B_meta .noClassOrTalent with status := .full }

/-- Eviscerate the Enervated, red. -/
def MPA_079_R : CardDef :=
  { DYN.contractAttack MPA_079_R_meta .infectedOwner with status := .full }

/-- Eviscerate the Enervated, yellow. -/
def MPA_080_Y : CardDef :=
  { DYN.contractAttack MPA_080_Y_meta .infectedOwner with status := .full }

/-- Eviscerate the Enervated, blue. -/
def MPA_081_B : CardDef :=
  { DYN.contractAttack MPA_081_B_meta .infectedOwner with status := .full }

/-- Slice the Sickly, red. -/
def MPA_096_R : CardDef :=
  { DYN.contractAttack MPA_096_R_meta .infectedOwner with status := .full }

/-- Slice the Sickly, yellow. -/
def MPA_097_Y : CardDef :=
  { DYN.contractAttack MPA_097_Y_meta .infectedOwner with status := .full }

/-- Slice the Sickly, blue. -/
def MPA_098_B : CardDef :=
  { DYN.contractAttack MPA_098_B_meta .infectedOwner with status := .full }

/-- Viral Sampling, red. -/
def MPA_106_R : CardDef :=
  { heroHitContract MPA_106_R_meta .infected with status := .full }

/-- Viral Sampling, yellow. -/
def MPA_107_Y : CardDef :=
  { heroHitContract MPA_107_Y_meta .infected with status := .full }

/-- Viral Sampling, blue. -/
def MPA_108_B : CardDef :=
  { heroHitContract MPA_108_B_meta .infected with status := .full }

/-- Cure a controlled Disease, gaining life only if it was actually destroyed. -/
def MPA_132 : CardDef :=
  { WTR.draftCard MPA_132_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
        body := .prim (.cure .controlled (.life 1)) }]
    with status := .full }

/-- Cure up to one Disease of each name and make twice as many Silver. -/
def MPA_069_B : CardDef :=
  { WTR.draftCard MPA_069_B_meta [] (some {
      body := .prim (.cure .distinctOpposing (.tokensPerDisease EVR.EVR_195.id 2)) })
    with status := .full }

/-- Mortimer can tap to Cure a Disease of an opponent and create Silver. -/
def mortimerCure (base : CardDef) : CardDef :=
  let silver : CardFilter := { types := [.token], nameIn := ["Silver"] }
  WTR.draftCard base [
    .activated .instant false {} [{ cost := .tapSource }] none false {
      body := .prim (.cure .opposing (.tokensPerDisease EVR.EVR_195.id 1)) },
    .activated .attackReaction false {} [{ cost := .tapSource }, { cost := .destroyPermanent silver 2 }] none false {
      targets := [{ kind := .anyAttack, filter := { supertypes := [.class_ .assassin] } }]
      body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink }]

/-- Dr. Mortimer, Blight of the Pits. -/
def MPA_002 : CardDef := { mortimerCure MPA_002_meta with status := .full }

/-- Dr. Mortimer, young. -/
def MPA_003 : CardDef := { mortimerCure MPA_003_meta with status := .full }

/-- Reward each later Contract completion for an Arakni who activates Bounty Brim. -/
def MPA_013 : CardDef :=
  let silver := Effect.prim (.createToken .controller EVR.EVR_195.id 1)
  { WTR.draftCard MPA_013_meta [.activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
      (some (.heroNamed "Arakni")) true { body := .onContractCompletedThisTurn false silver }]
    with status := .full }

/-- On resolution, perform the reward only if the source was successfully destroyed. -/
def destroyFor (reward : Effect) : Effect :=
  .ifThen .sourceInArena (.seqL [.prim (.destroy .self_),
    .ifThen (.not_ .sourceInArena) reward .nop]) .nop

/-- An Uzuri may sacrifice the vest for two resources after a Contract completion. -/
def MPA_014 : CardDef :=
  let paid := destroyFor (.prim (.gainResource .controller (.const 2)))
  let body := Effect.ifThen (.and_ (.heroNamed "Uzuri") .sourceInArena) (.may paid .nop) .nop
  { WTR.draftCard MPA_014_meta [.triggered .onContractCompleted false none none { body }]
    with status := .full }

/-- Reward the next Contract completion this turn with an action point. -/
def MPA_016 : CardDef :=
  let point := Effect.prim (.gainAP .controller (.const 1))
  { WTR.draftCard MPA_016_meta [.activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
      none true { body := .onContractCompletedThisTurn true point }]
    with status := .full }

/-- The attacking hero chooses a named Disease to create under the hero they hit. -/
def diseaseAfterHit : Effect :=
  let diseases := [OUT.Meta.OUT_235_meta.id, OUT.Meta.OUT_236_meta.id, OUT.Meta.OUT_234_meta.id]
  .chooseOneL (diseases.map fun disease => .prim (.createToken .defendingHero disease 1))

/-- Sick Intent rewards each actual Disease created for an opponent. -/
def MPA_027_R : CardDef :=
  { WTR.draftCard MPA_027_R_meta [
      .triggered .onCompleteDiseaseCreationContract false none none {
        body := .prim (.createToken .controller EVR.EVR_195.id 1) },
      .triggered .onHitHero false none none { body := diseaseAfterHit }]
    with status := .full }

/-- The lockbox sacrifices itself to reward one completed Contract. -/
def rewardLockbox (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onContractCompleted false none none { body := destroyFor reward }]

/-- Serums awards an action point during the controller's action phase. -/
def MPA_066_B : CardDef :=
  { rewardLockbox MPA_066_B_meta (.prim (.gainAP .controller (.const 1))) with status := .full }

/-- Valuables creates two Silver after destroying itself. -/
def MPA_067_B : CardDef :=
  { rewardLockbox MPA_067_B_meta (.prim (.createToken .controller EVR.EVR_195.id 2)) with status := .full }

/-- Arakni can banish a defending hero's top card and complete the Assassin Contract. -/
def breakDownBloodline (base : CardDef) : CardDef :=
  let arakni := Condition.heroNamed "Arakni"
  let assassin : CardFilter := { supertypes := [.class_ .assassin] }
  let reward := Effect.prim (.createToken .controller EVR.EVR_195.id 1)
  let banish := Effect.prim (.banishTopDeck .defendingHero 1 false)
  WTR.draftCard base [
    .triggered (.onCompleteBanishContract (.matching assassin)) false none (some arakni) { body := reward },
    .triggered .onHitHero false none none { body := .ifThen arakni banish .nop } ]

/-- Break Down the Bloodline, red. -/
def MPA_070_R : CardDef := { breakDownBloodline MPA_070_R_meta with status := .full }

/-- Break Down the Bloodline, yellow. -/
def MPA_071_Y : CardDef := { breakDownBloodline MPA_071_Y_meta with status := .full }

/-- Break Down the Bloodline, blue. -/
def MPA_072_B : CardDef := { breakDownBloodline MPA_072_B_meta with status := .full }

/-- Choose a name before revealing the indicated opponent's top card. -/
def nameAndBanish (base : CardDef) (trigger : Trigger) (player : PlayerRef) : CardDef :=
  WTR.draftCard base [.triggered trigger false none none {
    body := .prim (.banishNamedDeckTop player EVR.EVR_195.id) }]

/-- Kill Confirmed tests the defending hero's top card. -/
def MPA_039_R : CardDef := { nameAndBanish MPA_039_R_meta .onAttack .defendingHero with status := .full }

/-- Just My Type tests the attacking hero's top card. -/
def MPA_064_R : CardDef := { nameAndBanish MPA_064_R_meta .onDefend .attackingHero with status := .full }

/-- Name a card and test the defending hero's top card for a match. -/
def MPA_055_B : CardDef :=
  { WTR.draftCard MPA_055_B_meta [] (some {
    body := .prim (.banishNamedDeckTop .defendingHero EVR.EVR_195.id) }) with status := .full }

/-- Enable the printed hit reward after a dagger has hit on the same combat chain. -/
def woundAfterDagger (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none (some (.hitWithWeaponThisChain .dagger)) {
    body := reward }]

/-- Wound Excavation takes one life from the hero it hits. -/
def MPA_049_R : CardDef :=
  { woundAfterDagger MPA_049_R_meta (.prim (.loseLife .defendingHero (.const 1))) with status := .full }

/-- Wound Excision banishes the top two cards of the hero it hits. -/
def MPA_050_R : CardDef :=
  { woundAfterDagger MPA_050_R_meta (.prim (.banishTopDeck .defendingHero 2 false)) with status := .full }

/-- Wound Extraction gives the hero it hits a Disease chosen by its controller. -/
def MPA_051_R : CardDef := { woundAfterDagger MPA_051_R_meta diseaseAfterHit with status := .full }

/-- A Contract completed on this turn funds all three Diseases for each opponent. -/
def MPA_068_B : CardDef :=
  let diseases := [OUT.Meta.OUT_235_meta.id, OUT.Meta.OUT_236_meta.id, OUT.Meta.OUT_234_meta.id]
  let body := Effect.seqL (diseases.map fun disease => .prim (.createTokenForEachHero disease false))
  { WTR.draftCard MPA_068_B_meta [] (some { body := .ifThen .completedContractThisTurn body .nop })
    with status := .full }


/-- Demoralize watches attack action hits on the same chain and rewards banishing an opponent's red card. -/
def MPA_020_R : CardDef :=
  let red : CardFilter := { color := some .red }
  { WTR.draftCard MPA_020_R_meta [
    .triggered (.onCompleteBanishContract (.matching red)) false none none {
      body := .prim (.createToken .controller EVR.EVR_195.id 1) },
    .triggered .onAttackActionHit false none none {
      body := .prim (.banishTopDeck .defendingHero 1 false) }]
    with status := .full }

/-- Mortimer sacrifices the injectors to give the next Assassin attack a Disease trigger. -/
def MPA_015 : CardDef :=
  let assassin : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .assassin] }
  { WTR.draftCard MPA_015_meta [.activated .action false { actionPoints := 1 }
      [{ cost := .destroySelf }] (some (.heroNamed "Dr. Mortimer")) true {
        body := .grant (.nextAttack assassin) (.grantTrigger .onHitHero none diseaseAfterHit) .thisTurn }]
    with status := .full }

/-- A Mortimer attack lets the hit hero choose which Disease the attacker creates. -/
def tripleBlind (base : CardDef) : CardDef :=
  let diseases := [OUT.Meta.OUT_235_meta.id, OUT.Meta.OUT_236_meta.id, OUT.Meta.OUT_234_meta.id]
  let choices := diseases.map fun disease => Effect.prim (.createToken .defendingHero disease 1)
  WTR.draftCard base [.triggered .onHitHero false none (some (.heroNamed "Dr. Mortimer")) {
    body := .chooseOneL choices .defendingHero }]

/-- Triple Blind, red. -/
def MPA_103_R : CardDef := { tripleBlind MPA_103_R_meta with status := .full }

/-- Triple Blind, yellow. -/
def MPA_104_Y : CardDef := { tripleBlind MPA_104_Y_meta with status := .full }

/-- Triple Blind, blue. -/
def MPA_105_B : CardDef := { tripleBlind MPA_105_B_meta with status := .full }

/-- Create the two Diseases each opponent did not select. -/
def MPA_124_Y : CardDef :=
  let diseases := [OUT.Meta.OUT_235_meta.id, OUT.Meta.OUT_236_meta.id, OUT.Meta.OUT_234_meta.id]
  { WTR.draftCard MPA_124_Y_meta [] (some { body := .prim (.chooseOpposingTokens diseases true) })
    with status := .full }

/-- Banger gains power if defended and can be discarded from hand to create Silver. -/
def MPA_141_B : CardDef :=
  let create := Effect.prim (.createToken .controller EVR.EVR_195.id 1)
  { WTR.draftCard MPA_141_B_meta [
      .static_ (some .defendedByAnyCard) .self_ (.addPower (.const 6)),
      .activated .instant false {} [{ cost := .discardSelf }] none false { body := create }]
    with status := .full }

/-- Discard to stop opponents from creating tokens under the player's control this turn. -/
def MPA_142_B : CardDef :=
  let body := Effect.grant (.player .controller) .cantReceiveOpposingTokens .thisTurn
  { WTR.draftCard MPA_142_B_meta [.activated .instant false {} [{ cost := .discardSelf }] none false { body }]
    with status := .full }

/-- Destroy a controlled Silver to play this attack and create two Silver on a hit. -/
def spidersCut (base : CardDef) : CardDef :=
  WTR.draftCard base
    [.triggered .onHitHero false none none { body := .prim (.createToken .controller EVR.EVR_195.id 2) }]
    (some { extraCosts := [{ cost := .destroyPermanent { nameIn := ["Silver"] } 1 }] })

/-- The Spider's Cut, red. -/
def MPA_046_R : CardDef := { spidersCut MPA_046_R_meta with status := .full }

/-- The Spider's Cut, yellow. -/
def MPA_047_Y : CardDef := { spidersCut MPA_047_Y_meta with status := .full }

/-- The Spider's Cut, blue. -/
def MPA_048_B : CardDef := { spidersCut MPA_048_B_meta with status := .full }

/-- Concoct Agony gains its power and arsenal-banish hit trigger after three attack reactions. -/
def MPA_018_Y : CardDef :=
  let spent := some (Condition.attackReactionsAtLeast 3)
  { WTR.draftCard MPA_018_Y_meta [
      .static_ spent .self_ (.addPower (.const 3)),
      .triggered .onHitHero false none spent { body := .prim (.banishArsenal .defendingHero) }]
    with status := .full }

/-- Mutually Assured Destruction infects each hero and banishes their top card on first reactions. -/
def MPA_022_R : CardDef :=
  { WTR.draftCard MPA_022_R_meta [
    .triggered (.onCompleteBanishContract .infectedOwner) false none none {
      body := .prim (.createToken .controller EVR.EVR_195.id 1) },
    .triggered .onFirstReactionCardPlay false none none {
      body := .seqL [
        .prim (.createTokenForEachHero OUT.Meta.OUT_234_meta.id),
        .prim (.banishTopDeckForEachHero 1) ] }
  ] with status := .full }

/-- Offer the recurring Silver payment from the original card in its owner's graveyard. -/
def silverRecovery : Ability :=
  let silver : CardFilter := { types := [.token], nameIn := ["Silver"] }
  .triggered .onStartOfTurnInGraveyard false none none {
    body := .mayDestroyPermanentsToPay .controller silver 2 (.prim .equipSelfFromGraveyard) }

/-- Second Salvos returns after the Silver payment and can untap its hero. -/
def AMO_006 : CardDef :=
  { WTR.draftCard AMO_006_meta [silverRecovery,
    .activated .instant false {} [{ cost := .destroySelf }] none false { body := .prim (.untapHero .controller) }]
    with status := .full }

/-- The mask exchanges one card after returning through Silver. -/
def MPA_009 : CardDef :=
  { WTR.draftCard MPA_009_meta [silverRecovery,
    .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
      body := .seqL [.prim (.draw .controller (.const 1)), .prim (.putHandOnDeck .controller .bottom)] }]
    with status := .full }

/-- Scouting Cloak turns later Contract completions into life. -/
def MPA_010 : CardDef :=
  { WTR.draftCard MPA_010_meta [silverRecovery,
    .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
      body := .onContractCompletedThisTurn false (.prim (.gainLife .controller (.const 1))) }]
    with status := .full }

/-- Pay the recurring Silver cost or give the chosen dagger a Disease ability for the turn. -/
def MPA_006 : CardDef :=
  { WTR.draftCard MPA_006_meta [silverRecovery,
    .activated .attackReaction false { resources := 1 } [{ cost := .destroySelf }] none false {
      targets := [{ kind := .anyWeapon, filter := { subtypes := [.dagger] } }]
      body := .grant (.obj (.slot 0)) (.grantTrigger .onHitHero none diseaseAfterHit) .thisTurn }]
    with status := .full }

/-- Weaken the cards defending the declared Assassin attack against an infected hero. -/
def MPA_007 : CardDef :=
  { WTR.draftCard MPA_007_meta [silverRecovery,
    .activated .attackReaction false {} [{ cost := .destroySelf }] (some .activeDefenderInfected) false {
      targets := [{ kind := .anyAttack, filter := { supertypes := [.class_ .assassin] } }]
      body := .grant .defendingCards (.addDefense (.const (-1))) .thisChainLink }]
    with status := .full }

/-- Give the chosen Assassin attack Go Again after the defender has played a reaction card. -/
def MPA_012 : CardDef :=
  { WTR.draftCard MPA_012_meta [silverRecovery,
    .activated .attackReaction false {} [{ cost := .destroySelf }] (some .defenseReactionPlayedOnLink) false {
      targets := [{ kind := .attackAction, filter := { supertypes := [.class_ .assassin] } }]
      body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink }]
    with status := .full }

/-- Turn one of this card's controller's aura tokens into power for this attacking object. -/
def freeOfBurdens (base : CardDef) : CardDef :=
  let auraToken : CardFilter := { types := [.token], subtypes := [.aura] }
  WTR.draftCard base [
    .activated .instant true {} [{ cost := .destroyPermanent auraToken 1 }] none false {
      body := .grant .self_ (.addPower (.const 1)) .thisTurn }]

/-- Free of Burdens, red. -/
def MPA_147_R : CardDef := { freeOfBurdens MPA_147_R_meta with status := .full }

/-- Free of Burdens, yellow. -/
def MPA_148_Y : CardDef := { freeOfBurdens MPA_148_Y_meta with status := .full }

/-- Free of Burdens, blue. -/
def MPA_149_B : CardDef := { freeOfBurdens MPA_149_B_meta with status := .full }

/-- Carriers sacrifices itself when a Contract is completed to give an opposing hero a Disease. -/
def MPA_065_B : CardDef :=
  let diseases := [OUT.Meta.OUT_235_meta.id, OUT.Meta.OUT_236_meta.id, OUT.Meta.OUT_234_meta.id]
  let reward := Effect.chooseOneL (diseases.map fun token => .prim (.createTokenForChosenOpponent token))
  { rewardLockbox MPA_065_B_meta reward with status := .full }

/-- Give the declared Assassin attack live power only against an infected hero. -/
def easyPrey (base : CardDef) (amount : Int) : CardDef :=
  let assassin : CardFilter := { supertypes := [.class_ .assassin] }
  WTR.draftCard base [] (some {
    targets := [{ kind := .anyAttack, filter := assassin }]
    body := .grant (.obj (.slot 0)) (.conditionalPower .activeDefenderInfected amount) .thisChainLink })

/-- Easy Prey, red. -/
def MPA_115_R : CardDef := { easyPrey MPA_115_R_meta 3 with status := .full }

/-- Easy Prey, yellow. -/
def MPA_116_Y : CardDef := { easyPrey MPA_116_Y_meta 2 with status := .full }

/-- Easy Prey, blue. -/
def MPA_117_B : CardDef := { easyPrey MPA_117_B_meta 1 with status := .full }

/-- Spike Slasher discounts attack reaction cards throughout this combat link. -/
def MPA_028_R : CardDef :=
  { WTR.draftCard MPA_028_R_meta [.triggered .onAttack false none none {
      body := .prim (.discountCardPlaysOnLink { types := [.attackReaction] } 1 .everyPlayer) }] with status := .full }

/-- An Uzuri attack can recover an exactly two-cost attack when its defenders reach two. -/
def repeatReconnaissance (base : CardDef) : CardDef :=
  let twoCost := { CardFilter.attackAction with minCost := some 2, maxCost := some 2 }
  WTR.draftCard base [.triggered (.onDefendedThreshold 2) false none (some (.heroNamed "Uzuri")) {
        body := .ifThen (.sourceDefendedByAtLeast 2)
          (.prim (.putGraveyardCardOnDeck .controller twoCost true)) .nop }]

/-- Repeat Reconnaissance, red. -/
def MPA_090_R : CardDef := { repeatReconnaissance MPA_090_R_meta with status := .full }

/-- Repeat Reconnaissance, yellow. -/
def MPA_091_Y : CardDef := { repeatReconnaissance MPA_091_Y_meta with status := .full }

/-- Repeat Reconnaissance, blue. -/
def MPA_092_B : CardDef := { repeatReconnaissance MPA_092_B_meta with status := .full }

/-- The defender may accept banishment to avoid the bonus after the attacker puts a card away. -/
def MPA_023_R : CardDef :=
  let bonus := Effect.ifThen .sourceAttackingOrDefending
    (.grant .self_ (.addPower (.const 4)) .thisChainLink) .nop
  let banish := Effect.banishChosen .defendingHero .hand false .any .nop .nop
  let decision := Effect.ifThen (.zoneEmpty .defendingHero .hand) bonus
    (.chooseOneL [banish, bonus] .defendingHero)
  let payment := Effect.seqL [.prim (.putHandOnDeck .controller .bottom), decision]
  let effect := Effect.ifThen (.zoneEmpty .controller .hand) .nop (.may payment .nop)
  { WTR.draftCard MPA_023_R_meta [.triggered .onAttack false none none { body := effect }] with status := .full }

/-- Leaving the chain can change attacks on the link that remains open. -/
def departingAttack (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.triggered .onLeaveCombatChain false none none {
    body := .ifThen .hasActiveCombatLink (.grant (.allAttacks .any) modifier .thisChainLink) .nop }]

/-- Continued Coercion grants Go Again to attacks on its link when it leaves. -/
def MPA_019_Y : CardDef :=
  { departingAttack MPA_019_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Flip the Script grants power to attacks on its link when it leaves. -/
def MPA_021_B : CardDef :=
  { departingAttack MPA_021_B_meta (.addPower (.const 1)) with status := .full }

/-- Prolonged Illness copies each Disease when its name is destroyed for the first time this turn. -/
def MPA_032_B : CardDef :=
  { WTR.draftCard MPA_032_B_meta [] (some {
    body := .prim .copyFirstDestroyedDiseasesThisTurn }) with status := .full }

/-- Remember the Mists inspects the hit hero's hand and gives them a timed banished play permission. -/
def MPA_026_B : CardDef := { WTR.draftCard MPA_026_B_meta [
    .triggered .onHitHero false none none { body := .prim (.inspectAndBanishFromHand .defendingHero) },
    .static_ (some .attackEnteredOutsideHandOrArsenal) .self_ (.addPower (.const 2)) ]
  with status := .full }

/-- Plaguewarden's Wraps recover for two Silver and grant an Assassin attack a Disease transfer on hero hit. -/
def MPA_011 : CardDef :=
  let give := Effect.prim (.transferPermanent .controller .defendingHero { subtypes := [.disease] })
  { WTR.draftCard MPA_011_meta [silverRecovery,
      .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
        targets := [{ kind := .attackAction, filter := { supertypes := [.class_ .assassin] } }]
        body := .grant (.obj (.slot 0)) (.grantTrigger .onHitHero none give) .thisChainLink } ]
    with status := .full }

/-- Bribe the Guards spends a controlled Silver to weaken a defender on its own link (CR 7.0.5). -/
def MPA_017_B : CardDef :=
  let silver : CardFilter := { types := [.token], nameIn := ["Silver"] }
  { WTR.draftCard MPA_017_B_meta [
      .activated .instant false {} [{ cost := .destroyPermanent silver 1 }] none false {
        targets := [{ kind := .cardDefendingSource }]
        body := .grant (.obj (.slot 0)) (.addDefense (.const (-1))) .thisCombatChain } ]
    with status := .full }

/-- Tailored Targeting records the named card and checks its Contract on each actual banish. -/
def MPA_029_R : CardDef := { WTR.draftCard MPA_029_R_meta [
    .triggered .onAttack false none none { body := .prim (.nameCardForChain) },
    .triggered (.onCompleteBanishContract .chosenCardName) false none none {
      body := .prim (.createToken .controller EVR.EVR_195.id 1) },
    .triggered .onHeroHitOnSourceLink false none none {
      body := .prim (.banishThroughFirstOtherName .defendingHero) } ] with status := .full }

/-- Isolation Vestment discounts only Assassin attack actions paid toward an infected hero. -/
def AMO_004 : CardDef :=
  let filter : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .assassin] }
  { WTR.draftCard AMO_004_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
        body := .grant (.player .controller) (.discountPlayAttackingInfectedHero filter 1) .thisTurn } ]
    with status := .full }

/-- Prey on Insecurity pays a hand card and itself to strengthen another Stealth attack. -/
def MPA_024_R : CardDef := { WTR.draftCard MPA_024_R_meta [
    .activated .attackReaction false {}
      [{ cost := .putHandCardOnDeckBottom }, { cost := .destroySelf }] none false {
        targets := [{ kind := .otherAttackOnChainOrQueue, filter := { keywords := [.stealth] } }]
        body := .grant (.obj (.slot 0)) (.addPower (.const 3)) .thisCombatChain } ]
  with status := .full }

/-- Surgical Gloves pay by curing the attacking opponent's Disease and break during the End Phase. -/
def AMO_005 : CardDef := { WTR.draftCard AMO_005_meta [
    .activated .instant false {} [{ cost := .cureOpposingDisease }] none false {
      targets := [{ kind := .otherAttackOnChainOrQueue }]
      body := .seqL [
        .grant (.obj (.slot 0)) (.addPower (.const (-1))) .thisCombatChain,
        .prim .destroySelfAtEndPhase ] } ] with status := .full }

/-- Mastery Pack Assassin cards with native effects. -/
def overrides : List CardDef := [
  AMO_005,
  MPA_024_R,
  AMO_004,
  MPA_029_R,
  MPA_017_B,
  MPA_011,
  MPA_026_B,
  MPA_032_B,
  MPA_019_Y, MPA_021_B, MPA_023_R, MPA_028_R,
  MPA_090_R, MPA_091_Y, MPA_092_B,
  MPA_065_B, MPA_115_R, MPA_116_Y, MPA_117_B,
  AMO_006, MPA_006, MPA_007, MPA_009, MPA_010, MPA_012,
  MPA_147_R, MPA_148_Y, MPA_149_B,
  MPA_018_Y, MPA_022_R, MPA_141_B, MPA_142_B,
  MPA_046_R, MPA_047_Y, MPA_048_B,
  MPA_015, MPA_020_R, MPA_103_R, MPA_104_Y, MPA_105_B, MPA_124_Y,
  MPA_030_Y, MPA_049_R, MPA_050_R, MPA_051_R, MPA_052_B, MPA_053_Y, MPA_054_R,
  MPA_068_B,
  MPA_055_B,
  AMO_002, AMO_003, AMO_025_B, MPA_002, MPA_003, MPA_013, MPA_014, MPA_016, MPA_027_R,
  MPA_066_B, MPA_067_B, MPA_070_R, MPA_071_Y, MPA_072_B, MPA_031_B, MPA_089_B, MPA_118_Y, MPA_119_Y, MPA_120_Y,
  MPA_069_B, MPA_125_B, MPA_126_B, MPA_127_B, MPA_132,
  MPA_033_R, MPA_034_Y, MPA_035_B, MPA_039_R, MPA_064_R,
  MPA_079_R, MPA_080_Y, MPA_081_B,
  MPA_096_R, MPA_097_Y, MPA_098_B,
  MPA_106_R, MPA_107_Y, MPA_108_B,
  MPA_036_R, MPA_037_Y, MPA_038_B, MPA_040_R, MPA_041_Y, MPA_042_B,
  MPA_073_R, MPA_074_Y, MPA_075_B, MPA_076_R, MPA_077_Y, MPA_078_B,
  MPA_043_R, MPA_044_R, MPA_045_R, MPA_057_B, MPA_058_B, MPA_059_B, MPA_063_B,
  MPA_082_R, MPA_083_Y, MPA_084_B, MPA_100_R, MPA_101_R, MPA_102_R,
  MPA_137, MPA_138, MPA_139, MPA_140, AMO_019_R]

/-- Logical cards first printed in Mastery Pack Assassin and the Armory deck. -/
def mpaCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MPA

end
