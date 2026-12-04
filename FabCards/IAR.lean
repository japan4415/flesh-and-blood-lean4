module

public import FabCards.IAR.Meta
public import FabCards.DTD
public import FabCards.WTR
public import FabCards.HNT
public import FabCards.ARC
public import FabCards.MON
public import FabCards.ELE
public import FabCards.SEA
public import FabCards.OMN
public import FabCards.SUP

@[expose] public section

namespace FabCards.IAR

open Fab FabCards.IAR.Meta

/-- Hellbound Assault moves into banishment on hit and retains Blood Debt there. -/
def hellbound (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
      body := .prim (.banish .self_ false) }]

/-- Hellbound Assault, red. -/
def IAR_011_R : CardDef := { hellbound IAR_011_R_meta with status := .full }

/-- Hellbound Assault, yellow. -/
def IAR_012_Y : CardDef := { hellbound IAR_012_Y_meta with status := .full }

/-- Hellbound Assault, blue. -/
def IAR_013_B : CardDef := { hellbound IAR_013_B_meta with status := .full }

/-- Gorging Shadowbeast banishes the top card of its controller's deck on attack. -/
def gorging (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
      body := .prim (.banishTopDeck .controller 1 false) }]

/-- Gorging Shadowbeast, red. -/
def IAR_029_R : CardDef := { gorging IAR_029_R_meta with status := .full }

/-- Gorging Shadowbeast, yellow. -/
def IAR_030_Y : CardDef := { gorging IAR_030_Y_meta with status := .full }

/-- Gorging Shadowbeast, blue. -/
def IAR_031_B : CardDef := { gorging IAR_031_B_meta with status := .full }

/-- Whispers Within opts as a defense trigger. -/
def whispers (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
      body := .prim (.opt .controller 1) }]

/-- Whispers Within, red. -/
def IAR_239_R : CardDef := { whispers IAR_239_R_meta with status := .full }

/-- Whispers Within, yellow. -/
def IAR_240_Y : CardDef := { whispers IAR_240_Y_meta with status := .full }

/-- Whispers Within, blue. -/
def IAR_241_B : CardDef := { whispers IAR_241_B_meta with status := .full }

/-- The two separately selectable token faces represented by IAR158. -/
def twoTokenPrintingCardIds : List CardId := [ARC.runechantToken.id, ⟨"IAR_222"⟩]

/-- Create a Gate to I’arathael token on hit. -/
def breach (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onHit false none none {
    body := .prim (.createToken .controller IAR_222_meta.id 1) }]

/-- Breach Flesh, red. -/
def IAR_182_R : CardDef :=
  { breach IAR_182_R_meta with status := .full }

/-- Breach Flesh, yellow. -/
def IAR_183_Y : CardDef :=
  { breach IAR_183_Y_meta with status := .full }

/-- Breach Flesh, blue. -/
def IAR_184_B : CardDef :=
  { breach IAR_184_B_meta with status := .full }

/-- Corporeal Chasm, red. -/
def IAR_185_R : CardDef :=
  { breach IAR_185_R_meta with status := .full }

/-- Corporeal Chasm, yellow. -/
def IAR_186_Y : CardDef :=
  { breach IAR_186_Y_meta with status := .full }

/-- Corporeal Chasm, blue. -/
def IAR_187_B : CardDef :=
  { breach IAR_187_B_meta with status := .full }

/-- Battle Clearing Bellow strengthens the next attack whose base power is at least six. -/
def IAR_040_B : CardDef :=
  { WTR.nextMatchingAttackPower IAR_040_B_meta { minPower := some 6 } 6 with status := .full }

/-- Reveal the top card on attack, adding the printed keyword on six or more base power. -/
def topPowerKeyword (base : CardDef) (keyword : KeywordInst) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .prim (.revealDeckTopForKeyword { minPower := some 6 } keyword) }]

/-- Peak Power, red. -/
def IAR_041_R : CardDef := { topPowerKeyword IAR_041_R_meta .overpower with status := .full }

/-- Peak Power, yellow. -/
def IAR_042_Y : CardDef := { topPowerKeyword IAR_042_Y_meta .overpower with status := .full }

/-- Peak Power, blue. -/
def IAR_043_B : CardDef := { topPowerKeyword IAR_043_B_meta .overpower with status := .full }

/-- Headstrong Stampede, red. -/
def IAR_047_R : CardDef := { topPowerKeyword IAR_047_R_meta .goAgain with status := .full }

/-- Headstrong Stampede, yellow. -/
def IAR_048_Y : CardDef := { topPowerKeyword IAR_048_Y_meta .goAgain with status := .full }

/-- Headstrong Stampede, blue. -/
def IAR_049_B : CardDef := { topPowerKeyword IAR_049_B_meta .goAgain with status := .full }

/-- Grasp of the Darknight opts before creating a Runechant. -/
def IAR_109 : CardDef := { WTR.draftCard IAR_109_meta [
    .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .destroySelf }] none true {
      body := .seqL [.prim (.opt .controller 1), .prim (.createToken .controller ARC.runechantToken.id 1)] }]
  with status := .full }

/-- Battle Prep opts in either case and registers a bonus when played from arsenal. -/
def battlePrep (base : CardDef) (bonus : Int) : CardDef :=
  WTR.draftCard base [] (some {
    body := .seqL [.prim (.opt .controller 2),
      .ifThen .playedFromArsenal (.grant (.nextAttack .any) (.addPower (.const bonus)) .thisTurn) .nop] })

/-- Battle Prep, red. -/
def IAR_233_R : CardDef := { battlePrep IAR_233_R_meta 3 with status := .full }

/-- Battle Prep, yellow. -/
def IAR_234_Y : CardDef := { battlePrep IAR_234_Y_meta 2 with status := .full }

/-- Battle Prep, blue. -/
def IAR_235_B : CardDef := { battlePrep IAR_235_B_meta 1 with status := .full }

/-- The defense checks the top card, while the hand ability improves the next attack. -/
def riseToTheChallenge (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onDefend false none none { body := .prim (.revealDeckTopForDefense WTR.power6Filter 2) },
    .discardFromHand { body := .grant (.nextAttack .any) (.addPower (.const 2)) .thisTurn } ]

/-- Rise to the Challenge, red. -/
def IAR_050_R : CardDef := { riseToTheChallenge IAR_050_R_meta with status := .full }

/-- Rise to the Challenge, yellow. -/
def IAR_051_Y : CardDef := { riseToTheChallenge IAR_051_Y_meta with status := .full }

/-- Rise to the Challenge, blue. -/
def IAR_052_B : CardDef := { riseToTheChallenge IAR_052_B_meta with status := .full }

/-- Create a Runechant and strengthen the next Runeblade or Shadow attack. -/
def otherworldlySins (base : CardDef) (bonus : Nat) : CardDef :=
  let matching : CardFilter := { anySupertypes := [.class_ .runeblade, .talent .shadow] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack matching) (.addPower (.const bonus)) .thisTurn,
    .prim (.createToken .controller ARC.runechantToken.id 1)] })

/-- Otherworldly Sins, red. -/
def IAR_141_R : CardDef :=
  { otherworldlySins IAR_141_R_meta 3 with status := .full }

/-- Otherworldly Sins, yellow. -/
def IAR_142_Y : CardDef :=
  { otherworldlySins IAR_142_Y_meta 2 with status := .full }

/-- Otherworldly Sins, blue. -/
def IAR_143_B : CardDef :=
  { otherworldlySins IAR_143_B_meta 1 with status := .full }

/-- Discard a Runic attack at instant speed to create a Runechant. -/
def runicDiscard (base : CardDef) : CardDef :=
  WTR.draftCard base [.discardFromHand { body := .prim (.createToken .controller ARC.runechantToken.id 1) }]

/-- The attack can be played from its owner's face-up banished cards while retaining Blood Debt. -/
def gloomblade (base : CardDef) (more : List Ability := []) : CardDef :=
  WTR.draftCard base (.static_ none .self_ .playableFromBanished :: more)

/-- Murmuring Gloomblade creates a Runechant when it attacks and again if it hits. -/
def murmuringGloomblade (base : CardDef) : CardDef :=
  let chant : EffectDef := { body := .prim (.createToken .controller ARC.runechantToken.id 1) }
  gloomblade base [.triggered .onAttack false none none chant, .triggered .onHit false none none chant]

/-- Runic Disposition, red. -/
def IAR_146_R : CardDef := { runicDiscard IAR_146_R_meta with status := .full }

/-- Runic Disposition, yellow. -/
def IAR_147_Y : CardDef := { runicDiscard IAR_147_Y_meta with status := .full }

/-- Runic Disposition, blue. -/
def IAR_148_B : CardDef := { runicDiscard IAR_148_B_meta with status := .full }

/-- Runic Reaving, red. -/
def IAR_149_R : CardDef := { runicDiscard IAR_149_R_meta with status := .full }

/-- Runic Reaving, yellow. -/
def IAR_150_Y : CardDef := { runicDiscard IAR_150_Y_meta with status := .full }

/-- Runic Reaving, blue. -/
def IAR_151_B : CardDef := { runicDiscard IAR_151_B_meta with status := .full }

/-- Demonbound Gloomblade, red. -/
def IAR_126_R : CardDef := { gloomblade IAR_126_R_meta with status := .full }

/-- Demonbound Gloomblade, yellow. -/
def IAR_127_Y : CardDef := { gloomblade IAR_127_Y_meta with status := .full }

/-- Demonbound Gloomblade, blue. -/
def IAR_128_B : CardDef := { gloomblade IAR_128_B_meta with status := .full }

/-- Murmuring Gloomblade, red. -/
def IAR_132_R : CardDef := { murmuringGloomblade IAR_132_R_meta with status := .full }

/-- Murmuring Gloomblade, yellow. -/
def IAR_133_Y : CardDef := { murmuringGloomblade IAR_133_Y_meta with status := .full }

/-- Murmuring Gloomblade, blue. -/
def IAR_134_B : CardDef := { murmuringGloomblade IAR_134_B_meta with status := .full }

/-- Prepare the next Shadow attack and retain the printed Go Again of the action. -/
def abyssal (base : CardDef) (mod : ContinuousMod) : CardDef :=
  let filter : CardFilter := { supertypes := [.talent .shadow] }
  let card := WTR.draftCard base [.static_ none .self_ .playableFromBanished]
    (some { body := .grant (.nextAttack filter) mod .thisTurn })
  if card.front.keywords.contains .goAgain then card else
    { card with front := { card.front with keywords := .goAgain :: card.front.keywords } }

/-- Abyssal Bite adds one power to the next Shadow attack. -/
def IAR_206_B : CardDef := { abyssal IAR_206_B_meta (.addPower (.const 1)) with status := .full }

/-- Abyssal Force gives Overpower to the next Shadow attack. -/
def IAR_207_B : CardDef := { abyssal IAR_207_B_meta (.grantKeyword .overpower) with status := .full }

/-- Abyssal Rush grants a hit ability that earns Go Again for the next Shadow attack. -/
def IAR_208_B : CardDef := { abyssal IAR_208_B_meta
    (.grantTrigger .onHit none (.grant .self_ (.grantKeyword .goAgain) .thisChainLink)) with status := .full }

/-- Discard a Zombie on attack to resolve the printed reward. -/
def discardZombieOnAttack (base : CardDef) (reward : Effect) : CardDef :=
  let zombie : CardFilter := { subtypes := [.zombie] }
  let pay := Effect.discardChosen .controller zombie zombie reward .nop
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .ifThen (.zoneCountGe .controller .hand zombie 1) (.may pay .nop) .nop }]

/-- A Zombie discarded on attack strengthens the controller's next attack. -/
def boneMass (base : CardDef) : CardDef :=
  discardZombieOnAttack base (.grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn)

/-- Bone Mass, red. -/
def IAR_072_R : CardDef := { boneMass IAR_072_R_meta with status := .full }

/-- Bone Mass, yellow. -/
def IAR_073_Y : CardDef := { boneMass IAR_073_Y_meta with status := .full }

/-- Bone Mass, blue. -/
def IAR_074_B : CardDef := { boneMass IAR_074_B_meta with status := .full }

/-- Trade the Gate for permission to play a face-up Blood Debt action from banishment. -/
def IAR_222 : CardDef :=
  { WTR.draftCard IAR_222_meta [.activated .instant false { resources := 1 }
      [{ cost := .destroySelf }] none false {
        targets := [{ kind := .cardInZone .controller .banished, filter := { keywords := [.bloodDebt] } }]
        body := .prim (.permitBanishedAction (.slot 0)) }] with status := .full }

/-- Create a Gate controlled by the player resolving this effect. -/
def createGate : Effect := .prim (.createToken .controller IAR_222.id 1)

/-- Add an instant effect whose cost is banishing the card from hand. -/
def handBanish (base : CardDef) (body : Effect) : CardDef :=
  WTR.draftCard base [.banishFromHand body]

/-- Blood Harvest generates three resources at instant speed. -/
def IAR_005 : CardDef :=
  { handBanish IAR_005_meta (.prim (.gainResource .controller (.const 3))) with status := .full }

/-- Corrupt and Conquer blocks reactions when played from banishment and clears the arsenal on a hero hit. -/
def IAR_164_R : CardDef :=
  { WTR.draftCard IAR_164_R_meta [
      .static_ (some .playedFromOwnBanished) .self_ .forbidDefenseReactionsOnAttack,
      .triggered .onHitHero false none none { body := .prim (.banishArsenal .defendingHero) }]
    with status := .full }

/-- Fallen Herald reserves four points of prevention for this turn. -/
def IAR_165_Y : CardDef :=
  { handBanish IAR_165_Y_meta (.prim (.preventNextDamage .controller (.const 4) .thisTurn none))
    with status := .full }

/-- Tribute to Greater Power grants Overpower to the controller's next attack. -/
def IAR_177_R : CardDef :=
  { handBanish IAR_177_R_meta (.grant (.nextAttack .any) (.grantKeyword .overpower) .thisTurn)
    with status := .full }

/-- Rites of Nightfall creates one Gate. -/
def IAR_181_B : CardDef :=
  { WTR.draftCard IAR_181_B_meta [] (some { body := createGate }) with status := .full }

/-- The Gloomblade creates one Gate if the attack hits. -/
def shadowakeGloomblade (base : CardDef) : CardDef :=
  gloomblade base [.triggered .onHit false none none { body := createGate }]

/-- Inspect the deck, then create a Gate if the banished card has the matching color. -/
def pullFromBeyond (base : CardDef) (color : ColorStrip) : CardDef :=
  let prize : Effect := .prim (.createTokenAmount .controller IAR_222.id (.varVal ⟨0⟩))
  let body : Effect := .seqL [
    .prim (.opt .controller 2), .bindBanishTopCount .controller 1 { color := some color } ⟨0⟩ prize]
  let card := WTR.draftCard base [] (some { body })
  if card.front.keywords.contains .goAgain then card else
    { card with front := { card.front with keywords := .goAgain :: card.front.keywords } }

/-- Improve the next Shadow attack and let it create a Gate when it hits. -/
def stepThroughRealms (base : CardDef) (power : Nat) : CardDef :=
  let scope : ModScope := .nextAttack { supertypes := [.talent .shadow] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.addPower (.const power)) .thisTurn,
    .grant scope (.grantTrigger .onHit none createGate) .thisTurn ] })

/-- Cleave the Heavens, red. -/
def IAR_020_R : CardDef := { handBanish IAR_020_R_meta createGate with status := .full }

/-- Cleave the Heavens, yellow. -/
def IAR_021_Y : CardDef := { handBanish IAR_021_Y_meta createGate with status := .full }

/-- Cleave the Heavens, blue. -/
def IAR_022_B : CardDef := { handBanish IAR_022_B_meta createGate with status := .full }

/-- Satiate Bloodthirst, red. -/
def IAR_032_R : CardDef := { handBanish IAR_032_R_meta (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Satiate Bloodthirst, yellow. -/
def IAR_033_Y : CardDef := { handBanish IAR_033_Y_meta (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Satiate Bloodthirst, blue. -/
def IAR_034_B : CardDef := { handBanish IAR_034_B_meta (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Ominous Toll, red. -/
def IAR_078_R : CardDef := { discardZombieOnAttack IAR_078_R_meta createGate with status := .full }

/-- Ominous Toll, yellow. -/
def IAR_079_Y : CardDef := { discardZombieOnAttack IAR_079_Y_meta createGate with status := .full }

/-- Ominous Toll, blue. -/
def IAR_080_B : CardDef := { discardZombieOnAttack IAR_080_B_meta createGate with status := .full }

/-- Shadowake Gloomblade, red. -/
def IAR_135_R : CardDef := { shadowakeGloomblade IAR_135_R_meta with status := .full }

/-- Shadowake Gloomblade, yellow. -/
def IAR_136_Y : CardDef := { shadowakeGloomblade IAR_136_Y_meta with status := .full }

/-- Shadowake Gloomblade, blue. -/
def IAR_137_B : CardDef := { shadowakeGloomblade IAR_137_B_meta with status := .full }

/-- Pull from Beyond, red. -/
def IAR_212_R : CardDef := { pullFromBeyond IAR_212_R_meta .red with status := .full }

/-- Pull from Beyond, yellow. -/
def IAR_213_Y : CardDef := { pullFromBeyond IAR_213_Y_meta .yellow with status := .full }

/-- Pull from Beyond, blue. -/
def IAR_214_B : CardDef := { pullFromBeyond IAR_214_B_meta .blue with status := .full }

/-- Step through Realms, red. -/
def IAR_215_R : CardDef := { stepThroughRealms IAR_215_R_meta 4 with status := .full }

/-- Step through Realms, yellow. -/
def IAR_216_Y : CardDef := { stepThroughRealms IAR_216_Y_meta 3 with status := .full }

/-- Step through Realms, blue. -/
def IAR_217_B : CardDef := { stepThroughRealms IAR_217_B_meta 2 with status := .full }

/-- Unbound by Shadow creates a Gate only if the attack was played from banishment. -/
def IAR_178_R : CardDef :=
  { WTR.draftCard IAR_178_R_meta [.triggered .onAttack false none none {
    body := .ifThen .playedFromOwnBanished createGate .nop }] with status := .full }

/-- Create a Gate when this card defends the attack of a Shadow hero. -/
def damTheShadowake (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none (some (.activeAttackerSupertype (.talent .shadow))) {
    body := createGate }]

/-- Dam the Shadowake, red. -/
def IAR_218_R : CardDef := { damTheShadowake IAR_218_R_meta with status := .full }

/-- Dam the Shadowake, yellow. -/
def IAR_219_Y : CardDef := { damTheShadowake IAR_219_Y_meta with status := .full }

/-- Dam the Shadowake, blue. -/
def IAR_220_B : CardDef := { damTheShadowake IAR_220_B_meta with status := .full }

/-- Create a Gate on attack and offer the named search when it hits. -/
def countdown (base : CardDef) : CardDef :=
  let search := Effect.prim (.searchDeck .controller { nameIn := ["Darkest Hour"] } (some 1) .banished false none)
  WTR.draftCard base [
    .triggered .onAttack false none none { body := createGate },
    .triggered .onHit false none none { body := .may search .nop } ]

/-- Countdown to Extinction, red. -/
def IAR_167_R : CardDef := { countdown IAR_167_R_meta with status := .full }

/-- Countdown to Extinction, yellow. -/
def IAR_168_Y : CardDef := { countdown IAR_168_Y_meta with status := .full }

/-- Countdown to Extinction, blue. -/
def IAR_169_B : CardDef := { countdown IAR_169_B_meta with status := .full }

/-- Offer to banish a card in hand and reward it when that card is Shadow. -/
def shadowBanishAttack (base : CardDef) (reward : Effect) : CardDef :=
  let shadow : CardFilter := { supertypes := [.talent .shadow] }
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .banishChosen .controller .hand true shadow reward .nop }]

/-- Shadowrealm Bloodhound, red. -/
def IAR_194_R : CardDef :=
  { shadowBanishAttack IAR_194_R_meta (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) with status := .full }

/-- Shadowrealm Bloodhound, yellow. -/
def IAR_195_Y : CardDef :=
  { shadowBanishAttack IAR_195_Y_meta (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) with status := .full }

/-- Shadowrealm Bloodhound, blue. -/
def IAR_196_B : CardDef :=
  { shadowBanishAttack IAR_196_B_meta (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) with status := .full }

/-- Shadowrealm Ripper, red. -/
def IAR_197_R : CardDef :=
  { shadowBanishAttack IAR_197_R_meta (.grant .self_ (.addPower (.const 2)) .thisChainLink) with status := .full }

/-- Shadowrealm Ripper, yellow. -/
def IAR_198_Y : CardDef :=
  { shadowBanishAttack IAR_198_Y_meta (.grant .self_ (.addPower (.const 2)) .thisChainLink) with status := .full }

/-- Shadowrealm Ripper, blue. -/
def IAR_199_B : CardDef :=
  { shadowBanishAttack IAR_199_B_meta (.grant .self_ (.addPower (.const 2)) .thisChainLink) with status := .full }

/-- Shadowrealm Walker, red. -/
def IAR_200_R : CardDef :=
  { shadowBanishAttack IAR_200_R_meta (createGate) with status := .full }

/-- Shadowrealm Walker, yellow. -/
def IAR_201_Y : CardDef :=
  { shadowBanishAttack IAR_201_Y_meta (createGate) with status := .full }

/-- Shadowrealm Walker, blue. -/
def IAR_202_B : CardDef :=
  { shadowBanishAttack IAR_202_B_meta (createGate) with status := .full }

/-- Strengthen this attack if it was played from banished and condition its additional ability. -/
def shadowrealmAttack (base : CardDef) (ability : Ability) : CardDef :=
  WTR.draftCard base [.static_ (some .playedFromOwnBanished) .self_ (.addPower (.const 1)), ability]

/-- Harrower gains life based on the damage of its hit when played from banished. -/
def IAR_174_B : CardDef :=
  { shadowrealmAttack IAR_174_B_meta (.triggered .onHitHero false none (some .playedFromOwnBanished) {
    body := .prim (.gainLifeForAttackDamage .controller) }) with status := .full }

/-- Harvester has Overpower if it was played from banished. -/
def IAR_175_R : CardDef :=
  { shadowrealmAttack IAR_175_R_meta (.static_ (some .playedFromOwnBanished) .self_ (.grantKeyword .overpower))
    with status := .full }

/-- Reaper has Go Again if it was played from banished. -/
def IAR_176_Y : CardDef :=
  { shadowrealmAttack IAR_176_Y_meta (.static_ (some .playedFromOwnBanished) .self_ (.grantKeyword .goAgain))
    with status := .full }

/-- Murmur has Go Again once a card has entered its controller's banished zone this turn. -/
def IAR_230_R : CardDef :=
  { WTR.draftCard IAR_230_R_meta [
    .static_ (some .cardEnteredBanishedThisTurn) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Rumbling has Overpower once a card has entered its controller's banished zone this turn. -/
def IAR_231_R : CardDef :=
  { WTR.draftCard IAR_231_R_meta [
    .static_ (some .cardEnteredBanishedThisTurn) .self_ (.grantKeyword .overpower)] with status := .full }

/-- Swordsmanship creates a Flurry token when it was charged into soul. -/
def IAR_253_Y : CardDef :=
  { WTR.draftCard IAR_253_Y_meta [.triggered .onChargedToSoul false none none {
    body := .prim (.createToken .controller ⟨"MPW_135"⟩ 1) }] with status := .full }

/-- Bravery has Go Again and a Courage reward on hit after the controller has charged this turn. -/
def IAR_254_R : CardDef :=
  { MON.optionalCharge IAR_254_R_meta [
    .static_ (some .chargedThisTurn) .self_ (.grantKeyword .goAgain),
    .triggered .onHit false none (some .chargedThisTurn) { body := .prim (.createToken .controller ⟨"DTD_232"⟩ 1) }]
    with status := .full }

/-- These Runechants turn into ordinary tokens when destroyed and have a distinct Usurp trigger. -/
def specialRunechant (base : CardDef) (reward : Effect) : CardDef :=
  let destroy := Effect.prim (.destroy .self_)
  WTR.draftCard base [
    .static_ none .self_ .countsAsRunechant,
    .triggered .onUsurped false none none { body := reward },
    .triggered .onDestroy false none none { body := .prim (.createToken .controller ARC.runechantToken.id 1) },
    .triggered .onStartOfActionPhase false none none { body := destroy },
    .triggered .onPlayAttackAction false none none { body := destroy }]

/-- Runechant of Greed. -/
def IAR_145_Y : CardDef :=
  { specialRunechant IAR_145_Y_meta (.prim (.draw .controller (.const 1))) with status := .full }

/-- Runechant of Envy. -/
def IAR_152_Y : CardDef :=
  { specialRunechant IAR_152_Y_meta (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Runechant of Gluttony. -/
def IAR_153_Y : CardDef :=
  { specialRunechant IAR_153_Y_meta (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- Runechant of Lust. -/
def IAR_154_Y : CardDef :=
  { specialRunechant IAR_154_Y_meta (.prim (.createToken .controller ARC.runechantToken.id 1)) with status := .full }

/-- Runechant of Pride. -/
def IAR_155_Y : CardDef :=
  { specialRunechant IAR_155_Y_meta (.grant .self_ (.addPower (.const 1)) .thisChainLink) with status := .full }

/-- Runechant of Sloth. -/
def IAR_156_Y : CardDef :=
  { specialRunechant IAR_156_Y_meta (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) with status := .full }

/-- Runechant of Wrath. -/
def IAR_157_Y : CardDef :=
  { specialRunechant IAR_157_Y_meta (.grant .self_ (.grantKeyword .overpower) .thisChainLink) with status := .full }

/-- Empower the next attack and conceal the hit hero's banished cards. -/
def IAR_229_R : CardDef :=
  let hit := Effect.prim (.banishedCardEffect (.concealAll .defendingHero))
  { WTR.draftCard IAR_229_R_meta [] (some {
      body := .seqL [
        .grant (.nextAttack .any) (.addPower (.const 3)) .thisTurn,
        .grant (.nextAttack .any) (.grantTrigger .onHitHero none hit) .thisTurn ] })
    with status := .full }

/-- Pay with a Goldfin Harpoon from hand to draw two cards. -/
def IAR_251_Y : CardDef :=
  { WTR.draftCard IAR_251_Y_meta [] (some {
      extraCosts := [{ cost := .discardChoice { nameIn := ["Goldfin Harpoon"] } 1 }],
      body := .prim (.draw .controller (.const 2)) })
    with status := .full }

/-- The printed Demon Ally token created by the Shadow Brute cards. -/
def createBlasmophet : Effect := .prim (.createToken .controller IAR_221_meta.id 1)

/-- The legendary action costs its owner one life when pitched. -/
def IAR_000 : CardDef :=
  { WTR.draftCard IAR_000_meta [.triggered .onPitch false none none {
      body := .prim (.loseLife .controller (.const 1)) }] with status := .full }

/-- Create the Demon Ally and grant Go Again if the player has banished a six-power card. -/
def rumblingHunger (base : CardDef) : CardDef :=
  let reward := Effect.seqL [createBlasmophet, .grant .self_ (.grantKeyword .goAgain) .thisChainLink]
  WTR.draftCard base [.triggered .onHit false none (some .banishedSixPowerThisTurn) {
    body := reward }]

/-- Banish a top card on attack and create the Demon Ally on a hit. -/
def beckoningHunger (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onAttack false none none { body := .prim (.banishTopDeck .controller 1 false) },
    .triggered .onHit false none none { body := createBlasmophet }]

/-- Banish a top card on attack and apply a static effect while six-power history holds. -/
def sixPowerShadow (base : CardDef) (bonus : ContinuousMod) : CardDef :=
  WTR.draftCard base [
    .triggered .onAttack false none none { body := .prim (.banishTopDeck .controller 1 false) },
    .static_ (some .banishedSixPowerThisTurn) .self_ bonus ]

/-- Rumbling Hunger, red. -/
def IAR_014_R : CardDef :=
  { rumblingHunger IAR_014_R_meta with status := .full }

/-- Rumbling Hunger, yellow. -/
def IAR_015_Y : CardDef :=
  { rumblingHunger IAR_015_Y_meta with status := .full }

/-- Rumbling Hunger, blue. -/
def IAR_016_B : CardDef :=
  { rumblingHunger IAR_016_B_meta with status := .full }

/-- Beckoning Hunger, red. -/
def IAR_017_R : CardDef :=
  { beckoningHunger IAR_017_R_meta with status := .full }

/-- Beckoning Hunger, yellow. -/
def IAR_018_Y : CardDef :=
  { beckoningHunger IAR_018_Y_meta with status := .full }

/-- Beckoning Hunger, blue. -/
def IAR_019_B : CardDef :=
  { beckoningHunger IAR_019_B_meta with status := .full }

/-- Feasting Shadowbeast, red. -/
def IAR_023_R : CardDef :=
  { sixPowerShadow IAR_023_R_meta (.addPower (.const 2)) with status := .full }

/-- Feasting Shadowbeast, yellow. -/
def IAR_024_Y : CardDef :=
  { sixPowerShadow IAR_024_Y_meta (.addPower (.const 2)) with status := .full }

/-- Feasting Shadowbeast, blue. -/
def IAR_025_B : CardDef :=
  { sixPowerShadow IAR_025_B_meta (.addPower (.const 2)) with status := .full }

/-- Feeding Frenzy, red. -/
def IAR_026_R : CardDef :=
  { sixPowerShadow IAR_026_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Feeding Frenzy, yellow. -/
def IAR_027_Y : CardDef :=
  { sixPowerShadow IAR_027_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Feeding Frenzy, blue. -/
def IAR_028_B : CardDef :=
  { sixPowerShadow IAR_028_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Create the Demon Ally if a six-power card has been banished this turn. -/
def IAR_037_B : CardDef :=
  { WTR.draftCard IAR_037_B_meta [] (some {
      body := .ifThen .banishedSixPowerThisTurn createBlasmophet .nop })
    with status := .full }

/-- Baalghor banishes cards it sees pitched and strengthens attacks played from its own banishment. -/
def IAR_159 : CardDef :=
  { WTR.draftCard IAR_159_meta [
    .triggered (.onControlledPitch .any) false none none {
      body := .prim (.banishedCardEffect (.banishPitchedCard)) },
    .static_ (some .playedFromBanished) (.allAttacks .attackAction) (.addPower (.const 3))]
    with status := .full }

/-- Head Banging Chorus grants its hit ability until its Suspense aura leaves the arena. -/
def IAR_256_Y : CardDef :=
  let hit := Effect.ifThen (.zoneEmpty .controller .hand) (.prim (.draw .controller (.const 1))) .nop
  { SUP.suspenseAura IAR_256_Y_meta [
    .static_ none .self_ (.firstMatchingAttackGetsTrigger [.class_ .guardian, .talent .revered] .onHitHero hit)]
    with status := .full }

/-- Blasmophet permits one Blood Debt action per turn and checks its upkeep on every end phase. -/
def IAR_221 : CardDef :=
  { WTR.draftCard IAR_221_meta [
    .static_ none .self_ (.playOneMatchingFromBanished { types := [.action], keywords := [.bloodDebt] }),
    .triggered .onEachEndPhase false none none { body := .seqL [
      .banishChosen .controller .hand true .any .nop .nop,
      .ifThen .banishedBloodDebtThisTurn .nop (.prim (.destroy .self_))] }]
    with status := .full }

/-- Planar Chaos expands the next Gate activation's target to any player's banished zone. -/
def IAR_180_R : CardDef :=
  { WTR.draftCard IAR_180_R_meta [] (some { body := .seqL [createGate,
    .grant (.player .controller) (.nextActivationMayTargetAnyBanished IAR_222.id) .thisTurn] })
    with status := .full }

/-- Dimenxxional Ferryman bottoms itself and a face-up Blood Debt action in the chosen order. -/
def IAR_179_B : CardDef :=
  { WTR.draftCard IAR_179_B_meta [] (some {
    body := .prim (.banishedCardEffect (.bottomWithSource { types := [.action], keywords := [.bloodDebt] })) })
    with status := .full }

/-- Chains of Consecration shields all recipients from the declared Ally this turn. -/
def IAR_259_Y : CardDef :=
  { WTR.draftCard IAR_259_Y_meta [] (some {
    targets := [{ kind := .livingCard false, filter := { subtypes := [.ally] } }]
    body := .prim (.preventAllDamageOnce .controller none (some (.slot 0))) })
    with status := .full }

/-- Hoodwink discards itself and any other selected cards to shield their combined base defense. -/
def IAR_262_B : CardDef :=
  { WTR.draftCard IAR_262_B_meta [.activated .instant false {} [{ cost := .discardSelfAndAnyHandCards ⟨0⟩ }]
    none false { body := .prim (.preventNextDamage .controller (.varVal ⟨0⟩) .thisTurn (some .arcane)) }]
    with status := .full }

/-- Channel Stormgarden creates Lightning Flow and watches its controller's first such destruction. -/
def IAR_257_Y : CardDef :=
  { WTR.draftCard IAR_257_Y_meta [
    .triggered .onEnterArena false none none { body := .prim (.createToken .controller OMN.OMN_203.id 1) },
    .triggered (.onFirstDestroyedByController OMN.lightningFlowFilter) false none none {
      body := .prim (.amp .controller 1) },
    ELE.channelMaintenance (.talent .lightning)]
    with status := .full }

/-- Violent Gusto records the chosen Aura's name on this attack for its later hero hit. -/
def IAR_228_R : CardDef :=
  { WTR.draftCard IAR_228_R_meta [
    .triggered .onAttackHero false none none { body := .prim (.permanentControl (.nameAndReturnAura .defendingHero)) },
    .triggered .onHitHero false none none { body := .prim (.permanentControl (.returnNamedAuras .defendingHero)) }]
    with status := .full }

/-- Crushing Headache clears the non-attack actions actually revealed from its crushed hero's two zones. -/
def IAR_244_R : CardDef :=
  { WTR.draftCard IAR_244_R_meta [.triggered .onCrush false none none {
    body := .prim (.privateCardMove (.revealHandAndArsenal .defendingHero {
      types := [.action], excludeSubtypes := [.attack] })) }]
    with status := .full }

/-- Both Viserai printings share their front-side Runechant trigger and Usurper's back-side abilities. -/
def shadowViserai (base : CardDef) : CardDef :=
  let rune := ARC.runechantToken.id
  let front := { base.front with abilities := [
    .triggered (.onCreateToken rune) false none none { body := .seqL [
      .prim (.banishTopDeck .controller 1 false),
      .prim (.transform (.traverse false (.creations rune 3)))] } ] }
  let back := base.back.map fun face => { face with abilities := [
    .static_ none .self_ (.firstPlayedAttackActionWithKeywordGoAgain .bloodDebt),
    .triggered .onEachEndPhase false none none {
      body := .prim (.transform (.traverse true (.creationOrActivation IAR_222.id) true)) } ] }
  { base with front, back }

/-- Viserai, the Forsaken. -/
def IAR_106 : CardDef := { shadowViserai IAR_106_meta with status := .full }

/-- Viserai, Between Worlds. -/
def IAR_107 : CardDef := { shadowViserai IAR_107_meta with status := .full }

/-- Usurp the Shadow Throne is discounted after an Usurp and converts a hit into a life exchange. -/
def IAR_110_B : CardDef :=
  { WTR.draftCard IAR_110_B_meta [
    .static_ (some .usurpedThisTurn) .self_ .playableFromBanished,
    .static_ (some .usurpedThisTurn) .self_ (.modifyCost (-6)),
    .triggered .onHitHero false none none {
      body := .prim (.banishedCardEffect (.concealAllAndExchangeLife .defendingHero)) }]
    with status := .full }

/-- Arknight Descendancy counts all controlled Runechants and exchanges up to 3 life for tokens when banished. -/
def IAR_111_B : CardDef :=
  { WTR.draftCard IAR_111_B_meta [
    .static_ none .self_ (.modifyPlayCostPerRunechant (-1)),
    .triggered .onBanish false none none {
      body := .prim (.lifeLossEffect (.payLifeForTokens 3 ARC.runechantToken.id)) }]
    with status := .full }

/-- Bloodsong Gloomblade may banish an Aura permanent controlled by the hero it hits. -/
def IAR_114_R : CardDef :=
  { gloomblade IAR_114_R_meta [.triggered .onHitHero false none none {
    targets := [{ kind := .aura .defendingHero, minCount := 0 }]
    body := .prim (.banish (.slot 0) false) }]
    with status := .full }

/-- Embrace Sin empowers the next attack and gives a single Runechant-Aura play from banishment. -/
def IAR_120_Y : CardDef :=
  let rune : CardFilter := { subtypes := [.aura], nameContains := some "Runechant" }
  { WTR.draftCard IAR_120_Y_meta [] (some { body := .seqL [
    .grant (.nextAttack .any) (.addPower (.const 2)) .thisTurn,
    .grant (.player .controller) (.playOneMatchingFromBanished rune) .thisTurn] })
    with status := .full }

/-- Sonata Dystopia converts an X-resource and X-Runechant payment into the next attack action's bonuses. -/
def IAR_144_B : CardDef :=
  let rune : CardFilter := { runechantObject := true }
  let next := ModScope.nextAttack .attackAction
  let create := Effect.prim (.createTokenAmount .controller ARC.runechantToken.id .xValue)
  let printed := { IAR_144_B_meta with front := { IAR_144_B_meta.front with keywords := [.goAgain] } }
  { WTR.draftCard printed [] (some {
    extraCosts := [{ cost := .destroyVariablePermanents rune }]
    body := .seqL [
      .grant (.nextCardCosts .attackAction 1) (.reduceCostBy .xValue) .thisTurn,
      .grant next (.addPower .xValue) .thisTurn,
      .grant next (.grantKeyword .overpower) .thisTurn,
      .grant next (.grantTrigger .onHit none create) .thisTurn] })
    with status := .full }

/-- The hero hit by the Gloomblade chooses which card to banish from the specified zone. -/
def handOrArsenalGloomblade (base : CardDef) (zone : ZoneRef) : CardDef :=
  gloomblade base [.triggered .onHitHero false none none {
    body := .banishChosen .defendingHero zone false .any .nop .nop }]

/-- Cullingsong Gloomblade banishes a card from its hit hero's hand. -/
def IAR_115_R : CardDef :=
  { handOrArsenalGloomblade IAR_115_R_meta .hand with status := .full }

/-- Plundersong Gloomblade banishes a card from its hit hero's arsenal. -/
def IAR_116_R : CardDef :=
  { handOrArsenalGloomblade IAR_116_R_meta .arsenal with status := .full }

/-- Corpse Cover sacrifices or discards an Ally before installing a shield. -/
def corpseCover (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant true {} [
    { cost := .destroyOrDiscard { subtypes := [.ally] } 1 }]
    (some .sourceDefending) false {
      body := .prim (.preventNextDamage .controller (.const 2) .thisTurn) }]

/-- Corpse Cover, red. -/
def IAR_097_R : CardDef := { corpseCover IAR_097_R_meta with status := .full }

/-- Corpse Cover, yellow. -/
def IAR_098_Y : CardDef := { corpseCover IAR_098_Y_meta with status := .full }

/-- Corpse Cover, blue. -/
def IAR_099_B : CardDef := { corpseCover IAR_099_B_meta with status := .full }

/-- Offer the choice between destroying an ally and discarding one before granting the reward. -/
def optionalAllyPayment (reward : Effect) : Effect :=
  let ally : CardFilter := { subtypes := [.ally] }
  let controlled := Condition.hasDestructionChoice ally
  let inHand : Condition := .zoneCountGe .controller .hand ally 1
  let destroy := Effect.destroyPermanentChoice .controller ally false reward .nop
  let discard := Effect.discardChosen .controller ally ally reward .nop
  let choose := Effect.ifThen controlled
    (.ifThen inHand (.chooseOneL [destroy, discard]) destroy) discard
  .ifThen (.or_ controlled inHand) (.may choose .nop) .nop

/-- Danse Macabre can give the entering Ally one attack with Go Again before its end-phase destruction. -/
def IAR_091 : CardDef :=
  let ally : CardFilter := { subtypes := [.ally] }
  { WTR.draftCard IAR_091_meta [
      .triggered (.onControlledPermanentEnters ally) false none none {
        body := .prim (.tapCards (.supportEnteringAlly 2)) } ]
    with status := .full }

/-- Bone Barrier gains defense on the current link when its controller pays with an ally. -/
def IAR_093_B : CardDef :=
  let bonus := Effect.grant .self_ (.addDefense (.const 2)) .thisChainLink
  { WTR.draftCard IAR_093_B_meta [.triggered .onDefend false none none {
      body := optionalAllyPayment bonus }] with status := .full }

/-- Give a hit reward after the controller chooses and completes one of the two ally payments. -/
def allyPaymentOnHit (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none { body := optionalAllyPayment reward }]

/-- Bonded Burial makes the hit hero discard. -/
def burialReward : Effect := .prim (.discardChoice .defendingHero .any (.const 1))

/-- Mutual Sacrifice takes two life from the hit hero. -/
def sacrificeReward : Effect := .prim (.loseLife .defendingHero (.const 2))

/-- Bonded Burial, red. -/
def IAR_100_R : CardDef := { allyPaymentOnHit IAR_100_R_meta burialReward with status := .full }

/-- Bonded Burial, yellow. -/
def IAR_101_Y : CardDef := { allyPaymentOnHit IAR_101_Y_meta burialReward with status := .full }

/-- Bonded Burial, blue. -/
def IAR_102_B : CardDef := { allyPaymentOnHit IAR_102_B_meta burialReward with status := .full }

/-- Mutual Sacrifice, red. -/
def IAR_103_R : CardDef := { allyPaymentOnHit IAR_103_R_meta sacrificeReward with status := .full }

/-- Mutual Sacrifice, yellow. -/
def IAR_104_Y : CardDef := { allyPaymentOnHit IAR_104_Y_meta sacrificeReward with status := .full }

/-- Mutual Sacrifice, blue. -/
def IAR_105_B : CardDef := { allyPaymentOnHit IAR_105_B_meta sacrificeReward with status := .full }

/-- Rush of Knowledge can convert a controlled Ponder into a draw and action point. -/
def IAR_252_B : CardDef :=
  let ponder : CardFilter := { types := [.token], nameIn := ["Ponder"] }
  let reward := Effect.seqL [.prim (.draw .controller (.const 1)), .prim (.gainAP .controller (.const 1))]
  { WTR.draftCard IAR_252_B_meta [.triggered .onAttack false none none {
      body := .destroyPermanentChoice .controller ponder true reward .nop }] with status := .full }

/-- Pay the equipment's printed cost to conceal a Blood Debt card in the controller's banished zone. -/
def repentance (base : CardDef) (cost : ExtraCost := .destroySelf) : CardDef :=
  let choice : PublicConcealChoice := { scope := .banished .controller, filter := { keywords := [.bloodDebt] } }
  WTR.draftCard base [.activated .instant false {} [{ cost }] none false {
    body := .prim (.concealPublicCards (.choose choice)) }]

/-- Hex Gauntlet can be banished to conceal a Blood Debt card, including itself. -/
def IAR_004 : CardDef := { repentance IAR_004_meta .banishSelf with status := .full }

/-- Grille of Repentance. -/
def IAR_161 : CardDef := { repentance IAR_161_meta with status := .full }

/-- Robe of Repentance. -/
def IAR_162 : CardDef := { repentance IAR_162_meta with status := .full }

/-- Path of Repentance. -/
def IAR_163 : CardDef := { repentance IAR_163_meta with status := .full }

/-- When defending, conceal a card in the attacking hero's banished zone. -/
def IAR_223 : CardDef :=
  { WTR.draftCard IAR_223_meta [.triggered .onDefend false none none {
    body := .prim (.concealPublicCards (.choose { scope := .banished .attackingHero })) }] with status := .full }

/-- Conceal up to three cards, creating one Runechant for each Shadow card turned face down. -/
def IAR_121_Y : CardDef :=
  let choice : PublicConcealChoice := {
    scope := .banished .controller
    limit := 3
    optional := true
    reward := some ({ supertypes := [.talent .shadow] }, ARC.runechantToken.id) }
  { WTR.draftCard IAR_121_Y_meta [] (some { body := .prim (.concealPublicCards (.choose choice)) })
    with status := .full }

/-- Reveal the top card while defending and keep only a six-power match on top. -/
def IAR_038 : CardDef :=
  { WTR.draftCard IAR_038_meta [.triggered .onDefend false none none {
    body := .prim (.revealDeckTopForNextAttack WTR.power6Filter) }] with status := .full }

/-- Apex Buster can be discarded to destroy a defender of your large attack. -/
def IAR_039_Y : CardDef :=
  { WTR.draftCard IAR_039_Y_meta [
      .activated .instant false { resources := 2 } [{ cost := .discardSelf }] none false {
        targets := [{ kind := .cardDefendingControlledAttack 6 }]
        body := .prim (.destroy (.slot 0)) } ] with status := .full }

/-- Set up the next attack with a power bonus and conditional Overpower. -/
def rocktopBellow (base : CardDef) (bonus : Int) : CardDef :=
  let card := { base with front := { base.front with keywords := (.goAgain :: base.front.keywords).eraseDups } }
  WTR.draftCard card [] (some { body := .seqL [
    .prim (.revealDeckTopForNextAttack WTR.power6Filter (some .overpower)),
    .grant (.nextAttack .any) (.addPower (.const bonus)) .thisTurn ] })

/-- Rocktop Bellow, red. -/
def IAR_044_R : CardDef := { rocktopBellow IAR_044_R_meta 4 with status := .full }

/-- Rocktop Bellow, yellow. -/
def IAR_045_Y : CardDef := { rocktopBellow IAR_045_Y_meta 3 with status := .full }

/-- Rocktop Bellow, blue. -/
def IAR_046_B : CardDef := { rocktopBellow IAR_046_B_meta 2 with status := .full }

/-- Restless Looter can tap to exchange a hand card for a draw. -/
def IAR_063_R : CardDef :=
  let draw := Effect.prim (.draw .controller (.const 1))
  { WTR.draftCard IAR_063_R_meta [.activated .instant false {} [{ cost := .tapSource }] none false {
    body := .discardChosen .controller .any .any draw .nop }] with status := .full }

/-- Turn a controlled Ally's tap into a printed Action with Go Again. -/
def restlessUtility (base : CardDef) (benefit : Effect) : CardDef :=
  WTR.draftCard base [.activated .action false { actionPoints := 1 } [{ cost := .tapSource }] none true {
    body := benefit }]

/-- Restless Cleric restores one life to its controller. -/
def IAR_084_R : CardDef :=
  { restlessUtility IAR_084_R_meta (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Restless Corporal taps to recover a card and gives Go Again. -/
def IAR_085_R : CardDef :=
  { restlessUtility IAR_085_R_meta (.prim (.recoverBanished .controller false)) with status := .full }

/-- At every turn's start, Bridge survives if its controller recovers an eligible Zombie. -/
def IAR_058_B : CardDef :=
  let upkeep : EffectDef := {
    body := .prim (.recoverBanished .controller true (.maintainSource { subtypes := [.zombie] })) }
  { WTR.draftCard IAR_058_B_meta [
      .triggered .onStartOfTurn false none none upkeep,
      .triggered .onOpponentStartOfTurn false none none upkeep ] with status := .full }

/-- Offer to recover a banished card and reward a revealed Zombie. -/
def shadowrealm (base : CardDef) (reward : BanishedRecoveryReward) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.recoverBanished .controller true reward) })

/-- Shadowrealm Solace grants life for a recovered Zombie. -/
def IAR_081_B : CardDef := { shadowrealm IAR_081_B_meta (.life 1) with status := .full }

/-- Shadowrealm Strength powers up the next attack for a recovered Zombie. -/
def IAR_082_R : CardDef := { shadowrealm IAR_082_R_meta (.power 3) with status := .full }

/-- Shadowrealm Swiftness gives the next attack Go Again for a recovered Zombie. -/
def IAR_083_Y : CardDef := { shadowrealm IAR_083_Y_meta .goAgain with status := .full }

/-- Recover a banished card after discarding a Zombie on attack. -/
def malignantMigration (base : CardDef) : CardDef :=
  discardZombieOnAttack base (.prim (.recoverBanished .controller false))

/-- Malignant Migration, red. -/
def IAR_075_R : CardDef := { malignantMigration IAR_075_R_meta with status := .full }

/-- Malignant Migration, yellow. -/
def IAR_076_Y : CardDef := { malignantMigration IAR_076_Y_meta with status := .full }

/-- Malignant Migration, blue. -/
def IAR_077_B : CardDef := { malignantMigration IAR_077_B_meta with status := .full }

/-- Restless Plowman gives one resource to its controller. -/
def IAR_087_R : CardDef :=
  { restlessUtility IAR_087_R_meta (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- Restless Templar creates a Gate when one of its controller's Decay Zombies dies. -/
def IAR_059_R : CardDef :=
  let zombie : CardFilter := { subtypes := [.zombie], keywords := [.decay] }
  { WTR.draftCard IAR_059_R_meta [
      .triggered (.onControlledAllyDeath zombie) false none none { body := createGate }]
    with status := .full }

/-- Dark Arcanite Helm uses the standard Shadow Resist rule. -/
def IAR_224 : CardDef := { IAR_224_meta with status := .full }

/-- Dark Arcanite Plating uses the standard Shadow Resist rule. -/
def IAR_225 : CardDef := { IAR_225_meta with status := .full }

/-- Dark Arcanite Gloves use the standard Shadow Resist rule. -/
def IAR_226 : CardDef := { IAR_226_meta with status := .full }

/-- Dark Arcanite Boots use the standard Shadow Resist rule. -/
def IAR_227 : CardDef := { IAR_227_meta with status := .full }

/-- Restless Shieldmaiden uses the standard Decay and Shadow Resist rules. -/
def IAR_088_R : CardDef := { IAR_088_R_meta with status := .full }

/-- Offer the hand-to-deck cost option before setting up the next Shadow attack. -/
def darkestHour (base : CardDef) (bonus : Int) : CardDef :=
  let face := { base.front with keywords := (.goAgain :: base.front.keywords).eraseDups }
  let shadow : CardFilter := { supertypes := [.talent .shadow] }
  WTR.draftCard { base with front := face } [] (some {
    handCardInsteadOfResources := true
    body := .grant (.nextAttack shadow) (.addPower (.const bonus)) .thisTurn })

/-- Darkest Hour, red. -/
def IAR_209_R : CardDef := { darkestHour IAR_209_R_meta 4 with status := .full }

/-- Darkest Hour, yellow. -/
def IAR_210_Y : CardDef := { darkestHour IAR_210_Y_meta 3 with status := .full }

/-- Darkest Hour, blue. -/
def IAR_211_B : CardDef := { darkestHour IAR_211_B_meta 2 with status := .full }

/-- When played after Edge of Autumn, this gains Go Again and sets up a hit reward. -/
def IAR_245_R : CardDef :=
  let reward := Effect.grant (.nextAttack .any) (.addPower (.const 2)) .thisCombatChain
  let combo := Effect.seqL [
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink,
    .grant .self_ (.grantTrigger .onHit none reward) .thisChainLink ]
  { WTR.comboAttack IAR_245_R_meta "Edge of Autumn" combo with status := .full }

/-- Corrupted Corpse gives Go Again to its attacks while its ability is functional. -/
def IAR_090 : CardDef := { WTR.draftCard IAR_090_meta [
    .static_ none (.allAttacks .any) (.grantKeyword .goAgain) ] with status := .full }

/-- Produce a Corrupted Corpse in banished, subject to normal play permission. -/
def corruptedCorpse : Effect := .prim (.createCard .controller IAR_090.id (.const 1) .banished)

/-- Vox Necropolis — grant tapped graveyard and banished entry attacks and Zombie actions. -/
def IAR_055 : CardDef :=
  let zombie : CardFilter := { subtypes := [.zombie] }
  { WTR.draftCard IAR_055_meta [
    .static_ none .self_ (.graveyardOrBanishedAllyAttackOnEntry zombie),
    .static_ none .self_ (.grantTappedAllyAttack zombie 1 false)]
    with status := .full }

/-- Tome of Necrosis — destroy or discard one Ally, then draw and untap your hero. -/
def IAR_092_R : CardDef :=
  { WTR.draftCard IAR_092_R_meta [] (some {
    extraCosts := [{ cost := .destroyOrDiscard { subtypes := [.ally] } 1 }]
    body := .seqL [.prim (.draw .controller (.const 1)), .prim (.untapHero .controller)] })
    with status := .full }

/-- A Forsaken Strike mode combination without repeating any chosen instruction. -/
def forsakenMode (gate power again : Bool) (label : String) : ModeSpec :=
  { label := some label
    materialCount := some (([gate, power, again].filter id).length)
    onAttack := if gate then some createGate else none
    body := .seqL (
      (if power then [.grant .self_ (.addPower (.const 2)) .thisChainLink] else []) ++
      (if again then [.grant .self_ (.grantKeyword .goAgain) .thisChainLink] else [])) }

/-- Forsaken Strike — choose a distinct mode per Zombie paid, capped at all three modes. -/
def IAR_057_Y : CardDef :=
  { WTR.draftCard IAR_057_Y_meta [] (some {
    extraCosts := [{ cost := .destroyOrDiscard { subtypes := [.zombie] } 3 3, optional := true }]
    modes := [
      forsakenMode true false false "Create a Gate",
      forsakenMode false true false "+2 power",
      forsakenMode false false true "Go again",
      forsakenMode true true false "Create a Gate and +2 power",
      forsakenMode true false true "Create a Gate and go again",
      forsakenMode false true true "+2 power and go again",
      forsakenMode true true true "Create a Gate, +2 power, and go again"] })
    with status := .full }

/-- An instant Bind Aura granting its host power and the same reward on a hero hit or death. -/
def allyMark (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [
    .static_ none .boundPermanent (.addPower (.const 1)),
    .static_ none .boundPermanent (.grantTrigger .onHitHero none reward),
    .static_ none .boundPermanent (.grantTrigger .onDeath none reward)
  ] (some { body := .prim (.transform (.bindAsEntering { subtypes := [.ally] })) })

/-- Mark of Neverest — conceal a card in banishment to create a Corrupted Corpse. -/
def IAR_066_B : CardDef :=
  { allyMark IAR_066_B_meta (.prim (.concealPublicCards (.choose {
    scope := .banished .controller, optional := true, createdCardReward := some IAR_090.id })))
    with status := .full }

/-- Mark of Pathstone — the ally's hero hit and death each gain a life. -/
def IAR_067_B : CardDef :=
  { allyMark IAR_067_B_meta (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Mark of Ushering — the ally's hero hit and death each create a Gate. -/
def IAR_068_B : CardDef :=
  { allyMark IAR_068_B_meta createGate with status := .full }

/-- Both Malice heroes give one chosen Zombie graveyard play and observe controlled Zombie deaths. -/
def malice (base : CardDef) : CardDef :=
  let zombie : CardFilter := { subtypes := [.zombie] }
  WTR.draftCard base [
    .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .tapSource }] none true {
      targets := [{ kind := .cardInZone .controller .graveyard, filter := zombie }]
      body := .prim (.prepareGraveyardPlay (.allowTarget (.slot 0))) },
    .triggered (.onControlledAllyDeath zombie true) false none none { body := corruptedCorpse } ]

/-- Malice, Domina of the Dead. -/
def IAR_053 : CardDef := { malice IAR_053_meta with status := .full }

/-- Malice, young. -/
def IAR_054 : CardDef := { malice IAR_054_meta with status := .full }

/-- Restless Outlaw creates a Corrupted Corpse when it dies. -/
def IAR_086_R : CardDef :=
  { WTR.draftCard IAR_086_R_meta [.triggered .onDeath false none none { body := corruptedCorpse }]
    with status := .full }

/-- Strengthen the next attack and let it generate a Corpse if it hits. -/
def commitToCorruption (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack .any) (.addPower (.const power)) .thisTurn,
    .grant (.nextAttack .any) (.grantTrigger .onHit none corruptedCorpse) .thisTurn ] })

/-- Commit to Corruption, red. -/
def IAR_060_R : CardDef := { commitToCorruption IAR_060_R_meta 3 with status := .full }

/-- Commit to Corruption, yellow. -/
def IAR_061_Y : CardDef := { commitToCorruption IAR_061_Y_meta 2 with status := .full }

/-- Commit to Corruption, blue. -/
def IAR_062_B : CardDef := { commitToCorruption IAR_062_B_meta 1 with status := .full }

/-- Acrid Stench, red. -/
def IAR_069_R : CardDef := { discardZombieOnAttack IAR_069_R_meta corruptedCorpse with status := .full }

/-- Acrid Stench, yellow. -/
def IAR_070_Y : CardDef := { discardZombieOnAttack IAR_070_Y_meta corruptedCorpse with status := .full }

/-- Acrid Stench, blue. -/
def IAR_071_B : CardDef := { discardZombieOnAttack IAR_071_B_meta corruptedCorpse with status := .full }

/-- Echoing Trap makes the attacking hero discard for a repeated attack-card name. -/
def IAR_248_B : CardDef :=
  { WTR.draftCard IAR_248_B_meta [
      .triggered .onDefend false none (some .defendedRepeatedAttackName) {
        body := .prim (.discardChoice .attackingHero .any (.const 1)) }]
    with status := .full }

/-- Promise of Power creates Runechants when the next attack action is played from banishment. -/
def IAR_122_Y : CardDef :=
  let body := Effect.onNextBanishedCardThisTurn .attackAction
    (.prim (.createToken .controller ARC.ARC_112.id 2))
  { WTR.draftCard IAR_122_Y_meta [] (some { body }) with status := .full }

/-- Enshrine Sin may be played from banishment at its printed surcharge before opting and making a Runechant. -/
def enshrineSin (base : CardDef) (extra : Int) : CardDef :=
  let card := WTR.draftCard base [
      .static_ none .self_ .playableFromBanished,
      .static_ (some .playedFromOwnBanished) .self_ (.modifyCost extra)]
    (some { body := .seqL [.prim (.opt .controller 1), .prim (.createToken .controller ARC.ARC_112.id 1)] })
  { card with front := { card.front with keywords := (.goAgain :: card.front.keywords).eraseDups } }

/-- Enshrine Sin, red. -/
def IAR_138_R : CardDef := { enshrineSin IAR_138_R_meta 1 with status := .full }

/-- Enshrine Sin, yellow. -/
def IAR_139_Y : CardDef := { enshrineSin IAR_139_Y_meta 2 with status := .full }

/-- Enshrine Sin, blue. -/
def IAR_140_B : CardDef := { enshrineSin IAR_140_B_meta 3 with status := .full }

/-- The banished-play attack deals targeted arcane damage after hitting a hero. -/
def vexingGloomblade (base : CardDef) (amount : Nat) : CardDef :=
  gloomblade base [.triggered .onHitHero false none none {
    targets := [{ kind := .livingCard false }]
    body := .prim (.dealDamageToLiving .arcane (.slot 0) (.const amount)) }]

/-- Vexing Gloomblade, red. -/
def IAR_117_R : CardDef := { vexingGloomblade IAR_117_R_meta 2 with status := .full }

/-- Vexing Gloomblade, yellow. -/
def IAR_118_Y : CardDef := { vexingGloomblade IAR_118_Y_meta 2 with status := .full }

/-- Vexing Gloomblade, blue. -/
def IAR_119_B : CardDef := { vexingGloomblade IAR_119_B_meta 2 with status := .full }

/-- A Zombie's hit lets the hit hero choose a card to banish. -/
def restlessBanish (base : CardDef) (zone : ZoneRef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .banishChosen .defendingHero zone false .any .nop .nop }]

/-- Restless Magister banishes a card chosen from the hit hero's hand. -/
def IAR_064_R : CardDef := { restlessBanish IAR_064_R_meta .hand with status := .full }

/-- Restless Quartermaster banishes a card chosen from the hit hero's arsenal. -/
def IAR_065_R : CardDef := { restlessBanish IAR_065_R_meta .arsenal with status := .full }

/-- Restless Steed grants Go Again to the attack that hit. -/
def IAR_089_R : CardDef := { WTR.draftCard IAR_089_R_meta [
    .triggered .onHit false none none {
      body := .grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink } ]
  with status := .full }

/-- A Sinspeaker played from banishment can search for a Runechant aura and put it into the arena. -/
def IAR_112_R : CardDef :=
  let rune : CardFilter := { subtypes := [.aura], nameContains := some "Runechant" }
  let search := Effect.prim (.searchDeck .controller rune (some 1) .arena false none)
  { gloomblade IAR_112_R_meta [
      .triggered .onAttack false none (some .playedFromOwnBanished) { body := .may search .nop } ]
    with status := .full }

/-- Open the Gate to i'Arathael creates a Gate on a hit or its own qualifying banishment. -/
def IAR_166_R : CardDef := { WTR.draftCard IAR_166_R_meta [
    .triggered .onHit false none none { body := createGate },
    .triggered .onBanishedFromHandOrDeck false none none { body := createGate } ]
  with status := .full }

/-- Ice Aged Oak fills the hit hero's exposed armor slots only after an Ice pitch for this play. -/
def IAR_260_B : CardDef :=
  let ice := Condition.pitchedForCurrentPlay { supertypes := [.talent .ice] }
  { WTR.draftCard IAR_260_B_meta [
    .static_ (some ice) .self_ (.grantKeyword .dominate),
    .triggered .onHitHero false none none { body := .prim (.createToken .controller ELE.ELE_109.id 1) },
    .triggered .onHitHero false none (some ice) {
      body := .prim (.equipmentOperation (.createFrostbiteAt (.eachOf .defendingHero))) } ]
    with status := .full }

/-- Ancient Earth Oak creates Frostbite and uses only its own paid Earth pitch to check Earth Bond. -/
def IAR_261_R : CardDef :=
  let earth := Condition.pitchedForCurrentPlay { supertypes := [.talent .earth] }
  { WTR.draftCard IAR_261_R_meta [
    .static_ (some earth) .self_ (.addPower (.const 2)),
    .triggered .onHitHero false none none { body := .prim (.createToken .defendingHero ELE.ELE_111.id 1) },
    .triggered .onHitHero false none (some earth) { body := .prim (.moveCard .self_ .deck .bottom false) } ]
    with status := .full }

/-- Devouring Doomwake banishes itself and the defenders on the link where it hit. -/
def IAR_006_R : CardDef := { WTR.draftCard IAR_006_R_meta [
    .triggered .onHit false none none { body := .prim (.banishAttackAndDefendingCards none) } ]
  with status := .full }

/-- Ingest the Unknown gains the base power of the card actually banished from the top. -/
def IAR_007_Y : CardDef := { WTR.draftCard IAR_007_Y_meta [
    .triggered .onAttack false none none { body := .prim .banishTopForAttackPower } ]
  with status := .full }

/-- Reach of the Abyss banishes defenders across the chain when it closes after defending. -/
def IAR_160 : CardDef := { WTR.draftCard IAR_160_meta [
    .triggered .onChainClose false none (some .defendedOnThisChain) { body := .prim .banishAllDefendingCards } ]
  with status := .full }

/-- Banish one chosen hand card and apply its Runeblade and Shadow rewards independently. -/
def shadowRunebladeBanish (optional : Bool) (shadowAward : Effect) : Effect :=
  let branching := Effect.seqL [
    .ifThen (.chosenBanishMatches { supertypes := [.class_ .runeblade] })
      (.prim (.createToken .controller ARC.runechantToken.id 1)) .nop,
    .ifThen (.chosenBanishMatches { supertypes := [.talent .shadow] }) shadowAward .nop ]
  .banishChosen .controller .hand optional .any branching .nop

/-- Become the Shadow Lord rewards both traits of its required banishment. -/
def IAR_113_B : CardDef :=
  { WTR.draftCard IAR_113_B_meta [] (some { body := shadowRunebladeBanish false createGate })
    with status := .full }

/-- Choose whether to banish a card from hand for the Runeblade and Shadow rewards. -/
def embraceUrsur (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onAttack false none none {
    body := shadowRunebladeBanish true (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) }]

/-- Embrace Ursur, red. -/
def IAR_129_R : CardDef := { embraceUrsur IAR_129_R_meta with status := .full }

/-- Embrace Ursur, yellow. -/
def IAR_130_Y : CardDef := { embraceUrsur IAR_130_Y_meta with status := .full }

/-- Embrace Ursur, blue. -/
def IAR_131_B : CardDef := { embraceUrsur IAR_131_B_meta with status := .full }

/-- The attack has Go Again once its controller has damaged its defending hero. -/
def bloodfrenzyGloomblade (base : CardDef) : CardDef :=
  gloomblade base [.static_ (some .dealtDamageToDefendingHeroThisTurn) .self_ (.grantKeyword .goAgain)]

/-- Bloodfrenzy Gloomblade, red. -/
def IAR_123_R : CardDef := { bloodfrenzyGloomblade IAR_123_R_meta with status := .full }

/-- Bloodfrenzy Gloomblade, yellow. -/
def IAR_124_Y : CardDef := { bloodfrenzyGloomblade IAR_124_Y_meta with status := .full }

/-- Bloodfrenzy Gloomblade, blue. -/
def IAR_125_B : CardDef := { bloodfrenzyGloomblade IAR_125_B_meta with status := .full }

/-- Deadly Spinneret can be discarded to equip a Chelicera in every available weapon zone. -/
def IAR_243_R : CardDef := { WTR.draftCard IAR_243_R_meta [
    .activated .instant false {} [{ cost := .discardSelf }] none false {
      body := .prim (.equipWeaponTokens HNT.HNT_053.id 2) } ]
  with status := .full }

/-- The catalog names sharing the Blasmophet moniker (CR 2.7.3b). -/
def blasmophetNames : List String :=
  ["Blasmophet, the Soul Harvester", "Blasmophet, the Insatiable Hunger", "Blasmophet, Levia Consumed"]

/-- The attack requires a Blasmophet. Its hand activation can be paid independently of that requirement. -/
def consumingAttack (base : CardDef) (bonus : ContinuousMod) : CardDef :=
  let imported := WTR.draftCard base [.activated .instant false { resources := 1 }
    [{ cost := .banishSelfFromHand }] none false {
      body := .grant (.nextAttack .any) bonus .thisTurn }]
  { imported with front := { imported.front with
      playRequirement := some (.controlsNamedArenaObject blasmophetNames) } }

/-- Give controlled Blasmophet tokens a tap-to-attack ability for this turn. -/
def blasmophetAttackGrant : Effect :=
  let filter : CardFilter := { types := [.token], subtypes := [.ally], nameIn := ["Blasmophet, the Insatiable Hunger"] }
  .grant (.player .controller) (.grantTappedAllyAttack filter 0 true) .thisTurn

/-- Consuming Appetite can be banished from hand to grant Blasmophet attacks. -/
def IAR_008_Y : CardDef :=
  { WTR.draftCard IAR_008_Y_meta [
      .activated .instant false { resources := 1 } [{ cost := .banishSelfFromHand }] none false {
        body := blasmophetAttackGrant } ] with status := .full }

/-- Consuming Command grants Blasmophet attacks on resolution. -/
def IAR_036_B : CardDef :=
  { WTR.draftCard IAR_036_B_meta [] (some { body := blasmophetAttackGrant }) with status := .full }

/-- Consuming Lash can instead be banished from hand to give the next attack Go Again. -/
def IAR_009_Y : CardDef := { consumingAttack IAR_009_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Consuming Strength can instead be banished from hand to strengthen the next attack. -/
def IAR_010_Y : CardDef := { consumingAttack IAR_010_Y_meta (.addPower (.const 2)) with status := .full }

/-- Blasmophet's Boon defines its base power in every zone according to its controller's arena. -/
def IAR_035_B : CardDef := { WTR.draftCard IAR_035_B_meta [
    .static_ none .self_ (.definePower (.ifControlsNamedArenaObject blasmophetNames 6 0)) ]
  with status := .full }

/-- Seven Sin Nebula's tap cost is available after a card has been played from banishment. -/
def IAR_108 : CardDef := { WTR.draftCard IAR_108_meta [
    .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .tapSource }]
      (some .playedFromBanishmentThisTurn) false { body := .prim .weaponAttack },
    .triggered .onHitHero false none none { body := .prim (.createToken .controller ARC.ARC_112.id 1) } ]
  with status := .full }

/-- Wind Slicer suppresses the hero card's abilities during that hero's next action phase. -/
def IAR_246_B : CardDef :=
  { OMN.shurikenAttack IAR_246_B_meta [
      .triggered .onHitHero false none none {
        body := .grant (.hero .defendingHero) .loseAllAbilities .nextActionPhase } ]
    with status := .full }

/-- Cogwerx Prong Bot can supply steam on a hit or be discarded to create a Golden Cog. -/
def IAR_247_Y : CardDef :=
  let crankItems : CardFilter := { subtypes := [.item], keywords := [.crank] }
  { WTR.draftCard IAR_247_Y_meta [
      .triggered .onHitHero false none none {
        body := .ifThen (.controlledPermanentCountGe crankItems 1)
          (.may (.prim (.addCounterToControlledPermanent crankItems .steam 1 false)) .nop) .nop },
      .activated .instant false { resources := 1 } [{ cost := .discardSelf }] none false {
        body := .prim (.createToken .controller SEA.SEA_042.id 1) } ]
    with status := .full }

/-- Blessing of Suraya creates Ponder when a card enters its player's soul. -/
def IAR_258_Y : CardDef :=
  { DTD.soulEntryBlessing IAR_258_Y_meta (.prim (.createToken .controller DYN.DYN_244.id 1)) with status := .full }

/-- Appalling Bearers sacrifices the equipment and a Zombie card to prevent damage. -/
def IAR_056 : CardDef :=
  { WTR.draftCard IAR_056_meta [
    .activated .instant false {} [{ cost := .discardChoice { subtypes := [.zombie] } 1 }, { cost := .destroySelf }]
      none false { body := .prim (.preventNextDamage .controller (.const 2) .thisTurn) } ] with status := .full }

/-- Banish another hand card face up to improve this defending card for the turn. -/
def rallyShadowHorde (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .activated .instant true {} [{ cost := .banishHandCard .any }] (some .sourceDefending) false {
      body := .grant .self_ (.addDefense (.const 2)) .thisTurn } ]

/-- Harbinger of Destruction creates two Gates on hit after a Shadow banishment. -/
def IAR_170_R : CardDef :=
  let shadow := Condition.banishedForPlayMatches { supertypes := [.talent .shadow] }
  { WTR.draftCard IAR_170_R_meta [
    .triggered .onHit false none (some shadow) { body := .prim (.createToken .controller IAR_222.id 2) } ]
    (some { body := .nop, extraCosts := [{ cost := .banishHandCard .any }] }) with status := .full }

/-- Rally the Shadow Horde, red. -/
def IAR_171_R : CardDef := { rallyShadowHorde IAR_171_R_meta with status := .full }

/-- Rally the Shadow Horde, yellow. -/
def IAR_172_Y : CardDef := { rallyShadowHorde IAR_172_Y_meta with status := .full }

/-- Rally the Shadow Horde, blue. -/
def IAR_173_B : CardDef := { rallyShadowHorde IAR_173_B_meta with status := .full }

/-- Permanent Interment pumps the attack for each Shadow card its payment turns face down. -/
def permanentInterment (base : CardDef) : CardDef :=
  let conceal : PublicConcealChoice := {
    scope := .banished .controller, filter := { supertypes := [.talent .shadow] }
    limit := 3, powerPerCard := 1 }
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .prim (.concealPublicCards (.payUpTo conceal)) }]

/-- Permanent Interment, red. -/
def IAR_191_R : CardDef := { permanentInterment IAR_191_R_meta with status := .full }

/-- Permanent Interment, yellow. -/
def IAR_192_Y : CardDef := { permanentInterment IAR_192_Y_meta with status := .full }

/-- Permanent Interment, blue. -/
def IAR_193_B : CardDef := { permanentInterment IAR_193_B_meta with status := .full }

/-- Astral Ambience creates a shield on Fragment and can tap a shield to gain Go Again. -/
def IAR_250_Y : CardDef :=
  let shield : CardFilter := { types := [.token], nameIn := ["Spectral Shield"] }
  { WTR.draftCard IAR_250_Y_meta [
      .triggered .onFragment false none none { body := .prim (.createToken .controller MON.MON_104.id 1) },
      .activated .instant false {} [{ cost := .setPermanentTapped shield true }] none false {
        body := .grant .self_ (.grantKeyword .goAgain) .thisTurn } ]
    with status := .full }

/-- Fresh from the Forge sharpens each dagger and makes the next dagger hit offer a mark payment. -/
def IAR_255_R : CardDef :=
  let dagger : CardFilter := { types := [.weapon], subtypes := [.dagger] }
  let hit : DelayedAttackHit := { filter := dagger, hitsHero := true, includeFlickedDaggers := true }
  let mark := Effect.prim (.removeWeaponCounter .triggerAttackSource .plusOnePower none true
    (some (.defendingHero, .markHero)))
  { WTR.draftCard IAR_255_R_meta [] (some { body := .seqL [
      .prim (.sharpenControlled dagger), .onAttackHitThisTurn hit mark ] })
    with status := .full }

/-- Skeletal Puppetry trades either resources or an Ally for a bonus to the next Ally attack. -/
def skeletalPuppetry (base : CardDef) (power : Int) : CardDef :=
  let ally : CardFilter := { subtypes := [.ally] }
  WTR.draftCard base [] (some {
    discardInsteadOfResources := some ally
    body := .seqL [
      .grant (.nextAttack ally) (.addPower (.const power)) .thisTurn,
      .grant (.nextAttack ally) (.grantKeyword .goAgain) .thisTurn ] })

/-- Red Skeletal Puppetry. -/
def IAR_094_R : CardDef := { skeletalPuppetry IAR_094_R_meta 3 with status := .full }

/-- Yellow Skeletal Puppetry. -/
def IAR_095_Y : CardDef := { skeletalPuppetry IAR_095_Y_meta 2 with status := .full }

/-- Blue Skeletal Puppetry. -/
def IAR_096_B : CardDef := { skeletalPuppetry IAR_096_B_meta 1 with status := .full }

/-- Sigil of the Muse replaces action-phase draws and leaves a Ponder on its controller's next turn. -/
def IAR_249_R : CardDef :=
  { WTR.draftCard IAR_249_R_meta [
      .static_ none .self_ (.createTokensInsteadOfActionPhaseDraw DYN.DYN_244.id),
      .triggered .onStartOfActionPhase false none none {
        body := .seqL [.prim (.destroy .self_), .prim (.createToken .controller DYN.DYN_244.id 1)] } ]
    with status := .full }

/-- Usurp the Shadow Throne cards with native effects. -/
def overrides : List CardDef := [
  IAR_008_Y, IAR_036_B, IAR_249_R,
  IAR_004,
  IAR_171_R, IAR_172_Y, IAR_173_B,
  IAR_053, IAR_054, IAR_055, IAR_056, IAR_057_Y, IAR_058_B,
  IAR_258_Y,
  IAR_106, IAR_107, IAR_108, IAR_246_B, IAR_247_Y, IAR_250_Y, IAR_255_R,
  IAR_009_Y, IAR_010_Y, IAR_035_B,
  IAR_243_R,
  IAR_123_R, IAR_124_Y, IAR_125_B,
  IAR_110_B, IAR_111_B, IAR_113_B, IAR_129_R, IAR_130_Y, IAR_131_B,
  IAR_006_R, IAR_007_Y, IAR_160,
  IAR_260_B, IAR_261_R,
  IAR_064_R, IAR_065_R, IAR_066_B, IAR_067_B, IAR_068_B, IAR_089_R, IAR_112_R, IAR_166_R,
    IAR_117_R, IAR_118_Y, IAR_119_B,
  IAR_090, IAR_060_R, IAR_061_Y, IAR_062_B, IAR_069_R, IAR_070_Y, IAR_071_B,
  IAR_209_R, IAR_210_Y, IAR_211_B, IAR_245_R,
  IAR_088_R, IAR_224, IAR_225, IAR_226, IAR_227,
  IAR_122_Y, IAR_138_R, IAR_139_Y, IAR_140_B, IAR_248_B, IAR_059_R, IAR_063_R, IAR_084_R, IAR_085_R, IAR_086_R, IAR_087_R,
  IAR_075_R, IAR_076_Y, IAR_077_B, IAR_081_B, IAR_082_R, IAR_083_Y,
  IAR_038, IAR_039_Y, IAR_044_R, IAR_045_Y, IAR_046_B, IAR_121_Y, IAR_161, IAR_162, IAR_163, IAR_223,
  IAR_091, IAR_092_R, IAR_093_B, IAR_094_R, IAR_095_Y, IAR_096_B, IAR_097_R, IAR_098_Y, IAR_099_B, IAR_100_R, IAR_101_Y, IAR_102_B, IAR_103_R, IAR_104_Y, IAR_105_B, IAR_252_B,
  IAR_000, IAR_014_R, IAR_015_Y, IAR_016_B, IAR_017_R, IAR_018_Y, IAR_019_B,
  IAR_023_R, IAR_024_Y, IAR_025_B, IAR_026_R, IAR_027_Y, IAR_028_B, IAR_037_B, IAR_114_R, IAR_115_R, IAR_116_R, IAR_120_Y, IAR_144_B,
  IAR_229_R, IAR_251_Y,
  IAR_145_Y, IAR_152_Y, IAR_153_Y, IAR_154_Y,
  IAR_155_Y, IAR_156_Y, IAR_157_Y,
  IAR_253_Y, IAR_254_R,
  IAR_174_B, IAR_175_R, IAR_176_Y,
  IAR_230_R, IAR_231_R,
  IAR_191_R, IAR_192_Y, IAR_193_B, IAR_194_R, IAR_195_Y, IAR_196_B,
  IAR_197_R, IAR_198_Y, IAR_199_B,
  IAR_200_R, IAR_201_Y, IAR_202_B,
  IAR_167_R, IAR_168_Y, IAR_169_B, IAR_170_R,
  IAR_178_R, IAR_218_R, IAR_219_Y, IAR_220_B,
  IAR_222, IAR_005, IAR_164_R, IAR_165_Y, IAR_177_R, IAR_181_B, IAR_020_R,
  IAR_021_Y, IAR_022_B, IAR_032_R, IAR_033_Y, IAR_034_B, IAR_078_R,
  IAR_079_Y, IAR_080_B, IAR_135_R, IAR_136_Y, IAR_137_B, IAR_212_R,
  IAR_213_Y, IAR_214_B, IAR_215_R, IAR_216_Y, IAR_217_B,
  IAR_072_R, IAR_073_Y, IAR_074_B,
  IAR_206_B, IAR_207_B, IAR_208_B,
  IAR_146_R, IAR_147_Y, IAR_148_B, IAR_149_R, IAR_150_Y, IAR_151_B,
  IAR_126_R, IAR_127_Y, IAR_128_B, IAR_132_R, IAR_133_Y, IAR_134_B,
  IAR_141_R, IAR_142_Y, IAR_143_B,
  IAR_050_R, IAR_051_Y, IAR_052_B,
  IAR_109, IAR_233_R, IAR_234_Y, IAR_235_B, IAR_182_R, IAR_183_Y, IAR_184_B, IAR_185_R, IAR_186_Y, IAR_187_B,
  IAR_011_R, IAR_012_Y, IAR_013_B, IAR_029_R, IAR_030_Y, IAR_031_B,
  IAR_040_B, IAR_041_R, IAR_042_Y, IAR_043_B, IAR_047_R, IAR_048_Y, IAR_049_B,
  IAR_239_R, IAR_240_Y, IAR_241_B, IAR_179_B, IAR_244_R, IAR_159, IAR_256_Y, IAR_228_R, IAR_221, IAR_180_R,
  IAR_257_Y, IAR_259_Y, IAR_262_B]

/-- Logical cards first printed in Usurp the Shadow Throne. -/
def iarCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.IAR

end
