module

public import FabCards.MON.Meta
public import FabCards.WTR

@[expose] public section

namespace FabCards.MON

open Fab FabCards.MON.Meta

/-- Great Library of Solana rewards yellow pitches on each end phase and has a shared activation. -/
def MON_000 : CardDef :=
  let yellow : CardFilter := { color := some .yellow }
  { WTR.draftCard MON_000_meta [
    .triggered (.onEachEndPhaseWithPitch yellow 2) false none none {
      body := .grant (.hero .defendingHero) (.addIntellect 1) .thisTurn },
    .activated .action false {} [{ cost := .discardChoice yellow 2 }] none true {
      anyHeroMayActivate := true, body := .prim (.destroy .self_) } ] with status := .full }

/-- Prism can spend resources and a card from soul to create a Spectral Shield each turn. -/
def prism (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .activated .instant true { resources := 2 } [{ cost := .banishCardsFromSoul 1 }] none false {
      body := .prim (.createToken .controller MON_104_meta.id 1) } ]

/-- Prism, Sculptor of Arc Light. -/
def MON_001 : CardDef := { prism MON_001_meta with status := .full }

/-- Prism, young. -/
def MON_002 : CardDef := { prism MON_002_meta with status := .full }

/-- Illusionist auras can attack independently of the weapon granting that ability. -/
def illusionistAuraWeapons (power : Int) (resources : Nat) (goAgain : Bool) (always : Bool := false) : Ability :=
  .static_ none (.allMatching .controller { subtypes := [.aura], supertypes := [.class_ .illusionist] })
    (.aurasAsWeapons power resources goAgain always)

/-- Luminaris lets Illusionist auras attack for free and yellow pitch grants Illusionist attacks Go Again. -/
def MON_003 : CardDef :=
  { WTR.draftCard MON_003_meta [
    illusionistAuraWeapons 1 0 false,
    .static_ (some (.zoneCountGe .controller .pitch { color := some .yellow } 1))
      (.allAttacks { supertypes := [.class_ .illusionist] }) (.grantKeyword .goAgain)
  ] with status := .full }

/-- Iris of Reality grants each Illusionist aura a four-power attack with Go Again. -/
def MON_088 : CardDef :=
  { WTR.draftCard MON_088_meta [illusionistAuraWeapons 4 3 true] with status := .full }

/-- Boltyn rewards charging and grants Go Again to an attack above its base power. -/
def boltyn (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ (some (.and_ .chargedThisTurn (.defendedByMatching .attackAction)))
      (.allAttacks .any) (.addPower (.const 1)),
    .activated .attackReaction false {} [{ cost := .banishCardsFromSoul 1 }] none false {
      targets := [{ kind := .attackAboveBasePower }]
      body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink } ]

/-- Ser Boltyn, Breaker of Dawn. -/
def MON_029 : CardDef := { boltyn MON_029_meta with status := .full }

/-- Boltyn, young. -/
def MON_030 : CardDef := { boltyn MON_030_meta with status := .full }

/-- Beacon of Victory sets its attack bonus and optional search limit from the soul payment. -/
def MON_033_Y : CardDef :=
  let amount := NumExpr.banishedForPlayCount .any
  { WTR.draftCard MON_033_Y_meta [] (some {
    extraCosts := [{ cost := .banishChosenCardsFromSoul }]
    targets := [{ kind := .attackOnChainOrQueue }]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower amount) .thisChainLink,
      .ifThen .chargedThisTurn (.prim (.searchDeck .controller { types := [.action] }
        (some 1) .hand true none (maxCost := some amount))) .nop ] }) with status := .full }

/-- Lumina Ascension buffs controlled weapons, rewards hits, and adds one attack if charged. -/
def MON_034_Y : CardDef :=
  let weapons := ModScope.allMatching .controller { types := [.weapon] }
  let reveal := Effect.prim (.revealTopToSoulOrBottom { supertypes := [.talent .light] } 1)
  { WTR.draftCard MON_034_Y_meta [] (some {
    body := .seqL [
      .grant weapons (.addPower (.const 1)) .thisTurn,
      .grant weapons (.grantTrigger .onHit none reveal) .thisTurn,
      .ifThen .chargedThisTurn (.grant weapons .allowSecondWeaponAttack .thisTurn) .nop
    ] }) with status := .full }

/-- V of the Vanguard boosts every attack on its chain for each Light card charged for it. -/
def MON_035_Y : CardDef :=
  let light := { supertypes := [.talent .light] : CardFilter }
  { WTR.draftCard MON_035_Y_meta [] (some {
    extraCosts := [{ cost := .chargeAnyNumber, optional := true }]
    body := .grant .chainAttacks (.addPower (.chargedForPlayCount light)) .thisCombatChain }) with status := .full }

/-- Merciful Retribution observes arena destructions and puts the destroyed Light card into soul. -/
def MON_012_Y : CardDef :=
  { WTR.draftCard MON_012_Y_meta [
    .triggered (.onControlledDestroyed [{ subtypes := [.aura] }, .attackAction]
        (some { supertypes := [.talent .light] })) false none none {
      targets := [{ kind := .hero }]
      body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) } ] with status := .full }

/-- Ode to Wrath rewards damage to opponents and gives Illusionist attack action cards Go Again. -/
def MON_013_Y : CardDef :=
  let attacks := { CardFilter.attackAction with supertypes := [.class_ .illusionist] }
  { WTR.draftCard MON_013_Y_meta [
    .triggered .onControlledSourceDamagesOpponent false none none {
      body := .prim (.loseLife .defendingHero (.const 1)) },
    .static_ none (.allAttacks attacks) (.grantKeyword .goAgain) ] with status := .full }

/-- Replace the source's entry into the graveyard with banishment from any zone. -/
def banishInsteadOfGraveyard (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .replacement .standard (.selfWouldGoToGraveyard .any)
      { body := .prim (.banish .self_ false) } ]

/-- Mark of the Beast. -/
def MON_124_Y : CardDef := { banishInsteadOfGraveyard MON_124_Y_meta with status := .full }

/-- Phantasmal Footsteps offers action points and temporary defense, and can break at chain close. -/
def MON_089 : CardDef :=
  let illusionist := Supertype.class_ .illusionist
  let attack := { CardFilter.attackAction with supertypes := [illusionist] }
  { WTR.draftCard MON_089_meta [
    .triggered (.onFirstControlledDestroyed attack) false none none {
      body := .mayPayResources .controller 1 (.prim (.gainAP .controller (.const 1))) },
    .triggered .onDefend false none none {
      body := .mayPayResources .controller 1 (.grant .self_ (.setBaseDefense 1) .thisTurn) },
    .triggered (.onDefendingAttackAtLeast 6 illusionist) false none none {
      body := .onCombatClose (.prim (.destroy .self_)) } ] with status := .full }

/-- Dimenxxional Crossroads watches the first action of each kind and destroys itself on life loss. -/
def MON_157_Y : CardDef :=
  { WTR.draftCard MON_157_Y_meta [
    .triggered .onFirstActionOfKindPlayedFromBanishment false none none {
      targets := [{ kind := .hero }]
      body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) },
    .triggered .onControllerLosesLifeDuringOwnTurn false none none {
      body := .prim (.destroy .self_) } ] with status := .full }

/-- The hidden arsenal ability shared by the four Monarch mentors. -/
def revealMentor : Ability :=
  .triggered .onStartOfTurnFaceDownInArsenal false none none
    { body := .may (.prim .revealSelfInArsenal) .nop }

/-- Add lesson counters and, at the threshold, exchange the mentor for a specialization. -/
def creditMentorLessons (amount : NumExpr) (required : Nat)
    (studentCard : CardFilter := { requiresSpecialization := true }) : Effect :=
  let lesson : CounterKind := .named "lesson"
  .ifThen .sourceInFaceUpArsenal
    (.seqL [
      .prim (.addCounter .self_ lesson amount),
      .ifThen (.not_ (.sourceCounterLt lesson required)) (.seqL [
        .prim (.banish .self_ false),
        .prim (.searchDeck .controller studentCard (some 1) .arsenal true none)
      ]) .nop
    ]) .nop

/-- Minerva Themis rewards weapon hits and strengthens one-handed weapons. -/
def BOL_002 : CardDef :=
  { WTR.draftCard BOL_002_meta [
    revealMentor,
    .static_ (some .sourceInFaceUpArsenal) (.allMatching .controller { types := [.weapon], subtypes := [.oneHanded] })
      (.addPower (.const 1)),
    .triggered .onWeaponAttackHit false none none { body := creditMentorLessons (.const 1) 3 }
    ] with status := .full }

/-- Lord Sutcliffe records the arcane damage the trigger actually dealt to all heroes. -/
def CHN_002 : CardDef :=
  let before : VarId := ⟨0⟩
  { WTR.draftCard CHN_002_meta [
    revealMentor,
    .triggered (.onPlayCard { types := [.action], excludeSubtypes := [.attack] }) false none none {
      body := .bindNumber before .sourceArcaneDamage (.seqL [
        .prim (.dealArcaneDamageToOpponents 1 true),
        creditMentorLessons (.sourceArcaneDamageSince before) 3 ]) }
    ] with status := .full }

/-- Lady Barthimont gives the paid attack dominate if the banished card has at least six power. -/
def LEV_002 : CardDef :=
  { WTR.draftCard LEV_002_meta [
    revealMentor,
    .triggered .onPlayAttackAction false none none {
      body := .bindBanishTopCount .controller 1 { minPower := some 6 } ⟨0⟩ (.seqL [
        .grant (.obj .currentAttack) (.grantKeyword .dominate) .thisChainLink,
        creditMentorLessons (.const 1) 2 ]) true }
    ] with status := .full }

/-- The Librarian observes only Spectral Shield creation and rewards it once per turn. -/
def PSM_002 : CardDef :=
  { WTR.draftCard PSM_002_meta [
    revealMentor,
    .triggered (.onCreateToken MON_104_meta.id) true none none {
      body := .seqL [.prim (.draw .controller (.const 1)), creditMentorLessons (.const 1) 3] }
    ] with status := .full }

/-- Create the printed number of Spectral Shields. -/
def prismaticShield (card : CardDef) (count : Nat) : CardDef :=
  let effect : EffectDef := { body := .prim (.createToken .controller MON_104_meta.id count) }
  { card with front := { card.front with playEffect := some effect } }

/-- Prismatic Shield, red. -/
def MON_092_R : CardDef := { prismaticShield MON_092_R_meta 3 with status := .full }

/-- Prismatic Shield, yellow. -/
def MON_093_Y : CardDef := { prismaticShield MON_093_Y_meta 2 with status := .full }

/-- Prismatic Shield, blue. -/
def MON_094_B : CardDef := { prismaticShield MON_094_B_meta 1 with status := .full }

/-- Red Smash with Big Tree. -/
def MON_226_R : CardDef := { MON_226_R_meta with status := .full }

/-- Yellow Smash with Big Tree. -/
def MON_227_Y : CardDef := { MON_227_Y_meta with status := .full }

/-- Blue Smash with Big Tree. -/
def MON_228_B : CardDef := { MON_228_B_meta with status := .full }

/-- Spectral Shield's printed Ward prevents damage and destroys the token. -/
def MON_104 : CardDef := { MON_104_meta with status := .full }

/-- Genesis optionally puts one card into soul and checks both of its supertypes. -/
def MON_006_Y : CardDef := { WTR.draftCard MON_006_Y_meta [
  .triggered .onStartOfTurn false none none {
    body := .prim (.putHandCardIntoSoul true {
      drawIf := some { supertypes := [.talent .light] }
      tokenIf := some ({ supertypes := [.class_ .illusionist] }, MON_104.id) }) } ]
  with status := .full }

/-- Halo of Illumination puts a chosen hand card into soul and draws for a Light card. -/
def MON_061 : CardDef := { WTR.draftCard MON_061_meta [
  .activated .instant false { resources := 1 } [{ cost := .destroySelf }] none false {
    body := .prim (.putHandCardIntoSoul false { drawIf := some { supertypes := [.talent .light] } }) } ]
  with status := .full }

/-- Vestige of Sol replaces the assets produced by a Light pitch after a card entered soul this turn. -/
def MON_060 : CardDef := { WTR.draftCard MON_060_meta [
  .static_ (some .cardEnteredSoulThisTurn) .self_
    (.replacePitchWithResources { supertypes := [.talent .light] } 1) ] with status := .full }

/-- Phantasmaclasm chooses a card from the defending hero's hand before defense. -/
def MON_091_R : CardDef := { WTR.draftCard MON_091_R_meta [
  .triggered .onAttack false none none {
    body := .prim (.inspectAndBottomHandCardThenDraw .defendingHero) } ] with status := .full }

/-- Sonata Arcanix uses the chosen X to reveal cards before dealing arcane damage and shuffling. -/
def MON_231_R : CardDef := { WTR.draftCard MON_231_R_meta [] (some {
  targets := [{ kind := .hero }]
  body := .seqL [.prim (.revealActionPairsForArcane (.ownerOfSlot 0) 3),
    .prim (.shuffleZone .controller .deck), .prim (.banish .self_ false)] }) with status := .full }

/-- Courageous Steelhand selects an attack only if its player had charged by declaration. -/
def courageousSteelhand (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .anyAttack }]
    attackTargetRequiresCharge := true
    body := .grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink })

/-- Courageous Steelhand, red. -/
def MON_057_R : CardDef := { courageousSteelhand MON_057_R_meta 3 with status := .full }

/-- Courageous Steelhand, yellow. -/
def MON_058_Y : CardDef := { courageousSteelhand MON_058_Y_meta 2 with status := .full }

/-- Courageous Steelhand, blue. -/
def MON_059_B : CardDef := { courageousSteelhand MON_059_B_meta 1 with status := .full }

/-- Blinding Beam reduces the selected combat card's power through the current chain. -/
def blindingBeam (base : CardDef) (loss : Int) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .attackingOrDefendingCard, filter := .attackAction }]
    resourceDiscountForObjectTarget := some ({ supertypes := [.talent .shadow] }, 1)
    body := .grant (.obj (.slot 0)) (.addPower (.const (-loss))) .thisCombatChain })

/-- Glisten distributes power counters, then removes all such counters from the controller's weapons. -/
def glisten (base : CardDef) (maximum : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    body := .seqL [.prim (.distributeWeaponCounters .plusOnePower maximum),
      .prim (.clearWeaponCounters .plusOnePower true)] })

/-- Glisten, red. -/
def MON_069_R : CardDef := { glisten MON_069_R_meta 4 with status := .full }

/-- Glisten, yellow. -/
def MON_070_Y : CardDef := { glisten MON_070_Y_meta 3 with status := .full }

/-- Glisten, blue. -/
def MON_071_B : CardDef := { glisten MON_071_B_meta 2 with status := .full }

/-- Blinding Beam, red. -/
def MON_084_R : CardDef := { blindingBeam MON_084_R_meta 3 with status := .full }

/-- Blinding Beam, yellow. -/
def MON_085_Y : CardDef := { blindingBeam MON_085_Y_meta 2 with status := .full }

/-- Blinding Beam, blue. -/
def MON_086_B : CardDef := { blindingBeam MON_086_B_meta 1 with status := .full }

/-- Impenetrable Belief counts prior banished entries even after those cards leave the zone. -/
def impenetrableBelief (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ (some (.and_ .sourceDefending (.opposingBanishEntriesAtLeast 3))) .self_ (.addDefense (.const 2)) ]

/-- Impenetrable Belief, red. -/
def MON_075_R : CardDef := { impenetrableBelief MON_075_R_meta with status := .full }

/-- Impenetrable Belief, yellow. -/
def MON_076_Y : CardDef := { impenetrableBelief MON_076_Y_meta with status := .full }

/-- Impenetrable Belief, blue. -/
def MON_077_B : CardDef := { impenetrableBelief MON_077_B_meta with status := .full }

/-- Enigma Chimera, red. -/
def MON_098_R : CardDef := { MON_098_R_meta with status := .full }

/-- Enigma Chimera, yellow. -/
def MON_099_Y : CardDef := { MON_099_Y_meta with status := .full }

/-- Enigma Chimera, blue. -/
def MON_100_B : CardDef := { MON_100_B_meta with status := .full }

/-- Spears of Surreality, red. -/
def MON_101_R : CardDef := { MON_101_R_meta with status := .full }

/-- Spears of Surreality, yellow. -/
def MON_102_Y : CardDef := { MON_102_Y_meta with status := .full }

/-- Spears of Surreality, blue. -/
def MON_103_B : CardDef := { MON_103_B_meta with status := .full }

/-- Talisman of Dousing can be destroyed by Spellvoid after it enters the arena. -/
def MON_302_Y : CardDef := { MON_302_Y_meta with status := .full }

/-- Spell Fray Cloak uses printed Spellvoid. -/
def BOL_006 : CardDef := { BOL_006_meta with status := .full }

/-- Spell Fray Gloves uses printed Spellvoid. -/
def CHN_006 : CardDef := { CHN_006_meta with status := .full }

/-- Spell Fray Leggings uses printed Spellvoid. -/
def PSM_007 : CardDef := { PSM_007_meta with status := .full }

/-- Check the life comparison when the attack is paid and queue the indicated modifier. -/
def lessLifePlay (card : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard card [.triggered .onPlay false none (some .lessLifeThanOpponent) {
    body := .grant .self_ modifier .thisChainLink }]

/-- Grant one power to the next weapon attack after this attack hits. -/
def brandish (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onHit false none none {
    body := .grant (.nextAttack .weaponAttack) (.addPower (.const 1)) .thisTurn }]

/-- Grant Go Again only when the attack hits. -/
def overloadAttack (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onHit false none none {
    body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }]

/-- Adrenaline Rush, red. -/
def MON_263_R : CardDef :=
  { lessLifePlay MON_263_R_meta (.addPower (.const 3)) with status := .full }

/-- Adrenaline Rush, yellow. -/
def MON_264_Y : CardDef :=
  { lessLifePlay MON_264_Y_meta (.addPower (.const 3)) with status := .full }

/-- Adrenaline Rush, blue. -/
def MON_265_B : CardDef :=
  { lessLifePlay MON_265_B_meta (.addPower (.const 3)) with status := .full }

/-- Brandish, red. -/
def MON_269_R : CardDef :=
  { brandish MON_269_R_meta with status := .full }

/-- Brandish, yellow. -/
def MON_270_Y : CardDef :=
  { brandish MON_270_Y_meta with status := .full }

/-- Brandish, blue. -/
def MON_271_B : CardDef :=
  { brandish MON_271_B_meta with status := .full }

/-- Overload, red. -/
def MON_275_R : CardDef :=
  { overloadAttack MON_275_R_meta with status := .full }

/-- Overload, yellow. -/
def MON_276_Y : CardDef :=
  { overloadAttack MON_276_Y_meta with status := .full }

/-- Overload, blue. -/
def MON_277_B : CardDef :=
  { overloadAttack MON_277_B_meta with status := .full }

/-- Pound for Pound, red. -/
def MON_278_R : CardDef :=
  { lessLifePlay MON_278_R_meta (.grantKeyword .dominate) with status := .full }

/-- Pound for Pound, yellow. -/
def MON_279_Y : CardDef :=
  { lessLifePlay MON_279_Y_meta (.grantKeyword .dominate) with status := .full }

/-- Pound for Pound, blue. -/
def MON_280_B : CardDef :=
  { lessLifePlay MON_280_B_meta (.grantKeyword .dominate) with status := .full }

/-- Dusk Path Pilgrimage strengthens a weapon attack and rewards a hit with another use of that weapon. -/
def duskPathPilgrimage (base : CardDef) (power : Int) : CardDef :=
  let scope := ModScope.nextAttack CardFilter.weaponAttack
  let hit := Effect.may (.grant (.obj .currentAttack) .additionalWeaponAttack .thisTurn) .nop
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.addPower (.const power)) .thisTurn,
    .grant scope (.grantTrigger .onHit none hit) .thisTurn ] })

/-- Dusk Path Pilgrimage, red. -/
def MON_110_R : CardDef := { duskPathPilgrimage MON_110_R_meta 3 with status := .full }

/-- Dusk Path Pilgrimage, yellow. -/
def MON_111_Y : CardDef := { duskPathPilgrimage MON_111_Y_meta 2 with status := .full }

/-- Dusk Path Pilgrimage, blue. -/
def MON_112_B : CardDef := { duskPathPilgrimage MON_112_B_meta 1 with status := .full }

/-- Minnowism waits for the next attack action whose base power is at most three. -/
def minnowism (base : CardDef) (power : Nat) : CardDef :=
  let filter := { CardFilter.attackAction with maxPower := some 3 }
  WTR.draftCard base [] (some {
    body := .grant (.nextCardPlayed filter) (.addPower (.const power)) .thisTurn })

/-- Minnowism, red. -/
def MON_296_R : CardDef := { minnowism MON_296_R_meta 3 with status := .full }

/-- Minnowism, yellow. -/
def MON_297_Y : CardDef := { minnowism MON_297_Y_meta 2 with status := .full }

/-- Minnowism, blue. -/
def MON_298_B : CardDef := { minnowism MON_298_B_meta 1 with status := .full }

/-- Move a hitting attack to Soul and resolve any additional hit effect. -/
def soulStrike (base : CardDef) (additional : List Effect := []) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
    body := .seqL (.prim (.moveCard .self_ .soul .top false) :: additional) }]

/-- Herald of Protection also creates one Spectral Shield on hit. -/
def protectiveHerald (base : CardDef) : CardDef :=
  soulStrike base [.prim (.createToken .controller MON_104.id 1)]

/-- Apply a self-modifier while the controller has charged this turn. -/
def chargedAttack (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.static_ (some .chargedThisTurn) .self_ modifier]

/-- Complete the printed Opt before banishing the resulting top card. -/
def bloodTribute (base : CardDef) (count : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .prim (.opt .controller count), .prim (.banishTopDeck .controller 1 false) ] })

/-- Herald of Protection, red. -/
def MON_014_R : CardDef :=
  { protectiveHerald MON_014_R_meta with status := .full }

/-- Herald of Protection, yellow. -/
def MON_015_Y : CardDef :=
  { protectiveHerald MON_015_Y_meta with status := .full }

/-- Herald of Protection, blue. -/
def MON_016_B : CardDef :=
  { protectiveHerald MON_016_B_meta with status := .full }

/-- Herald of Tenacity, red. -/
def MON_023_R : CardDef :=
  { soulStrike MON_023_R_meta with status := .full }

/-- Herald of Tenacity, yellow. -/
def MON_024_Y : CardDef :=
  { soulStrike MON_024_Y_meta with status := .full }

/-- Herald of Tenacity, blue. -/
def MON_025_B : CardDef :=
  { soulStrike MON_025_B_meta with status := .full }

/-- Wartune Herald, red. -/
def MON_026_R : CardDef :=
  { soulStrike MON_026_R_meta with status := .full }

/-- Wartune Herald, yellow. -/
def MON_027_Y : CardDef :=
  { soulStrike MON_027_Y_meta with status := .full }

/-- Wartune Herald, blue. -/
def MON_028_B : CardDef :=
  { soulStrike MON_028_B_meta with status := .full }

/-- Battlefield Blitz, red. -/
def MON_036_R : CardDef :=
  { chargedAttack MON_036_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Battlefield Blitz, yellow. -/
def MON_037_Y : CardDef :=
  { chargedAttack MON_037_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Battlefield Blitz, blue. -/
def MON_038_B : CardDef :=
  { chargedAttack MON_038_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Valiant Thrust, red. -/
def MON_039_R : CardDef :=
  { chargedAttack MON_039_R_meta (.addPower (.const 3)) with status := .full }

/-- Valiant Thrust, yellow. -/
def MON_040_Y : CardDef :=
  { chargedAttack MON_040_Y_meta (.addPower (.const 3)) with status := .full }

/-- Valiant Thrust, blue. -/
def MON_041_B : CardDef :=
  { chargedAttack MON_041_B_meta (.addPower (.const 3)) with status := .full }

/-- Illuminate, red. -/
def MON_072_R : CardDef :=
  { soulStrike MON_072_R_meta with status := .full }

/-- Illuminate, yellow. -/
def MON_073_Y : CardDef :=
  { soulStrike MON_073_Y_meta with status := .full }

/-- Illuminate, blue. -/
def MON_074_B : CardDef :=
  { soulStrike MON_074_B_meta with status := .full }

/-- Rising Solartide, red. -/
def MON_078_R : CardDef :=
  { soulStrike MON_078_R_meta with status := .full }

/-- Rising Solartide, yellow. -/
def MON_079_Y : CardDef :=
  { soulStrike MON_079_Y_meta with status := .full }

/-- Rising Solartide, blue. -/
def MON_080_B : CardDef :=
  { soulStrike MON_080_B_meta with status := .full }

/-- Blood Tribute, red. -/
def MON_215_R : CardDef :=
  { bloodTribute MON_215_R_meta 3 with status := .full }

/-- Blood Tribute, yellow. -/
def MON_216_Y : CardDef :=
  { bloodTribute MON_216_Y_meta 2 with status := .full }

/-- Blood Tribute, blue. -/
def MON_217_B : CardDef :=
  { bloodTribute MON_217_B_meta 1 with status := .full }

/-- Strengthen the next attack action and give it a hit trigger that moves the card. -/
def nextAttackHitMove (base : CardDef) (bonus : Int) (zone : ZoneRef) (pos : DeckPos) : CardDef :=
  let target := ModScope.nextAttack .attackAction
  let hit := Effect.prim (.moveCard .self_ zone pos false)
  WTR.draftCard base [] (some { body := .seqL [
    .grant target (.addPower (.const bonus)) .thisTurn,
    .grant target (.grantTrigger .onHit none hit) .thisTurn ] })

/-- Allow this attack action to be played from its own face-up banishment. -/
def banishedAttack (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ .playableFromBanished]

/-- Add the printed power while fewer than two non-equipment cards are defending. -/
def stonyWoottonhog (base : CardDef) (bonus : Int) : CardDef :=
  WTR.draftCard base [.static_ (some (.defendedByFewerNonEquip 2)) .self_ (.addPower (.const bonus))]

/-- Add one power for each non-equipment card defending this attack. -/
def surgingMilitia (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.addPowerPerNonEquipmentDefender 1)]

/-- Seek Enlightenment, red. -/
def MON_081_R : CardDef :=
  { nextAttackHitMove MON_081_R_meta 3 .soul .top with status := .full }

/-- Seek Enlightenment, yellow. -/
def MON_082_Y : CardDef :=
  { nextAttackHitMove MON_082_Y_meta 2 .soul .top with status := .full }

/-- Seek Enlightenment, blue. -/
def MON_083_B : CardDef :=
  { nextAttackHitMove MON_083_B_meta 1 .soul .top with status := .full }

/-- Ghostly Visit, red. -/
def MON_203_R : CardDef :=
  { banishedAttack MON_203_R_meta with status := .full }

/-- Ghostly Visit, yellow. -/
def MON_204_Y : CardDef :=
  { banishedAttack MON_204_Y_meta with status := .full }

/-- Ghostly Visit, blue. -/
def MON_205_B : CardDef :=
  { banishedAttack MON_205_B_meta with status := .full }

/-- Void Wraith, red. -/
def MON_209_R : CardDef :=
  { banishedAttack MON_209_R_meta with status := .full }

/-- Void Wraith, yellow. -/
def MON_210_Y : CardDef :=
  { banishedAttack MON_210_Y_meta with status := .full }

/-- Void Wraith, blue. -/
def MON_211_B : CardDef :=
  { banishedAttack MON_211_B_meta with status := .full }

/-- Stony Woottonhog, red. -/
def MON_284_R : CardDef :=
  { stonyWoottonhog MON_284_R_meta 1 with status := .full }

/-- Stony Woottonhog, yellow. -/
def MON_285_Y : CardDef :=
  { stonyWoottonhog MON_285_Y_meta 1 with status := .full }

/-- Stony Woottonhog, blue. -/
def MON_286_B : CardDef :=
  { stonyWoottonhog MON_286_B_meta 1 with status := .full }

/-- Surging Militia, red. -/
def MON_287_R : CardDef :=
  { surgingMilitia MON_287_R_meta with status := .full }

/-- Surging Militia, yellow. -/
def MON_288_Y : CardDef :=
  { surgingMilitia MON_288_Y_meta with status := .full }

/-- Surging Militia, blue. -/
def MON_289_B : CardDef :=
  { surgingMilitia MON_289_B_meta with status := .full }

/-- Warmonger's Recital, red. -/
def MON_299_R : CardDef :=
  { nextAttackHitMove MON_299_R_meta 3 .deck .bottom with status := .full }

/-- Warmonger's Recital, yellow. -/
def MON_300_Y : CardDef :=
  { nextAttackHitMove MON_300_Y_meta 2 .deck .bottom with status := .full }

/-- Warmonger's Recital, blue. -/
def MON_301_B : CardDef :=
  { nextAttackHitMove MON_301_B_meta 1 .deck .bottom with status := .full }

/-- Put a targeted arcane damage ability on the stack when the card attacks. -/
def arcaneOnAttack (base : CardDef) (damage : Nat) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    targets := [{ kind := .hero }]
    body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const damage)) }]

/-- Vexing Malice, red. -/
def MON_232_R : CardDef :=
  { arcaneOnAttack MON_232_R_meta 2 with status := .full }

/-- Vexing Malice, yellow. -/
def MON_233_Y : CardDef :=
  { arcaneOnAttack MON_233_Y_meta 2 with status := .full }

/-- Vexing Malice, blue. -/
def MON_234_B : CardDef :=
  { arcaneOnAttack MON_234_B_meta 2 with status := .full }

/-- Arcanic Crackle, red. -/
def MON_235_R : CardDef :=
  { arcaneOnAttack MON_235_R_meta 1 with status := .full }

/-- Arcanic Crackle, yellow. -/
def MON_236_Y : CardDef :=
  { arcaneOnAttack MON_236_Y_meta 1 with status := .full }

/-- Arcanic Crackle, blue. -/
def MON_237_B : CardDef :=
  { arcaneOnAttack MON_237_B_meta 1 with status := .full }

/-- Allow a Shadow card to be played from its owner's face-up banishment. -/
def shadowPermission (base : CardDef) (abilities : List Ability := []) (play : Option EffectDef := none) : CardDef :=
  WTR.draftCard base (.static_ none .self_ .playableFromBanished :: abilities) play

/-- Improve the next attack action card whose base cost is within the printed limit. -/
def seepingShadows (base : CardDef) (cost : Nat) : CardDef :=
  let scope : ModScope := .nextAttack { CardFilter.attackAction with maxCost := some cost }
  shadowPermission base [] (some { body := .seqL [
    .grant scope (.addPower (.const 1)) .thisTurn,
    .grant scope (.grantKeyword .goAgain) .thisTurn ] })

/-- Its modifier is active after the controller has dealt arcane damage to an opposing hero. -/
def opposingArcane (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  shadowPermission base [.static_ (some (.dealtArcaneDamageThisTurn true)) .self_ modifier]

/-- Tome of Torment draws a card from either legal origin. -/
def MON_194_R : CardDef :=
  { shadowPermission MON_194_R_meta [] (some { body := .prim (.draw .controller (.const 1)) })
    with status := .full }

/-- Strengthen the next attack action card. -/
def howlFromBeyond (base : CardDef) (bonus : Nat) : CardDef :=
  shadowPermission base [] (some {
    body := .grant (.nextAttack .attackAction) (.addPower (.const bonus)) .thisTurn })

/-- Seeping Shadows, red. -/
def MON_165_R : CardDef := { seepingShadows MON_165_R_meta 2 with status := .full }

/-- Seeping Shadows, yellow. -/
def MON_166_Y : CardDef := { seepingShadows MON_166_Y_meta 1 with status := .full }

/-- Seeping Shadows, blue. -/
def MON_167_B : CardDef := { seepingShadows MON_167_B_meta 0 with status := .full }

/-- Piercing Shadow Vise, red. -/
def MON_171_R : CardDef := { opposingArcane MON_171_R_meta (.addPower (.const 2)) with status := .full }

/-- Piercing Shadow Vise, yellow. -/
def MON_172_Y : CardDef := { opposingArcane MON_172_Y_meta (.addPower (.const 2)) with status := .full }

/-- Piercing Shadow Vise, blue. -/
def MON_173_B : CardDef := { opposingArcane MON_173_B_meta (.addPower (.const 2)) with status := .full }

/-- Rip Through Reality, red. -/
def MON_180_R : CardDef := { opposingArcane MON_180_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Rip Through Reality, yellow. -/
def MON_181_Y : CardDef := { opposingArcane MON_181_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Rip Through Reality, blue. -/
def MON_182_B : CardDef := { opposingArcane MON_182_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Howl from Beyond, red. -/
def MON_200_R : CardDef := { howlFromBeyond MON_200_R_meta 3 with status := .full }

/-- Howl from Beyond, yellow. -/
def MON_201_Y : CardDef := { howlFromBeyond MON_201_Y_meta 2 with status := .full }

/-- Howl from Beyond, blue. -/
def MON_202_B : CardDef := { howlFromBeyond MON_202_B_meta 1 with status := .full }

/-- The hitting Herald moves to Soul and resolves the accompanying effects in order. -/
def heraldHit (effects : List Effect) : Ability :=
  .triggered .onHit false none none { body := .seqL (.prim (.moveCard .self_ .soul .top false) :: effects) }

/-- Herald of Erudition. -/
def MON_004_Y : CardDef := { WTR.draftCard MON_004_Y_meta [
    heraldHit [.prim (.draw .controller (.const 2))]] with status := .full }

/-- Herald of Judgment restricts the defending hero immediately through their next turn. -/
def MON_007_Y : CardDef := { WTR.draftCard MON_007_Y_meta [
    heraldHit [.grant (.hero .defendingHero) .cantPlayFromBanished .untilEndOfNextTurn]] with status := .full }

/-- Herald of Triumph weakens the attack action cards defending its link. -/
def heraldOfTriumph (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ (.modifyMatchingDefendersPower .attackAction (-1)), heraldHit []]

/-- Herald of Triumph, red. -/
def MON_008_R : CardDef := { heraldOfTriumph MON_008_R_meta with status := .full }

/-- Herald of Triumph, yellow. -/
def MON_009_Y : CardDef := { heraldOfTriumph MON_009_Y_meta with status := .full }

/-- Herald of Triumph, blue. -/
def MON_010_B : CardDef := { heraldOfTriumph MON_010_B_meta with status := .full }

/-- Parable of Humility lowers the power of opposing attack actions while they attack or defend. -/
def MON_011_Y : CardDef := { WTR.draftCard MON_011_Y_meta [
  .static_ none .self_ (.modifyCombatParticipantPower .attackAction (-1)) ] with status := .full }

/-- Herald of Rebirth moves itself and offers a Phantasm card from its controller's graveyard. -/
def heraldOfRebirth (base : CardDef) : CardDef :=
  WTR.draftCard base [heraldHit [.prim (.putGraveyardCardOnDeck .controller { keywords := [.phantasm] })]]

/-- Herald of Rebirth, red. -/
def MON_020_R : CardDef := { heraldOfRebirth MON_020_R_meta with status := .full }

/-- Herald of Rebirth, yellow. -/
def MON_021_Y : CardDef := { heraldOfRebirth MON_021_Y_meta with status := .full }

/-- Herald of Rebirth, blue. -/
def MON_022_B : CardDef := { heraldOfRebirth MON_022_B_meta with status := .full }

/-- Celestial Cataclysm requires a choice of three Soul cards before play is complete. -/
def MON_062_Y : CardDef := { WTR.draftCard MON_062_Y_meta [] (some {
    body := .nop, extraCosts := [{ cost := .banishCardsFromSoul 3 }] }) with status := .full }

/-- Soul Shield moves from the combat chain to its controller's Soul during the Close Step. -/
def MON_063_Y : CardDef := { WTR.draftCard MON_063_Y_meta [
    .triggered .onChainClose false none none { body := .prim (.putCardIntoSoul) }]
    with status := .full }

/-- Soul Food puts itself and the cards currently in hand into Soul. -/
def MON_064_Y : CardDef := { WTR.draftCard MON_064_Y_meta []
    (some { body := .prim (.putCardIntoSoul (includeHand := true)) }) with status := .full }

/-- Tome of Divinity checks this turn's Soul entries when it resolves. -/
def MON_065_Y : CardDef := { WTR.draftCard MON_065_Y_meta [] (some {
    body := .ifThen .cardEnteredSoulThisTurn (.prim (.draw .controller (.const 3)))
      (.prim (.draw .controller (.const 2))) }) with status := .full }

/-- Invigorating Light checks the empty Soul at play time and moves at the Close Step. -/
def invigoratingLight (base : CardDef) : CardDef :=
  let empty := Condition.zoneEmpty .controller .soul
  WTR.draftCard base [.triggered .onPlay false none (some empty) {
    body := .onCombatClose (.prim (.putCardIntoSoul)) }]

/-- Invigorating Light, red. -/
def MON_066_R : CardDef := { invigoratingLight MON_066_R_meta with status := .full }

/-- Invigorating Light, yellow. -/
def MON_067_Y : CardDef := { invigoratingLight MON_067_Y_meta with status := .full }

/-- Invigorating Light, blue. -/
def MON_068_B : CardDef := { invigoratingLight MON_068_B_meta with status := .full }

/-- The hitting Herald moves to Soul, then deals arcane damage to the selected hero. -/
def heraldOfRavages (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
    targets := [{ kind := .hero }]
    body := .seqL [.prim (.moveCard .self_ .soul .top false),
      .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1))] }]

/-- Herald of Ravages, red. -/
def MON_017_R : CardDef := { heraldOfRavages MON_017_R_meta with status := .full }

/-- Herald of Ravages, yellow. -/
def MON_018_Y : CardDef := { heraldOfRavages MON_018_Y_meta with status := .full }

/-- Herald of Ravages, blue. -/
def MON_019_B : CardDef := { heraldOfRavages MON_019_B_meta with status := .full }

/-- This card offers one optional Charge before the attack resolves. -/
def optionalCharge (base : CardDef) (abilities : List Ability := []) : CardDef :=
  WTR.draftCard base abilities (some { extraCosts := [{ cost := .chargeHandCard, optional := true }] })

/-- Reward a hit after the player's first Charge of the turn. -/
def chargedHit (base : CardDef) (reward : Effect) : CardDef :=
  optionalCharge base [.triggered .onHit false none (some .chargedThisTurn) { body := reward }]

/-- Bolt of Courage, red. -/
def MON_042_R : CardDef := { chargedHit MON_042_R_meta (.prim (.draw .controller (.const 1))) with status := .full }

/-- Bolt of Courage, yellow. -/
def MON_043_Y : CardDef := { chargedHit MON_043_Y_meta (.prim (.draw .controller (.const 1))) with status := .full }

/-- Bolt of Courage, blue. -/
def MON_044_B : CardDef := { chargedHit MON_044_B_meta (.prim (.draw .controller (.const 1))) with status := .full }

/-- Cross the Line, red. -/
def MON_045_R : CardDef := { optionalCharge MON_045_R_meta with status := .full }

/-- Cross the Line, yellow. -/
def MON_046_Y : CardDef := { optionalCharge MON_046_Y_meta with status := .full }

/-- Cross the Line, blue. -/
def MON_047_B : CardDef := { optionalCharge MON_047_B_meta with status := .full }

/-- Engulfing Light, red. -/
def MON_048_R : CardDef := { chargedHit MON_048_R_meta (.prim (.moveCard .self_ .soul .bottom false)) with status := .full }

/-- Engulfing Light, yellow. -/
def MON_049_Y : CardDef := { chargedHit MON_049_Y_meta (.prim (.moveCard .self_ .soul .bottom false)) with status := .full }

/-- Engulfing Light, blue. -/
def MON_050_B : CardDef := { chargedHit MON_050_B_meta (.prim (.moveCard .self_ .soul .bottom false)) with status := .full }

/-- Express Lightning, red. -/
def MON_051_R : CardDef := { optionalCharge MON_051_R_meta with status := .full }

/-- Express Lightning, yellow. -/
def MON_052_Y : CardDef := { optionalCharge MON_052_Y_meta with status := .full }

/-- Express Lightning, blue. -/
def MON_053_B : CardDef := { optionalCharge MON_053_B_meta with status := .full }

/-- Take Flight, red. -/
def MON_054_R : CardDef := { optionalCharge MON_054_R_meta [.static_ (some .chargedThisTurn) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Take Flight, yellow. -/
def MON_055_Y : CardDef := { optionalCharge MON_055_Y_meta [.static_ (some .chargedThisTurn) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Take Flight, blue. -/
def MON_056_B : CardDef := { optionalCharge MON_056_B_meta [.static_ (some .chargedThisTurn) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Second Swing strengthens the next attack after the player has attacked with a weapon. -/
def secondSwing (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some {
    body := .ifThen .attackedWithWeaponThisTurn (.grant (.nextAttack .any) (.addPower (.const power)) .thisTurn) .nop })

/-- Second Swing, red. -/
def MON_116_R : CardDef := { secondSwing MON_116_R_meta 4 with status := .full }

/-- Second Swing, yellow. -/
def MON_117_Y : CardDef := { secondSwing MON_117_Y_meta 3 with status := .full }

/-- Second Swing, blue. -/
def MON_118_B : CardDef := { secondSwing MON_118_B_meta 2 with status := .full }

/-- A paid Ironhide defense grants defense and a close-time destruction trigger. -/
def ironhide (base : CardDef) : CardDef :=
  let raise := Effect.grant .self_ (.addDefense (.const 2)) .thisCombatChain
  let destroy := Effect.grant .self_ (.grantTrigger .onChainClose none (.prim (.destroy .self_))) .thisCombatChain
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .mayPayResources .controller 1 (.seqL [raise, destroy]) }]

/-- Carrion Husk can banish itself at turn start or after defending. -/
def MON_187 : CardDef :=
  let banish := Effect.prim (.banish .self_ false)
  { WTR.draftCard MON_187_meta [
      .triggered .onDefend false none none { body := .onCombatClose banish },
      .triggered .onStartOfTurn false none none {
        body := .ifThen (.controllerLifeAtMost 13) banish .nop } ] with status := .full }

/-- Ironhide Helm. -/
def MON_241 : CardDef := { ironhide MON_241_meta with status := .full }

/-- Ironhide Plate. -/
def MON_242 : CardDef := { ironhide MON_242_meta with status := .full }

/-- Ironhide Gauntlet. -/
def MON_243 : CardDef := { ironhide MON_243_meta with status := .full }

/-- Ironhide Legs. -/
def MON_244 : CardDef := { ironhide MON_244_meta with status := .full }

/-- Exude Confidence restricts its defender's responses and can raise its own power. -/
def MON_245_R : CardDef := { WTR.draftCard MON_245_R_meta [
  .static_ none .self_ .forbidResponsesUnlessDefendedByEqualPower,
  .activated .instant false { resources := 3 } [] (some .sourceAttacking) false {
    body := .grant .self_ (.addPower (.const 2)) .thisCombatChain } ] with status := .full }

/-- Rouse the Ancients rewards paying its optional combined-power reveal cost. -/
def MON_247_B : CardDef := { WTR.draftCard MON_247_B_meta [
  .static_ (some .additionalCostPaid) .self_ (.addPower (.const 7)),
  .static_ (some .additionalCostPaid) .self_ (.grantKeyword .goAgain) ] (some {
    extraCosts := [{ cost := .revealHandCardsForPower .attackAction 13, optional := true }]
    body := .nop }) with status := .full }

/-- Time Skippers pays three resources and sacrifices itself for two action points. -/
def MON_240 : CardDef :=
  { WTR.draftCard MON_240_meta [.activated .action false { actionPoints := 1, resources := 3 }
    [{ cost := .destroySelf }] none false { body := .prim (.gainAP .controller (.const 2)) }] with status := .full }

/-- Shadow Puppetry grants the next attack action additional power, Go Again and a private banish choice. -/
def MON_193_R : CardDef :=
  let scope := ModScope.nextAttack CardFilter.attackAction
  let hit := Effect.prim (.lookDeckToBanish .controller 1 .any true)
  { WTR.draftCard MON_193_R_meta [] (some { body := .seqL [
      .grant scope (.addPower (.const 1)) .thisTurn,
      .grant scope (.grantKeyword .goAgain) .thisTurn,
      .grant scope (.grantTrigger .onHit none hit) .thisTurn ] }) with status := .full }

/-- Mutated Mass defines both base combat stats from the distinct costs in its controller's pitch zone. -/
def MON_191_B : CardDef :=
  let size := PropertyValue.distinctPitchCostsTimes 2
  { WTR.draftCard MON_191_B_meta [
      .static_ none .self_ .playableFromBanished,
      .static_ none .self_ (.definePower size),
      .static_ none .self_ (.defineDefense size) ] with status := .full }

/-- One high-power card was among those banished to pay for this play. -/
def sixPowerForBanishCost : Condition :=
  .banishedForPlayMatches { minPower := some 6 }

/-- Monarch Shadow Brute cards that banish three random graveyard cards as an effect-cost. -/
def graveyardBanishPlay (base : CardDef) (abilities : List Ability := [])
    (body : Effect := .nop) : CardDef :=
  WTR.draftCard base abilities (some {
    extraCosts := [{ cost := .banishRandom 3 }], body })

/-- An attack whose printed bonus depends on the cards actually banished to play it. -/
def sixPowerBanishAttack (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  graveyardBanishPlay base [.static_ (some sixPowerForBanishCost) .self_ modifier]

/-- If the random payment included a high-power card, the next attack action gains both bonuses. -/
def convulsions (base : CardDef) (power : Int) : CardDef :=
  let next : ModScope := .nextCardPlayed .attackAction
  let bonuses := Effect.seqL [
    .grant next (.addPower (.const power)) .thisTurn,
    .grant next (.grantKeyword .dominate) .thisTurn ]
  graveyardBanishPlay base [] (.ifThen sixPowerForBanishCost bonuses .nop)

/-- Give the next Brute or Shadow attack action its power bonus after paying the graveyard cost. -/
def unworldlyBellow (base : CardDef) (power : Int) : CardDef :=
  let eligible := { CardFilter.attackAction with anySupertypes := [.class_ .brute, .talent .shadow] }
  graveyardBanishPlay base [] (.grant (.nextCardPlayed eligible) (.addPower (.const power)) .thisTurn)

/-- Endless Maw, red. -/
def MON_126_R : CardDef :=
  { sixPowerBanishAttack MON_126_R_meta (.addPower (.const 3)) with status := .full }

/-- Endless Maw, yellow. -/
def MON_127_Y : CardDef :=
  { sixPowerBanishAttack MON_127_Y_meta (.addPower (.const 3)) with status := .full }

/-- Endless Maw, blue. -/
def MON_128_B : CardDef :=
  { sixPowerBanishAttack MON_128_B_meta (.addPower (.const 3)) with status := .full }

/-- Writhing Beast Hulk, red. -/
def MON_129_R : CardDef :=
  { sixPowerBanishAttack MON_129_R_meta (.grantKeyword .dominate) with status := .full }

/-- Writhing Beast Hulk, yellow. -/
def MON_130_Y : CardDef :=
  { sixPowerBanishAttack MON_130_Y_meta (.grantKeyword .dominate) with status := .full }

/-- Writhing Beast Hulk, blue. -/
def MON_131_B : CardDef :=
  { sixPowerBanishAttack MON_131_B_meta (.grantKeyword .dominate) with status := .full }

/-- Convulsions from the Bellows of Hell, red. -/
def MON_132_R : CardDef :=
  { convulsions MON_132_R_meta 3 with status := .full }

/-- Convulsions from the Bellows of Hell, yellow. -/
def MON_133_Y : CardDef :=
  { convulsions MON_133_Y_meta 2 with status := .full }

/-- Convulsions from the Bellows of Hell, blue. -/
def MON_134_B : CardDef :=
  { convulsions MON_134_B_meta 1 with status := .full }

/-- Boneyard Marauder, red. -/
def MON_135_R : CardDef :=
  { graveyardBanishPlay MON_135_R_meta with status := .full }

/-- Boneyard Marauder, yellow. -/
def MON_136_Y : CardDef :=
  { graveyardBanishPlay MON_136_Y_meta with status := .full }

/-- Boneyard Marauder, blue. -/
def MON_137_B : CardDef :=
  { graveyardBanishPlay MON_137_B_meta with status := .full }

/-- Dread Screamer, red. -/
def MON_141_R : CardDef :=
  { sixPowerBanishAttack MON_141_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Dread Screamer, yellow. -/
def MON_142_Y : CardDef :=
  { sixPowerBanishAttack MON_142_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Dread Screamer, blue. -/
def MON_143_B : CardDef :=
  { sixPowerBanishAttack MON_143_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Hungering Slaughterbeast, red. -/
def MON_147_R : CardDef :=
  { graveyardBanishPlay MON_147_R_meta with status := .full }

/-- Hungering Slaughterbeast, yellow. -/
def MON_148_Y : CardDef :=
  { graveyardBanishPlay MON_148_Y_meta with status := .full }

/-- Hungering Slaughterbeast, blue. -/
def MON_149_B : CardDef :=
  { graveyardBanishPlay MON_149_B_meta with status := .full }

/-- Unworldly Bellow, red. -/
def MON_150_R : CardDef :=
  { unworldlyBellow MON_150_R_meta 4 with status := .full }

/-- Unworldly Bellow, yellow. -/
def MON_151_Y : CardDef :=
  { unworldlyBellow MON_151_Y_meta 3 with status := .full }

/-- Unworldly Bellow, blue. -/
def MON_152_B : CardDef :=
  { unworldlyBellow MON_152_B_meta 2 with status := .full }

/-- Arc Light Sentinel takes an opposing attack's mandatory attack target. -/
def MON_005_Y : CardDef :=
  { WTR.draftCard MON_005_Y_meta [.static_ none .self_ .mustBeAttackTarget] with status := .full }

/-- Ursur attacks once each turn and gains Go Again against a hero with cards in soul (CR 8.6.9). -/
def MON_220 : CardDef :=
  { WTR.draftCard MON_220_meta [
      .activated .action true { actionPoints := 1 } [] none false { body := .prim .allyAttack },
      .static_ (some .attackingHeroWithSoul) .self_ (.grantKeyword .goAgain) ] with status := .full }

/-- Bolting Blade receives a two-resource discount for each Charge completed during the turn. -/
def MON_032_Y : CardDef :=
  { WTR.draftCard MON_032_Y_meta [
      .static_ none .self_ (.modifyPlayCostPerCharge (-2)) ] with status := .full }

/-- Phantasmify, red. -/
def MON_095_R : CardDef :=
  { WTR.illusionistAttackPreparation MON_095_R_meta (.addPower (.const 5)) with status := .full }

/-- Phantasmify, yellow. -/
def MON_096_Y : CardDef :=
  { WTR.illusionistAttackPreparation MON_096_Y_meta (.addPower (.const 4)) with status := .full }

/-- Phantasmify, blue. -/
def MON_097_B : CardDef :=
  { WTR.illusionistAttackPreparation MON_097_B_meta (.addPower (.const 3)) with status := .full }

/-- Recover a non-attack action with Blood Debt and allow play from a face-up banishment this turn. -/
def banishedRites (base : CardDef) : CardDef :=
  let filter : CardFilter := { types := [.action], excludeSubtypes := [.attack], keywords := [.bloodDebt] }
  WTR.draftCard base [.static_ (some .nonAttackActionPlayedThisTurn) .self_ .playableFromBanished]
    (some { body := .prim (.putGraveyardCardOnDeck .controller filter true) })

/-- A Bounding Demigon checks the play's actual origin in addition to its banishment permission. -/
def boundingDemigon (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ (some .nonAttackActionPlayedThisTurn) .self_ .playableFromBanished,
    .static_ (some .playedFromBanished) .self_ (.addPower (.const 1)) ]

/-- Unhallowed Rites, red. -/
def MON_159_R : CardDef :=
  { banishedRites MON_159_R_meta with status := .full }

/-- Unhallowed Rites, yellow. -/
def MON_160_Y : CardDef :=
  { banishedRites MON_160_Y_meta with status := .full }

/-- Unhallowed Rites, blue. -/
def MON_161_B : CardDef :=
  { banishedRites MON_161_B_meta with status := .full }

/-- Bounding Demigon, red. -/
def MON_168_R : CardDef :=
  { boundingDemigon MON_168_R_meta with status := .full }

/-- Bounding Demigon, yellow. -/
def MON_169_Y : CardDef :=
  { boundingDemigon MON_169_Y_meta with status := .full }

/-- Bounding Demigon, blue. -/
def MON_170_B : CardDef :=
  { boundingDemigon MON_170_B_meta with status := .full }

/-- Rift Bind counts paid non-attack action cards when its on-play trigger resolves. -/
def riftBind (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ .playableFromBanished,
    .triggered .onPlay false none (some .playedFromBanished) {
      body := .grant .self_ (.addPower (.nonAttackCardsPlayedThisTurn .controller)) .thisChainLink } ]

/-- Rifted Torment deals one arcane damage to its chosen hero when played from banishment. -/
def riftedTorment (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ .playableFromBanished,
    .triggered .onPlay false none (some .playedFromBanished) {
      targets := [{ kind := .hero }]
      body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) } ]

/-- Tremor gets its bonus when a card has entered the controller's banished zone. -/
def tremorOfIArathael (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .cardEnteredBanishedThisTurn) .self_ (.addPower (.const 2))]

/-- Offer the hand-to-top alternative when paying for Rise Above. -/
def riseAbove (base : CardDef) : CardDef :=
  WTR.draftCard base [] (some { handCardInsteadOfResources := true })

/-- Rift Bind, red. -/
def MON_174_R : CardDef := { riftBind MON_174_R_meta with status := .full }

/-- Rift Bind, yellow. -/
def MON_175_Y : CardDef := { riftBind MON_175_Y_meta with status := .full }

/-- Rift Bind, blue. -/
def MON_176_B : CardDef := { riftBind MON_176_B_meta with status := .full }

/-- Rifted Torment, red. -/
def MON_177_R : CardDef := { riftedTorment MON_177_R_meta with status := .full }

/-- Rifted Torment, yellow. -/
def MON_178_Y : CardDef := { riftedTorment MON_178_Y_meta with status := .full }

/-- Rifted Torment, blue. -/
def MON_179_B : CardDef := { riftedTorment MON_179_B_meta with status := .full }

/-- Tremor of i’Arathael, red. -/
def MON_254_R : CardDef := { tremorOfIArathael MON_254_R_meta with status := .full }

/-- Tremor of i’Arathael, yellow. -/
def MON_255_Y : CardDef := { tremorOfIArathael MON_255_Y_meta with status := .full }

/-- Tremor of i’Arathael, blue. -/
def MON_256_B : CardDef := { tremorOfIArathael MON_256_B_meta with status := .full }

/-- Rise Above, red. -/
def MON_257_R : CardDef := { riseAbove MON_257_R_meta with status := .full }

/-- Rise Above, yellow. -/
def MON_258_Y : CardDef := { riseAbove MON_258_Y_meta with status := .full }

/-- Rise Above, blue. -/
def MON_259_B : CardDef := { riseAbove MON_259_B_meta with status := .full }

/-- Out Muscle has Go Again while every defender with power is weaker. -/
def outMuscle (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ .goAgainUnlessDefendedByEqualPower]

/-- Out Muscle, red. -/
def MON_248_R : CardDef := { outMuscle MON_248_R_meta with status := .full }

/-- Out Muscle, yellow. -/
def MON_249_Y : CardDef := { outMuscle MON_249_Y_meta with status := .full }

/-- Out Muscle, blue. -/
def MON_250_B : CardDef := { outMuscle MON_250_B_meta with status := .full }

/-- Captain's Call prepares one bonus for the next attack action at or below the chosen cost cap. -/
def captainsCall (base : CardDef) (cap : Nat) : CardDef :=
  let next := ModScope.nextCardPlayed { CardFilter.attackAction with maxCost := some cap }
  WTR.draftCard base [] (some { modes := [
    { body := .grant next (.addPower (.const 2)) .thisTurn },
    { body := .grant next (.grantKeyword .goAgain) .thisTurn }] })

/-- Captain's Call, red. -/
def MON_260_R : CardDef := { captainsCall MON_260_R_meta 2 with status := .full }

/-- Captain's Call, yellow. -/
def MON_261_Y : CardDef := { captainsCall MON_261_Y_meta 1 with status := .full }

/-- Captain's Call, blue. -/
def MON_262_B : CardDef := { captainsCall MON_262_B_meta 0 with status := .full }

/-- Belittle's optional reveal cost enables a separate Minnowism search trigger. -/
def belittle (base : CardDef) : CardDef :=
  let reveal := ExtraCost.revealHandCard { CardFilter.attackAction with maxPower := some 3 }
  WTR.draftCard base [.triggered .onPlay false none (some .additionalCostPaid) {
    body := .prim (.searchDeck .controller { nameIn := ["Minnowism"] } (some 1) .hand true none) }]
    (some { extraCosts := [{ cost := reveal, optional := true }] })

/-- Belittle, red. -/
def MON_266_R : CardDef := { belittle MON_266_R_meta with status := .full }

/-- Belittle, yellow. -/
def MON_267_Y : CardDef := { belittle MON_267_Y_meta with status := .full }

/-- Belittle, blue. -/
def MON_268_B : CardDef := { belittle MON_268_B_meta with status := .full }

/-- Frontline Scout offers a private look at the defender's hand and gains Go Again from arsenal. -/
def frontlineScout (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ (some .playedFromArsenal) .self_ (.grantKeyword .goAgain),
    .triggered .onAttack false none none { body := .may (.prim (.lookAtHand .defendingHero)) .nop }]

/-- Frontline Scout, red. -/
def MON_272_R : CardDef := { frontlineScout MON_272_R_meta with status := .full }

/-- Frontline Scout, yellow. -/
def MON_273_Y : CardDef := { frontlineScout MON_273_Y_meta with status := .full }

/-- Frontline Scout, blue. -/
def MON_274_B : CardDef := { frontlineScout MON_274_B_meta with status := .full }

/-- Yinti Yanti receives the applicable bonus while its controller has an aura on the board. -/
def yintiYanti (base : CardDef) : CardDef :=
  let aura := Condition.controlledPermanentCountGe { subtypes := [.aura] } 1
  WTR.draftCard base [
    .static_ (some (.and_ .sourceAttacking aura)) .self_ (.addPower (.const 1)),
    .static_ (some (.and_ .sourceDefending aura)) .self_ (.addDefense (.const 1))]

/-- Yinti Yanti, red. -/
def MON_290_R : CardDef := { yintiYanti MON_290_R_meta with status := .full }

/-- Yinti Yanti, yellow. -/
def MON_291_Y : CardDef := { yintiYanti MON_291_Y_meta with status := .full }

/-- Yinti Yanti, blue. -/
def MON_292_B : CardDef := { yintiYanti MON_292_B_meta with status := .full }

/-- Zealous Belting checks its controller's live pitch zone for a stronger card. -/
def zealousBelting (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .pitchPowerExceedsSourceBase) .self_ (.grantKeyword .goAgain)]

/-- Zealous Belting, red. -/
def MON_293_R : CardDef := { zealousBelting MON_293_R_meta with status := .full }

/-- Zealous Belting, yellow. -/
def MON_294_Y : CardDef := { zealousBelting MON_294_Y_meta with status := .full }

/-- Zealous Belting, blue. -/
def MON_295_B : CardDef := { zealousBelting MON_295_B_meta with status := .full }

/-- Memorial Ground moves its declared eligible graveyard card to the top of the deck. -/
def memorialGround (base : CardDef) (cap : Nat) : CardDef :=
  let filter := { CardFilter.attackAction with maxCost := some cap }
  WTR.draftCard base [] (some {
    targets := [{ kind := .cardInZone .controller .graveyard, filter }]
    body := .prim (.moveCard (.slot 0) .deck .top true) })

/-- Memorial Ground, red. -/
def MON_303_R : CardDef := { memorialGround MON_303_R_meta 2 with status := .full }

/-- Memorial Ground, yellow. -/
def MON_304_Y : CardDef := { memorialGround MON_304_Y_meta 1 with status := .full }

/-- Memorial Ground, blue. -/
def MON_305_B : CardDef := { memorialGround MON_305_B_meta 0 with status := .full }

/-- Graveling Growl can be played after a card with at least six power entered the payer's banished zone. -/
def gravelingGrowl (base : CardDef) : CardDef :=
  { base with front := { base.front with playRequirement := some .banishedSixPowerThisTurn } }

/-- Graveling Growl, red. -/
def MON_144_R : CardDef := { gravelingGrowl MON_144_R_meta with status := .full }

/-- Graveling Growl, yellow. -/
def MON_145_Y : CardDef := { gravelingGrowl MON_145_Y_meta with status := .full }

/-- Graveling Growl, blue. -/
def MON_146_B : CardDef := { gravelingGrowl MON_146_B_meta with status := .full }

/-- Lunartide Plunderer banishes itself on a hero hit and can banish one card from that hero's Soul. -/
def lunartidePlunderer (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .seqL [.prim (.banish .self_ false), .prim (.banishChosenSoulCard .defendingHero true)] }]

/-- Lunartide Plunderer, red. -/
def MON_206_R : CardDef := { lunartidePlunderer MON_206_R_meta with status := .full }

/-- Lunartide Plunderer, yellow. -/
def MON_207_Y : CardDef := { lunartidePlunderer MON_207_Y_meta with status := .full }

/-- Lunartide Plunderer, blue. -/
def MON_208_B : CardDef := { lunartidePlunderer MON_208_B_meta with status := .full }

/-- Dread Scythe damages an attacked hero and bars a hero it damages from healing in their next action phase. -/
def MON_229 : CardDef := { WTR.draftCard MON_229_meta [
    WTR.weaponAttackAbility 3,
    .triggered .onAttackHero false none none { body := .prim (.dealDamage .arcane .defendingHero (.const 1)) },
    .triggered (.onDealDamage 1 true) false none none {
      body := .grant (.hero .defendingHero) .cantGainLife .nextActionPhase } ] with status := .full }

/-- Aether Ironweave generates resources after both kinds of action card were played this turn. -/
def MON_230 : CardDef := { WTR.draftCard MON_230_meta [
    .activated .action false {} [{ cost := .destroySelf }] (some .attackAndNonAttackActionPlayedThisTurn) true
      { body := .prim (.gainResource .controller (.const 2)) }] with status := .full }

/-- Blood Drop Brocade generates a resource after its controller dealt or took physical damage. -/
def MON_238 : CardDef := { WTR.draftCard MON_238_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some .involvedInPhysicalDamageThisTurn) false
      { body := .prim (.gainResource .controller (.const 1)) }] with status := .full }

/-- Stubby Hammerers strengthens low-base-power attack action cards while they are attacking. -/
def MON_239 : CardDef := { WTR.draftCard MON_239_meta [
    .activated .action false {} [{ cost := .destroySelf }] none true
      { body := .grant (.attackingCards { CardFilter.attackAction with maxPower := some 3 })
          (.addPower (.const 1)) .thisTurn }] with status := .full }

/-- Nourishing Emptiness grants Dominate and the hit reward while the controller's graveyard qualifies. -/
def MON_246_R : CardDef :=
  let condition := Condition.not_ (.zoneCountGe .controller .graveyard .attackAction 1)
  { WTR.draftCard MON_246_R_meta [
      .static_ (some condition) .self_ (.grantKeyword .dominate),
      .triggered .onHit false none (some condition) {
        body := .grant (.hero .controller) (.addIntellect 1) .thisTurn }] with status := .full }

/-- Seek Horizon grants Go Again when the optional additional cost has been paid. -/
def seekHorizon (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .additionalCostPaid) .self_ (.grantKeyword .goAgain)]
    (some { extraCosts := [{ cost := .putHandCardOnDeckTop, optional := true }] })

/-- Seek Horizon, red. -/
def MON_251_R : CardDef := { seekHorizon MON_251_R_meta with status := .full }

/-- Seek Horizon, yellow. -/
def MON_252_Y : CardDef := { seekHorizon MON_252_Y_meta with status := .full }

/-- Seek Horizon, blue. -/
def MON_253_B : CardDef := { seekHorizon MON_253_B_meta with status := .full }

/-- Rally the Rearguard can discard a card to improve its defense once per turn. -/
def rallyTheRearguard (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant true {} [{ cost := .discardChoice .any 1 }]
    (some .sourceDefending) false { body := .grant .self_ (.addDefense (.const 3)) .thisTurn }]

/-- Rally the Rearguard, red. -/
def MON_281_R : CardDef := { rallyTheRearguard MON_281_R_meta with status := .full }

/-- Rally the Rearguard, yellow. -/
def MON_282_Y : CardDef := { rallyTheRearguard MON_282_Y_meta with status := .full }

/-- Rally the Rearguard, blue. -/
def MON_283_B : CardDef := { rallyTheRearguard MON_283_B_meta with status := .full }

/-- Raydn, Duskbane attacks for zero resources and gains power after a charge. -/
def MON_031 : CardDef := { WTR.draftCard MON_031_meta [
  WTR.weaponAttackAbility 0,
  .static_ (some .chargedThisTurn) .self_ (.addPower (.const 3)) ] with status := .full }

/-- Each Hatchet grows if its counterpart made the immediately preceding attack. -/
def monarchHatchet (base : CardDef) (other : String) : CardDef :=
  WTR.draftCard base [
    WTR.weaponAttackAbility 1,
    .triggered .onAttack false none (some (.previousAttackNamedThisTurn other))
      { body := .grant .self_ (.addPower (.const 1)) .thisTurn } ]

/-- Hatchet of Body. -/
def MON_105 : CardDef :=
  { monarchHatchet MON_105_meta "Hatchet of Mind" with status := .full }

/-- Hatchet of Mind. -/
def MON_106 : CardDef :=
  { monarchHatchet MON_106_meta "Hatchet of Body" with status := .full }

/-- Valiant Dynamo can remove a defense counter after two or more weapon attacks. -/
def MON_107 : CardDef := { WTR.draftCard MON_107_meta [
  .triggered .onStartOfEndPhase false none (some (.weaponAttacksThisTurn 2)) {
    body := .ifThen (.sourceCounterLt .minusOneDefense 1) .nop
      (.may (.prim (.removeCounter .self_ .minusOneDefense (.const 1))) .nop) } ] with status := .full }

/-- Gallantry Gold boosts the controller's weapon attacks this turn. -/
def MON_108 : CardDef := { WTR.draftCard MON_108_meta [
  .activated .action false { resources := 1 } [{ cost := .destroySelf }] none true {
    body := .grant (.allAttacks .weaponAttack) (.addPower (.const 1)) .thisTurn } ] with status := .full }

/-- Spill Blood grants power and Dominate to axes controlled this turn. -/
def MON_109_R : CardDef :=
  let axes := ModScope.allMatching .controller { types := [.weapon], subtypes := [.axe] }
  { WTR.draftCard MON_109_R_meta [] (some { body := .seqL [
    .grant axes (.addPower (.const 2)) .thisTurn,
    .grant axes (.grantKeyword .dominate) .thisTurn ] }) with status := .full }

/-- Plow Through buffs the next weapon attack and can leave a separate power bonus on its weapon. -/
def plowThrough (base : CardDef) (power : Int) : CardDef :=
  let next := ModScope.nextAttack .weaponAttack
  let reward := Effect.grant .triggerAttackSource (.addPower (.const 1)) .thisTurn
  WTR.draftCard base [] (some { body := .seqL [
    .grant next (.addPower (.const power)) .thisTurn,
    .grant next (.grantTrigger (.onDefendedBy .attackAction) none reward) .thisTurn ] })

/-- Plow Through, red. -/
def MON_113_R : CardDef := { plowThrough MON_113_R_meta 3 with status := .full }

/-- Plow Through, yellow. -/
def MON_114_Y : CardDef := { plowThrough MON_114_Y_meta 2 with status := .full }

/-- Plow Through, blue. -/
def MON_115_B : CardDef := { plowThrough MON_115_B_meta 1 with status := .full }

/-- Hexagore deals generic damage to its controller based on face-up Blood Debt cards. -/
def MON_121 : CardDef := { WTR.draftCard MON_121_meta [
  WTR.weaponAttackAbility 2,
  .triggered .onAttack false none none {
    body := .prim (.dealDamage .generic .controller (.subtractBanishedWithKeyword 6 .bloodDebt)) } ]
  with status := .full }

/-- Deep Rooted Evil can be played from banishment after a qualifying card entered that zone. -/
def MON_123_Y : CardDef := { WTR.draftCard MON_123_Y_meta [
  .static_ (some .banishedSixPowerThisTurn) .self_ .playableFromBanished ] with status := .full }

/-- Galaxxi Black rewards previous banished-zone play and deals arcane damage on a hero hit. -/
def MON_155 : CardDef := { WTR.draftCard MON_155_meta [
  WTR.weaponAttackAbility 1,
  .static_ (some .playedFromBanishmentThisTurn) .self_ (.addPower (.const 2)),
  .triggered .onHitHero false none none { body := .prim (.dealDamage .arcane .defendingHero (.const 1)) } ]
  with status := .full }

/-- Both Levia heroes share the same end-phase protection. -/
def leviaDebtProtection : List Ability :=
  [.static_ (some .banishedSixPowerThisTurn) .self_ (.loseOwnedKeywordAtEndPhase .bloodDebt)]

/-- Levia, Shadowborn Abomination. -/
def MON_119 : CardDef := { WTR.draftCard MON_119_meta leviaDebtProtection with status := .full }

/-- Levia, young. -/
def MON_120 : CardDef := { WTR.draftCard MON_120_meta leviaDebtProtection with status := .full }

/-- Hooves of the Shadowbeast can be destroyed to gain an action point. -/
def MON_122 : CardDef := { WTR.draftCard MON_122_meta [
  .triggered (.onCardEnteredBanishedAtPower 6) false none none {
    body := .may (.destroyThen .self_ (.prim (.gainAP .controller (.const 1)))) .nop } ]
  with status := .full }

/-- Draw, randomly discard from hand, and reward a discard of at least six power. -/
def drawAndDiscardForSix (reward : Effect) : Effect := .seqL [
  .prim (.draw .controller (.const 1)),
  .ifThen (.zoneCountGe .controller .hand .any 2) (.prim (.shuffleZone .controller .hand)) .nop,
  .discardTopOfHand .controller WTR.power6Filter reward .nop ]

/-- Install the draw and random discard as an attack trigger. -/
def drawDiscardAttack (base : CardDef) (reward : Effect) (abilities : List Ability := []) : CardDef :=
  WTR.draftCard base (.triggered .onAttack false none none { body := drawAndDiscardForSix reward } :: abilities)

/-- Shadow of Blasmophet searches its controller's deck for a Blood Debt card. -/
def MON_125_R : CardDef := { drawDiscardAttack MON_125_R_meta
  (.prim (.searchDeck .controller { keywords := [.bloodDebt] } (some 1) .banished false none))
  with status := .full }

/-- Deadwood Rumbler banishes a card chosen from any graveyard. -/
def deadwoodRumbler (base : CardDef) : CardDef :=
  drawDiscardAttack base (.prim .banishChosenGraveyardCard)

/-- Deadwood Rumbler, red. -/
def MON_138_R : CardDef := { deadwoodRumbler MON_138_R_meta with status := .full }

/-- Deadwood Rumbler, yellow. -/
def MON_139_Y : CardDef := { deadwoodRumbler MON_139_Y_meta with status := .full }

/-- Deadwood Rumbler, blue. -/
def MON_140_B : CardDef := { deadwoodRumbler MON_140_B_meta with status := .full }

/-- Ravenous Meataxe can gain two power for the turn on attack. -/
def MON_221 : CardDef := { drawDiscardAttack MON_221_meta
  (.grant .self_ (.addPower (.const 2)) .thisTurn) [WTR.weaponAttackAbility 2] with status := .full }

/-- Tear Limb from Limb gives the next Brute attack action a bonus equal to its base power. -/
def MON_222_B : CardDef :=
  let bruteAttack := { CardFilter.attackAction with supertypes := [.class_ .brute] }
  let bonus := Effect.grant (.nextCardPlayed bruteAttack) .nextPlayedCardPowerFromBase .thisTurn
  { WTR.draftCard MON_222_B_meta [] (some { body := drawAndDiscardForSix bonus }) with status := .full }

/-- Pulping can gain Dominate on attack and has Go Again until two non-equipment cards defend it. -/
def pulping (base : CardDef) : CardDef :=
  drawDiscardAttack base (.grant .self_ (.grantKeyword .dominate) .thisChainLink) [
    .static_ (some (.defendedByFewerNonEquip 2)) .self_ (.grantKeyword .goAgain) ]

/-- Pulping, red. -/
def MON_223_R : CardDef := { pulping MON_223_R_meta with status := .full }

/-- Pulping, yellow. -/
def MON_224_Y : CardDef := { pulping MON_224_Y_meta with status := .full }

/-- Pulping, blue. -/
def MON_225_B : CardDef := { pulping MON_225_B_meta with status := .full }

/-- Soul Shackle banishes its controller's deck top at the start of each action phase. -/
def MON_186 : CardDef := { WTR.draftCard MON_186_meta [
  .triggered .onStartOfActionPhase false none none { body := .prim (.banishTopDeck .controller 1 false) } ]
  with status := .full }

/-- Chane creates the token as a cost before the ability can resolve. -/
def chane (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .action true {} [{ cost := .createToken MON_186.id }] none true {
    body := .grant (.player .controller) (.nextMatchingActionGoAgain [.class_ .runeblade, .talent .shadow]) .thisTurn }]

/-- Chane, Bound by Shadow. -/
def MON_153 : CardDef := { chane MON_153_meta with status := .full }

/-- Chane, young. -/
def MON_154 : CardDef := { chane MON_154_meta with status := .full }

/-- Seeds of Agony grants an aimed arcane trigger to the next attack action within its base-cost limit. -/
def seedsOfAgony (base : CardDef) (limit : Nat) : CardDef :=
  let attack := { CardFilter.attackAction with maxCost := some limit }
  let damage := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1))
  WTR.draftCard base [.static_ none .self_ .playableFromBanished] (some {
    body := .grant (.nextCardPlayed attack) (.grantTrigger .onAttack none damage [{ kind := .hero }]) .thisTurn })

/-- Seeds of Agony, red. -/
def MON_183_R : CardDef := { seedsOfAgony MON_183_R_meta 2 with status := .full }

/-- Seeds of Agony, yellow. -/
def MON_184_Y : CardDef := { seedsOfAgony MON_184_Y_meta 1 with status := .full }

/-- Seeds of Agony, blue. -/
def MON_185_B : CardDef := { seedsOfAgony MON_185_B_meta 0 with status := .full }

/-- Ray of Hope strengthens attacks into Shadow heroes and can move itself to soul. -/
def MON_087_Y : CardDef := { WTR.draftCard MON_087_Y_meta [] (some { body := .seqL [
  .grant (.player .controller) (.addPowerAgainstHeroTalent .shadow 1) .thisTurn,
  .ifThen (.lessLifeThanOpponentWithTalent .shadow)
    (.prim (.moveCard .self_ .soul .bottom false)) .nop ] }) with status := .full }

/-- Destroy Dream Weavers to suppress Phantasm on the next Illusionist attack action played. -/
def MON_090 : CardDef := { WTR.draftCard MON_090_meta [
  .activated .action false {} [{ cost := .destroySelf }] none true {
    body := .grant (.nextCardPlayed { CardFilter.attackAction with supertypes := [.class_ .illusionist] })
      .suppressPhantasm .thisTurn } ] with status := .full }

/-- Shadow of Ursur can pay a Blood Debt card from hand for Go Again. -/
def MON_156_B : CardDef := { WTR.draftCard MON_156_B_meta [
  .static_ none .self_ .playableFromBanished,
  .static_ (some (.banishedForPlayMatches { keywords := [.bloodDebt] } 1)) .self_ (.grantKeyword .goAgain) ]
  (some { body := .nop, extraCosts := [{ cost := .banishHandCard { keywords := [.bloodDebt] }, optional := true }] })
  with status := .full }

/-- Opt before independently applying the Runeblade and Shadow outcomes of the reveal. -/
def dimenxxionalGateway (base : CardDef) (optCount : Nat) : CardDef :=
  let reveal := Prim.revealTopWithArcaneAndBanish { supertypes := [.class_ .runeblade] } 1
    { supertypes := [.talent .shadow] }
  WTR.draftCard base [] (some { body := .seqL [.prim (.opt .controller optCount), .prim reveal] })

/-- Dimenxxional Gateway, red. -/
def MON_162_R : CardDef := { dimenxxionalGateway MON_162_R_meta 3 with status := .full }

/-- Dimenxxional Gateway, yellow. -/
def MON_163_Y : CardDef := { dimenxxionalGateway MON_163_Y_meta 2 with status := .full }

/-- Dimenxxional Gateway, blue. -/
def MON_164_B : CardDef := { dimenxxionalGateway MON_164_B_meta 1 with status := .full }

/-- Ebon Fold banishes a hand card and draws if it was Shadow. -/
def MON_188 : CardDef := { WTR.draftCard MON_188_meta [
  .activated .instant false { resources := 1 } [{ cost := .destroySelf }] none false {
    body := .banishChosen .controller .hand false { supertypes := [.talent .shadow] }
      (.prim (.draw .controller (.const 1))) .nop } ] with status := .full }

/-- Consuming Aftermath can banish any hand card, awarding Dominate for a Shadow card. -/
def consumingAftermath (base : CardDef) : CardDef :=
  let shadow : CardFilter := { supertypes := [.talent .shadow] }
  WTR.draftCard base [.static_ (some (.banishedForPlayMatches shadow 1)) .self_ (.grantKeyword .dominate)]
    (some { body := .nop, extraCosts := [{ cost := .banishHandCard .any, optional := true }] })

/-- Consuming Aftermath, red. -/
def MON_195_R : CardDef := { consumingAftermath MON_195_R_meta with status := .full }

/-- Consuming Aftermath, yellow. -/
def MON_196_Y : CardDef := { consumingAftermath MON_196_Y_meta with status := .full }

/-- Consuming Aftermath, blue. -/
def MON_197_B : CardDef := { consumingAftermath MON_197_B_meta with status := .full }

/-- Invert Existence can be played from banishment and checks which cards actually moved. -/
def MON_158_B : CardDef := { WTR.draftCard MON_158_B_meta [.static_ none .self_ .playableFromBanished]
  (some { body := .prim (.banishGraveyardActionsForArcane 2) }) with status := .full }

/-- Blasmophet can spend a Shadow card to banish a card from the defending hero's soul. -/
def MON_219 : CardDef := { WTR.draftCard MON_219_meta [
  .activated .action true { actionPoints := 1 } [] none false { body := .prim .allyAttack },
  .triggered .onAttack false none none {
    body := .banishChosen .controller .hand true .any
      (.prim (.banishChosenSoulCard .defendingHero true)) .nop { supertypes := [.talent .shadow] } } ]
  with status := .full }

/-- Doomsday requires six Blood Debt cards currently in the caster's banishment. -/
def MON_189_B : CardDef :=
  let base := WTR.draftCard MON_189_B_meta [] (some { body := .prim (.createToken .controller MON_219.id 1) })
  { base with front := { base.front with playRequirement := some (.banishedBloodDebtAtLeast 6) }, status := .full }

/-- Eclipse counts cards already played with Blood Debt and creates Ursur. -/
def MON_190_B : CardDef :=
  let base := WTR.draftCard MON_190_B_meta [.static_ none .self_ .playableFromBanished]
    (some { body := .prim (.createToken .controller MON_220.id 1) })
  { base with front := { base.front with playRequirement := some (.playedBloodDebtAtLeast 6) }, status := .full }

/-- Guardian of the Shadowrealm returns to hand by activating from face-up banishment. -/
def MON_192_R : CardDef := { WTR.draftCard MON_192_R_meta [
  .activated .action false { resources := 2 } [] (some .sourceInBanished) false {
    body := .prim (.moveCard .self_ .hand .top false) } ] with status := .full }

/-- Soul Harvest counts the Blood Debt cards banished for its own play. -/
def MON_198_B : CardDef :=
  let debt := { CardFilter.any with keywords := [.bloodDebt] }
  { WTR.draftCard MON_198_B_meta [
      .static_ (some (.banishedForPlayMatches debt)) .self_ (.addPower (.banishedForPlayCount debt)),
      .triggered .onHitHero false none none { body := .prim (.banishSoulAndLoseLife .defendingHero) } ]
      (some { body := .nop, extraCosts := [{ cost := .banishFromGraveyard .any 6 }] }) with status := .full }

/-- Soul Reaping rewards Blood Debt among its alternative payment and checks the defending hero's soul. -/
def MON_199_R : CardDef :=
  let debt := { CardFilter.any with keywords := [.bloodDebt] }
  { WTR.draftCard MON_199_R_meta [
      .static_ (some .attackingHeroWithSoul) .self_ (.grantKeyword .goAgain),
      .triggered .onPlay false none (some (.banishedForPlayMatches .any)) {
        body := .prim (.gainResource .controller (.banishedForPlayCount debt)) } ]
      (some { body := .nop, banishHandInsteadOfResources := true }) with status := .full }

/-- Spew Shadow grants permission to one chosen attack and power against a Light hero. -/
def spewShadow (base : CardDef) (limit : Nat) : CardDef :=
  let filter := { CardFilter.attackAction with maxCost := some limit }
  WTR.draftCard base [] (some { body := .prim (.prepareBanishedAttackAgainstTalent filter .light 2) })

/-- Spew Shadow, red. -/
def MON_212_R : CardDef := { spewShadow MON_212_R_meta 2 with status := .full }

/-- Spew Shadow, yellow. -/
def MON_213_Y : CardDef := { spewShadow MON_213_Y_meta 1 with status := .full }

/-- Spew Shadow, blue. -/
def MON_214_B : CardDef := { spewShadow MON_214_B_meta 0 with status := .full }

/-- Eclipse Existence watches hits on Light heroes and checks their relative life at resolution. -/
def MON_218_B : CardDef := { WTR.draftCard MON_218_B_meta [] (some { body := .seqL [
  .onAttackHitThisTurn { hitsHero := true, defenderTalent := some .light, controllerOnly := false, once := false }
    (.banishChosen .defendingHero .soul true .any (.prim (.loseLife .defendingHero (.const 1))) .nop),
  .ifThen (.moreLifeThanOpponentWithTalent .light)
    (.banishChosen .controller .graveyard true .any .nop .nop { types := [.action] }) .nop ] }) with status := .full }

/-- Rules-complete card definitions. -/
def overrides : List CardDef :=
  [
  MON_000, MON_001, MON_002, MON_003, MON_012_Y, MON_013_Y, MON_029, MON_030, MON_033_Y, MON_034_Y, MON_035_Y,
  MON_088, MON_089, MON_124_Y,
  MON_004_Y, MON_006_Y, MON_007_Y, MON_008_R, MON_009_Y, MON_010_B, MON_011_Y, MON_020_R, MON_021_Y, MON_022_B,
  MON_057_R, MON_058_Y, MON_059_B, MON_060, MON_061, MON_062_Y, MON_063_Y, MON_064_Y, MON_065_Y, MON_066_R, MON_067_Y,
  MON_068_B, MON_069_R, MON_070_Y, MON_071_B, MON_075_R, MON_076_Y, MON_077_B, MON_084_R, MON_085_Y, MON_086_B,
  MON_174_R, MON_175_Y, MON_176_B,
  MON_177_R, MON_178_Y, MON_179_B,
  MON_254_R, MON_255_Y, MON_256_B,
  MON_257_R, MON_258_Y, MON_259_B,
  MON_248_R, MON_249_Y, MON_250_B, MON_260_R, MON_261_Y, MON_262_B, MON_266_R, MON_267_Y, MON_268_B,
  MON_272_R, MON_273_Y, MON_274_B, MON_290_R, MON_291_Y, MON_292_B, MON_293_R, MON_294_Y, MON_295_B,
  MON_303_R, MON_304_Y, MON_305_B,
  MON_144_R, MON_145_Y, MON_146_B, MON_206_R, MON_207_Y, MON_208_B, MON_229, MON_230, MON_231_R, MON_238, MON_239,
  MON_245_R, MON_246_R, MON_247_B, MON_251_R, MON_252_Y, MON_253_B, MON_281_R, MON_282_Y, MON_283_B,
  MON_031, MON_105, MON_106, MON_107, MON_108, MON_109_R, MON_113_R, MON_114_Y, MON_115_B,
  MON_119, MON_120, MON_121, MON_122, MON_123_Y, MON_125_R, MON_138_R, MON_139_Y, MON_140_B, MON_155,
  MON_221, MON_222_B, MON_223_R, MON_224_Y, MON_225_B,
  MON_087_Y, MON_090, MON_091_R, MON_153, MON_154, MON_156_B, MON_157_Y, MON_162_R, MON_163_Y, MON_164_B,
  MON_183_R, MON_184_Y, MON_185_B, MON_186, MON_188,
  MON_195_R, MON_196_Y, MON_197_B, MON_198_B, MON_199_R,
  MON_158_B, MON_189_B, MON_190_B, MON_192_R, MON_212_R, MON_213_Y, MON_214_B, MON_218_B, MON_219,
  MON_159_R, MON_160_Y, MON_161_B, MON_168_R, MON_169_Y, MON_170_B,
  MON_095_R, MON_096_Y, MON_097_B,
  MON_032_Y,
  MON_126_R, MON_127_Y, MON_128_B,
  MON_129_R, MON_130_Y, MON_131_B,
  MON_132_R, MON_133_Y, MON_134_B,
  MON_135_R, MON_136_Y, MON_137_B,
  MON_141_R, MON_142_Y, MON_143_B,
  MON_147_R, MON_148_Y, MON_149_B,
  MON_150_R, MON_151_Y, MON_152_B,
  MON_191_B,
  MON_193_R,
  MON_240,
  MON_187, MON_241, MON_242, MON_243, MON_244,
  MON_005_Y, MON_220,
  MON_116_R, MON_117_Y, MON_118_B,
  MON_042_R, MON_043_Y, MON_044_B,
  MON_045_R, MON_046_Y, MON_047_B,
  MON_048_R, MON_049_Y, MON_050_B,
  MON_051_R, MON_052_Y, MON_053_B,
  MON_054_R, MON_055_Y, MON_056_B,
  MON_017_R, MON_018_Y, MON_019_B,
  MON_194_R, MON_165_R, MON_166_Y, MON_167_B, MON_171_R, MON_172_Y,
  MON_173_B, MON_180_R, MON_181_Y, MON_182_B, MON_200_R, MON_201_Y,
  MON_202_B,
  MON_232_R, MON_233_Y, MON_234_B, MON_235_R, MON_236_Y, MON_237_B,
   MON_081_R, MON_082_Y, MON_083_B,
   MON_203_R, MON_204_Y, MON_205_B,
   MON_209_R, MON_210_Y, MON_211_B,
   MON_284_R, MON_285_Y, MON_286_B,
   MON_287_R, MON_288_Y, MON_289_B,
   MON_299_R, MON_300_Y, MON_301_B,
   MON_014_R, MON_015_Y, MON_016_B,
   MON_023_R, MON_024_Y, MON_025_B,
   MON_026_R, MON_027_Y, MON_028_B,
   MON_036_R, MON_037_Y, MON_038_B,
   MON_039_R, MON_040_Y, MON_041_B,
   MON_072_R, MON_073_Y, MON_074_B,
   MON_078_R, MON_079_Y, MON_080_B,
   MON_215_R, MON_216_Y, MON_217_B,
   MON_110_R, MON_111_Y, MON_112_B, MON_296_R, MON_297_Y, MON_298_B,
   MON_263_R, MON_264_Y, MON_265_B, MON_269_R, MON_270_Y, MON_271_B,
   MON_275_R, MON_276_Y, MON_277_B, MON_278_R, MON_279_Y, MON_280_B,
   MON_098_R, MON_099_Y, MON_100_B, MON_101_R, MON_102_Y, MON_103_B,
   MON_104, MON_226_R, MON_227_Y, MON_228_B, MON_302_Y, BOL_002, BOL_006, CHN_002, CHN_006, LEV_002,
   PSM_002, PSM_007, MON_092_R, MON_093_Y, MON_094_B]

/-- Logical cards introduced in the Monarch booster and its four launch-day Blitz decks. -/
def monCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MON

end
