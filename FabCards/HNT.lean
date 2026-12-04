module

public import FabCards.HNT.Meta
public import FabCards.WTR
public import FabCards.DTD
public import FabCards.ARC

@[expose] public section

namespace FabCards.HNT

open Fab FabCards.HNT.Meta

/-- Apply Marked to the hero that this attack hit. -/
def markDefender : Effect := .prim (.markHero .defendingHero)

/-- Trigger Mark when the source hits a hero. -/
def markOnHit : Ability := .triggered .onHitHero false none none { body := markDefender }

/-- Prowess of Agility rewards the fourth attack and checks its own end-phase threshold on resolution. -/
def HNT_073_B : CardDef :=
  { WTR.draftCard HNT_073_B_meta [
      .triggered (.onControlledAttackOrdinal 4) false none none {
        body := .may (.destroyThen .self_ (.prim (.draw .controller (.const 1)))) .nop },
      .triggered .onStartOfEndPhase false none none {
        body := .ifThen (.controlledAttacksGe 3) .nop (.prim (.destroy .self_)) }]
    with status := .full }

/-- Hunter's Klaive marks a hero on hit and has Piercing 1. -/
def HNT_009 : CardDef := { WTR.draftCard HNT_009_meta [
    WTR.weaponAttackAbility 2, .static_ none .self_ (.grantKeyword .goAgain), markOnHit ]
  with status := .full }

/-- Mark of the Huntsman can be destroyed on hit to mark the hero it hit. -/
def HNT_010 : CardDef := { WTR.draftCard HNT_010_meta [
    WTR.weaponAttackAbility 2,
    .static_ none .self_ (.grantKeyword .goAgain),
    .static_ (some .attackingMarkedHero) .self_ (.addPower (.const 1)),
    .triggered .onHitHero false none none { body := .may (.prim (.destroy .self_)) markDefender } ]
  with status := .full }

/-- Kiss of Death causes additional loss of life when it hits a hero. -/
def HNT_012_R : CardDef := { WTR.draftCard HNT_012_R_meta [
    .triggered .onHitHero false none none { body := .prim (.loseLife .defendingHero (.const 1)) } ]
  with status := .full }

/-- Tarantula Toxin targets a Dagger attack, a defender against Stealth, or one of each. -/
def HNT_015_R : CardDef :=
  let dagger : TargetSpec := { kind := .attackOnChainOrQueue, filter := { subtypes := [.dagger] } }
  let defender : TargetSpec := { kind := .cardDefendingAttack { keywords := [.stealth] } }
  let power := Effect.grant (.obj (.slot 0)) (.addPower (.const 3)) .thisChainLink
  let defense (slot : Nat) := Effect.grant (.obj (.slot slot)) (.addDefense (.const (-3))) .thisTurn
  { WTR.draftCard HNT_015_R_meta [] (some {
      modes := [
        { targets := [dagger], body := power },
        { targets := [defender], body := defense 0 },
        { targets := [dagger, defender], body := .seqL [power, defense 1] }] }) with status := .full }

/-- Attach the Mark on hit trigger to an attack card. -/
def markingAttack (base : CardDef) : CardDef :=
  WTR.draftCard base [markOnHit]

/-- Increase the power of this card against a marked hero. -/
def strongerAgainstMarked (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .attackingMarkedHero) .self_ (.addPower (.const 1))]

/-- Trigger Go Again when this attacks a marked hero. -/
def scuttle (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none (some .attackingMarkedHero) {
      body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }]

/-- Increase the power of the next Dagger attack this turn. -/
def cutDeep (base : CardDef) (power : Nat) : CardDef :=
  WTR.nextMatchingAttackPower base { subtypes := [.dagger] } (Int.ofNat power)

/-- Tooth of the Dragon strengthens the next Draconic attack. -/
def HNT_166_R : CardDef :=
  { WTR.nextMatchingAttackPower HNT_166_R_meta { supertypes := [.talent .draconic] } 3
    with status := .full }

/-- Leap Frog gear can defend after an opponent has paid for an attack reaction. -/
def leapFrogEquipment (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onOpposingAttackReaction false none none { body := .defendWithSourceEquipment } ]

/-- Leap Frog Vocal Sac. -/
def HNT_169 : CardDef := { leapFrogEquipment HNT_169_meta with status := .full }

/-- Leap Frog Slime Skin. -/
def HNT_170 : CardDef := { leapFrogEquipment HNT_170_meta with status := .full }

/-- Leap Frog Gloves. -/
def HNT_171 : CardDef := { leapFrogEquipment HNT_171_meta with status := .full }

/-- Leap Frog Leggings. -/
def HNT_172 : CardDef := { leapFrogEquipment HNT_172_meta with status := .full }

/-- Danger Digits sacrifices itself to flick a controlled Dagger outside the active chain link. -/
def HNT_173 : CardDef :=
  { WTR.draftCard HNT_173_meta [
      .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
        targets := [{ kind := .dagger .controller true }]
        body := .prim (.flickDagger (.slot 0) .defendingHero) } ]
    with status := .full }

/-- Pain in the Backside causes a second hit from the chosen Dagger when it hits a hero. -/
def HNT_174_R : CardDef :=
  { WTR.draftCard HNT_174_R_meta [
      .triggered .onHitHero false none none {
        targets := [{ kind := .dagger .controller false }]
        body := .prim (.flickDagger (.slot 0) .defendingHero false .keep) } ]
    with status := .full }

/-- Throw Dagger draws when the selected Dagger actually deals damage, then destroys it. -/
def HNT_175_B : CardDef :=
  { WTR.draftCard HNT_175_B_meta [] (some {
      targets := [{ kind := .dagger .controller true }]
      body := .prim (.flickDagger (.slot 0) .defendingHero true .drawAndDestroy) })
    with status := .full }

/-- Mark the Prey, red. -/
def HNT_038_R : CardDef := { markingAttack HNT_038_R_meta with status := .full }

/-- Mark the Prey, yellow. -/
def HNT_039_Y : CardDef := { markingAttack HNT_039_Y_meta with status := .full }

/-- Mark the Prey, blue. -/
def HNT_040_B : CardDef := { markingAttack HNT_040_B_meta with status := .full }

/-- Plunge the Prospect, red. -/
def HNT_041_R : CardDef := { strongerAgainstMarked HNT_041_R_meta with status := .full }

/-- Plunge the Prospect, yellow. -/
def HNT_042_Y : CardDef := { strongerAgainstMarked HNT_042_Y_meta with status := .full }

/-- Plunge the Prospect, blue. -/
def HNT_043_B : CardDef := { strongerAgainstMarked HNT_043_B_meta with status := .full }

/-- Scuttle the Canal, red. -/
def HNT_047_R : CardDef := { scuttle HNT_047_R_meta with status := .full }

/-- Scuttle the Canal, yellow. -/
def HNT_048_Y : CardDef := { scuttle HNT_048_Y_meta with status := .full }

/-- Scuttle the Canal, blue. -/
def HNT_049_B : CardDef := { scuttle HNT_049_B_meta with status := .full }

/-- Tag the Target, red. -/
def HNT_092_R : CardDef := { markingAttack HNT_092_R_meta with status := .full }

/-- Tag the Target, yellow. -/
def HNT_093_Y : CardDef := { markingAttack HNT_093_Y_meta with status := .full }

/-- Tag the Target, blue. -/
def HNT_094_B : CardDef := { markingAttack HNT_094_B_meta with status := .full }

/-- Trap and Release, red. -/
def HNT_095_R : CardDef := { markingAttack HNT_095_R_meta with status := .full }

/-- Trap and Release, yellow. -/
def HNT_096_Y : CardDef := { markingAttack HNT_096_Y_meta with status := .full }

/-- Trap and Release, blue. -/
def HNT_097_B : CardDef := { markingAttack HNT_097_B_meta with status := .full }

/-- Cut Deep, red. -/
def HNT_128_R : CardDef := { cutDeep HNT_128_R_meta 4 with status := .full }

/-- Cut Deep, yellow. -/
def HNT_129_Y : CardDef := { cutDeep HNT_129_Y_meta 3 with status := .full }

/-- Cut Deep, blue. -/
def HNT_130_B : CardDef := { cutDeep HNT_130_B_meta 2 with status := .full }

/-- Pursue to the Edge of Oblivion, red. -/
def HNT_224_R : CardDef := { markingAttack HNT_224_R_meta with status := .full }

/-- Pursue to the Pits of Despair, red. -/
def HNT_225_R : CardDef := { markingAttack HNT_225_R_meta with status := .full }

/-- Strengthen the next Dagger attack and make its hit mark the opposing hero. -/
def daggerMarks (card : CardDef) (bonus : Int) : CardDef :=
  let scope : ModScope := .nextAttack { subtypes := [.dagger] }
  WTR.draftCard card [] (some { body := .seqL [
    .grant scope (.addPower (.const bonus)) .thisTurn,
    .grant scope (.grantTrigger .onHitHero none markDefender) .thisTurn ] })

/-- Hunt a Killer, red. -/
def HNT_131_R : CardDef := { daggerMarks HNT_131_R_meta 4 with status := .full }

/-- Hunt a Killer, yellow. -/
def HNT_132_Y : CardDef := { daggerMarks HNT_132_Y_meta 3 with status := .full }

/-- Hunt a Killer, blue. -/
def HNT_133_B : CardDef := { daggerMarks HNT_133_B_meta 2 with status := .full }

/-- Sworn Vengeance, red. -/
def HNT_140_R : CardDef := { daggerMarks HNT_140_R_meta 3 with status := .full }

/-- Sworn Vengeance, yellow. -/
def HNT_141_Y : CardDef := { daggerMarks HNT_141_Y_meta 2 with status := .full }

/-- Sworn Vengeance, blue. -/
def HNT_142_B : CardDef := { daggerMarks HNT_142_B_meta 1 with status := .full }

/-- Strengthen the next dagger attack and allow its weapon to attack again on a hit. -/
def twistAndTurn (base : CardDef) (power : Int) : CardDef :=
  let scope := ModScope.nextAttack { CardFilter.weaponAttack with subtypes := [.dagger] }
  let hit := Effect.may (.grant (.obj .currentAttack) .additionalWeaponAttack .thisTurn) .nop
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.addPower (.const power)) .thisTurn,
    .grant scope (.grantTrigger .onHit none hit) .thisTurn ] })

/-- Twist and Turn, red. -/
def HNT_122_R : CardDef := { twistAndTurn HNT_122_R_meta 4 with status := .full }

/-- Twist and Turn, yellow. -/
def HNT_123_Y : CardDef := { twistAndTurn HNT_123_Y_meta 3 with status := .full }

/-- Twist and Turn, blue. -/
def HNT_124_B : CardDef := { twistAndTurn HNT_124_B_meta 2 with status := .full }

/-- Discard this card to mark a chosen opposing hero. -/
def discardToMark (base : CardDef) : CardDef :=
  WTR.draftCard base [.discardFromHand {
    targets := [{ kind := .opposingHero }]
    body := .prim (.markHero (.ownerOfSlot 0)) }]

/-- Reaper's Call, red. -/
def HNT_044_R : CardDef :=
  { discardToMark HNT_044_R_meta with status := .full }

/-- Reaper's Call, yellow. -/
def HNT_045_Y : CardDef :=
  { discardToMark HNT_045_Y_meta with status := .full }

/-- Reaper's Call, blue. -/
def HNT_046_B : CardDef :=
  { discardToMark HNT_046_B_meta with status := .full }

/-- Tip-Off, red. -/
def HNT_232_R : CardDef :=
  { discardToMark HNT_232_R_meta with status := .full }

/-- Tip-Off, yellow. -/
def HNT_233_Y : CardDef :=
  { discardToMark HNT_233_Y_meta with status := .full }

/-- Tip-Off, blue. -/
def HNT_234_B : CardDef :=
  { discardToMark HNT_234_B_meta with status := .full }

/-- Reduce the play cost for each Draconic link currently controlled. -/
def draconicLinkDiscount (card : CardDef) (body : Option EffectDef := none) : CardDef :=
  WTR.draftCard card [.static_ none .self_ (.modifyPlayCostPerChainLink (.talent .draconic) (-1))] body

/-- Blood Runs Deep flicks all currently controlled Daggers before destroying them. -/
def HNT_057_R : CardDef :=
  let base := { HNT_057_R_meta with front := { HNT_057_R_meta.front with keywords := [.goAgain] } }
  { WTR.draftCard base [
    .static_ none .self_ (.modifyPlayCostPerChainLink (.talent .draconic) (-1)),
    .triggered .onAttackHero false none none {
      body := .prim (.heroGroup (.controlledDaggersHitHero .defendingHero)) } ] with status := .full }

/-- A preceding Draconic attack supplies this attack's conditional modifier. -/
def growAfterDraconicAttack (card : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard card [.static_ (some (.precedingAttackHasSupertype (.talent .draconic))) .self_ modifier]

/-- Strengthen a subsequent Draconic attack on the same open chain. -/
def fireTenet (card : CardDef) : CardDef :=
  let next := ModScope.nextAttack { supertypes := [.talent .draconic] }
  WTR.draftCard card [.triggered .onAttack false none none {
    body := .grant next (.addPower (.const 1)) .thisCombatChain }]

/-- The play program of a reaction aimed at the active dagger attack. -/
def daggerReactionEffect (body : Effect) : EffectDef :=
  { targets := [{ kind := .anyAttack, filter := { subtypes := [.dagger] } }], body }

/-- A reaction aimed at the active dagger attack. -/
def daggerReaction (card : CardDef) (body : Effect) : CardDef :=
  WTR.draftCard card [] (some (daggerReactionEffect body))

/-- Increase the selected dagger attack's power at the indicated Draconic-link threshold. -/
def strengthenDaggerByLinks (ordinary enhanced : Int) : Effect :=
  let bonus (amount : Int) := Effect.grant (.obj (.slot 0)) (.addPower (.const amount)) .thisChainLink
  .ifThen (.controlledChainLinksGe (.talent .draconic) 2) (bonus enhanced) (bonus ordinary)

/-- Strengthen a dagger attack and conditionally give it a hero-hit Mark trigger. -/
def daggerLinkMark (power : Int) : Effect :=
  let attack := ModScope.obj (.slot 0)
  Effect.seqL [
    .grant attack (.addPower (.const power)) .thisChainLink,
    .ifThen (.controlledChainLinksGe (.talent .draconic) 2)
      (.grant attack (.grantTrigger .onHitHero none (.prim (.markHero .defendingHero))) .thisChainLink) .nop ]

/-- Fire Tenet: Strike First, red. -/
def HNT_083_R : CardDef :=
  { fireTenet HNT_083_R_meta with status := .full }

/-- Fire Tenet: Strike First, yellow. -/
def HNT_084_Y : CardDef :=
  { fireTenet HNT_084_Y_meta with status := .full }

/-- Fire Tenet: Strike First, blue. -/
def HNT_085_B : CardDef :=
  { fireTenet HNT_085_B_meta with status := .full }

/-- Grow Claws, red. -/
def HNT_086_R : CardDef :=
  { growAfterDraconicAttack HNT_086_R_meta (.addPower (.const 1)) with status := .full }

/-- Grow Claws, yellow. -/
def HNT_087_Y : CardDef :=
  { growAfterDraconicAttack HNT_087_Y_meta (.addPower (.const 1)) with status := .full }

/-- Grow Claws, blue. -/
def HNT_088_B : CardDef :=
  { growAfterDraconicAttack HNT_088_B_meta (.addPower (.const 1)) with status := .full }

/-- Grow Wings, red. -/
def HNT_089_R : CardDef :=
  { growAfterDraconicAttack HNT_089_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Grow Wings, yellow. -/
def HNT_090_Y : CardDef :=
  { growAfterDraconicAttack HNT_090_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Grow Wings, blue. -/
def HNT_091_B : CardDef :=
  { growAfterDraconicAttack HNT_091_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Blood Drop. -/
def HNT_062_R : CardDef :=
  { draconicLinkDiscount HNT_062_R_meta with status := .full }

/-- Blood Line. -/
def HNT_063_R : CardDef :=
  { draconicLinkDiscount HNT_063_R_meta with status := .full }

/-- Compounding Anger. -/
def HNT_151_R : CardDef :=
  { draconicLinkDiscount HNT_151_R_meta with status := .full }

/-- Blistering Blade. -/
def HNT_106_R : CardDef :=
  { daggerReaction HNT_106_R_meta (strengthenDaggerByLinks 2 3) with status := .full }

/-- Sizzling Steel. -/
def HNT_113_R : CardDef :=
  { daggerReaction HNT_113_R_meta (strengthenDaggerByLinks 3 4) with status := .full }

/-- Dynastic Dedication. -/
def HNT_108_R : CardDef :=
  { draconicLinkDiscount HNT_108_R_meta (some (daggerReactionEffect
    (.grant (.obj (.slot 0)) (.addPower (.const 3)) .thisChainLink))) with status := .full }

/-- Imperial Intent. -/
def HNT_109_R : CardDef :=
  { draconicLinkDiscount HNT_109_R_meta (some (daggerReactionEffect
    (.grant (.obj (.slot 0)) (.addPower (.const 2)) .thisChainLink))) with status := .full }

/-- Scalding Iron. -/
def HNT_110_R : CardDef :=
  { daggerReaction HNT_110_R_meta
    (.grant (.obj (.slot 0)) (.addPower (.chainLinksWithSupertype (.talent .draconic))) .thisChainLink) with status := .full }

/-- Searing Gaze. -/
def HNT_111_R : CardDef :=
  { daggerReaction HNT_111_R_meta (daggerLinkMark 2) with status := .full }

/-- Stabbing Pain. -/
def HNT_114_R : CardDef :=
  { daggerReaction HNT_114_R_meta (daggerLinkMark 3) with status := .full }

/-- Drop of Dragon Blood. -/
def HNT_155_R : CardDef :=
  { draconicLinkDiscount HNT_155_R_meta (some { body := .seqL [
    .prim (.gainResource .controller (.const 1)), .prim (.draw .controller (.const 1))] }) with status := .full }

/-- Jagged Edge strengthens a weapon attack and bars prevention of its damage. -/
def HNT_116_R : CardDef :=
  let attack := ModScope.obj (.slot 0)
  { WTR.draftCard HNT_116_R_meta [] (some {
    targets := [{ kind := .weaponAttack }]
    body := .seqL [.grant attack (.addPower (.const 3)) .thisChainLink,
      .grant attack .forbidDamagePrevention .thisChainLink] }) with status := .full }

/-- These attacks gain Go Again and a hero-hit Mark trigger at the Draconic threshold. -/
def draconicThresholdMark (card : CardDef) : CardDef :=
  let threshold := Condition.controlledChainLinksGe (.talent .draconic) 2
  WTR.draftCard card [
    .static_ (some threshold) .self_ (.grantKeyword .goAgain),
    .triggered .onHitHero false none (some threshold) { body := markDefender } ]

/-- Hot on Their Heels checks the current chain as the attack hits. -/
def HNT_067_R : CardDef := { draconicThresholdMark HNT_067_R_meta with status := .full }

/-- Mark with Magma checks the current chain as the attack hits. -/
def HNT_069_R : CardDef := { draconicThresholdMark HNT_069_R_meta with status := .full }

/-- A dagger reaction which can only be played after two controlled Draconic links. -/
def daggerReactionNeedsLinks (base : CardDef) (bonus : Int) : CardDef :=
  let card := daggerReaction base (.grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink)
  { card with front := { card.front with playRequirement := some (.needsChainLinks (.talent .draconic) 2) } }

/-- Brothers of Flame adds four power to the selected dagger attack. -/
def HNT_107_R : CardDef := { daggerReactionNeedsLinks HNT_107_R_meta 4 with status := .full }

/-- Sisters of Fire adds three power to the selected dagger attack. -/
def HNT_112_R : CardDef := { daggerReactionNeedsLinks HNT_112_R_meta 3 with status := .full }

/-- Dual Threat prepares each attack kind only after the other kind has attacked. -/
def HNT_223_Y : CardDef :=
  let attack := ContinuousMod.addPower (.const 3)
  { WTR.draftCard HNT_223_Y_meta [] (some { body := .seqL [
    .ifThen .attackedWithWeaponThisTurn (.grant (.nextCardPlayed .attackAction) attack .thisTurn) .nop,
    .ifThen .attackedWithActionCardThisTurn (.grant (.nextAttack .weaponAttack) attack .thisTurn) .nop ] })
    with status := .full }

/-- Raise this defender's defense after the attacker pays for an attack reaction -/
def redAlertArmor (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .attackReactionUsedOnLink) .self_ (.addDefense (.const 1))]

/-- Red Alert Visor. -/
def HNT_192 : CardDef := { redAlertArmor HNT_192_meta with status := .full }

/-- Red Alert Vest. -/
def HNT_193 : CardDef := { redAlertArmor HNT_193_meta with status := .full }

/-- Red Alert Gloves. -/
def HNT_194 : CardDef := { redAlertArmor HNT_194_meta with status := .full }

/-- Red Alert Boots. -/
def HNT_195 : CardDef := { redAlertArmor HNT_195_meta with status := .full }

/-- Raise this card's defense while it defends a weapon attack -/
def bladeBeckonerArmor (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .defendingWeaponAttack) .self_ (.addDefense (.const 1))]

/-- Blade Beckoner Helm. -/
def HNT_216 : CardDef := { bladeBeckonerArmor HNT_216_meta with status := .full }

/-- Blade Beckoner Plating. -/
def HNT_217 : CardDef := { bladeBeckonerArmor HNT_217_meta with status := .full }

/-- Blade Beckoner Gauntlets. -/
def HNT_218 : CardDef := { bladeBeckonerArmor HNT_218_meta with status := .full }

/-- Blade Beckoner Boots. -/
def HNT_219 : CardDef := { bladeBeckonerArmor HNT_219_meta with status := .full }

/-- Bunker Beard offers to defend with an action card from arsenal. -/
def HNT_220 : CardDef :=
  { WTR.defendWithHeldCardEquipment HNT_220_meta .arsenal { types := [.action] } with status := .full }

/-- Fealty makes the next card Draconic and expires in an inactive end phase. -/
def HNT_167 : CardDef :=
  let draconic := Supertype.talent .draconic
  let active := Condition.or_ (.createdObjectThisTurn HNT_167_meta.id) (.playedSupertypeThisTurn draconic)
  { WTR.draftCard HNT_167_meta [
      .activated .instant false {} [{ cost := .destroySelf }] none false {
        body := .grant (.player .controller) (.nextPlayedCardSupertype draconic) .thisTurn },
      .triggered .onStartOfEndPhase false none (some (.not_ active)) {
        body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Ignite discounts the next Draconic card played or activated on the same combat chain. -/
def HNT_058_R : CardDef :=
  let body : Effect := .grant (.player .controller)
    (.discountNextCardPlayOrActivation (.talent .draconic) 1) .thisCombatChain
  { WTR.draftCard HNT_058_R_meta [.triggered .onAttack false none none { body }] with status := .full }

/-- At two Draconic links an attack gains Go Again and creates Fealty when attacking a hero. -/
def draconicFealtyAttack (base : CardDef) : CardDef :=
  let threshold := Condition.controlledChainLinksGe (.talent .draconic) 2
  WTR.draftCard base [
    .static_ (some threshold) .self_ (.grantKeyword .goAgain),
    .triggered .onAttackHero false none (some threshold) {
      body := .prim (.createToken .controller HNT_167.id 1) } ]

/-- Demonstrate Devotion checks Draconic links when attacking a hero. -/
def HNT_059_R : CardDef := { draconicFealtyAttack HNT_059_R_meta with status := .full }

/-- Display Loyalty checks Draconic links when attacking a hero. -/
def HNT_060_R : CardDef := { draconicFealtyAttack HNT_060_R_meta with status := .full }

/-- A dagger reaction can create Fealty if the Draconic chain threshold is met on resolution. -/
def daggerFealty (base : CardDef) (power : Nat) : CardDef :=
  daggerReaction base (.seqL [
    .grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink,
    .ifThen (.controlledChainLinksGe (.talent .draconic) 2)
      (.prim (.createToken .controller HNT_167.id 1)) .nop ])

/-- Affirm Loyalty gives two power and may generate Fealty through the chain condition. -/
def HNT_103_R : CardDef := { daggerFealty HNT_103_R_meta 2 with status := .full }

/-- Endear Devotion gives three power and may generate Fealty through the chain condition. -/
def HNT_104_R : CardDef := { daggerFealty HNT_104_R_meta 3 with status := .full }

/-- Reward an attack made against a marked hero. -/
def fealtyForMarked (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttackHero false none (some .attackingMarkedHero) {
    body := .prim (.createToken .controller HNT_167.id 1) }]

/-- For the Dracai creates Fealty when attacking a marked hero. -/
def HNT_158_R : CardDef :=
  { fealtyForMarked HNT_158_R_meta with status := .full }

/-- For the Emperor creates Fealty when attacking a marked hero. -/
def HNT_159_R : CardDef :=
  { fealtyForMarked HNT_159_R_meta with status := .full }

/-- For the Realm creates Fealty when attacking a marked hero. -/
def HNT_160_R : CardDef :=
  { fealtyForMarked HNT_160_R_meta with status := .full }

/-- Thick Hide Hunter discards a random card when it attacks or defends. -/
def HNT_246_Y : CardDef :=
  { let effect : EffectDef := { body := .prim (.discardRandom .controller (.const 1)) }
    WTR.draftCard HNT_246_Y_meta [.triggered .onAttack false none none effect,
      .triggered .onDefend false none none effect] with status := .full }

/-- Art of the Dragon grants Go Again and three discounts once its attack is Draconic. -/
def HNT_071_R : CardDef :=
  let draconic : Supertype := .talent .draconic
  let discounts := Effect.grant (.nextCardCosts { supertypes := [draconic] } 3) (.modifyCost (-1)) .thisTurn
  let body := Effect.ifThen (.sourceHasSupertype draconic)
    (.seqL [.grant .self_ (.grantKeyword .goAgain) .thisChainLink, discounts]) .nop
  { WTR.draftCard HNT_071_R_meta [.triggered .onAttack false none none { body }] with status := .full }

/-- A marked defending hero discounts this reaction to a qualifying Stealth attack. -/
def stainsOfTheRedback (base : CardDef) (power : Nat) : CardDef :=
  let stealth : CardFilter := { keywords := [.stealth] }
  let attack := ModScope.obj (.slot 0)
  WTR.draftCard base [.static_ (some .attackingMarkedHero) .self_ (.modifyCost (-1))] (some {
    targets := [{ kind := .anyAttack, filter := stealth }]
    body := .seqL [
      .grant attack (.addPower (.const power)) .thisChainLink,
      .grant attack (.grantKeyword .goAgain) .thisChainLink ] })

/-- Stains of the Redback, red. -/
def HNT_023_R : CardDef := { stainsOfTheRedback HNT_023_R_meta 3 with status := .full }

/-- Stains of the Redback, yellow. -/
def HNT_024_Y : CardDef := { stainsOfTheRedback HNT_024_Y_meta 2 with status := .full }

/-- Stains of the Redback, blue. -/
def HNT_025_B : CardDef := { stainsOfTheRedback HNT_025_B_meta 1 with status := .full }

/-- Diced strengthens the current dagger attack and the next one independently. -/
def diced (base : CardDef) (power : Int) : CardDef :=
  let dagger : CardFilter := { CardFilter.weaponAttack with subtypes := [.dagger] }
  WTR.weaponAttackFollowup base dagger dagger (.addPower (.const 1)) power

/-- Diced, red. -/
def HNT_119_R : CardDef := { diced HNT_119_R_meta 3 with status := .full }

/-- Diced, yellow. -/
def HNT_120_Y : CardDef := { diced HNT_120_Y_meta 2 with status := .full }

/-- Diced, blue. -/
def HNT_121_B : CardDef := { diced HNT_121_B_meta 1 with status := .full }

/-- A full public hand reveal can mark its owner and independently strengthen the next dagger. -/
def sameCloth (base : CardDef) (power : Int) : CardDef :=
  let reaction : CardFilter := { types := [.attackReaction] }
  let dagger : CardFilter := { CardFilter.weaponAttack with subtypes := [.dagger] }
  WTR.draftCard base [] (some {
    targets := [{ kind := .opposingHero }]
    body := .seqL [
      .prim (.revealHand (.ownerOfSlot 0)),
      .ifThen (.zoneCountGe (.ownerOfSlot 0) .hand reaction 1)
        (.prim (.markHero (.ownerOfSlot 0))) .nop,
      .grant (.nextAttack dagger) (.addPower (.const power)) .thisTurn ] })

/-- Cut from the Same Cloth, red. -/
def HNT_202_R : CardDef := { sameCloth HNT_202_R_meta 4 with status := .full }

/-- Cut from the Same Cloth, yellow. -/
def HNT_203_Y : CardDef := { sameCloth HNT_203_Y_meta 3 with status := .full }

/-- Cut from the Same Cloth, blue. -/
def HNT_204_B : CardDef := { sameCloth HNT_204_B_meta 2 with status := .full }

/-- Sound the Alarm reveals the defending hero's hand and may seek a defense reaction. -/
def HNT_226_R : CardDef :=
  let counter := Effect.prim (.searchDeckToTop .controller { types := [.defenseReaction] })
  { WTR.draftCard HNT_226_R_meta [.triggered .onAttackHero false none none {
      body := .seqL [.prim (.revealHand .defendingHero),
        .ifThen (.zoneCountGe .defendingHero .hand { types := [.attackReaction] } 1)
          (.may counter .nop) .nop] }]
    with status := .full }

/-- An Art of the Dragon attack resolves its effect only while the source is Draconic. -/
def draconicAttackReward (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .ifThen (.sourceHasSupertype (.talent .draconic)) reward .nop }]

/-- Art of the Dragon: Scale can weaken a hit hero's equipment when the attack is Draconic. -/
def HNT_076_R : CardDef :=
  let reward := Effect.prim (.destroyCards .defendingHero (.weakenEquipment 1))
  { draconicAttackReward HNT_076_R_meta
    (.grant .self_ (.grantTrigger .onHitHero none reward) .thisChainLink) with status := .full }

/-- Art of the Dragon: Claw adds its destruction trigger to the attacking card. -/
def HNT_074_R : CardDef :=
  { draconicAttackReward HNT_074_R_meta
      (.grant .self_ (.grantTrigger .onHitHero none (.prim (.destroyArsenal .defendingHero))) .thisChainLink)
    with status := .full }

/-- Dragon Power, red. -/
def HNT_077_R : CardDef :=
  { draconicAttackReward HNT_077_R_meta (.grant .self_ (.addPower (.const 3)) .thisChainLink)
    with status := .full }

/-- Dragon Power, yellow. -/
def HNT_078_Y : CardDef :=
  { draconicAttackReward HNT_078_Y_meta (.grant .self_ (.addPower (.const 3)) .thisChainLink)
    with status := .full }

/-- Dragon Power, blue. -/
def HNT_079_B : CardDef :=
  { draconicAttackReward HNT_079_B_meta (.grant .self_ (.addPower (.const 3)) .thisChainLink)
    with status := .full }

/-- Pledge Fealty creates the Fealty aura token. -/
def HNT_164_R : CardDef := { WTR.draftCard HNT_164_R_meta [] (some {
    body := .prim (.createToken .controller HNT_167.id 1) }) with status := .full }

/-- Graphene Chelicera gives its attack Go Again when it attacks a marked hero. -/
def HNT_053 : CardDef := { WTR.draftCard HNT_053_meta [
    WTR.weaponAttackAbility 1,
    .triggered .onAttackHero false none (some .attackingMarkedHero) {
      body := .grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink } ]
  with status := .full }

/-- Equip one Chelicera when the attack is declared against a marked hero. -/
def whittleFromBone (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onAttackHero false none (some .attackingMarkedHero) {
    body := .prim (.equipWeaponTokens HNT_053.id) }]

/-- Equip one Chelicera and prepare the controller's next Stealth attack. -/
def orbWeaverSpinneret (card : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard card [] (some { body := .seqL [
    .prim (.equipWeaponTokens HNT_053.id),
    .grant (.nextAttack { keywords := [.stealth] }) (.addPower (.const amount)) .thisTurn ] })

/-- Whittle from Bone, red. -/
def HNT_020_R : CardDef := { whittleFromBone HNT_020_R_meta with status := .full }

/-- Whittle from Bone, yellow. -/
def HNT_021_Y : CardDef := { whittleFromBone HNT_021_Y_meta with status := .full }

/-- Whittle from Bone, blue. -/
def HNT_022_B : CardDef := { whittleFromBone HNT_022_B_meta with status := .full }

/-- Orb-Weaver Spinneret, red. -/
def HNT_026_R : CardDef := { orbWeaverSpinneret HNT_026_R_meta 3 with status := .full }

/-- Orb-Weaver Spinneret, yellow. -/
def HNT_027_Y : CardDef := { orbWeaverSpinneret HNT_027_Y_meta 2 with status := .full }

/-- Orb-Weaver Spinneret, blue. -/
def HNT_028_B : CardDef := { orbWeaverSpinneret HNT_028_B_meta 1 with status := .full }

/-- March of Loyalty rewards creating Fealty this turn. -/
def HNT_153_R : CardDef :=
  { WTR.draftCard HNT_153_R_meta
      [.static_ (some (.createdObjectThisTurn HNT_167.id)) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Grant power and optionally a hero-hit ability to the chosen dagger attack. -/
def sharpenDaggerReaction (base : CardDef) (power : Int) (marks : Bool) : CardDef :=
  let target := ModScope.obj (.slot 0)
  let bonus := Effect.grant target (.addPower (.const power)) .thisChainLink
  let mark := Effect.grant target (.grantTrigger .onHitHero none markDefender) .thisChainLink
  daggerReaction base (if marks then .seqL [bonus, mark] else bonus)

/-- A hit on a marked hero banishes one chosen card from their arsenal. -/
def markFunnelWeb (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none (some .attackingMarkedHero) {
    body := .prim (.banishOneArsenal .defendingHero) }]

/-- Incision, red. -/
def HNT_205_R : CardDef := { sharpenDaggerReaction HNT_205_R_meta 3 false with status := .full }

/-- Incision, yellow. -/
def HNT_206_Y : CardDef := { sharpenDaggerReaction HNT_206_Y_meta 2 false with status := .full }

/-- Incision, blue. -/
def HNT_207_B : CardDef := { sharpenDaggerReaction HNT_207_B_meta 1 false with status := .full }

/-- Scar Tissue, red. -/
def HNT_208_R : CardDef := { sharpenDaggerReaction HNT_208_R_meta 3 true with status := .full }

/-- Scar Tissue, yellow. -/
def HNT_209_Y : CardDef := { sharpenDaggerReaction HNT_209_Y_meta 2 true with status := .full }

/-- Scar Tissue, blue. -/
def HNT_210_B : CardDef := { sharpenDaggerReaction HNT_210_B_meta 1 true with status := .full }

/-- On a marked hero hit, the weapon's controller may gain one more attack with it. -/
def takeAStab (base : CardDef) (power : Int) : CardDef :=
  let attack := ModScope.obj (.slot 0)
  let hit := Effect.may (.grant (.obj .currentAttack) .additionalWeaponAttack .thisTurn) .nop
  daggerReaction base (.seqL [
    .grant attack (.addPower (.const power)) .thisChainLink,
    .grant attack (.grantTrigger .onHitHero (some .attackingMarkedHero) hit) .thisChainLink ])

/-- Take a Stab, red. -/
def HNT_211_R : CardDef := { takeAStab HNT_211_R_meta 3 with status := .full }

/-- Take a Stab, yellow. -/
def HNT_212_Y : CardDef := { takeAStab HNT_212_Y_meta 2 with status := .full }

/-- Take a Stab, blue. -/
def HNT_213_B : CardDef := { takeAStab HNT_213_B_meta 1 with status := .full }

/-- Mark of the Funnel Web, red. -/
def HNT_035_R : CardDef := { markFunnelWeb HNT_035_R_meta with status := .full }

/-- Mark of the Funnel Web, yellow. -/
def HNT_036_Y : CardDef := { markFunnelWeb HNT_036_Y_meta with status := .full }

/-- Mark of the Funnel Web, blue. -/
def HNT_037_B : CardDef := { markFunnelWeb HNT_037_B_meta with status := .full }

/-- Rake Over the Coals increases Draconic attacks of any controller. -/
def HNT_156_R : CardDef :=
  let draconic : CardFilter := { supertypes := [.talent .draconic] }
  { WTR.draftCard HNT_156_R_meta [] (some {
      body := .grant (.liveAttacks draconic false) (.addPower (.const 1)) .thisTurn }) with status := .full }

/-- Imperial Seal of Command prevents defense reaction plays and rewards a Royal hero's next hit. -/
def HNT_228_R : CardDef :=
  let reactions : CardFilter := { types := [.defenseReaction] }
  let clearArsenal := Effect.onAttackHitThisTurn { hitsHero := true, includeFlickedDaggers := true }
    (.prim (.destroyArsenal .defendingHero))
  let body := Effect.seqL [
    .grant (.allMatchingCards reactions) .forbidDefenseReactionCardPlays .thisTurn,
    .ifThen (.controllerHasTalent .royal) clearArsenal .nop ]
  { WTR.draftCard HNT_228_R_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true { body } ]
    with status := .full }

/-- Tremorshield Sabatons gives an arcane shield increased by controlling a Seismic Surge that turn. -/
def HNT_247 : CardDef :=
  let shield (amount : Int) := Effect.prim (.preventNextDamage .controller (.const amount) .thisTurn (some .arcane))
  let body := Effect.ifThen (.controlledTokenThisTurn WTR.WTR_075.id) (shield 2) (shield 1)
  { WTR.draftCard HNT_247_meta [
      .activated .instant false {} [{ cost := .destroySelf }] none false { body } ] with status := .full }

/-- Roiling Fissure can spend Seismic Surges to repeat its destruction of an Aura with cost up to X. -/
def HNT_248_B : CardDef :=
  let base := { HNT_248_B_meta with
    front := { HNT_248_B_meta.front with cost := some { actionPoints := 1, resources := 1 } } }
  let surge : CardFilter := { types := [.token], nameIn := ["Seismic Surge"] }
  let body : Effect := .prim (.destroyCards .controller (.repeatAuraDestruction .xValue surge))
  { WTR.draftCard base [] (some { body }) with status := .full }

/-- Misfire Dampener prevents one or two arcane damage based on actual Boost plays this turn. -/
def HNT_250 : CardDef :=
  let shield (amount : Int) := Effect.prim (.preventNextDamage .controller (.const amount) .thisTurn (some .arcane))
  { WTR.draftCard HNT_250_meta [
      .activated .instant false {} [{ cost := .destroySelf }] none false {
        body := .ifThen (.boostedThisTurn 1) (shield 2) (shield 1) }] with status := .full }

/-- Enchanted Quiver's arcane shield is stronger with a face-up arrow in arsenal. -/
def HNT_252 : CardDef :=
  let shield (amount : Int) := Effect.prim (.preventNextDamage .controller (.const amount) .thisTurn (some .arcane))
  { WTR.draftCard HNT_252_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .ifThen (.faceUpArsenalCardMatches { subtypes := [.arrow] }) (shield 2) (shield 1) } ]
    with status := .full }

/-- Cut Through gains power and Go Again while its controller has a dagger hit on this chain. -/
def cutThrough (base : CardDef) : CardDef :=
  let hit := some (Condition.hitWithWeaponThisChain .dagger)
  WTR.draftCard base [
    .static_ hit .self_ (.addPower (.const 1)),
    .static_ hit .self_ (.grantKeyword .goAgain) ]

/-- Cut Through, red. -/
def HNT_176_R : CardDef := { cutThrough HNT_176_R_meta with status := .full }

/-- Cut Through, yellow. -/
def HNT_177_Y : CardDef := { cutThrough HNT_177_Y_meta with status := .full }

/-- Cut Through, blue. -/
def HNT_178_B : CardDef := { cutThrough HNT_178_B_meta with status := .full }

/-- The declared dagger attack gets the higher bonus if its defender is marked. -/
def toThePoint (base : CardDef) (power : Int) : CardDef :=
  let bonus (amount : Int) := Effect.grant (.obj (.slot 0)) (.addPower (.const amount)) .thisChainLink
  daggerReaction base (.ifThen .activeDefenderMarked (bonus (power + 1)) (bonus power))

/-- To the Point, red. -/
def HNT_199_R : CardDef := { toThePoint HNT_199_R_meta 3 with status := .full }

/-- To the Point, yellow. -/
def HNT_200_Y : CardDef := { toThePoint HNT_200_Y_meta 2 with status := .full }

/-- To the Point, blue. -/
def HNT_201_B : CardDef := { toThePoint HNT_201_B_meta 1 with status := .full }

/-- The hit hero chooses their own card to banish from hand. -/
def markOfTheBlackWidow (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none (some .attackingMarkedHero) {
    body := .banishChosen .defendingHero .hand false .any .nop .nop }]

/-- Mark of the Black Widow, red. -/
def HNT_032_R : CardDef := { markOfTheBlackWidow HNT_032_R_meta with status := .full }

/-- Mark of the Black Widow, yellow. -/
def HNT_033_Y : CardDef := { markOfTheBlackWidow HNT_033_Y_meta with status := .full }

/-- Mark of the Black Widow, blue. -/
def HNT_034_B : CardDef := { markOfTheBlackWidow HNT_034_B_meta with status := .full }

/-- These cards retrieve a dagger and can strengthen the next dagger attack. -/
def retrieveDagger : Effect := .prim (.retrieveWeapon { subtypes := [.dagger] })

/-- Strengthen the next dagger attack, including one from a weapon just retrieved. -/
def nextDaggerPower (power : Int) : Effect :=
  .grant (.nextAttack { CardFilter.weaponAttack with subtypes := [.dagger] }) (.addPower (.const power)) .thisTurn

/-- Starting Point requires a paid card play or activation earlier in the current Reaction Step. -/
def HNT_196 : CardDef :=
  { WTR.draftCard HNT_196_meta [
      .activated .attackReaction false {} [{ cost := .destroySelf }] (some .announcedInCurrentReactionStep) false {
        targets := [{ kind := .attackOnChainOrQueue }]
        body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink }]
    with status := .full }

/-- Obsidian Fire Vein checks the played supertypes of this attack's exact link. -/
def HNT_100 : CardDef :=
  let played := some (Condition.playedSupertypeOnLink (.talent .draconic))
  { WTR.draftCard HNT_100_meta [
      WTR.weaponAttackAbility 1,
      .static_ played .sourceWeaponAttacks (.addPower (.const 1)),
      .static_ played .sourceWeaponAttacks (.grantKeyword .goAgain) ]
    with status := .full }

/-- Savor Bloodshed observes both combat hits and dagger flicks against Marked heroes. -/
def HNT_198_R : CardDef :=
  let watch : DelayedAttackHit := {
    filter := { types := [.weapon], subtypes := [.dagger] }
    hitsHero := true, markedHeroOnly := true, includeFlickedDaggers := true }
  { WTR.draftCard HNT_198_R_meta [] (some { body := .seqL [
      nextDaggerPower 4,
      .onAttackHitThisTurn watch (.prim (.draw .controller (.const 1))) ] })
    with status := .full }

/-- Provoke makes the defending hero reveal a card, then adds an action or discards a non-action. -/
def HNT_117_B : CardDef :=
  { WTR.draftCard HNT_117_B_meta [] (some {
      body := .ifThen .attackingHeroWithWeapon
        (.prim (.revealHandSubset .defendingHero 1 false .defendActionOrDiscard)) .nop }) with status := .full }

/-- Sharpened Senses evaluates each weapon attack's power against its current base. -/
def HNT_118_Y : CardDef :=
  let weapons := ModScope.allAttacks CardFilter.weaponAttack
  { WTR.draftCard HNT_118_Y_meta [
      .static_ none weapons (.addPower (.const 1)),
      .static_ none weapons (.goAgainAboveBaseMultiple 2),
      .triggered .onStartOfEndPhase false none none { body := .prim (.destroy .self_) }]
    with status := .full }

/-- The dagger may be retrieved before setting up the power bonus. -/
def upSticksAndRun (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [retrieveDagger, nextDaggerPower power] })

/-- Up Sticks and Run, red. -/
def HNT_179_R : CardDef := { upSticksAndRun HNT_179_R_meta 4 with status := .full }

/-- Up Sticks and Run, yellow. -/
def HNT_180_Y : CardDef := { upSticksAndRun HNT_180_Y_meta 3 with status := .full }

/-- Up Sticks and Run, blue. -/
def HNT_181_B : CardDef := { upSticksAndRun HNT_181_B_meta 2 with status := .full }

/-- The attack creates a separate trigger to retrieve a dagger. -/
def pickUpThePoint (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none { body := retrieveDagger }]

/-- Pick Up the Point, red. -/
def HNT_182_R : CardDef := { pickUpThePoint HNT_182_R_meta with status := .full }

/-- Pick Up the Point, yellow. -/
def HNT_183_Y : CardDef := { pickUpThePoint HNT_183_Y_meta with status := .full }

/-- Pick Up the Point, blue. -/
def HNT_184_B : CardDef := { pickUpThePoint HNT_184_B_meta with status := .full }

/-- Give each subsequently declared attack against a marked hero Go Again. -/
def knifeThroughButter (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    nextDaggerPower power,
    .onAttackMarkedHeroThisTurn false (.grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink) ] })

/-- Knife Through Butter, red. -/
def HNT_134_R : CardDef := { knifeThroughButter HNT_134_R_meta 4 with status := .full }

/-- Knife Through Butter, yellow. -/
def HNT_135_Y : CardDef := { knifeThroughButter HNT_135_Y_meta 3 with status := .full }

/-- Knife Through Butter, blue. -/
def HNT_136_B : CardDef := { knifeThroughButter HNT_136_B_meta 2 with status := .full }

/-- Strengthen the next dagger and check live marked status for every attack this turn. -/
def pointOfEngagement (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    nextDaggerPower power, .grant (.player .controller) (.addPowerAgainstMarkedHero 1) .thisTurn ] })

/-- Point of Engagement, red. -/
def HNT_137_R : CardDef := { pointOfEngagement HNT_137_R_meta 3 with status := .full }

/-- Point of Engagement, yellow. -/
def HNT_138_Y : CardDef := { pointOfEngagement HNT_138_Y_meta 2 with status := .full }

/-- Point of Engagement, blue. -/
def HNT_139_B : CardDef := { pointOfEngagement HNT_139_B_meta 1 with status := .full }

/-- Mark one opposing hero and strengthen the first attack against any marked hero this turn. -/
def publicBounty (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .opposingHero }]
    body := .seqL [
      .prim (.markHero (.ownerOfSlot 0)),
      .onAttackMarkedHeroThisTurn true (.grant (.obj .currentAttack) (.addPower (.const power)) .thisChainLink) ] })

/-- Public Bounty, red. -/
def HNT_241_R : CardDef := { publicBounty HNT_241_R_meta 3 with status := .full }

/-- Public Bounty, yellow. -/
def HNT_242_Y : CardDef := { publicBounty HNT_242_Y_meta 2 with status := .full }

/-- Public Bounty, blue. -/
def HNT_243_B : CardDef := { publicBounty HNT_243_B_meta 1 with status := .full }

/-- Hunt to the Ends of Rathe marks Arakni and gains power against any marked hero. -/
def HNT_152_R : CardDef :=
  { WTR.draftCard HNT_152_R_meta [
      .triggered .onAttackHero false none (some (.defendingHeroNamed "Arakni")) {
        body := .prim (.markHero .defendingHero) },
      .static_ (some .attackingMarkedHero) .self_ (.addPower (.const 2)) ]
    with status := .full }

/-- Declare a controlled Dagger, optionally deal damage with it, then destroy it. -/
def daggerStrikeTrigger (event : Trigger) (condition : Option Condition) : Ability :=
  .triggered event false none condition {
    targets := [{ kind := .dagger .controller false }]
    body := .seqL [.may (.prim (.flickDagger (.slot 0) .defendingHero false)) .nop,
      .prim (.destroy (.slot 0))] }

/-- Anaphylactic Shock drains the opposing heroes and allies that have damaged its controller. -/
def HNT_016_B : CardDef :=
  { WTR.draftCard HNT_016_B_meta [] (some {
    body := .prim (.lifeLossEffect (.opposingLivingDamageSources 1)) }) with status := .full }

/-- Bite, red. -/
def HNT_017_R : CardDef :=
  { WTR.draftCard HNT_017_R_meta [daggerStrikeTrigger .onAttackHero none] with status := .full }

/-- Bite, yellow. -/
def HNT_018_Y : CardDef :=
  { WTR.draftCard HNT_018_Y_meta [daggerStrikeTrigger .onAttackHero none] with status := .full }

/-- Bite, blue. -/
def HNT_019_B : CardDef :=
  { WTR.draftCard HNT_019_B_meta [daggerStrikeTrigger .onAttackHero none] with status := .full }

/-- Silver Talons, red. -/
def HNT_080_R : CardDef :=
  { WTR.draftCard HNT_080_R_meta [daggerStrikeTrigger .onAttackHero (some (.activeDefenderSupertype (.talent .draconic)))] with status := .full }

/-- Silver Talons, yellow. -/
def HNT_081_Y : CardDef :=
  { WTR.draftCard HNT_081_Y_meta [daggerStrikeTrigger .onAttackHero (some (.activeDefenderSupertype (.talent .draconic)))] with status := .full }

/-- Silver Talons, blue. -/
def HNT_082_B : CardDef :=
  { WTR.draftCard HNT_082_B_meta [daggerStrikeTrigger .onAttackHero (some (.activeDefenderSupertype (.talent .draconic)))] with status := .full }

/-- Poisoned Blade observes hits with owned Daggers for the current combat chain. -/
def poisonedBlade (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered (.onOwnedSubtypeHitHeroOnChain .dagger) false none none
    { body := .prim (.loseLife .defendingHero (.const 1)) }]

/-- Poisoned Blade, red. -/
def HNT_185_R : CardDef := { poisonedBlade HNT_185_R_meta with status := .full }

/-- Poisoned Blade, yellow. -/
def HNT_186_Y : CardDef := { poisonedBlade HNT_186_Y_meta with status := .full }

/-- Poisoned Blade, blue. -/
def HNT_187_B : CardDef := { poisonedBlade HNT_187_B_meta with status := .full }

/-- Throw Yourself at Them, red. -/
def HNT_188_R : CardDef :=
  { WTR.draftCard HNT_188_R_meta [daggerStrikeTrigger .onAttackHero none] with status := .full }

/-- Throw Yourself at Them, yellow. -/
def HNT_189_Y : CardDef :=
  { WTR.draftCard HNT_189_Y_meta [daggerStrikeTrigger .onAttackHero none] with status := .full }

/-- Throw Yourself at Them, blue. -/
def HNT_190_B : CardDef :=
  { WTR.draftCard HNT_190_B_meta [daggerStrikeTrigger .onAttackHero none] with status := .full }


/-- Burning Blade Dance gains Go Again and flicks a Dagger on a hit at two Draconic links. -/
def HNT_064_R : CardDef :=
  let threshold := some (Condition.controlledChainLinksGe (.talent .draconic) 2)
  { WTR.draftCard HNT_064_R_meta [
    .static_ threshold .self_ (.grantKeyword .goAgain), daggerStrikeTrigger .onHitHero threshold
    ] with status := .full }

/-- A stance gives each Dagger attack the specified bonus after the controller's next start phase. -/
def daggerStance (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfTurn false none none { body := .seqL [
    .prim (.destroy .self_),
    .grant (.liveAttacks { subtypes := [.dagger] } true) modifier .thisTurn ] }]

/-- Agility Stance gives Dagger attacks Go Again. -/
def HNT_125_Y : CardDef :=
  { daggerStance HNT_125_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Flurry Stance raises the attack limit of each controlled Dagger for the turn. -/
def HNT_126_R : CardDef :=
  let daggers : CardFilter := { types := [.weapon], subtypes := [.dagger] }
  { WTR.draftCard HNT_126_R_meta [.triggered .onStartOfTurn false none none { body := .seqL [
      .prim (.destroy .self_),
      .grant (.allMatching .controller daggers) .allowSecondWeaponAttack .thisTurn ] }]
    with status := .full }

/-- Power Stance adds one power to Dagger attacks. -/
def HNT_127_B : CardDef :=
  { daggerStance HNT_127_B_meta (.addPower (.const 1)) with status := .full }

/-- Fire and Brimstone improves controlled Daggers and gives the weapons one additional attack. -/
def HNT_105_R : CardDef :=
  let daggers : CardFilter := { subtypes := [.dagger] }
  let weapons := ModScope.allMatching .controller { daggers with types := [.weapon] }
  { draconicLinkDiscount HNT_105_R_meta (some { body := .seqL [
      .grant (.allMatching .controller daggers) (.addPower (.const 1)) .thisTurn,
      .grant weapons .allowSecondWeaponAttack .thisTurn ] }) with status := .full }

/-- Hunt's End requires three Fealty tokens to announce a dagger reaction. -/
def HNT_101_R : CardDef :=
  let card := daggerReaction HNT_101_R_meta (.grant (.obj (.slot 0)) (.addPower (.const 4)) .thisChainLink)
  let fealty : CardFilter := { types := [.token], nameIn := ["Fealty"] }
  { card with
    front := { card.front with playRequirement := some (.controlledPermanentCountGe fealty 3) }
    status := .full }

/-- Perforate grants another attack and reduces every activation cost of the selected Dagger this turn. -/
def HNT_197_Y : CardDef :=
  { WTR.draftCard HNT_197_Y_meta [] (some {
      targets := [{ kind := .anyDagger }]
      body := .seqL [
        .grant (.obj (.slot 0)) .additionalWeaponAttack .thisTurn,
        .grant (.attacksWithWeapon (.slot 0)) (.modifyCost (-1)) .thisTurn,
        .prim (.draw .controller (.const 1)) ] }) with status := .full }

/-- Wrath of Retribution lowers its own play cost and improves controlled Daggers for the chain. -/
def HNT_061_R : CardDef :=
  let weapons : CardFilter := { CardFilter.weaponAttack with subtypes := [.dagger] }
  let daggers : CardFilter := { subtypes := [.dagger] }
  { WTR.draftCard HNT_061_R_meta [
    .static_ none .self_ (.modifyPlayCostPerChainLink (.talent .draconic) (-1)),
    .triggered .onAttack false none none { body := .seqL [
      .grant (.allMatching .controller daggers) (.addPower (.const 1)) .thisCombatChain,
      .grant (.allAttacks weapons) (.modifyCost (-1)) .thisCombatChain ] } ] with status := .full }

/-- Cull lets each hero banish a hand card and can use instant timing after life loss. -/
def HNT_259_R : CardDef :=
  { DTD.afterLifeLossAction HNT_259_R_meta (.prim (.eachHeroBanishesCard false)) with status := .full }

/-- Trot Along gives the next attack of base power three or lower Go Again. -/
def HNT_240_B : CardDef :=
  { WTR.draftCard HNT_240_B_meta [] (some {
    body := .grant (.nextAttack { maxPower := some 3 }) (.grantKeyword .goAgain) .thisTurn })
    with status := .full }

/-- Null Time Zone blocks the named card from hand and consumes steam at upkeep. -/
def HNT_251_B : CardDef :=
  let upkeep := Effect.ifThen (.sourceCounterLt .steam 1) (.prim (.destroy .self_))
    (.prim (.removeCounter .self_ .steam (.const 1)))
  let item := WTR.draftCard HNT_251_B_meta [
    .triggered .onStartOfTurn false none none { body := upkeep },
    .triggered .onEnterArena false none none { body := .prim (.restrictNamedCard none .pitchOrPlayFromHand) }]
  { item with front := { item.front with entryCounters := [(.steam, 2)] }, status := .full }

/-- Retrace the Past names this attack and rewards a preceding Gustwave attack. -/
def HNT_249_B : CardDef :=
  { WTR.draftCard HNT_249_B_meta
      [.triggered .onAttack false none (some (.prevChainLinkNameContains "Gustwave")) { body := .seqL [
        .prim (.modifyCardsByName .nameSource),
        .grant .self_ (.addPower (.const 2)) .thisChainLink,
        .grant .self_ (.grantKeyword .goAgain) .thisChainLink ] }]
    with status := .full }

/-- An upkeep trigger may banish two separate graveyard cards with the printed name. -/
def banishNamedPairAtUpkeep (name : String) (reward : Effect) : Ability :=
  let filter : CardFilter := { nameIn := [name] }
  let second := Effect.banishChosen .controller .graveyard false .any reward .nop filter
  let first := Effect.banishChosen .controller .graveyard false .any second .nop filter
  .triggered .onStartOfTurnInGraveyard false none none {
    body := .ifThen (.zoneCountGe .controller .graveyard filter 2) (.may first .nop) .nop }

/-- Loyalty Beyond the Grave trades two named graveyard cards for a draw. -/
def HNT_150_R : CardDef :=
  { WTR.draftCard HNT_150_R_meta [
    banishNamedPairAtUpkeep "Loyalty Beyond the Grave" (.prim (.draw .controller (.const 1))) ]
    with status := .full }

/-- Devotion Never Dies can be replayed this turn after a hit with a Draconic predecessor. -/
def HNT_072_R : CardDef :=
  { WTR.draftCard HNT_072_R_meta [
    .triggered .onHit false none (some (.precedingAttackHasSupertype (.talent .draconic))) {
      body := .prim (.banishCardToPlay .self_) } ] with status := .full }

/-- Bubble to the Surface reveals through the first red card, banishes it for play, and shuffles. -/
def HNT_154_R : CardDef :=
  { WTR.draftCard HNT_154_R_meta [
    .static_ none .self_ (.modifyPlayCostPerChainLink (.talent .draconic) (-1)) ]
    (some { body := .prim (.banishTopWithPlayPermission { color := some .red } .thisTurn .revealThroughMatch) })
    with status := .full }

/-- Blessing of Vynserakai makes the next attack Draconic and gives it three power. -/
def HNT_163_R : CardDef :=
  { WTR.draftCard HNT_163_R_meta [.triggered .onStartOfTurn false none none {
    body := .seqL [
      .prim (.destroy .self_),
      .grant (.nextAttack .any) (.addSupertype (.talent .draconic)) .thisTurn,
      .grant (.nextAttack .any) (.addPower (.const 3)) .thisTurn ] } ] with status := .full }

/-- Hunted or Hunter punishes the attacking hero for an earlier reaction on this link. -/
def HNT_052_R : CardDef :=
  { WTR.draftCard HNT_052_R_meta [.triggered (.onDefendAttack .attackerUsedReaction) false none none {
    body := .prim (.loseLife .attackingHero (.const 1)) }] with status := .full }

/-- Hunt the Hunter checks for a different red card at the time its attack trigger resolves. -/
def HNT_161_R : CardDef :=
  { WTR.draftCard HNT_161_R_meta [.triggered .onAttackHero false none none {
    body := .ifThen (.playedOtherColorThisTurn .red) markDefender .nop }] with status := .full }

/-- A qualifying defense marks the hero who sourced the attack. -/
def defendToMark (base : CardDef) (criterion : DefendCriterion) : CardDef :=
  WTR.draftCard base [.triggered (.onDefendAttack criterion) false none none {
    body := .prim (.markHero .attackingHero) }]

/-- Smoke Out reacts to a red attack. -/
def HNT_162_R : CardDef := { defendToMark HNT_162_R_meta (.attackColor .red) with status := .full }

/-- Proclaim Vengeance rewards marking an opposing hero named Arakni. -/
def HNT_165_R : CardDef :=
  let target : PlayerRef := .ownerOfSlot 0
  { WTR.draftCard HNT_165_R_meta [] (some {
    targets := [{ kind := .opposingHero }]
    body := .seqL [
      .prim (.markHero target),
      .ifThen (.heroRefNamed target "Arakni") (.prim (.gainResource .controller (.const 1))) .nop ] })
    with status := .full }

/-- Lair of the Spider reacts to an attack with Go Again. -/
def HNT_191_R : CardDef := { defendToMark HNT_191_R_meta (.attackKeyword .goAgain) with status := .full }

/-- Den of the Spider reacts to an attack with power above its base. -/
def HNT_214_R : CardDef := { defendToMark HNT_214_R_meta .attackAboveBasePower with status := .full }

/-- Quickdodge Flexors can join the current defense and are destroyed after defending that turn. -/
def HNT_215 : CardDef :=
  { WTR.draftCard HNT_215_meta [
    .activated .defenseReaction false { resources := 1 } [] none false {
      body := .seqL [.defendWithSourceEquipment .mandatory, .grant .self_ (.setBaseDefense 2) .thisChainLink] },
    .triggered .onEachEndPhase false none (some .sourceDefendedThisTurn) {
      body := .prim (.destroy .self_) } ] with status := .full }

/-- Rotten Remains grows after banishing a 1-power card from each hero's graveyard, and can repeat. -/
def HNT_221_B : CardDef :=
  { WTR.draftCard HNT_221_B_meta [
      .triggered .onAttack false none none {
        body := .prim (.banishedCardEffect (.repeatFromEachGraveyard { minPower := some 1, maxPower := some 1 } 1)) }]
    with status := .full }

/-- Prevent one point from each of the next three damage events this turn. -/
def threeSmallShields : Effect :=
  .prim (.preventNextDamage .controller (.const 3) .thisTurn (maximumPerEvent := some 1))

/-- Shelter from the Storm can be discarded from hand to set up its three shields. -/
def HNT_222_R : CardDef :=
  { WTR.draftCard HNT_222_R_meta [.discardFromHand { body := threeSmallShields }] with status := .full }

/-- Relentless Pursuit returns to the deck if its controller already attacked the target this turn. -/
def HNT_229_B : CardDef :=
  { WTR.draftCard HNT_229_B_meta [] (some {
    targets := [{ kind := .opposingHero }]
    body := .seqL [
      .prim (.markHero (.ownerOfSlot 0)),
      .ifThen (.attackedHeroThisTurn (.ownerOfSlot 0)) (.prim (.moveCard .self_ .deck .bottom true)) .nop ]
  }) with status := .full }

/-- Calming Breeze sets up the same three shields when played. -/
def HNT_230_R : CardDef :=
  { WTR.draftCard HNT_230_R_meta [] (some { body := threeSmallShields }) with status := .full }

/-- Ring of Roses responds to the controller's first actual arcane damage each turn. -/
def HNT_256_Y : CardDef :=
  { WTR.draftCard HNT_256_Y_meta [.triggered .onFirstArcaneDamageThisTurn false none none {
    body := .prim (.gainLife .controller (.const 1)) }] with status := .full }

/-- Outed is unavailable while its player is marked and rewards attacking a marked hero. -/
def HNT_235_R : CardDef :=
  let base := HNT_235_R_meta
  let card := WTR.draftCard base [.static_ (some .attackingMarkedHero) .self_ (.addPower (.const 1))]
  { card with front := { card.front with playRequirement := some .unmarked }, status := .full }

/-- Lay Low weakens a marked hero's next attack and requires an unmarked defender to be played. -/
def HNT_236_Y : CardDef :=
  let reaction := WTR.draftCard HNT_236_Y_meta [] (some {
    body := .ifThen .activeAttackerMarked
      (.grant .nextAttackByActiveAttacker (.addPower (.const (-1))) .thisTurn) .nop })
  { reaction with status := .full, front := { reaction.front with playRequirement := some .unmarked } }

/-- Exposed strengthens the selected attack and marks its defending hero. -/
def HNT_237_B : CardDef :=
  let card := WTR.draftCard HNT_237_B_meta [] (some {
    targets := [{ kind := .anyAttack }]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink,
      markDefender ] })
  { card with front := { card.front with playRequirement := some .unmarked }, status := .full }

/-- Put in Context can defend only attacks with no more than three base power. -/
def HNT_238_B : CardDef :=
  { WTR.draftCard HNT_238_B_meta [.static_ none .self_ (.onlyDefendAttackBasePowerAtMost 3)]
    with status := .full }

/-- Marked is a reminder for the hero status stored in the rules state. -/
def HNT_244 : CardDef := { HNT_244_meta with status := .full }

/-- Nip at the Heels targets the active attack using its base power. -/
def HNT_239_B : CardDef :=
  { WTR.draftCard HNT_239_B_meta [] (some {
    targets := [{ kind := .anyAttack, filter := { maxPower := some 3 } }]
    body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink }) with status := .full }

/-- Declare a living target as the attack trigger enters the stack, then check for Draconic on resolution. -/
def HNT_075_R : CardDef :=
  let damage := Effect.prim (.dealDamageToLiving .physical (.slot 0) (.const 2))
  { WTR.draftCard HNT_075_R_meta [.triggered .onAttack false none none {
    targets := [{ kind := .livingCard }]
    body := .ifThen (.sourceHasSupertype (.talent .draconic)) damage .nop }] with status := .full }

/-- Under the Trap-Door pays with itself to banish a declared Trap for repeat use this turn. -/
def HNT_013_B : CardDef :=
  { WTR.draftCard HNT_013_B_meta [
    .activated .instant false {} [{ cost := .discardSelf }] none false {
      targets := [{ kind := .cardInZone .controller .graveyard, filter := { subtypes := [.trap] } }]
      body := .prim (.banishCardToPlay (.slot 0) .thisTurn true) } ] with status := .full }

/-- Two Sides to the Blade chooses between a dagger strike and marking from a Stealth attack action. -/
def HNT_051_R : CardDef :=
  let stealth := { CardFilter.attackAction with keywords := [.stealth] }
  let attack := ModScope.obj (.slot 0)
  let bonus := Effect.grant attack (.addPower (.const 3)) .thisChainLink
  let mark := Effect.grant attack (.grantTrigger .onHitHero none markDefender) .thisChainLink
  { WTR.draftCard HNT_051_R_meta [] (some { modes := [
      { targets := [{ kind := .weaponAttack, filter := { subtypes := [.dagger] } }], body := bonus },
      { targets := [{ kind := .anyAttack, filter := stealth }], body := .seqL [bonus, mark] }] })
    with status := .full }

/-- This Arakni gives the first Stealth attack of each turn Go Again, regardless of controller. -/
def HNT_261 : CardDef :=
  { WTR.draftCard HNT_261_meta [.static_ none .self_ (.firstAttackWithKeywordGoAgain .stealth false)]
    with status := .full }

/-- Cindra earns Fealty on a marked hit and can equip up to two Draconic Daggers from the graveyard. -/
def cindra (card : CardDef) : CardDef :=
  let dagger : CardFilter := { types := [.weapon], subtypes := [.dagger], supertypes := [.talent .draconic] }
  WTR.draftCard card [
    .triggered .onControlledHitMarkedHero false none none {
      body := .prim (.createToken .controller HNT_167.id 1) },
    .activated .instant true { resources := 3 } [] none false {
      activationDiscountPerChainLink := some (.talent .draconic, 1)
      body := .prim (.retrieveWeapon dagger (.graveyardUpTo 2) true) } ]

/-- Cindra, Dracai of Retribution. -/
def HNT_054 : CardDef := { cindra HNT_054_meta with status := .full }

/-- Cindra, the young hero. -/
def HNT_055 : CardDef := { cindra HNT_055_meta with status := .full }

/-- Fang rewards each hit against a marked hero and discounts Dagger attacks with three Fealty. -/
def fang (card : CardDef) : CardDef :=
  let dagger : CardFilter := { subtypes := [.dagger] }
  let fealty : CardFilter := { types := [.token], nameIn := ["Fealty"] }
  WTR.draftCard card [
    .triggered .onControlledHitMarkedHero false none none {
      body := .prim (.createToken .controller HNT_167.id 1) },
    .static_ (some (.controlledPermanentCountGe fealty 3)) (.allAttacks dagger) (.modifyCost (-1)) ]

/-- Fang, Dracai of Blades. -/
def HNT_098 : CardDef := { fang HNT_098_meta with status := .full }

/-- Fang. -/
def HNT_099 : CardDef := { fang HNT_099_meta with status := .full }

/-- Blood Splattered Vest can reward Dagger hits until its third stain breaks it. -/
def HNT_168 : CardDef :=
  let stain := CounterKind.named "stain"
  let reward := Effect.seqL [
    .prim (.gainResource .controller (.const 1)), .prim (.addCounter .self_ stain (.const 1)) ]
  let body := Effect.ifThen .sourceInArena (.seqL [
    .may reward .nop,
    .ifThen (.not_ (.sourceCounterLt stain 3)) (.prim (.destroy .self_)) .nop ]) .nop
  { WTR.draftCard HNT_168_meta [
      .triggered (.onControlledWeaponHitMatching { subtypes := [.dagger] }) false none none { body } ]
    with status := .full }

/-- Dragonscaler Flight Path grants a Draconic attack Go Again and another use of its weapon or ally. -/
def HNT_143 : CardDef :=
  { WTR.draftCard HNT_143_meta [
    .activated .instant false { resources := 3 } [{ cost := .destroySelf }] none false {
      targets := [{ kind := .attackOnChainOrQueue, filter := { supertypes := [.talent .draconic] } }]
      activationDiscountPerChainLink := some (.talent .draconic, 1)
      body := .seqL [
        .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink,
        .grant (.obj (.slot 0)) .additionalWeaponAttack .thisTurn ] } ] with status := .full }

/-- Vow of Vengeance marks a living Arakni hero after sacrificing the equipment. -/
def HNT_144 : CardDef :=
  { WTR.draftCard HNT_144_meta [
      .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
        targets := [{ kind := .heroWithName "Arakni" }]
        body := .prim (.markHero (.ownerOfSlot 0)) } ] with status := .full }

/-- Heart of Vengeance discounts the next paid attack against a hero named Arakni. -/
def HNT_145 : CardDef :=
  { WTR.draftCard HNT_145_meta [
      .activated .instant false {} [{ cost := .destroySelf }] none false {
        body := .grant (.player .controller) (.discountNextAttackTargetingHeroName "Arakni" 1) .thisTurn } ]
    with status := .full }

/-- A Vengeance reaction improves the chosen attack against a hero named Arakni. -/
def vengeanceReaction (card : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard card [
    .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
      targets := [{ kind := .attackTargetingHeroName "Arakni" }]
      body := .grant (.obj (.slot 0)) modifier .thisChainLink } ]

/-- Hand of Vengeance increases the attack's power. -/
def HNT_146 : CardDef := { vengeanceReaction HNT_146_meta (.addPower (.const 1)) with status := .full }

/-- Path of Vengeance grants Go Again for the active chain link. -/
def HNT_147 : CardDef := { vengeanceReaction HNT_147_meta (.grantKeyword .goAgain) with status := .full }

/-- Schism of Chaos shuffles each hero's deck before loading any empty arsenals. -/
def HNT_000_B : CardDef :=
  { WTR.draftCard HNT_000_B_meta [
      .triggered .onPitch false none none {
        body := .prim (.arsenalEffect (.loadForEachHero .shuffledDeckTop)) } ] with status := .full }

/-- Coat of Allegiance gains a resource and restricts card plays for the rest of the turn. -/
def HNT_148 : CardDef :=
  { WTR.draftCard HNT_148_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
        body := .seqL [
          .prim (.gainResource .controller (.const 1)),
          .grant (.player .controller) (.onlyPlayWithSupertype (.talent .draconic)) .thisTurn ] } ]
    with status := .full }

/-- Oath of Loyalty must be the first action and allows only Draconic card plays after triggering. -/
def HNT_149_R : CardDef :=
  let front := { HNT_149_R_meta.front with playRequirement := some .firstActionOfTurn }
  let base := { HNT_149_R_meta with front }
  { WTR.draftCard base [.triggered .onPlay false none none {
      body := .grant (.player .controller) (.onlyPlayWithSupertype (.talent .draconic)) .thisTurn }]
    with status := .full }

/-- Kabuto of Imperial Authority prohibits opponents from starting weapon attacks once it defends. -/
def HNT_115 : CardDef :=
  { WTR.draftCard HNT_115_meta [.triggered .onDefend false none none {
    body := .grant (.player .controller) .forbidOpponentWeaponAttacks .thisTurn }] with status := .full }

/-- Kunai of Retribution pays for its attack with destruction at combat close. -/
def HNT_056 : CardDef := { WTR.draftCard HNT_056_meta [
  .activated .action true { resources := 1 } [{ cost := .destroySelfOnCombatClose }]
    none true { body := .prim .weaponAttack }] with status := .full }

/-- Draw a card for each hit that fulfills the named marked-hero Contract. -/
def markedHeroContract (base : CardDef) (hero : String) : CardDef :=
  WTR.draftCard base [.triggered (.onCompleteHitContract (.markedHeroNamed hero)) false none none {
      body := .prim (.draw .controller (.const 1)) }]

/-- Defang the Dragon rewards each hit against a marked Fang. -/
def HNT_030_R : CardDef := { markedHeroContract HNT_030_R_meta "Fang" with status := .full }

/-- Extinguish the Flames rewards each hit against a marked Cindra. -/
def HNT_031_R : CardDef := { markedHeroContract HNT_031_R_meta "Cindra" with status := .full }

/-- Chain Reaction turns a non-attack action face up and grants that card instant timing. -/
def HNT_253_Y : CardDef :=
  let filter : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let body : Effect := .prim (.chooseArsenalToTurnFaceUp .controller true
    (filter := some filter) (permitInstant := true))
  { WTR.draftCard HNT_253_Y_meta
    [.triggered (.onDefendAttack (.attackKeyword .goAgain)) false none none { body }] with status := .full }

/-- Douse in Runeblood rewards the number of Runechants actually created by its attack trigger. -/
def HNT_254_R : CardDef :=
  let body : Effect := .prim (.createTokenAmount .controller ARC.runechantToken.id
    (.nonAttackCardsPlayedThisTurn .controller) (some 3))
  { WTR.draftCard HNT_254_R_meta [.triggered .onAttack false none none { body }] with status := .full }

/-- Take Up the Mantle strengthens stealth and can copy a banished attack against a marked hero. -/
def HNT_014_Y : CardDef :=
  let stealth := { CardFilter.attackAction with keywords := [.stealth] }
  let boost (power : Int) := Effect.grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink
  let assumeFace := Effect.prim (.transform (.copyAttackFace (.slot 0)))
  let banish := Effect.banishChosen .controller .graveyard true .any assumeFace .nop (eligible := stealth)
  { WTR.draftCard HNT_014_Y_meta [] (some {
      targets := [{ kind := .attackOnChainOrQueue, filter := stealth }]
      body := .ifThen (.targetAttackAttacksMarkedHero (.slot 0)) (.seqL [boost 3, banish]) (boost 2) }) with
    status := .full }

/-- Spur Locked reveals simultaneous secret choices and rewards the unique highest choice. -/
def HNT_255_B : CardDef :=
  { WTR.draftCard HNT_255_B_meta [] (some {
      body := .prim (.heroGroup (.secretNumberDeckSearch 6)) }) with status := .full }

/-- The six Agent of Chaos identities in their printed numerical order. -/
def agentsOfChaos : EffectList :=
  .ofList ([HNT_003_meta, HNT_004_meta, HNT_005_meta, HNT_006_meta, HNT_007_meta, HNT_008_meta].map
    (fun card => .prim (.transform (.becomeDemiHero card.id))))

/-- Revert to the original hero at the start of its own end phase. -/
def returnToTheBrood : Ability :=
  .triggered .onStartOfEndPhase false none none { body := .prim (.transform .returnToBaseHero) }

/-- The base Arakni forms strengthen stealth attacks against marked heroes and become an Agent. -/
def arakniBroodHero (card : CardDef) : CardDef :=
  let stealth := ModScope.allAttacks { keywords := [.stealth] }
  let goAgain := Effect.grant .self_ (.grantKeyword .goAgain) .thisChainLink
  { WTR.draftCard card [
      .static_ (some .attackingMarkedHero) stealth (.addPower (.const 1)),
      .static_ (some .attackingMarkedHero) stealth (.grantTrigger .onHit none goAgain),
      .triggered .onStartOfEndPhase false none none {
        body := .ifThen .opponentMarked (.randomOne agentsOfChaos) .nop } ] with status := .full }

/-- Arakni, Marionette uses the shared Brood hero abilities. -/
def HNT_001 : CardDef := { arakniBroodHero HNT_001_meta with status := .full }

/-- The young Arakni, Web of Deceit has the same abilities. -/
def HNT_002 : CardDef := { arakniBroodHero HNT_002_meta with status := .full }

/-- The Agents' printed discard payment accepts any card with the Assassin class. -/
def agentDiscardCost : ExtraCostSpec :=
  { cost := .discardChoice { supertypes := [.class_ .assassin] } 1 }

/-- Each attack-reaction Agent strengthens its selected attack and can apply a printed bonus. -/
def agentReaction (filter : CardFilter) (bonus : Effect := .nop) : Ability :=
  .activated .attackReaction true {} [agentDiscardCost] none false {
    targets := [{ kind := .attackOnChainOrQueue, filter }]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const 3)) .thisChainLink,
      .ifThen (.targetAttackHasKeyword (.slot 0) .stealth) bonus .nop ] }

/-- The Agents' class-restricted reaction abilities target Assassin attacks. -/
def agentAssassinAttack : CardFilter := { supertypes := [.class_ .assassin] }

/-- Black Widow lets a stealth attack banish a card from its victim's hand. -/
def HNT_003 : CardDef :=
  let banish := Effect.banishChosen .defendingHero .hand false .any .nop .nop
  let bonus := Effect.grant (.obj (.slot 0)) (.grantTrigger .onHitHero none banish) .thisChainLink
  { WTR.draftCard HNT_003_meta [agentReaction agentAssassinAttack bonus, returnToTheBrood] with status := .full }

/-- Funnel Web lets a stealth attack banish a card from the defender's arsenal. -/
def HNT_004 : CardDef :=
  let bonus := Effect.grant (.obj (.slot 0))
    (.grantTrigger .onHitHero none (.prim (.banishOneArsenal .defendingHero))) .thisChainLink
  { WTR.draftCard HNT_004_meta [agentReaction agentAssassinAttack bonus, returnToTheBrood] with status := .full }

/-- Orb-Weaver discounts Chelicera activations and can equip a new Chelicera. -/
def HNT_005 : CardDef :=
  let chelicera := ModScope.allAttacks { nameIn := [HNT_053.front.name] }
  let ready := Effect.seqL [
    .prim (.equipWeaponTokens HNT_053.id),
    .grant (.nextAttack { keywords := [.stealth] }) (.addPower (.const 3)) .thisTurn ]
  { WTR.draftCard HNT_005_meta [
      .static_ none chelicera (.modifyCost (-1)),
      .activated .instant true {} [agentDiscardCost] none false { body := ready },
      returnToTheBrood ] with status := .full }

/-- Redback gives the strengthened attack Go Again while resolving against a stealth target. -/
def HNT_006 : CardDef :=
  let goAgain := Effect.grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink
  { WTR.draftCard HNT_006_meta [agentReaction agentAssassinAttack goAgain, returnToTheBrood] with status := .full }

/-- Tarantula punishes a hero who is hit by a dagger it owns and strengthens dagger attacks. -/
def HNT_007 : CardDef :=
  let sting := Ability.triggered (.onOwnedSubtypeHitHero .dagger) false none none {
    body := .prim (.loseLife .defendingHero (.const 1)) }
  { WTR.draftCard HNT_007_meta [sting, agentReaction { subtypes := [.dagger] }, returnToTheBrood] with status := .full }

/-- Trap-Door optionally searches for a face-down card that it may play if it is a Trap. -/
def HNT_008 : CardDef :=
  let trap := Effect.prim (.banishedCardEffect (.banishDeckCardFaceDownForPlay { subtypes := [.trap] }))
  { WTR.draftCard HNT_008_meta [
      .triggered .onBecomeDemiHero false none none { body := .may trap .nop },
      returnToTheBrood ] with status := .full }

/-- Mask of Deceit chooses a form if a marked hero is attacking and chooses randomly otherwise. -/
def HNT_011 : CardDef :=
  { WTR.draftCard HNT_011_meta [
      .triggered .onDefend false none none {
        body := .ifThen .markedHeroAttacking (.chooseOne agentsOfChaos) (.randomOne agentsOfChaos) } ] with
    status := .full }

/-- Arakni's face-up mentor rewards the first Contract attack and asks for Silver at end phase. -/
def ARK_007 : CardDef :=
  let silver : CardFilter := { types := [.token], nameIn := ["Silver"] }
  let noSilver := Effect.seqL [
    .prim (.moveCard .self_ .deck .bottom true),
    .prim (.draw .controller (.const 1)) ]
  { WTR.draftCard ARK_007_meta [
    .activated .attackReaction true {} [] (some .sourceInFaceDownArsenal) false {
      body := .prim .revealSelfInArsenal },
    .static_ none .self_ (.firstAttackWithKeywordGoAgain .contract true (some (.talent .royal, 1))),
    .triggered .onStartOfEndPhase false none none {
      body := .destroyPermanentChoice .controller silver false .nop noSilver } ] with status := .full }

/-- Choose distinct Dagger effects according to the player's Draconic links. -/
def HNT_102_R : CardDef :=
  let attack : TargetSpec := { kind := .attackOnChainOrQueue, filter := { subtypes := [.dagger] } }
  let weapon : TargetSpec := { kind := .anyDagger }
  let power (slot : Nat) := Effect.grant (.obj (.slot slot)) (.addPower (.const 2)) .thisChainLink
  let extra (slot : Nat) := Effect.grant (.obj (.slot slot)) .additionalWeaponAttack .thisTurn
  let mark (slot : Nat) := Effect.onAttackHitThisTurn {
    hitsHero := true, controllerOnly := false, weapon := .targetSlot slot, includeFlickedDaggers := true } markDefender
  let mode (label : String) (targets : List TargetSpec) (body : Effect) : ModeSpec :=
    let count := targets.length
    { label := some label, targets, body
      chainLinkCount := some (.talent .draconic, count, if count == 3 then none else some count) }
  { WTR.draftCard HNT_102_R_meta [] (some { modes := [
      mode "Choose no modes" [] .nop,
      mode "Give a dagger attack +2" [attack] (power 0),
      mode "Allow another attack with a dagger" [weapon] (extra 0),
      mode "Mark on a dagger's next hit" [weapon] (mark 0),
      mode "Give +2 and allow another attack" [attack, weapon] (.seqL [power 0, extra 1]),
      mode "Give +2 and mark on the next hit" [attack, weapon] (.seqL [power 0, mark 1]),
      mode "Allow another attack and mark on the next hit" [weapon, weapon] (.seqL [extra 0, mark 1]),
      mode "Choose all three modes" [attack, weapon, weapon] (.seqL [power 0, extra 1, mark 2])] })
    with status := .full }

/-- Themis strengthens the next Angel and can conceal exactly X banished cards for a soul cost. -/
def HNT_257_Y : CardDef := { WTR.draftCard HNT_257_Y_meta [
    .activated .instant false {} [{ cost := .discardSelf }, { cost := .banishVariableFromSoul }] none false {
      concealBanishedTargetsForSoulX := true } ] (some {
    body := .grant (.nextAttack { subtypes := [.angel] }) (.addPower (.const 4)) .thisTurn })
  with status := .full }

/-- Bellona strengthens Raydn and can return a chosen weapon's next small hit as unpreventable damage. -/
def HNT_258_Y : CardDef := { WTR.draftCard HNT_258_Y_meta [
    .activated .instant false {} [{ cost := .discardSelf }, { cost := .banishVariableFromSoul }] none false {
      targets := [{ kind := .anyWeapon }]
      body := .onHeroDamageThisTurn (.reflectFromWeapon (.slot 0) .xValue) .nop } ] (some {
    targets := [{ kind := .equipmentItemOrWeapon, filter := { types := [.weapon], nameIn := ["Raydn, Duskbane"] } }]
    body := .grant (.obj (.slot 0)) (.addPower (.const 2)) .thisTurn })
  with status := .full }

/-- Card definitions with behavior available in the simulation database. -/
def overrides : List CardDef := [HNT_258_Y, HNT_257_Y, HNT_102_R, ARK_007,
  HNT_001, HNT_002, HNT_003, HNT_004, HNT_005, HNT_006, HNT_007, HNT_008, HNT_011,
  HNT_014_Y, HNT_255_B,
  HNT_057_R,
  HNT_030_R, HNT_031_R,
  HNT_056,
  HNT_000_B, HNT_054, HNT_055, HNT_143, HNT_144, HNT_145, HNT_146, HNT_147, HNT_148,
  HNT_098, HNT_099, HNT_115, HNT_168,
  HNT_261,
  HNT_051_R,
  HNT_013_B, HNT_015_R,
  HNT_075_R,
  HNT_235_R, HNT_236_Y, HNT_238_B, HNT_239_B, HNT_244,
  HNT_222_R, HNT_229_B, HNT_230_R, HNT_256_Y,
  HNT_052_R, HNT_161_R, HNT_162_R, HNT_165_R, HNT_191_R, HNT_214_R,
  HNT_163_R,
  HNT_072_R, HNT_154_R,
  HNT_150_R,
  HNT_249_B,
  HNT_251_B,
  HNT_240_B,
  HNT_259_R,
  HNT_016_B, HNT_017_R, HNT_018_Y, HNT_019_B, HNT_061_R, HNT_064_R, HNT_080_R, HNT_081_Y, HNT_082_B,
  HNT_125_Y, HNT_127_B, HNT_185_R, HNT_186_Y, HNT_187_B, HNT_188_R, HNT_189_Y, HNT_190_B,
  HNT_032_R, HNT_033_Y, HNT_034_B, HNT_179_R, HNT_180_Y, HNT_181_B, HNT_182_R, HNT_183_Y, HNT_184_B, HNT_134_R, HNT_135_Y, HNT_136_B, HNT_137_R, HNT_138_Y, HNT_139_B, HNT_241_R, HNT_242_Y, HNT_243_B, HNT_152_R,
  HNT_199_R, HNT_200_Y, HNT_201_B,
  HNT_176_R, HNT_177_Y, HNT_178_B,
  HNT_250,
  HNT_156_R,
  HNT_205_R, HNT_206_Y, HNT_207_B, HNT_208_R, HNT_209_Y, HNT_210_B,
  HNT_035_R, HNT_036_Y, HNT_037_B,
  HNT_153_R,

  HNT_053, HNT_020_R, HNT_021_Y, HNT_022_B, HNT_026_R, HNT_027_Y, HNT_028_B,
  HNT_074_R, HNT_076_R, HNT_077_R, HNT_078_Y, HNT_079_B, HNT_164_R,
  HNT_202_R, HNT_203_Y, HNT_204_B, HNT_226_R,
  HNT_119_R, HNT_120_Y, HNT_121_B,
  HNT_023_R, HNT_024_Y, HNT_025_B,
  HNT_071_R,
  HNT_158_R, HNT_159_R, HNT_160_R, HNT_246_Y,
  HNT_192, HNT_193, HNT_194, HNT_195,
  HNT_215, HNT_216, HNT_217, HNT_218, HNT_219, HNT_220, HNT_221_B,
  HNT_223_Y,
  HNT_167, HNT_059_R, HNT_060_R, HNT_103_R, HNT_104_R,
  HNT_067_R, HNT_069_R, HNT_107_R, HNT_112_R,
  HNT_116_R,
  HNT_083_R, HNT_084_Y, HNT_085_B,
  HNT_086_R, HNT_087_Y, HNT_088_B,
  HNT_089_R, HNT_090_Y, HNT_091_B,
  HNT_062_R, HNT_063_R, HNT_151_R,
  HNT_106_R, HNT_113_R, HNT_108_R,
  HNT_109_R, HNT_110_R, HNT_111_R,
  HNT_114_R, HNT_155_R,
    HNT_044_R, HNT_045_Y, HNT_046_B, HNT_232_R, HNT_233_Y, HNT_234_B,
  HNT_122_R, HNT_123_Y, HNT_124_B, HNT_131_R, HNT_132_Y, HNT_133_B, HNT_140_R, HNT_141_Y, HNT_142_B,
  HNT_009, HNT_010, HNT_012_R, HNT_038_R, HNT_039_Y, HNT_040_B,
  HNT_041_R, HNT_042_Y, HNT_043_B, HNT_047_R, HNT_048_Y, HNT_049_B,
  HNT_092_R, HNT_093_Y, HNT_094_B, HNT_095_R, HNT_096_Y, HNT_097_B,
  HNT_128_R, HNT_129_Y, HNT_130_B, HNT_166_R, HNT_169, HNT_170, HNT_171, HNT_172,
  HNT_173, HNT_174_R, HNT_175_B, HNT_224_R, HNT_225_R,
  HNT_105_R, HNT_126_R, HNT_197_Y, HNT_211_R, HNT_212_Y, HNT_213_B, HNT_237_B,
  HNT_058_R, HNT_073_B, HNT_100, HNT_101_R, HNT_117_B, HNT_118_Y, HNT_149_R, HNT_196, HNT_198_R, HNT_228_R, HNT_247, HNT_248_B,
  HNT_252, HNT_253_Y, HNT_254_R]

/-- Logical cards first printed in The Hunted and its launch decks. -/
def hntCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.HNT

end
