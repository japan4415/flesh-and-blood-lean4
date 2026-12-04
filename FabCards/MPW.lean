module

public import FabCards.MPW.Meta
public import FabCards.WTR

@[expose] public section

namespace FabCards.MPW

open Fab FabCards.MPW.Meta

/-- Zenith Blade's first attack has Go Again while the blade has been sharpened this turn. -/
def MPW_005 : CardDef :=
  let sharpenedFirst := Condition.and_ (.sourceWeaponAttackCount 1) .attackSourceSharpened
  { WTR.draftCard MPW_005_meta [
      WTR.weaponAttackAbility 1,
      .static_ (some sharpenedFirst) .sourceWeaponAttacks (.grantKeyword .goAgain) ]
    with status := .full }

/-- Dealer's Grip can boost an attack with an established wager. -/
def MPW_019 : CardDef :=
  { WTR.draftCard MPW_019_meta [.activated .attackReaction false { resources := 2 }
    [{ cost := .destroySelf }] none false {
      targets := [{ kind := .wageringAttack }]
      body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink }] with status := .full }

/-- Into the Muck removes a non-equipment defender after its controller has wagered. -/
def MPW_023_R : CardDef :=
  let reaction := WTR.draftCard MPW_023_R_meta [] (some {
    body := .prim (.chooseDefendingCardMove .banishActive CardFilter.nonEquipment) })
  { reaction with status := .full, front := { reaction.front with playRequirement := some .wageredOnActiveLink } }

/-- Match weapon attacks made with a sword. -/
def swordAttack : CardFilter := { CardFilter.weaponAttack with subtypes := [.sword] }

/-- Shove Off returns a non-equipment defender from any controlled sword attack on the open chain. -/
def MPW_052_B : CardDef :=
  { WTR.draftCard MPW_052_B_meta [] (some {
      body := .prim (.chooseDefendingCardMove (.returnToHand true (some .sword)) .nonEquipment) })
    with status := .full }

/-- Steel to the Dome strengthens the next sword attack and threatens a Warrior hero's hand. -/
def MPW_070_R : CardDef :=
  let scope := ModScope.nextAttack swordAttack
  let discard := Effect.prim (.discardChoice .defendingHero .any (.const 1))
  let hit := ContinuousMod.grantTrigger .onHitHero (some (.activeDefenderSupertype (.class_ .warrior))) discard
  { WTR.draftCard MPW_070_R_meta [] (some { body := .seqL [
      .grant scope (.addPower (.const 4)) .thisTurn, .grant scope hit .thisTurn ] }) with status := .full }

/-- Improve the printed defense only while this card defends a weapon attack. -/
def steelOnSteel (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .defendingWeaponAttack) .self_ (.addDefense (.const 1))]

/-- Steel on Steel, red. -/
def MPW_096_R : CardDef := { steelOnSteel MPW_096_R_meta with status := .full }

/-- Steel on Steel, yellow. -/
def MPW_097_Y : CardDef := { steelOnSteel MPW_097_Y_meta with status := .full }

/-- Steel on Steel, blue. -/
def MPW_098_B : CardDef := { steelOnSteel MPW_098_B_meta with status := .full }

/-- Heavy Swing trades itself for a bonus to the controller's first sword attack that turn. -/
def MPW_133_R : CardDef :=
  { WTR.draftCard MPW_133_R_meta [.triggered .onStartOfTurn false none none {
      body := .seqL [.prim (.destroy .self_), .grant (.nextAttack swordAttack) (.addPower (.const 3)) .thisTurn] }]
    with status := .full }

/-- Blade Dance gives Go Again to the weapon attack that consumed it. -/
def MPW_134 : CardDef :=
  { WTR.draftCard MPW_134_meta [.triggered .onActivateWeaponAttack false none none {
      body := .seqL [.prim (.destroy .self_), .grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink] }]
    with status := .full }

/-- Flurry permits two attacks this turn with the weapon that consumed it. -/
def MPW_135 : CardDef :=
  { WTR.draftCard MPW_135_meta [.triggered .onActivateWeaponAttack false none none {
      body := .seqL [.prim (.destroy .self_),
        .grant (.obj .currentAttack) .allowSecondWeaponAttack .thisTurn] }]
    with status := .full }

/-- Shuck creates Flurry. -/
def MPW_129_B : CardDef :=
  { WTR.draftCard MPW_129_B_meta [] (some { body := .prim (.createToken .controller MPW_135.id 1) })
    with status := .full }

/-- Longsword Leggings trades itself for the controller's choice of weapon aura. -/
def MPW_016 : CardDef :=
  let choices := EffectList.ofList ([MPW_134.id, MPW_135.id].map fun token =>
    .prim (.createToken .controller token 1))
  { WTR.draftCard MPW_016_meta [.activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
      none false { body := .chooseOne choices }] with status := .full }

/-- Sharpen a controlled sword, then evaluate its live power counter total. -/
def sharpenSword (base : CardDef) (minimum : Nat) (reward : Effect) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .weapon .controller, filter := { subtypes := [.sword] } }]
    body := .seqL [.prim (.sharpen (.slot 0)), .ifThen (.targetWeaponCounterGe .plusOnePower minimum) reward .nop]
  })

/-- Edict of Steel creates Flurry after reaching its pitch-dependent counter threshold. -/
def edictOfSteel (base : CardDef) (minimum : Nat) : CardDef :=
  sharpenSword base minimum (.prim (.createToken .controller MPW_135.id 1))

/-- Edict of Steel, red. -/
def MPW_103_R : CardDef := { edictOfSteel MPW_103_R_meta 1 with status := .full }

/-- Edict of Steel, yellow. -/
def MPW_104_Y : CardDef := { edictOfSteel MPW_104_Y_meta 2 with status := .full }

/-- Edict of Steel, blue. -/
def MPW_105_B : CardDef := { edictOfSteel MPW_105_B_meta 3 with status := .full }

/-- Jive creates Blade Dance. -/
def MPW_115_B : CardDef :=
  { WTR.draftCard MPW_115_B_meta [] (some { body := .prim (.createToken .controller MPW_134.id 1) })
    with status := .full }

/-- Sharp Incline discounts the next attack with the same sword if its counter threshold is met. -/
def sharpIncline (base : CardDef) (minimum : Nat) : CardDef :=
  sharpenSword base minimum (.grant .nextTargetedWeaponAttack (.modifyCost (-1)) .thisTurn)

/-- Sharp Incline, red. -/
def MPW_119_R : CardDef := { sharpIncline MPW_119_R_meta 1 with status := .full }

/-- Sharp Incline, yellow. -/
def MPW_120_Y : CardDef := { sharpIncline MPW_120_Y_meta 2 with status := .full }

/-- Sharp Incline, blue. -/
def MPW_121_B : CardDef := { sharpIncline MPW_121_B_meta 3 with status := .full }

/-- Sharp 'n Shine creates Blade Dance after reaching its pitch-dependent counter threshold. -/
def sharpAndShine (base : CardDef) (minimum : Nat) : CardDef :=
  sharpenSword base minimum (.prim (.createToken .controller MPW_134.id 1))

/-- Sharp 'n Shine, red. -/
def MPW_123_R : CardDef := { sharpAndShine MPW_123_R_meta 1 with status := .full }

/-- Sharp 'n Shine, yellow. -/
def MPW_124_Y : CardDef := { sharpAndShine MPW_124_Y_meta 2 with status := .full }

/-- Sharp 'n Shine, blue. -/
def MPW_125_B : CardDef := { sharpAndShine MPW_125_B_meta 3 with status := .full }

/-- Overbear grants Dominate to the next weapon attack. -/
def MPW_151_R : CardDef :=
  { WTR.draftCard MPW_151_R_meta [] (some {
      body := .grant (.nextAttack .weaponAttack) (.grantKeyword .dominate) .thisTurn }) with status := .full }

/-- Edge Laden Plate can be sacrificed for a resource after sharpening a sword. -/
def MPW_014 : CardDef :=
  { WTR.draftCard MPW_014_meta [.activated .instant false {} [{ cost := .destroySelf }]
      (some .controllerSharpenedSword) false { body := .prim (.gainResource .controller (.const 1)) }]
    with status := .full }

/-- Overwhelming Swing locks its resource cost at play and counts the target's defenders at resolution. -/
def MPW_024_Y : CardDef :=
  { WTR.draftCard MPW_024_Y_meta [
    .static_ none .self_ (.modifyPlayCostPerActiveDefender 1) ] (some {
      targets := [{ kind := .weaponAttack, filter := .weaponAttack }]
      body := .grant (.obj (.slot 0)) (.addPower (.defendingCardsOnTargetAttack 2 1)) .thisChainLink })
    with status := .full }

/-- Point of Escalation counts attacks this turn with the targeted sword. -/
def MPW_025_Y : CardDef :=
  { WTR.draftCard MPW_025_Y_meta [] (some {
    targets := [{ kind := .weaponAttack, filter := swordAttack }]
    body := .grant (.obj (.slot 0)) (.addPower (.attacksWithTargetWeapon 2)) .thisChainLink })
    with status := .full }

/-- Sharpening Sparks strengthens a sword attack and sharpens the same sword if it hits. -/
def MPW_026_R : CardDef :=
  let scope := ModScope.obj (.slot 0)
  let hit := ContinuousMod.grantTrigger .onHit none (.prim (.sharpen .currentAttack))
  { WTR.draftCard MPW_026_R_meta [] (some {
      targets := [{ kind := .weaponAttack, filter := swordAttack }]
      body := .seqL [
        .grant scope (.addPower (.const 2)) .thisChainLink,
        .grant scope hit .thisChainLink ] }) with status := .full }

/-- Strengthen the weapon attack and grant its hit trigger if that weapon was sharpened. -/
def deadlyDisplay (base : CardDef) (power : Nat) : CardDef :=
  let scope := ModScope.obj (.slot 0)
  let hit := ContinuousMod.grantTrigger .onHitHero none (.prim (.createToken .controller MPW_135.id 1))
  WTR.draftCard base [] (some {
    targets := [{ kind := .weaponAttack }]
    body := .seqL [
      .grant scope (.addPower (.const power)) .thisChainLink,
      .ifThen .attackSourceSharpened (.grant scope hit .thisChainLink) .nop ] })

/-- Deadly Display, red. -/
def MPW_080_R : CardDef := { deadlyDisplay MPW_080_R_meta 3 with status := .full }

/-- Deadly Display, yellow. -/
def MPW_081_Y : CardDef := { deadlyDisplay MPW_081_Y_meta 2 with status := .full }

/-- Deadly Display, blue. -/
def MPW_082_B : CardDef := { deadlyDisplay MPW_082_B_meta 1 with status := .full }

/-- Improve the next sword attack and establish a mandatory wager when it attacks. -/
def wagerNextSword (base : CardDef) (bonus : Nat) (prize : WagerPrize) : CardDef :=
  let scope := ModScope.nextAttack swordAttack
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.addPower (.const bonus)) .thisTurn,
    .grant scope (.grantTrigger .onAttack none (.prim (.wager .currentAttack prize))) .thisTurn ] })

/-- Improve and wager with the specific sword attack declared for the reaction. -/
def wagerSwordReaction (base : CardDef) (bonus : Nat) (prize : WagerPrize) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .weaponAttack, filter := swordAttack }]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink,
      .prim (.wager (.slot 0) prize) ] })

/-- Prepare a sword wager that accepts Gold in place of its resource cost. -/
def wagerNextSwordForGold (base : CardDef) (bonus : Nat) (prize : WagerPrize) : CardDef :=
  let card := wagerNextSword base bonus prize
  { card with front := { card.front with playEffect := card.front.playEffect.map (fun effect =>
      { effect with permanentsInsteadOfResources := [(.gold, 1)] }) } }

/-- Bluff Catcher accepts Gold as payment and wagers an intellect bonus on the next sword attack. -/
def MPW_029_Y : CardDef :=
  { wagerNextSwordForGold MPW_029_Y_meta 3 .nextEndPhaseIntellect with status := .full }

/-- Rake Back can use Gold as payment and wagers a chance to equip from the graveyard. -/
def MPW_033_B : CardDef :=
  { wagerNextSwordForGold MPW_033_B_meta 2 .equipFromGraveyard with status := .full }

/-- Donkey forces the wager winner to destroy a card in their own arsenal. -/
def MPW_042_B : CardDef := { wagerSwordReaction MPW_042_B_meta 1 .destroyOwnArsenal with status := .full }

/-- Downswing makes the wager winner lose one life. -/
def MPW_043_R : CardDef :=
  { wagerSwordReaction MPW_043_R_meta 1 (.loseLife 1) with status := .full }

/-- Drawing Dead makes the wager winner discard one card of their choice. -/
def MPW_044_Y : CardDef := { wagerSwordReaction MPW_044_Y_meta 1 .discard with status := .full }

/-- Big Slick, red. -/
def MPW_060_R : CardDef :=
  { wagerNextSword MPW_060_R_meta 5 .draw with status := .full }

/-- Big Slick, yellow. -/
def MPW_061_Y : CardDef :=
  { wagerNextSword MPW_061_Y_meta 4 .draw with status := .full }

/-- Big Slick, blue. -/
def MPW_062_B : CardDef :=
  { wagerNextSword MPW_062_B_meta 3 .draw with status := .full }

/-- Big Blinder, red. -/
def MPW_076_R : CardDef :=
  { wagerSwordReaction MPW_076_R_meta 4 (.tokens [MPW_135.id]) with status := .full }

/-- Big Blinder, yellow. -/
def MPW_077_Y : CardDef :=
  { wagerSwordReaction MPW_077_Y_meta 3 (.tokens [MPW_135.id]) with status := .full }

/-- Big Blinder, blue. -/
def MPW_078_B : CardDef :=
  { wagerSwordReaction MPW_078_B_meta 2 (.tokens [MPW_135.id]) with status := .full }

/-- Small Blinder, red. -/
def MPW_090_R : CardDef :=
  { wagerSwordReaction MPW_090_R_meta 4 (.tokens [MPW_134.id]) with status := .full }

/-- Small Blinder, yellow. -/
def MPW_091_Y : CardDef :=
  { wagerSwordReaction MPW_091_Y_meta 3 (.tokens [MPW_134.id]) with status := .full }

/-- Small Blinder, blue. -/
def MPW_092_B : CardDef :=
  { wagerSwordReaction MPW_092_B_meta 2 (.tokens [MPW_134.id]) with status := .full }

/-- Gutshot, red. -/
def MPW_109_R : CardDef :=
  { wagerNextSword MPW_109_R_meta 3 (.tokens [MPW_134.id]) with status := .full }

/-- Gutshot, yellow. -/
def MPW_110_Y : CardDef :=
  { wagerNextSword MPW_110_Y_meta 2 (.tokens [MPW_134.id]) with status := .full }

/-- Gutshot, blue. -/
def MPW_111_B : CardDef :=
  { wagerNextSword MPW_111_B_meta 1 (.tokens [MPW_134.id]) with status := .full }

/-- Showdown, red. -/
def MPW_126_R : CardDef :=
  { wagerNextSword MPW_126_R_meta 3 (.tokens [MPW_135.id]) with status := .full }

/-- Showdown, yellow. -/
def MPW_127_Y : CardDef :=
  { wagerNextSword MPW_127_Y_meta 2 (.tokens [MPW_135.id]) with status := .full }

/-- Showdown, blue. -/
def MPW_128_B : CardDef :=
  { wagerNextSword MPW_128_B_meta 1 (.tokens [MPW_135.id]) with status := .full }

/-- Hala taps to sharpen a controlled sword, then grants Go Again. -/
def sharpenAsHala (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .action false { resources := 3, actionPoints := 1 }
    [{ cost := .tapSource }] none true {
      targets := [{ kind := .weapon .controller, filter := { subtypes := [.sword] } }]
      body := .prim (.sharpen (.slot 0)) }]

/-- Hala, Bladesaint of the Vow. -/
def MPW_003 : CardDef := { sharpenAsHala MPW_003_meta with status := .full }

/-- Hala, young. -/
def MPW_004 : CardDef := { sharpenAsHala MPW_004_meta with status := .full }

/-- Play the reaction on a weapon attack or spend it from hand to create the printed aura. -/
def bladeAuraReaction (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.discardFromHand { body := .prim (.createToken .controller token 1) }] (some {
    targets := [WTR.targetWeaponAttack]
    body := .grant (.obj (.slot 0)) (.addPower (.const 3)) .thisChainLink })

/-- Gleam of the Blade. -/
def MPW_045_R : CardDef :=
  { bladeAuraReaction MPW_045_R_meta MPW_135.id with status := .full }

/-- Shimmer of the Blade. -/
def MPW_051_R : CardDef :=
  { bladeAuraReaction MPW_051_R_meta MPW_134.id with status := .full }

/-- Drawn to the Blade rewards the next hit by the sharpened sword after it reaches two counters. -/
def MPW_030_Y : CardDef :=
  { sharpenSword MPW_030_Y_meta 2
    (.onAttackHitThisTurn { weapon := .playTarget, controllerOnly := false } (.prim (.draw .controller (.const 1)))) with status := .full }

/-- Honed for Honor optionally recovers a reaction after the sharpened sword reaches three counters. -/
def MPW_031_B : CardDef :=
  { sharpenSword MPW_031_B_meta 3
    (.prim (.putGraveyardCardOnDeck .controller { types := [.attackReaction] })) with status := .full }

/-- A weapon attack can spend a counter from its weapon after hitting a hero. -/
def weaponHitCounterReaction (base : CardDef) (reward : WeaponCounterReward) : CardDef :=
  let spend := Effect.prim (.removeWeaponCounter .triggerAttackSource .plusOnePower
    (optional := true) (onPayment := some (.defendingHero, reward)))
  WTR.draftCard base [] (some {
    targets := [WTR.targetWeaponAttack]
    body := .grant (.obj (.slot 0)) (.grantTrigger .onHitHero none spend) .thisChainLink })

/-- Carve Up can spend a weapon counter to destroy a card in the hit hero's arsenal. -/
def MPW_079_Y : CardDef :=
  { weaponHitCounterReaction MPW_079_Y_meta .destroyArsenalCard with status := .full }

/-- Dice Up can spend a weapon counter to destroy an aura controlled by the hit hero. -/
def MPW_083_B : CardDef :=
  { weaponHitCounterReaction MPW_083_B_meta .destroyAura with status := .full }

/-- Slice Up can spend a weapon counter to make the hit hero discard a card. -/
def MPW_089_R : CardDef :=
  { weaponHitCounterReaction MPW_089_R_meta .discardCard with status := .full }

/-- Draw and put one hand card on top of the deck before strengthening the next sword attack. -/
def MPW_032_R : CardDef :=
  { WTR.draftCard MPW_032_R_meta [] (some { body := .seqL [
    .prim (.draw .controller (.const 1)),
    .prim (.putHandOnDeck .controller .top),
    .grant (.nextAttack swordAttack) (.addPower (.const 3)) .thisTurn ] }) with status := .full }

/-- Hot Top can recover a reaction to the top of its owner's deck when blocking a weapon. -/
def MPW_017 : CardDef :=
  { WTR.draftCard MPW_017_meta [.triggered .onDefend false none (some .defendingWeaponAttack) {
    body := .prim (.putGraveyardCardOnDeck .controller { types := [.attackReaction] }) }]
    with status := .full }

/-- Give the current sword attack Go Again and leave a bonus for the next sword attack. -/
def runThrough (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .weaponAttack, filter := swordAttack }]
    body := .seqL [
      .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink,
      .grant (.nextAttack swordAttack) (.addPower (.const power)) .thisTurn ] })

/-- Run Through, red. -/
def MPW_048_R : CardDef := { runThrough MPW_048_R_meta 3 with status := .full }

/-- Run Through, blue. -/
def MPW_050_B : CardDef := { runThrough MPW_050_B_meta 1 with status := .full }

/-- Crimson Waltz strengthens the next sword attack and lets its controller exchange a hand card. -/
def MPW_064_Y : CardDef :=
  let scope := ModScope.nextAttack swordAttack
  let exchange := Effect.seqL [.prim (.draw .controller (.const 1)), .prim (.putHandOnDeck .controller .top)]
  { WTR.draftCard MPW_064_Y_meta [] (some { body := .seqL [
    .grant scope (.addPower (.const 4)) .thisTurn,
    .grant scope (.grantTrigger .onAttack none exchange) .thisTurn ] }) with status := .full }

/-- Rest Before Battle requires an earlier weapon attack and expires at the next start of turn. -/
def MPW_067_Y : CardDef :=
  let planned := WTR.draftCard MPW_067_Y_meta [.triggered .onStartOfTurn false none none {
    body := .seqL [.prim (.destroy .self_), .prim (.draw .controller (.const 1))] }]
  { planned with front := { planned.front with playRequirement := some .attackedWithWeaponThisTurn }, status := .full }

/-- Clip Flexor offers to defend with an attack reaction card from hand. -/
def MPW_138 : CardDef :=
  { WTR.defendWithHeldCardEquipment MPW_138_meta .hand { types := [.attackReaction] } with status := .full }

/-- Vigilant Dodgers trades itself for one point of prevention after either player attacked with a weapon. -/
def MPW_139 : CardDef :=
  { WTR.draftCard MPW_139_meta [.activated .instant false {} [{ cost := .destroySelf }]
    (some .anyWeaponAttackedThisTurn) false { body := .prim (.preventNextDamage .controller (.const 1) .thisTurn) }]
    with status := .full }

/-- Silverdrop Downpour discounts its resource payment if the weapon sourcing its target was sharpened. -/
def silverdropDownpour (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .attackSourceSharpened) .self_ (.modifyCost (-1))]
    (some { targets := [{ kind := .weaponAttack }]
            body := .grant (.obj (.slot 0)) (.addPower (.const 4)) .thisChainLink })

/-- Silverdrop Downpour, red. -/
def MPW_086_R : CardDef := { silverdropDownpour MPW_086_R_meta with status := .full }

/-- Silverdrop Downpour, yellow. -/
def MPW_087_Y : CardDef := { silverdropDownpour MPW_087_Y_meta with status := .full }

/-- Silverdrop Downpour, blue. -/
def MPW_088_B : CardDef := { silverdropDownpour MPW_088_B_meta with status := .full }

/-- Strengthen the next sword attack, with an additional increase while a Warrior card defends. -/
def engageSteel (base : CardDef) (power : Nat) : CardDef :=
  let sword : ModScope := .nextAttack { CardFilter.weaponAttack with subtypes := [.sword] }
  let condition := Condition.defendedByMatching { supertypes := [.class_ .warrior] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant sword (.addPower (.const power)) .thisTurn,
    .grant sword (.conditionalPower condition 1) .thisTurn ] })

/-- Engage Steel, red. -/
def MPW_106_R : CardDef := { engageSteel MPW_106_R_meta 3 with status := .full }

/-- Engage Steel, yellow. -/
def MPW_107_Y : CardDef := { engageSteel MPW_107_Y_meta 2 with status := .full }

/-- Engage Steel, blue. -/
def MPW_108_B : CardDef := { engageSteel MPW_108_B_meta 1 with status := .full }

/-- Visit the Dawnsmith sacrifices itself at start of turn and sharpens each controlled sword. -/
def MPW_071_B : CardDef := { WTR.draftCard MPW_071_B_meta [.triggered .onStartOfTurn false none none {
    body := .seqL [
      .prim (.destroy .self_),
      .prim (.sharpenControlled { types := [.weapon], subtypes := [.sword] }) ] }]
  with status := .full }

/-- Olde Leather responds to attacks aimed at its controller's hero. -/
def oldeLeather (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some (.attacksReceivedThisTurn 2)) .self_ (.addDefense (.const 2))]

/-- Olde Leather Helm. -/
def MPW_140 : CardDef := { oldeLeather MPW_140_meta with status := .full }

/-- Olde Leather Plate. -/
def MPW_141 : CardDef := { oldeLeather MPW_141_meta with status := .full }

/-- Olde Leather Gloves. -/
def MPW_142 : CardDef := { oldeLeather MPW_142_meta with status := .full }

/-- Olde Leather Boots. -/
def MPW_143 : CardDef := { oldeLeather MPW_143_meta with status := .full }

/-- Take the Lead awards Blade Dance after its prevention works. -/
def MPW_073_R : CardDef :=
  { WTR.preventionRewardCard MPW_073_R_meta 2 MPW_134.id with status := .full }

/-- Toe the Line awards Flurry after its prevention works. -/
def MPW_074_R : CardDef :=
  { WTR.preventionRewardCard MPW_074_R_meta 2 MPW_135.id with status := .full }

/-- Golden Company can pay its resource cost by destroying one controlled Gold. -/
def goldenCompany (base : CardDef) : CardDef :=
  WTR.draftCard base [] (some { permanentsInsteadOfResources := [(.gold, 1)], body := .nop })

/-- Golden Company, red. -/
def MPW_053_R : CardDef := { goldenCompany MPW_053_R_meta with status := .full }

/-- Golden Company, yellow. -/
def MPW_054_Y : CardDef := { goldenCompany MPW_054_Y_meta with status := .full }

/-- Golden Company, blue. -/
def MPW_055_B : CardDef := { goldenCompany MPW_055_B_meta with status := .full }

/-- Increase the power of the next controlled attack that wagers this turn. -/
def checkRaise (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .grant (.player .controller) (.nextWagerPower amount) .thisTurn })

/-- Check-Raise, red. -/
def MPW_099_R : CardDef := { checkRaise MPW_099_R_meta 4 with status := .full }

/-- Check-Raise, yellow. -/
def MPW_100_Y : CardDef := { checkRaise MPW_100_Y_meta 3 with status := .full }

/-- Check-Raise, blue. -/
def MPW_101_B : CardDef := { checkRaise MPW_101_B_meta 2 with status := .full }

/-- Modify the defense of attack or defense reactions defending the associated attack. -/
def penalizeReactionDefense : ContinuousMod :=
  .modifyMatchingDefendersDefense { anyTypes := [.attackReaction, .defenseReaction] } (-1)

/-- Durendal weakens reactions during its attacks while it has a power counter. -/
def MPW_008 : CardDef :=
  { WTR.draftCard MPW_008_meta [
    WTR.weaponAttackAbility 1,
    .static_ (some (.not_ (.sourceCounterLt .plusOnePower 1))) .sourceWeaponAttacks penalizeReactionDefense ]
    with status := .full }

/-- Duelist Gauntlets give the declared Sword attack the reaction-defense penalty. -/
def MPW_015 : CardDef :=
  { WTR.draftCard MPW_015_meta [
    .activated .attackReaction false { resources := 1 } [{ cost := .destroySelf }] none false {
      targets := [{ kind := .weaponAttack, filter := { subtypes := [.sword] } }]
      body := .grant (.obj (.slot 0)) penalizeReactionDefense .thisChainLink } ] with status := .full }

/-- Strengthen a weapon attack and penalize defending reactions when its weapon was sharpened. -/
def displayOfArtistry (base : CardDef) (power : Int) : CardDef :=
  let target := ModScope.obj (.slot 0)
  WTR.draftCard base [] (some {
    targets := [WTR.targetWeaponAttack]
    body := .seqL [
      .grant target (.addPower (.const power)) .thisChainLink,
      .ifThen .attackSourceSharpened (.grant target penalizeReactionDefense .thisChainLink) .nop ] })

/-- Display of Artistry, red. -/
def MPW_039_R : CardDef := { displayOfArtistry MPW_039_R_meta 3 with status := .full }

/-- Display of Artistry, yellow. -/
def MPW_040_Y : CardDef := { displayOfArtistry MPW_040_Y_meta 2 with status := .full }

/-- Display of Artistry, blue. -/
def MPW_041_B : CardDef := { displayOfArtistry MPW_041_B_meta 1 with status := .full }

/-- Thwart removes the power counters from the card making the attack it defends. -/
def MPW_145_Y : CardDef :=
  { WTR.draftCard MPW_145_Y_meta [.triggered .onDefend false none none {
    body := .prim (.removeAllCounters .triggerAttackSource (some .plusOnePower)) }] with status := .full }

/-- Below the Belt strengthens the next sword attack and threatens a Warrior's arsenal. -/
def MPW_059_R : CardDef :=
  let sword := ModScope.nextAttack swordAttack
  let warrior := Condition.activeDefenderSupertype (.class_ .warrior)
  let destroy := Effect.prim (.destroyOneArsenal .defendingHero)
  { WTR.draftCard MPW_059_R_meta [] (some { body := .seqL [
      .grant sword (.addPower (.const 4)) .thisTurn,
      .grant sword (.grantTrigger .onHitHero (some warrior) destroy) .thisTurn ] }) with status := .full }

/-- Strengthen the next sword attack and sharpen the next sword an additional time. -/
def swordmastersPath (base : CardDef) (bonus : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack swordAttack) (.addPower (.const bonus)) .thisTurn,
    .grant (.player .controller) (.extraNextSharpen .sword) .thisTurn ] })

/-- Swordmaster's Path, red. -/
def MPW_130_R : CardDef := { swordmastersPath MPW_130_R_meta 3 with status := .full }

/-- Swordmaster's Path, yellow. -/
def MPW_131_Y : CardDef := { swordmastersPath MPW_131_Y_meta 2 with status := .full }

/-- Swordmaster's Path, blue. -/
def MPW_132_B : CardDef := { swordmastersPath MPW_132_B_meta 1 with status := .full }

/-- Cutting Couriers trades itself for Go Again when the controller's sword attack hits. -/
def DDD_006 : CardDef :=
  let sword : CardFilter := { subtypes := [.sword] }
  let goAgain := Effect.grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
  let reward := Effect.ifThen .sourceInArena (.may (.destroyThen .self_ goAgain) .nop) .nop
  { WTR.draftCard DDD_006_meta [.triggered (.onControlledWeaponHitMatching sword) false none none {
      body := reward }] with status := .full }

/-- Blade Rush gives the first Sword attack Go Again and adds one power to the second. -/
def MPW_063_Y : CardDef :=
  { WTR.draftCard MPW_063_Y_meta [] (some { body := .seqL [
      .grant (.attackSubtypeOrdinal 1 [.sword]) (.grantKeyword .goAgain) .thisTurn,
      .grant (.attackSubtypeOrdinal 2 [.sword]) (.addPower (.const 1)) .thisTurn ] })
    with status := .full }

/-- Lessons Learned shuffles up to three differently named attack reactions from the graveyard into the deck. -/
def MPW_036_B : CardDef :=
  { WTR.draftCard MPW_036_B_meta [] (some {
      body := .prim (.shuffleZoneIntoDeck .controller .graveyard { types := [.attackReaction] } (some 3) false true) })
    with status := .full }

/-- Paragon Plate taps and removes a power counter from the controller's attacking Sword. -/
def MPW_009 : CardDef :=
  let sword : CardFilter := { types := [.weapon], subtypes := [.sword] }
  { WTR.draftCard MPW_009_meta [
      .activated .attackReaction false {}
        [{ cost := .tapSource }, { cost := .removeCountersFrom sword .plusOnePower 1 (attacking := true) }]
        none false { body := .prim (.gainResource .controller (.const 1)) }] with status := .full }

/-- Blunt Retort can take a power counter off the weapon whose attack it defended. -/
def MPW_013 : CardDef :=
  { WTR.draftCard MPW_013_meta [.triggered .onDefend false none (some .defendingWeaponAttack) {
      body := .prim (.removeWeaponCounter .triggerAttackSource .plusOnePower (optional := true)) }]
    with status := .full }

/-- Reward removing a power counter from the targeted attacking weapon. -/
def weaponCounterReaction (base : CardDef) (token : CardDef) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .activeAttackingCard, filter := { types := [.weapon] } }]
    body := .prim (.removeWeaponCounter (.slot 0) .plusOnePower (some token.id)) })

/-- Olé creates Flurry and draws if the weapon loses its counter. -/
def MPW_046_B : CardDef := { weaponCounterReaction MPW_046_B_meta MPW_135 with status := .full }

/-- Quicksilver Dance creates Blade Dance and draws if the weapon loses its counter. -/
def MPW_047_B : CardDef := { weaponCounterReaction MPW_047_B_meta MPW_134 with status := .full }

/-- Peaceful Sanctuary prevents aura token creation until the controller's next action phase. -/
def MPW_144_R : CardDef :=
  { WTR.draftCard MPW_144_R_meta [
      .static_ none .self_ (.cantCreateTokenSubtype .aura),
      .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Squire's Bracers strengthen the next attack by the exact sword that just hit. -/
def DDD_005 : CardDef :=
  let boost := Effect.grant (.nextAttackWithWeapon .triggerAttackSource) (.addPower (.const 2)) .thisTurn
  { WTR.draftCard DDD_005_meta [
      .triggered (.onControlledWeaponAttackHitMatching swordAttack) false none none {
        body := .may (.destroyThen .self_ boost) .nop } ]
    with status := .full }

/-- Prepare a stronger sword attack with an on-hit effect against Warrior equipment at zero defense. -/
def MPW_068_R : CardDef :=
  let sword := ModScope.nextAttack swordAttack
  let warrior := Condition.activeDefenderSupertype (.class_ .warrior)
  let filter : CardFilter := { types := [.equipment], exactDefense := some 0 }
  let destroy := Effect.destroyPermanentChoice .controller filter false .nop .nop (some .defendingHero)
  { WTR.draftCard MPW_068_R_meta [] (some { body := .seqL [
      .grant sword (.addPower (.const 4)) .thisTurn,
      .grant sword (.grantTrigger .onHitHero (some warrior) destroy) .thisTurn ] })
    with status := .full }

/-- Terms of Combat strengthens the next weapon attack and rewards each defense reaction on it. -/
def MPW_034_R : CardDef :=
  let weapon := ModScope.nextAttack .weaponAttack
  let reward := Effect.prim (.draw .controller (.const 1))
  { WTR.draftCard MPW_034_R_meta [] (some { body := .seqL [
    .grant weapon (.addPower (.const 4)) .thisTurn,
    .grant weapon (.grantTrigger .onDefenseReactionOnAttackLink none reward) .thisTurn ] })
    with status := .full }

/-- Stand Tall gains defense for reactions played or activated by the attacking hero. -/
def MPW_037_Y : CardDef :=
  { WTR.draftCard MPW_037_Y_meta [
    .triggered .onAttackerReactionWhileDefending false none none {
      body := .grant .self_ (.addDefense (.const 2)) .thisChainLink } ] with status := .full }

/-- Back for Seconds gives an extra point when its target is its controller's second attack. -/
def DDD_011_Y : CardDef :=
  let weapon := { CardFilter.weaponAttack with subtypes := [.sword], requiresOnCombatChain := true }
  let boost (amount : Int) := Effect.grant (.obj (.slot 0)) (.addPower (.const amount)) .thisChainLink
  { WTR.draftCard DDD_011_Y_meta [] (some {
    targets := [{ kind := .attackOnChainOrQueue, filter := weapon }]
    body := .ifThen (.targetAttackOrdinal (.slot 0) 2) (boost 3) (boost 2) }) with status := .full }

/-- Backside of the Blade grants an additional activation to the weapon behind a Go Again attack. -/
def MPW_038_B : CardDef :=
  let weapon := { CardFilter.weaponAttack with requiresOnCombatChain := true }
  let target := ModScope.obj (.slot 0)
  { WTR.draftCard MPW_038_B_meta [] (some {
    targets := [{ kind := .attackOnChainOrQueue, filter := weapon }]
    body := .seqL [
      .grant target (.addPower (.const 1)) .thisChainLink,
      .ifThen (.targetAttackHasGoAgain (.slot 0)) (.grant target .additionalWeaponAttack .thisTurn) .nop ] })
    with status := .full }

/-- A Moment's Peace bars the sword it defended from attacking the defender again this turn. -/
def MPW_075_B : CardDef :=
  { WTR.draftCard MPW_075_B_meta [
      .triggered (.onDefendAttack (.attackWeaponSubtype .sword)) false none none {
        body := .grant .triggerAttackSource .forbidAttackingEffectController .thisTurn } ] none with
    status := .full }

/-- Off Beat destroys up to one token of each name, sharpening a chosen sword for each. -/
def MPW_066_B : CardDef :=
  let names : CardFilter := { types := [.token], nameIn := ["Blade Dance", "Flurry"] }
  { WTR.draftCard MPW_066_B_meta [] (some {
      targets := [{ kind := .weapon .controller, filter := { subtypes := [.sword] } }]
      body := .prim (.choosePermanentsToDestroy names (.const 2)
        (onePerName := true) (sharpenPerDestroyed := some (.slot 0))) }) with status := .full }

/-- All In stakes its controller's game on the next sword attack this turn. -/
def MPW_027_R : CardDef :=
  let risk := Effect.prim (.destroyCards .controller (.permanentsForAttack { goldObject := true } 2 (some .controller)))
  { WTR.draftCard MPW_027_R_meta [] (some {
      body := .onWeaponAttackThisTurn risk { subtypes := [.sword] } (once := true) }) with status := .full }

/-- The native Golden Grail attack can use Gold as payment and gets power once it wagers. -/
def MPW_007 : CardDef :=
  { WTR.draftCard MPW_007_meta [
      .activated .action true { actionPoints := 1, resources := 2 } [] none false {
        permanentsInsteadOfResources := [(.gold, 1)],
        weaponAttackPowerIfWagered := 1,
        body := .prim .weaponAttack } ] with status := .full }

/-- Heart of Bladehold lets its hero waive base resources for the turn's second sword attack. -/
def MPW_018 : CardDef :=
  { WTR.draftCard MPW_018_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
        body := .grant (.player .controller) (.waiveWeaponAttackBaseResources 2 .sword) .thisTurn } ] with
    status := .full }

/-- And Again creates a weapon attack independently of the sword's activated ability. -/
def MPW_028_B : CardDef :=
  { WTR.draftCard MPW_028_B_meta [] (some {
      targets := [{ kind := .weapon .controller, filter := { subtypes := [.sword] } }]
      body := .prim (.arenaAttack .sword) }) with status := .full }

/-- Implemented Mastery Pack Warrior card rules. -/
def overrides : List CardDef := [MPW_028_B, MPW_018, MPW_007, MPW_027_R, MPW_066_B, MPW_075_B, DDD_011_Y, MPW_034_R, MPW_037_Y, MPW_038_B, DDD_005, MPW_005, MPW_068_R,
  MPW_013, MPW_046_B, MPW_047_B, MPW_144_R,
  MPW_009, MPW_063_Y,
  MPW_036_B,
  DDD_006,
  MPW_059_R,
  MPW_145_Y,
  MPW_008, MPW_015, MPW_039_R, MPW_040_Y, MPW_041_B,
  MPW_053_R, MPW_054_Y, MPW_055_B, MPW_073_R, MPW_074_R,
  MPW_140, MPW_141, MPW_142, MPW_143,
  MPW_071_B,
  MPW_106_R, MPW_107_Y, MPW_108_B,
  MPW_086_R, MPW_087_Y, MPW_088_B,
  MPW_067_Y, MPW_138, MPW_139,
    MPW_017, MPW_019, MPW_023_R, MPW_024_Y, MPW_025_Y, MPW_030_Y, MPW_031_B, MPW_032_R, MPW_048_R, MPW_050_B, MPW_064_Y,
    MPW_045_R, MPW_051_R, MPW_052_B, MPW_003, MPW_004, MPW_014, MPW_016, MPW_026_R, MPW_070_R, MPW_079_Y, MPW_080_R, MPW_081_Y, MPW_082_B, MPW_083_B, MPW_089_R,
  MPW_096_R, MPW_097_Y, MPW_098_B, MPW_099_R, MPW_100_Y, MPW_101_B,
  MPW_103_R, MPW_104_Y, MPW_105_B, MPW_115_B, MPW_119_R, MPW_120_Y, MPW_121_B,
  MPW_123_R, MPW_124_Y, MPW_125_B, MPW_129_B, MPW_130_R, MPW_131_Y, MPW_132_B, MPW_133_R, MPW_134, MPW_135, MPW_151_R,
  MPW_029_Y, MPW_033_B, MPW_042_B, MPW_043_R, MPW_044_Y, MPW_060_R, MPW_061_Y, MPW_062_B, MPW_076_R,
  MPW_077_Y, MPW_078_B, MPW_090_R, MPW_091_Y, MPW_092_B, MPW_109_R,
  MPW_110_Y, MPW_111_B, MPW_126_R, MPW_127_Y, MPW_128_B]

/-- Logical cards first printed in the Warrior pack and its launch deck. -/
def mpwCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MPW

end
