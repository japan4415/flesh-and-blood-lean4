module

public import Fab.Card.CardDef

/-!
# Static well-formedness of the Effect IR

Decidable static checks verifying target-slot bounds, lexical variable bindings, `X` cost
availability, modal non-emptiness, die-roll bounds, and target count ranges across `Effect`,
`EffectDef`, `Ability`, `CardFace`, and `CardDef` (design.md §7.1).
-/

@[expose] public section

namespace Fab

/-- Check whether a `PlayerRef` stays within `numSlots` declared target slots. -/
def PlayerRef.wfBool (numSlots : Nat) : PlayerRef → Bool
  | .ownerOfSlot i => decide (i < numSlots)
  | _ => true

/-- Check whether an `ObjRef` stays within `numSlots` target slots and bound variables `env`. -/
def ObjRef.wfBool (numSlots : Nat) (env : List VarId) : ObjRef → Bool
  | .slot i => decide (i < numSlots)
  | .declared _ => false
  | .var v => env.contains v
  | _ => true

/-- Check whether a `NumExpr` references only bound variables in `env`, and uses `xValue` only
when `hasX` is true. -/
def NumExpr.wfBool (numSlots : Nat) (env : List VarId) (hasX : Bool) : NumExpr → Bool
  | .const _ | .startingHeroCount | .heroesWithLifeLossThisTurn | .arcaneDamageToOpposingHeroes
  | .defendingCardsOnChain _ _ | .allPitchCardsTimes _ | .drawsSince _ | .opposingHeroCount | .controlledGold => true
  | .defendingCardsOnTargetAttack _ _ | .attacksWithTargetWeapon _ => decide (0 < numSlots)
  | .xValue | .xValuePlus _ | .xValueTimes _ => hasX
  | .sourceCounterCount _ | .sourceArcaneDamage | .banishedForPlayCount _ _ | .chargedForPlayCount _
  | .scrapCountTimes _ | .permanentsDestroyedForPlay | .arcaneDamageTotalThisTurn => true
  | .destroyedPermanentGroupsForPlay groups _ => groups.all (fun (_, size) => 0 < size)
  | .varVal v => env.contains v
  | .handCount p | .controlledEquipment p | .equippedCount p _ => p.wfBool numSlots
  | .chainHits | .attackHitsOnChain | .activeAttackWagers | .weaponHitsOnChain _ | .weaponAttackHitsThisTurn
  | .chainBoostCount | .turnBoostCount | .pitchedMatchingCountThisTurn _ | .departedTokenCountThisTurn _
  | .chainLinksWithSupertype _ | .otherMatchingChainCards _ | .controlledCardsNamed _ _ | .clashWinsThisTurn _
  | .ownSoulBanishmentsThisChain => true
  | .allGraveyardsCountPlus _ _ | .controlledPermanentCountPlus _ _
  | .cardsPlayedWithSupertypeThisTurn _ => true
  | .subtractBanishedWithKeyword _ _ | .distinctArenaTokenNames _ => true
  | .halfRoundDown v | .subtractBound _ v | .sourceArcaneDamageSince v _ => env.contains v
  | .sourceArcaneHeroHits previous => previous.all env.contains
  | .soulCount p => p.wfBool numSlots
  | .banishedCount p | .arcaneDamageDealtTo p | .lifeGainedThisTurn p | .nonAttackCardsPlayedThisTurn p
  | .zoneCountPlus p _ _ _ | .controlledCardCountPlus p _ _ _ => p.wfBool numSlots

/-- Check whether a `Condition` stays within `numSlots` target slots. -/
def Condition.wfBool (numSlots : Nat) : Condition → Bool
  | .stackTargetResourceBelow limit => decide (0 < numSlots) && limit.wfBool numSlots [] false
  | .heroInGame p | .heroRefNamed p _ | .attackedHeroThisTurn p | .compareLifeToHero p _ => p.wfBool numSlots
  | .zoneCountGe p _ _ _ => p.wfBool numSlots
  | .zoneEmpty p _ => p.wfBool numSlots
  | .handCountLess first second => first.wfBool numSlots && second.wfBool numSlots
  | .targetWeaponCounterGe _ _ | .targetAttackDefendedBy _ => decide (0 < numSlots)
  | .targetAttackOrdinal attack _ | .targetAttackHasGoAgain attack | .targetAttackHasKeyword attack _
  | .targetAttackAttacksMarkedHero attack =>
    attack.wfBool numSlots []
  | .and_ a b => a.wfBool numSlots && b.wfBool numSlots
  | .or_ a b => a.wfBool numSlots && b.wfBool numSlots
  | .not_ c => c.wfBool numSlots
  | _ => true

/-- Check whether a `ModScope` stays within `numSlots` target slots and bound variables `env`. -/
def ModScope.wfBool (numSlots : Nat) (env : List VarId) : ModScope → Bool
  | .self_ | .triggerAttackSource | .playedCard | .sourceWeaponAttacks | .nextSourceWeaponAttack
  | .boundPermanent => true
  | .obj ref | .nextAttackWithWeapon ref | .nextAttackFromPermanent ref | .attacksWithWeapon ref => ref.wfBool numSlots env
  | .paidAttack _ => false
  | .targetedWeaponAttacks | .nextTargetedWeaponAttack => decide (0 < numSlots)
  | .nextCardPlayed _ | .nextAttackCardFromArsenal _ => true
  | .nextAttacks _ count | .nextCardCosts _ count => decide (0 < count)
  | .nextAttack _ | .nextAttackWithCost _ | .nextAttackTargetingHeroClass _ => true
  | .allAttacks _ | .chainAttacks | .opposingAttacks | .attackingCards _ _ | .liveAttacks _ _ | .allFaceUpArsenalAttacks _ => true
  | .attackOrdinal n => decide (0 < n)
  | .attackSubtypeOrdinal n subtypes => decide (0 < n) && !subtypes.isEmpty
  | .nextDefend _ => true
  | .nextDefendGroup who _ | .nextMatchingDefender who _ => who.wfBool numSlots
  | .allMatching p _ | .controlledDefenders p _ => p.wfBool numSlots
  | .allHeroes | .allMatchingCards _ | .allOpposingMatchingCards _ => true
  | .allOwnedMatchingCards p _ => p.wfBool numSlots
  | .arenaObjectsOfType p _ _ => p.wfBool numSlots
  | .hero p | .player p => p.wfBool numSlots
  | .firstActionNextTurn p => p.wfBool numSlots
  | .firstAttackNextTurn p | .firstAttackActionNextTurn p => p.wfBool numSlots
  | .playerActionsAndAttacks p | .attacksTargetingHero p => p.wfBool numSlots
  | .attacksByPlayerTargetingHero attacker target => attacker.wfBool numSlots && target.wfBool numSlots
  | .weaponAndArsenalAttacks | .defendingCards | .matchingDefenders _ | .nextAttackByActiveAttacker => true

/-- Check whether a `TargetKind` stays within `numSlots` target slots. -/
def TargetKind.wfBool (numSlots : Nat) : TargetKind → Bool
  | .weapon p | .dagger p _ => p.wfBool numSlots
  | .equipment p | .equipmentWithCounter p _ | .aura p | .permanent p => p.wfBool numSlots
  | .cardInZone p _ => p.wfBool numSlots
  | _ => true

/-- Check whether a `TargetSpec` has a valid count range (`minCount ≤ maxCount` when bounded). -/
def TargetSpec.wfBool (numSlots : Nat) (t : TargetSpec) : Bool :=
  t.kind.wfBool numSlots &&
  match t.maxCount with
  | none => true
  | some hi => decide (t.minCount ≤ hi)

/-- Validate the public zone and selection limit for a concealment effect. -/
def PublicConcealChoice.wfBool (choice : PublicConcealChoice) (numSlots : Nat) : Bool :=
  decide (0 < choice.limit) && match choice.scope with
  | .banished player => player.wfBool numSlots
  | .anyBanished => true
  | .graveyard player => player.all (·.wfBool numSlots)
  | .equippedCloaked player => player.wfBool numSlots

/-- Check whether a `Prim` stays within `numSlots`, `env`, and `hasX`. -/
def Prim.wfBool (numSlots : Nat) (env : List VarId) (hasX : Bool) : Prim → Bool
  | .restrictNamedCard name scope => name.all (!·.isEmpty) &&
    (match scope with | .playerThroughNextTurn player => player.wfBool numSlots | _ => true)
  | .modifyCardsByName (.namePlayedCard object _) name => object.isNone && name.isNone
  | .modifyCardsByName (.nameMatchingPlaysThisTurn _) name => name.isNone
  | .modifyCardsByName _ name => name.isNone
  | .gainNamesFromChain => true
  | .treasureIsland (.addGold _) | .treasureIsland .divvyUp | .treasureIsland (.takeOne false) => true
  | .treasureIsland (.claimDamage _) | .treasureIsland (.takeOne true) => false
  | .nameCardForChain name | .banishNamedOpposingGraveyardCards name => name.isNone
  | .banishThroughFirstOtherName p => p.wfBool numSlots
  | .banishNamedDeckTop p _ none => p.wfBool numSlots
  | .banishNamedDeckTop _ _ (some _) => false
  | .revealDeckTop (.banishNamedThenSearchAttacker limit) => 0 < limit
  | .revealDeckTop effect =>
    match effect with
    | .compareAttackPower p _ power => p.wfBool numSlots && power.isNone
    | .grantCombatStats hero _ _ _ => hero.wfBool numSlots
    | .defendMatchingAndDiscard _ link => link.isNone
    | .grantDefenseOrBottom _ amount => decide (0 < amount)
    | .keepOrBottom p _ => p.wfBool numSlots
    | .banishFromHandOnMatch owner _ => owner.wfBool numSlots
    | .rewardCount count _ (.damageHeroOrAlly hero multiplier) =>
      count > 0 && hero.wfBool numSlots && multiplier > 0
    | .rewardCount count _ (.weakenEquipment hero) => count > 0 && hero.wfBool numSlots
    | .damageTargetThenShuffle count _ _ (.inl target) =>
      count.wfBool numSlots env hasX && target.wfBool numSlots env
    | .damageTargetThenShuffle _ _ _ (.inr _) => false
    | _ => true
  | .resolveFragment _ => false
  | .resolveDecay => true
  | .weaponAttack | .arenaAttack _ => true
  | .copyHeroUntilNextTurn target => target.wfBool numSlots env
  | .sharpen target => target.wfBool numSlots env
  | .sharpenControlled _ => true
  | .destroySelfAtEndPhase => true
  | .offerArcaneDamageIncrease none cost amount => decide (0 < cost ∧ 0 < amount)
  | .offerArcaneDamageIncrease (some _) _ _ | .increasePlayedArcaneDamage _ _ => false
  | .scalePlayedAttackBasePower layer numerator denominator =>
    layer.isNone && decide (0 < numerator ∧ 0 < denominator)
  | .choosePermanentsToDestroy _ limit selected _ _ sharpenReward =>
    selected.isEmpty && limit.wfBool numSlots env hasX && sharpenReward.all (·.wfBool numSlots env)
  | .permanentControl selection =>
    match selection with
    | .gainLowCostItem _ _ | .returnBorrowedPermanent _ _ _
    | .returnAfterActionPhase _ _ _ _ | .stealSelectedItem _ _ | .takeSelectedPermanent _ _ => false
    | .stealItems victim amount chosen => victim.wfBool numSlots && amount == 0 && chosen.isEmpty
    | .stealUntilActionPhaseEnd victim _ _ chosen => victim.wfBool numSlots && chosen.isNone
    | .takeAuraTokenUntilEnd previous chosen => previous.wfBool numSlots && chosen.isNone
    | .transfer previous next _ _ chosen =>
      previous.wfBool numSlots && next.wfBool numSlots && chosen.isNone
    | .stealGold previous _ chosen _ => previous.wfBool numSlots && chosen.isNone
    | .giveGold recipient chosen => recipient.isNone && chosen.isNone
    | .demandGold victim damage remaining chosen =>
      victim.wfBool numSlots && damage > 0 && remaining.isNone && chosen.isNone
    | .raidGold _ remaining gained chosen => remaining.isNone && !gained && chosen.isNone
    | .returnControlledToHand _ | .stealOpposing _ => true
    | .nameAndReturnAura owner chosen => owner.wfBool numSlots && chosen.isNone
    | .returnNamedAuras owner => owner.wfBool numSlots
  | .wager attack _ opponent => attack.wfBool numSlots env && opponent.isNone
  | .awardWager _ _ _ _ _ => false
  | .createTokensForHeroes _ (.choosing _ _) | .createTokensForHeroes _ (.eachCreates _) => false
  | .createTokensForHeroes _ (.randomForOpponents otherTokens) => !otherTokens.isEmpty
  | .banishTopDeckForEachHero _ | .createTokensForHeroes _ _ | .cure _ _ => true
  | .heroGroup (.defeatHero player) | .heroGroup (.controlledDaggersHitHero player)
  | .heroGroup (.redirectNextDamageToSource player _) => player.wfBool numSlots
  | .heroGroup (.reorderPalaceDeck _) | .heroGroup (.shuffleAndFlipPalaceEvent true)
  | .heroGroup (.equipPalaceEvent true) => false
  | .heroGroup (.raiseNextDamageTo minimum) => decide (1 < minimum)
  | .heroGroup (.exchangeHeldForDraw selected) => selected.isNone
  | .heroGroup (.secretNumberDeckSearch maximum none []) => decide (0 < maximum)
  | .heroGroup (.secretNumberDeckSearch _ _ _) => false
  | .heroGroup (.banishHandForPower _ remaining losses selected) =>
    remaining.isNone && losses.isEmpty && selected.isNone
  | .heroGroup (.settleAttackPowerReplacement ..)
  | .heroGroup (.settleContinuousAttackPowerReplacement ..) => false
  | .heroGroup (.declarePhysicalDamageThreshold token number confirmed) =>
    !token.val.isEmpty && number.isNone && !confirmed
  | .heroGroup _ | .eachHeroCreatesToken _
  | .bottomGraveyardCardForEachOtherHero _ => true
  | .banishAllDefendingCards _ link _ => link.isNone
  | .banishTopForAttackPower _ => true
  | .banishAttackAndDefendingCards link | .destroyHitLinkDefenders link => link.isNone
  | .banishTopAndLinkDefender hero link selected => hero.isNone && link.isNone && selected.isNone
  | .banishFromHeroesWithLifeLoss zone _ =>
    zone == .hand || zone == .arsenal || zone == .deck || zone == .graveyard
  | .chooseTokenToCreate p tokens => p.wfBool numSlots && !tokens.isEmpty
  | .createTokenForChosenOpponent _ _ | .equipWeaponTokens _ _ => true
  | .chooseOpposingTokens tokens _ => !tokens.isEmpty
  | .chooseOpposingTokensStep _ _ _ _ | .selectCure _ _ | .finishCure _ _ _ => false
  | .clash _ (.winBoth _ _) _ _ _ => false
  | .clash opposing _ _ comparison switchEffect =>
    comparison.isNone && switchEffect.isNone && opposing.wfBool numSlots
  | .draw p n _ => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .finishDraw _ => false
  | .untapHero p => p.wfBool numSlots
  | .equipmentOperation (.face .turnSourceFaceUp) => true
  | .equipmentOperation (.face (.turnTargetFaceUpWithWardReward target token count)) =>
    target.wfBool numSlots env && !token.val.isEmpty && decide (0 < count)
  | .equipmentOperation (.face (.announceOptionalEquippedTrigger _)) => false
  | .equipmentOperation (.moveModular _ destination) => destination.isNone
  | .equipmentOperation (.returnAllyUntilEndAndDiscard selected) => selected.isNone
  | .equipmentOperation .destroySourceIfAttackMissed => true
  | .equipmentOperation (.wardForDeclaredX amount) => hasX && amount.isNone
  | .equipmentOperation (.createTokenFromEffect ..) | .equipmentOperation (.resumeTokenEntry ..)
  | .equipmentOperation (.resumeExposedFrostbite ..) => false
  | .equipmentOperation (.preparePermanentDamageAbility _ _ _ chosen) => chosen.isNone
  | .equipmentOperation (.takeEquippedEquipment player selected) => player.wfBool numSlots && selected.isNone
  | .equipmentOperation (.chooseRequiredDefender player selected) =>
    player.wfBool numSlots && hasX && selected.isEmpty
  | .equipmentOperation (.requireDefender _ _) => false
  | .equipmentOperation (.equipFromInventory count selected) => hasX && count.isNone && selected.isNone
  | .equipmentOperation (.equipFromInventoryMatching _ _ selected) => selected.isNone
  | .equipmentOperation (.equipProto selected) | .equipmentOperation (.putSourceUnderEvo selected) =>
    selected.isNone
  | .equipmentOperation .increaseEvoDefense => true
  | .equipmentOperation (.chooseEvoBreakerMaterials _ selected) => selected.isEmpty
  | .equipmentOperation (.equipEvoBreaker _ _) => false
  | .equipmentOperation (.destroyEvoMaterial (.attackPower attack) material) => attack.isNone && material.isNone
  | .equipmentOperation (.destroyEvoMaterial (.gainLowCostItem player target) material) =>
    player.wfBool numSlots && target.wfBool numSlots env && material.isNone
  | .equipmentOperation (.destroyEvoMaterial _ material) => material.isNone
  | .equipmentOperation (.attachBoostBanishedCard card) => card.isNone
  | .equipmentOperation (.drawWithMatchingSubcards _ _) => true
  | .equipmentOperation (.recoverCardAtDepth _ _) => true
  | .equipmentOperation (.formMechropotent weapon) => weapon.isNone
  | .equipmentOperation .reduceNextPhysicalPrevention | .equipmentOperation (.restoreGraveyardWeapon _) => true
  | .equipmentOperation (.installDiscardInstantPrevention _) => true
  | .equipmentOperation (.clearCountersByEquippedCount player _ _ _) => player.wfBool numSlots
  | .equipmentOperation (.createFrostbiteAt placement selected) =>
    selected.isNone && (match placement with | .eachOf player => player.wfBool numSlots | _ => true)
  | .crowdRespond (.player p) _ => p.wfBool numSlots
  | .crowdRespond (.heroesWith _) _ => true
  | .equipFromGraveyard target => target.wfBool numSlots env
  | .retrieveWeapon _ _ _ | .equipEvo _ => true
  | .taxOpposingPaymentsThisTurn amount | .taxCardPlaysThisTurn amount _ _
  | .taxNextDefendingHeroPlay _ amount | .discountCardPlaysOnLink _ amount _ => decide (0 < amount)
  | .untapPermanents p _ _ _ => p.wfBool numSlots
  | .untapSelected .. => false
  | .drawOnNextAttackActionHit amount => decide (0 < amount)
  | .suppressNextAttackActionHit => true
  | .adjustExtremeHeroLife _ delta _ => delta != 0
  | .discardRandom p n => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .discardHandPrefix _ _ | .watchRandomDiscardsForReveal _ => true
  | .banishDiscardedThenRevealForDraw _ _ => false
  | .discardChoice p _ n => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .destroyCards p (.allyAtCost target _) | .destroyCards p (.replaceFromHand target _) =>
    p.wfBool numSlots && target.wfBool numSlots env
  | .destroyCards p (.chooseHeroes _ _ selected) => p.wfBool numSlots && selected.isEmpty
  | .destroyCards p (.eachHeroDestroys _ count) => p.wfBool numSlots && count.wfBool numSlots env hasX
  | .destroyCards p (.repeatAuraDestruction limit _) => p.wfBool numSlots && limit.wfBool numSlots env hasX
  | .destroyCards p (.chooseCostBoundedAuraAndTokens limit selected) =>
    selected.isEmpty && p.wfBool numSlots && limit.wfBool numSlots env hasX
  | .destroyCards _ (.collectPermanents ..) => false
  | .destroyCards p (.banDestroyedAuraNames selected) | .destroyCards p (.destroyAuraOfHeroClass _ selected) =>
    p.wfBool numSlots && selected.isNone
  | .banishedCardEffect (.untilAuraLeaves target _) => target.wfBool numSlots env
  | .destroyCards p (.namedAuraTokensForAttack count selected) =>
    p.wfBool numSlots && count > 0 && selected.isEmpty
  | .destroyCards p (.permanentsForAttack _ amount defeat none) =>
    p.wfBool numSlots && decide (0 < amount) && defeat.all (·.wfBool numSlots)
  | .destroyCards _ (.permanentsForAttack _ _ _ (some _)) => false
  | .destroyCards p _ | .destroyOneArsenal p _ _ | .banishArsenal p | .banishOneArsenal p _
  | .banishedCardEffect (.concealAll p) | .banishedCardEffect (.concealAllAndExchangeLife p) => p.wfBool numSlots
  | .banishedCardEffect (.moveIntimidatedToGraveyard p)
  | .banishedCardEffect (.destroyIntimidated p) => p.wfBool numSlots
  | .chooseArsenalToTurnFaceUp p _ selected _ _ _ _ => p.wfBool numSlots && selected.isNone
  | .arsenalEffect (.scheduleBanishmentLoad ..) | .arsenalEffect (.loadFromBanishment ..) => false
  | .arsenalEffect (.addAim target) | .arsenalEffect (.paidFaceUpGoAgain target) => target.isNone
  | .arsenalEffect (.banishWithDeckTop owner choice) => owner.wfBool numSlots && choice.isNone
  | .arsenalEffect (.banishUntilLinkMisses player selected) => player.wfBool numSlots && selected.isNone
  | .arsenalEffect (.returnFaceUpBanishment ..) => false
  | .arsenalEffect (.loadForEachHero _ remaining loaded) => remaining.isNone && loaded.isEmpty
  | .arsenalEffect (.loadSelectedForHero ..) => false
  | .arsenalEffect _ => true
  | .concealSourceInGraveyard => true
  | .tapCards (.heroSkipNextEndPhaseUntap player) => player.wfBool numSlots
  | .tapCards (.heroOrPermanent p _ selected) =>
    p.wfBool numSlots && selected.isNone
  | .tapCards (.selected target _) | .tapCards (.untapThenDestroyAtEnd target) => target.wfBool numSlots env
  | .tapCards (.supportEnteringAlly _ ally) => ally.isNone
  | .tapCards (.controlledPermanents player _ _) => player.wfBool numSlots
  | .tapCards (.heroesAndAllies controller) => controller.all (PlayerRef.wfBool numSlots)
  | .destroyControlledRunechants _ | .putTopIntoArsenal => true
  | .destroyAllArsenals | .destroyRandomArenaItem => true
  | .destroyItemsForDamage p selected confirmed => p.wfBool numSlots && selected.isEmpty && !confirmed
  | .concealPublicCards (.choose choice selected) => choice.wfBool numSlots && selected.isEmpty
  | .concealPublicCards (.payUpTo choice amount) => choice.wfBool numSlots && amount.isNone
  | .concealPublicCards (.finish _ _) => false
  | .concealCloakedEquipment count => count.wfBool numSlots env hasX
  | .recoverBanished _ _ _ => true
  | .banishedCardEffect .randomDefenderFromEachLink
  | .banishedCardEffect (.banishDeckCardFaceDownForPlay _) => true
  | .banishedCardEffect (.pitchOrBanishHand _ count .offer) => decide (0 < count)
  | .banishedCardEffect (.pitchOrBanishHand _ _ _) => false
  | .banishedCardEffect (.resetItems (.select selected)) => hasX && selected.isEmpty
  | .banishedCardEffect (.returnTappedWithCounter _ card crank) => card.isNone && crank.isNone
  | .banishedCardEffect (.resetItems (.banish _)) | .banishedCardEffect (.resetItems (.returnCards _)) => false
  | .banishedCardEffect (.randomDefenderFromLink _ _) => false
  | .banishedCardEffect (.grant _ _ chosen) => chosen.isNone
  | .banishedCardEffect (.chooseExactAttackBonus power chosen) => power > 0 && chosen.isNone
  | .banishedCardEffect (.borrowFromOpponent _ chosen) => chosen.isNone
  | .banishedCardEffect (.declarePlayPermission _) => false
  | .banishedCardEffect (.banishHandArcaneX _) => true
  | .banishedCardEffect (.banishPitchedCard card) => card.isNone
  | .banishedCardEffect (.allowZonePlay _ _) => false
  | .banishedCardEffect (.allowCostCardsNextActionPhase _) | .banishedCardEffect (.bottomWithSource _) => true
  | .banishedCardEffect (.matchDeckTopInHand owner) => owner.wfBool numSlots
  | .banishedCardEffect (.searchDeckForSameName _ names) => names.isNone
  | .banishedCardEffect (.revealAttackForPowerLoss missing) => decide (0 ≤ missing)
  | .recoverSelectedBanished _ _ _ => false
  | .dealDamage _ p n _ => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .arcaneDamageToMany (.runechant target) => target.wfBool numSlots
  | .arcaneDamageToMany (.fromHero target amount) => target.wfBool numSlots && decide (amount > 0)
  | .arcaneDamageToMany (.fromHeroToLiving target amount) =>
    target.wfBool numSlots env && decide (amount > 0)
  | .arcaneDamageToMany (.fromActiveAttackAction source amount) =>
    source.wfBool numSlots env && decide (amount > 0)
  | .arcaneDamageToMany (.pair p q _) => p.wfBool numSlots && q.wfBool numSlots
  | .arcaneDamageToMany (.opponents _ _) | .revealSelfInArsenal => true
  | .arcaneDamageToMany (.chosenOpponent amount) => decide (amount > 0)
  | .arcaneDamageToMany (.declaredHeroAndAllies amount first) => decide (amount > 0) && first.isNone
  | .arcaneDamageToMany .afterDestroyingDeclaredAuras => hasX && decide (numSlots == 1)
  | .arcaneDamageToMany (.livingObjects amount targets first) =>
    decide (amount > 0 && numSlots = 1) && targets.isEmpty && first.isNone
  | .dealDamageToLiving _ target amount _ => target.wfBool numSlots env && amount.wfBool numSlots env hasX
  | .amp p _ => p.wfBool numSlots
  | .ampAmount p amount => p.wfBool numSlots && amount.wfBool numSlots env hasX
  | .gainLife p n => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .lifeGainEffect .installLossReplacement | .lifeGainEffect .prohibitThisTurn => true
  | .lifeGainEffect (.applyLossReplacement ..) | .lifeGainEffect (.applyOpposingLossAndTokens ..) => false
  | .loseLife p n => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .lifeLossEffect (.opposingLivingDamageSources amount) | .lifeLossEffect (.payLifeForTokens amount _) => decide (0 < amount)
  | .lifeLossEffect (.livingCard ..) | .lifeLossEffect .bloodDebt => false
  | .lifeLossEffect (.forPhasePermanentCount _ threshold snapshot) => snapshot.isNone && decide (0 < threshold)
  | .gainAP p n => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .recordDieResult result => decide (1 ≤ result ∧ result ≤ 6)
  | .gainResource p n => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .gainChi p n => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .intimidate p => p.wfBool numSlots
  | .intimidateHandFront _ => true
  | .opt p _ => p.wfBool numSlots
  | .optValue p n => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .openBoosters _ => true
  | .transform (.chooseTokens _ _ _) | .copyFirstDestroyedDiseasesThisTurn => true
  | .transform (.bindAsEntering _ chosen) => chosen.isNone
  | .transform (.traverse ..) => true
  | .transform (.selectedToken _ _ _ _) | .transform (.copyAttackFace _ (some _))
  | .transform (.collectTokenMaterials ..) => false
  | .transform (.copyPermanentAsToken _ selected cranked) => selected.isNone && cranked.isNone
  | .transform (.copyDefendingFace layer) => layer.isNone
  | .transform (.copyAttackFace target none) => target.wfBool numSlots env
  | .transform (.construct requirements) =>
    !requirements.isEmpty && requirements.all (fun (_, count) => decide (0 < count))
  | .transform (.constructEquipped requirements) =>
    !requirements.isEmpty && requirements.all (fun (_, count) => decide (0 < count))
  | .transform (.becomeDemiHero _) | .transform (.installInventoryDemiHero _) | .transform .returnToBaseHero
  | .transform (.animateEquipmentAsAlly _ _ _) | .transform (.returnActivationBanishedPermanent _) => true
  | .transform (.becomeLivingLegendHero names chosen) =>
    !names.isEmpty && decide names.Nodup && names.all (!·.isEmpty) && chosen.isNone
  | .transform (.invocation _ target) | .transform (.targetedToken _ _ target _)
  | .transform (.awaken target) => target.wfBool numSlots env
  | .createToken p _ _ _ _
  | .attackHitReward (.createToken p _)
  | .attackHitReward (.gainLife p)
  | .attackHitReward (.destroyEquipmentWithDefenseCounter p _) => p.wfBool numSlots
  | .attackHitReward (.damageAnotherAlly hit) => hit.isNone
  | .attackHitReward (.damageAllAllies hit first) => hit.isNone && first.isNone
  | .attackHitReward (.destroySourceAndDefendingEquipment chosen) => chosen.isNone
  | .attackHitReward .banishTopDeck | .attackHitReward .discardUnlessRevealStronger
  | .attackHitReward .restrictNextTurnAttacks | .attackHitReward .destroyHitAlly => true
  | .createCard p _ count _ => p.wfBool numSlots && count.wfBool numSlots env hasX
  | .createDistinctTokenCopies source target _ => source.wfBool numSlots && target.wfBool numSlots
  | .finishTokenEntry .. => false
  | .declareCardCrank _ | .putCrankPermanent _ _ _ _ => false
  | .acquireBanishedItem _ => true
  | .flickerAura _ _ selected => selected.isNone
  | .exposeArsenalDefenseReaction selected => selected.isNone
  | .lockEquipmentActivations target => target.wfBool numSlots env
  | .preventEquipmentDefense selected => selected.isNone
  | .privateCardMove (.revealHandAndArsenal owner _) => owner.wfBool numSlots
  | .privateCardMove (.offerHandCycle _ _) => false
  | .privateCardMove (.offerDrawForToken player _) => player.wfBool numSlots
  | .privateCardMove (.inspectForDefender (.deckTop count _)) => decide (0 < count)
  | .privateCardMove (.chooseBanishNameFromHand owner count) => owner.wfBool numSlots && decide (0 < count)
  | .privateCardMove (.searchForChosenBanishNames _ _ _) => false
  | .privateCardMove (.banishForRandomArsenal _ count) => decide (0 < count)
  | .privateCardMove (.arsenalRandomBanishment _) => false
  | .privateCardMove (.revealRandomHandsByColor _ remaining discards selected) =>
    remaining.isNone && discards.isEmpty && selected.isNone
  | .privateCardMove _ => true
  | .payUsurp _ => false
  | .substituteAttack attack paid => attack.wfBool numSlots env && paid.isNone
  | .flickDagger dagger target _ _ => dagger.wfBool numSlots env && target.wfBool numSlots
  | .permitBanishedAction target _ _ _ | .banishCardToPlay target _ _ _ => target.wfBool numSlots env
  | .banishedCardEffect (.untilPowerOrDefeat _) | .banishedCardEffect (.repeatFromEachGraveyard _ _) => true
  | .createTokenAmount p _ n _ _ => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .chooseTokenRepeatedly tokens count => !tokens.isEmpty && count.wfBool numSlots env hasX
  | .createTokenForDefendingCards _ => true
  | .createTokenForLifeDifference _ multiplier => decide (0 < multiplier)
  | .prepareGraveyardPlay instruction =>
    match instruction with
    | .asInstant _ => true
    | .choose player _ _ => player.wfBool numSlots
    | .allowDiscardedInstant card => card.isNone
    | .allowTarget card => card.wfBool numSlots env
    | .optionallyPlayWithoutBaseResources _ selected => selected.isNone
    | .oneMatching _ => true
  | .loadArrowWithBonus _ => true
  | .destroy o => o.wfBool numSlots env
  | .discardHand p _ | .deckTopToGraveyard p _ _ => p.wfBool numSlots
  | .payCounterMaintenance (.destroyControlled _ _ selected) => selected.isEmpty
  | .payCounterMaintenance _ => true
  | .addCounterToControlledPermanent _ _ _ _ _ player _ _ => player.wfBool numSlots
  | .galvanize _ | .revealTopAndRecoverSameColorItem => true
  | .finishGalvanize _ _ => false
  | .banish o _ => o.wfBool numSlots env
  | .moveCard o _ _ _ => o.wfBool numSlots env
  | .transcendSelf | .markHero _ => true
  | .putHandOnDeck p _ => p.wfBool numSlots
  | .cycleHandOnDeckBottom maximum liveMaximum =>
    liveMaximum.elim (decide (0 < maximum)) (·.wfBool numSlots env hasX)
  | .putCardIntoSoul card _ observed => card.wfBool numSlots env && observed.isNone
  | .putHandOnTop p count => p.wfBool numSlots && count.wfBool numSlots env hasX
  | .cycleArsenal p _ _ _ => p.wfBool numSlots
  | .putSelectedCardOnDeckBottom p _ | .putHeldCardsOnDeckBottom p _ _ => p.wfBool numSlots
  | .eachHeroMovesHeldCard _ _ => true
  | .moveChosenHeldCards _ _ => false
  | .randomHandMove player count destination sampled =>
    player.wfBool numSlots && decide (count > 0) && !sampled && match destination with
    | .guessNamedCard _ stage => stage == .look
    | _ => true
  | .chooseDefendingCardMove (.returnToHand _ _ _) _ | .chooseDefendingCardMove .banishActive _
  | .returnChosenDefendingCard _ _ _ => true
  | .chooseDefendingCardMove (.joinFrom origin) _ => origin == .hand || origin == .arsenal
  | .chooseDefendingCardMove .banishFromHandThenJoin _ => true
  | .chooseDefendingCardMove (.joinBanishedCards _) _ => false
  | .chooseDefendingCardMove (.banishBelowChainLinks _ resolved) _ => resolved.isNone
  | .chooseDefendingCardMove (.returnAtLinkResolution selected confirmed) _ => selected.isEmpty && !confirmed
  | .searchDeck p _ _ _ _ _ _ price maximum topCount repetitions =>
    p.wfBool numSlots && price.all (·.wfBool numSlots env hasX) &&
      maximum.all (·.wfBool numSlots env hasX) && topCount.all (·.wfBool numSlots env hasX) &&
      repetitions.all (·.wfBool numSlots env hasX)
  | .putHandArsenal p _ _ _ | .putRequiredHandArsenal p _ _ _ | .returnArsenalToHand p => p.wfBool numSlots
  | .loadEmptyArsenals | .heaveToArsenal _ _ => true
  | .searchDeckToTop p _ bound _ _ => p.wfBool numSlots && bound.all (·.wfBool numSlots env hasX)
  | .lookAtDeckTop player mode =>
    player.wfBool numSlots && match mode with
    | .pitchFromPrefix count _ _ | .reorderThenBanishForContract count _ => 0 < count
    | .finishPrefixPitch .. | .buryPrefix .. | .askColorGuess .. | .checkColorGuess .. => false
    | _ => true
  | .lookAtHand player _ => player.wfBool numSlots
  | .inspectAndBottomHandCard player _ _ => player.wfBool numSlots
  | .putHandCardIntoSoul _ reward _ => reward.arcaneDamage.all fun (target, amount) =>
    decide (0 < amount) && match target with
      | .inl ref => ref.wfBool numSlots env
      | .inr player => player.wfBool numSlots
  | .revealActionPairsForArcane target _ => hasX && target.wfBool numSlots
  | .discardInspectedCard _ _ _ _ | .finishHandReveal _ _ _ => false
  | .putDeclaredGraveyardOnDeckTop _ => true
  | .recoverGraveyardCard _ _ _ cap => cap.all (·.wfBool numSlots env hasX)
  | .freezeHero p (.equipmentItemsAndAllies remaining selected) =>
    p.wfBool numSlots && remaining.isNone && selected.isEmpty
  | .freezeHero _ (.selectedEquipmentItemsAndAllies _) => false
  | .freezeHero p _ | .freezeChosenCard p _ _ => p.wfBool numSlots
  | .freezeObject target _ _ => target.wfBool numSlots env
  | .chooseHeroToFreeze => true
  | .destroyFrozenArsenal player => player.wfBool numSlots
  | .destroyFrozenAlly target => target.wfBool numSlots env
  | .banishHandAttackForPlay limit _ | .revealTopAttackForPlay limit => limit.wfBool numSlots env hasX
  | .revealOpposingHands => true
  | .putFromAnyGraveyardOnBottom _ _ _ limit => limit.all (·.wfBool numSlots env hasX)
  | .putGraveyardCardOnDeck p _ _ _ _ _ _ => p.wfBool numSlots
  | .putChosenDeckCardOnTop p _ | .reload p | .putBanishedCardOnDeckTop p _
  | .inspectAndDiscardFromHand p _ _ | .revealHand p | .revealHandThenMove p _ _
  | .revealHandSubset p _ _ _ | .revealAndDiscardHand p _ _
  | .lookAtPrivateEquipmentOrArsenal p | .inspectAndBanishFromHand p _ _
  | .lookDeckToArsenal p _ _ | .lookDeckToTopAndBottom p _ | .revealTopPairToHand p _ _
  | .revealTopToHandIf p _ _ | .banishTopForInstantIf p _
  | .revealTopToArenaIf p _ | .orderDeckTop p _ | .reorderDeckPrefix p _
  | .putChosenDeckCardsOnBottom p _ | .lookTopToBanishedAsInstant p _ _
  | .lookDeckToBanish p _ _ _ _ => p.wfBool numSlots
  | .banishSameNameFromDeckTop p count => p.wfBool numSlots && decide (0 < count)
  | .banishHandToPlayAsInstant p _ cap => p.wfBool numSlots && cap.wfBool numSlots env hasX
  | .banishHandThenDraw p _ _ => p.wfBool numSlots
  | .putHandPermanent p _ _ cap => p.wfBool numSlots && cap.all (·.wfBool numSlots env hasX)
  | .putPublicPermanents p _ _ _ => p.wfBool numSlots
  | .instructCounters _ (.fromSource target accepted) => target.isNone && !accepted
  | .instructCounters _ (.gather _) => true
  | .instructCounters _ (.gatherFrom _ _ _) => false
  | .instructCounters _ (.addToDeclared _) => hasX
  | .installBanishedEventCard card => card.isNone
  | .shuffleZone p _ _ => p.wfBool numSlots
  | .shuffleZoneIntoDeck p _ _ _ _ _ => p.wfBool numSlots
  | .shufflePublicCards (.selectedFrom source maximum _) _ =>
    maximum != 0 && (source == .banished || source == .graveyard)
  | .shufflePublicCards .allControlledPermanents _ | .shufflePublicCards (.sampleGraveyard ..) _ => true
  | .revealTopToArsenalIf p _ _ => p.wfBool numSlots
  | .addCounter o _ n | .removeCounter o _ n => o.wfBool numSlots env && n.wfBool numSlots env hasX
  | .addCounterToAttackWeapon _ count => decide (0 < numSlots ∧ 0 < count)
  | .distributeWeaponCounters _ _ | .clearWeaponCounters _ _ _ => true
  | .removeAllCounters o _ | .clearCountersWithReward o _ _ => o.wfBool numSlots env
  | .removeWeaponCounter o _ _ _ reward =>
    o.wfBool numSlots env && reward.all (fun (player, _) => player.wfBool numSlots)
  | .chooseSteamCounterRemoval p => p.wfBool numSlots
  | .choosePermanentCounterRemoval p _ _ _ _ count _ reward =>
    p.wfBool numSlots && count.wfBool numSlots env hasX &&
      (match reward with | some (.destroySourceThenDraw n) => decide (0 < n) | _ => true)
  | .shuffleHandThenDrawFewer p _ => p.wfBool numSlots
  | .preventNextDamage p n _ _ _ _ => p.wfBool numSlots && n.wfBool numSlots env hasX
  | .shieldDamageFromChosenSource p amount _ selected _ declared =>
    p.wfBool numSlots && 0 < amount && selected.isNone && declared.all (fun ref => ref.wfBool numSlots env)
  | .preventDamageOnce p n _ _ _ chooseHero _ =>
    p.wfBool numSlots && n.wfBool numSlots env hasX && (!chooseHero || p == .controller)
  | .preventDamageAtMost p maximum => p.wfBool numSlots && decide (0 < maximum)
  | .preventAllDamageOnce p _ source => p.wfBool numSlots && source.all (·.wfBool numSlots env)
  | .loseLifeForActionPlays p _ => p.wfBool numSlots
  | .tokenForAbilityActivations p _ => p.wfBool numSlots
  | .closeCombatChain => true
  | .phantasmOperation (.resolve _ _) | .phantasmOperation (.recheckAttack _) => false
  | .phantasmOperation (.negate attack) => attack.wfBool numSlots env
  | .charge p => p.wfBool numSlots
  | .banishFromSoul p _ | .banishSoulAndLoseLife p => p.wfBool numSlots
  | .banishChosenSoulCard p _ => p.wfBool numSlots
  | .prepareBanishedAttackAgainstTalent _ _ _ => true
  | .banishChosenGraveyardCard count _ => count.wfBool numSlots env hasX
  | .banishGraveyardActionsForArcane _ owner => owner.isNone
  | .banishTopDeck p _ _ => p.wfBool numSlots
  | .banishTopWithPlayPermission _ duration source =>
    let valid := match source with
      | .top owner => owner.wfBool numSlots
      | _ => true
    valid && (duration == .thisTurn || duration == .thisCombatChain || duration == .untilEndOfNextTurn)
  | .shuffleOwnedCardsOnChain _ | .putPitchOnTop
  | .shuffleHandAndArsenalThenDraw => true
  | .banishFromGraveyard p _ _ => p.wfBool numSlots

/-- Whether `EffectList` is non-empty. -/
def EffectList.isNonEmpty : EffectList → Bool
  | .nil => false
  | .cons _ _ => true

mutual

/-- Static well-formedness check for `Effect`. -/
def Effect.wfBool (numSlots : Nat) (env : List VarId) (hasX : Bool) : Effect → Bool
  | .nop => true
  | .prim p => p.wfBool numSlots env hasX
  | .seq es => es.wfBool numSlots env hasX
  | .randomOne es => es != .nil && es.wfBool numSlots env hasX
  | .ifThen c t e =>
    c.wfBool numSlots && t.wfBool numSlots env hasX && e.wfBool numSlots env hasX
  | .may body ifDone =>
    body.wfBool numSlots env hasX && ifDone.wfBool numSlots env hasX
  | .mayForPlayer _ body ifDone =>
    body.wfBool numSlots env hasX && ifDone.wfBool numSlots env hasX
  | .chooseOne modes chooser =>
    modes.isNonEmpty && chooser.wfBool numSlots && modes.wfBool numSlots env hasX
  | .rollDie6 bindVar branches cont =>
    let env' := bindVar :: env
    branches.wfBool numSlots env' hasX && cont.wfBool numSlots env' hasX
  | .pitchGraveyardCard _ selected => selected.isNone
  | .defendWithSourceEquipment choice => choice != .accepted
  | .bindRevealTopCount p _ _ bindVar cont | .bindBanishTopCount p _ _ bindVar cont _
  | .bindRevealTopPitch p bindVar cont _ =>
    p.wfBool numSlots && cont.wfBool numSlots (bindVar :: env) hasX
  | .bindNumber v value cont =>
    value.wfBool numSlots env hasX && cont.wfBool numSlots (v :: env) hasX
  | .installNextBoostBanishThisTurn _ => true
  | .onAttackHitThisTurn watch body =>
    (match watch.weapon with
    | .any => true
    | .playTarget => decide (0 < numSlots)
    | .targetSlot index => decide (index < numSlots)
    | .exact _ => false) &&
      (!watch.includeFlickedDaggers || (!watch.damageFromAttack && !watch.requirePowerAboveBase)) &&
      body.wfBool 0 [] false
  | .destroyAttackSourceOnCombatClose attack => attack.wfBool numSlots env
  | .banishSubcardForAttack host keywords =>
    host.wfBool numSlots env && !keywords.isEmpty
  | .onHeroDamageThisTurn watch body =>
    (match watch with
    | .reflectFromWeapon weapon limit => weapon.wfBool numSlots env && limit.wfBool numSlots env hasX
    | _ => true) && body.wfBool 0 [] false
  | .onCombatClose body | .onAttackActionHitsThisChain body
  | .onBoostThisTurn body | .onWeaponAttackThisTurn body _ _ | .onAttackMarkedHeroThisTurn _ body
  | .onPlayCardThisTurn _ body
  | .onNextActionCardThisTurn _ body | .onNextBanishedCardThisTurn _ body
  | .onContractCompletedThisTurn _ body => body.wfBool 0 [] false
  | .banishChosenHandUntilEndPhase _ => true
  | .opponentsChoosePermanentToSteal _ => true
  | .onNextTalentFusionThisTurn _ body => body.wfBool 1 [] false
  | .chooseArenaOpponent onEndPhase onTargeted selected =>
    selected.isNone && onEndPhase.wfBool 1 [] false && onTargeted.wfBool 0 [] false
  | .onGoAgainThisTurn body target =>
    (match target.kind with | .livingCard _ => true | _ => false) &&
      target.minCount == 1 && target.maxCount == some 1 && target.wfBool 0 && body.wfBool 1 [] false
  | .onNextInstantCardThisLink body auraTarget =>
    body.wfBool (if auraTarget.isSome then 1 else 0) [] false
  | .onNextHeroArcaneDamageCreate _ | .onNextArcaneDamageCreate _ | .ampOnAuraDepartureThisTurn _ _ => true
  | .onPlayerEndPhase p body => p.wfBool numSlots && body.wfBool numSlots [] false
  | .decompose reward => reward.wfBool numSlots env hasX
  | .banishChosen p zone _ _ ifMatches otherwise _ excluded =>
    excluded.all (·.wfBool numSlots env) &&
    (zone == .hand || zone == .arsenal || zone == .soul || zone == .graveyard) && p.wfBool numSlots &&
      ifMatches.wfBool numSlots env hasX && otherwise.wfBool numSlots env hasX
  | .discardTopOfHand p _ ifMatches otherwise =>
    p.wfBool numSlots && ifMatches.wfBool numSlots env hasX && otherwise.wfBool numSlots env hasX
  | .discardChosen p _ _ ifMatches otherwise bindPitch =>
    let bound := bindPitch.toList ++ env
    p.wfBool numSlots && ifMatches.wfBool numSlots bound hasX && otherwise.wfBool numSlots bound hasX
  | .destroyPermanentChoice player _ _ ifDestroyed otherwise controller =>
    player.wfBool numSlots && controller.all (PlayerRef.wfBool numSlots) &&
      ifDestroyed.wfBool numSlots env hasX && otherwise.wfBool numSlots env hasX
  | .opponentsDestroyPermanent _ | .damageOpposingHeroes _ _ => true
  | .chooseGraveyardSplit _ first => first.isNone
  | .finishDestroyPermanentChoice _ _ _ _ _ _ | .payDestroyedPermanents _ _ _ _ _ => false
  | .mayDestroyPermanentsToPay player _ count reward =>
    player.wfBool numSlots && decide (count > 0) && reward.wfBool numSlots env hasX
  | .mayTapPermanent _ reward => reward.wfBool numSlots env hasX
  | .destroyThen object reward => object.wfBool numSlots env && reward.wfBool numSlots env hasX
  | .destroyDeckTop player _ reward _ | .pitchTopOfHand player _ reward =>
    player.wfBool numSlots && reward.wfBool numSlots env hasX
  | .grant scope mod _ =>
    scope.wfBool numSlots env && mod.wfBool numSlots env hasX
  | .custom id _ => !id.val.isEmpty
  | .unlessPayResources payer _ body | .mayPayResources payer _ body =>
    payer.wfBool numSlots && body.wfBool numSlots env hasX
  | .heave _ _ => true

/-- Static well-formedness check for `EffectList`. -/
def EffectList.wfBool (numSlots : Nat) (env : List VarId) (hasX : Bool) : EffectList → Bool
  | .nil => true
  | .cons h t => h.wfBool numSlots env hasX && t.wfBool numSlots env hasX

/-- Static well-formedness check for `DieBranchList` (each range must satisfy `1 ≤ lo ≤ hi ≤ 6`). -/
def DieBranchList.wfBool (numSlots : Nat) (env : List VarId) (hasX : Bool) : DieBranchList → Bool
  | .nil => true
  | .cons lo hi body tail =>
    decide (1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 6) &&
    body.wfBool numSlots env hasX &&
    tail.wfBool numSlots env hasX

/-- Static well-formedness check for `ContinuousMod`. -/
def ContinuousMod.wfBool (numSlots : Nat) (env : List VarId) (hasX : Bool) : ContinuousMod → Bool
  | .definePower _ | .defineDefense _ | .multiplyBasePower _ | .setBasePower _ | .addPowerWithKeyword _ _ | .addPowerIfWagered _ => true
  | .addPowerPerControlledToken name => !name.isEmpty
  | .suppressDefendingHeroOwnedAbilities | .forbidControllerOwnedAnnouncements => true
  | .graveyardOrBanishedAllyAttackOnEntry _ => true
  | .grantAllyAttack _ _ | .grantTappedAllyAttack _ _ _ | .materialKeyword _ | .materialKeywordUnlessNamed _ _ | .materialPower _ => true
  | .replacePitchWithResources _ _ | .replaceOneResourcePitch => true
  | .addToEachPowerGain amount => amount > 0
  | .addPower d => d.wfBool numSlots env hasX
  | .addDefense d | .addDefenseOnNextDefend d => d.wfBool numSlots env hasX
  | .setBaseDefense _ | .halveBaseDefenseRoundedUp => true
  | .addNames names => !names.isEmpty && names.all (!·.isEmpty)
  | .addDefenseWhileDefending _ | .addDefensePerControlledTokenWhileDefending _
  | .improveDefendersWithPowerAboveAttack | .ownedCardsLoseBloodDebt
  | .playOneBloodDebtFromBanishment | .replaceBloodDebtLifeLoss => true
  | .preventNextLethalWithHeldCard name => !name.isEmpty
  | .addIntellect _ => true
  | .setBaseIntellect value => value.wfBool numSlots env hasX
  | .reduceCostBy amount => amount.wfBool numSlots env hasX
  | .firstMatchingAttackGetsTrigger tags _ body => !tags.isEmpty && body.wfBool numSlots env hasX
  | .skipEndPhaseUntapWhileTapped | .modifyCost _ | .modifyCostPerOpposingHero _ | .discountFirstNamedWeaponAttack _ _ | .addPowerPerOpposingHero _ | .attackAnyOpposingHero
  | .attackAnyOpposingHeroOrAlly
  | .playMatchingFromBanished _ | .lookAtOwnDeckTop | .playDeckTopAsInstant _ _ | .countsAsEquippedEvos _
  | .addPaymentCost _ | .addOpposingPaymentCost _
  | .modifyPlayCostPerPermanent _ _ | .modifyPlayCostPerChainLink _ _
  | .modifyPlayCostPerCharge _ | .modifyPlayCostPerCounter _ _ _ | .discountByDaggerDamage
  | .modifyPlayCostPerMatchingPermanent _ _ | .modifyPlayCostPerEquipped _ _
  | .modifyPlayCostPerActiveDefender _ => true
  | .addToNextEphemeralCreation _ | .extraNextSharpen _ | .addTokenCreation _ _ | .addTokenCreationMatching _ _ | .addAuraTokenCreation _
  | .nextCardAsInstant _ _ _ | .nextCardAsInstantWithEntryCounter _ _ | .playMatchingCardsAsInstant _
  | .nextNonAttackActionGoAgain | .extraDieIgnoreLowest => true
  | .giveEquipmentKeywordAtDefense _ minimum => decide (0 < minimum)
  | .nextClashRevealBonus amount reward => decide (0 < amount) && !reward.val.isEmpty
  | .drawOnEachClashWin card | .extraTurnOnLethalDamage card => !card.val.isEmpty
  | .wagerOnHeroAttacks card _ _ => !card.val.isEmpty
  | .replaceNextLostWagerForDiscard => true
  | .nextWagerPower amount _ _ | .wagerTokenBonus amount => decide (0 < amount)
  | .nextActionGoAgain | .cardTypePlayGoAgain _ | .nextMatchingActionGoAgain _ | .cantUntapUnless _ | .cantUntap | .forbidHeroCreation
  | .addPowerAgainstHeroTalent _ _ | .addPowerAgainstMarkedHero _ | .playArsenalAsInstantOffTurn _ => true
  | .weaponZoneCapacity _ | .ownedCardPowerOutsideCombat _ _ | .enterArenaInsteadOfSoul | .goldToRepeatFirstFailedClash | .winOwnRevealedClashInstead | .replaceNextClashReveals
  | .forbidDefenseReactionsFrom _ | .nextPlayedCardSupertype _ | .playedCardEntryCounter _
  | .onlyDefendIfAttackerDrew => true
  | .forbidDefenseReactionsOnAttack | .forbidEquipmentDefenseOnAttack | .forbidDefendingSubtype _ | .forbidDefendingTypes _ | .forbidMatchingDefender _ | .forbidDefendersNamedInBanishment | .onlyDefendAttackBasePowerAtMost _ | .onlyDefendIfAttackerDestroyed _
  | .nonBlockDefenseLimit _
  | .requireEquipmentDefenseForBoosts | .requireEquipmentDefenseAfterBoost | .requireEquipmentDefense
  | .requireCounterEquipmentDefenseByEquipped _
  | .forbidHandDefenseAtPowerAtMost _
  | .allowAdditionalDeckCopies _ | .allowDeckCardsMatching _ | .deckCardsMustBeColor _
  | .allowAnyHeroSpecialization
  | .onlyActionDefenders _ | .capDefenderBasePowerByChainLinks | .minimumDefenderCostByChainLinks
  | .minimumAttackDefenderCostByEquipped _
  | .allowAttackActionDefendFromArsenal | .mayDefendSelfFromArsenal | .mustBeAttackTarget | .unequipOnAttack => true
  | .suppressEquipmentWearAtAttackPower _ => true
  | .equalLifeCountsAsHigher | .replaceFirstOpposingLifeGain _ => true
  | .destroySelfToPreventDamage amount | .banishSelfToPreventDamage amount
  | .preventDamagePerEvent amount _ _ | .preventFirstDamageEachTurn amount _ | .preventExactDamage amount =>
    decide (0 < amount)
  | .preventOwnDamageWithCounter _ amount => decide (0 < amount)
  | .removeCountersToPreventDamage _ | .preventArcaneWithControlledCounter _ _
  | .reduceTokensFromActionEffects => true
  | .preventWithSoulAndDestroyAtEnd | .mandatorySoulPrevention | .replaceFrostbiteCreationByDestroyingSelf | .replaceFrostbiteCreationByBanishFromGraveyard | .destroyRunechantsToPreventDamage
  | .entersWithTurnBoostCounters _ | .entersWithPitchCounter _ _ | .entersWithPlayPitchCounters _ _ _
  | .entersWithBanishedPlayCounter _ | .entersWithCounterMatching _ _ _ => true
  | .addToNextArcaneCard amount _ _ => amount.wfBool numSlots env hasX
  | .addToFirstDamageOfNextCard _ amount => decide (0 < amount)
  | .nextArcaneCardDestroysFrozenArsenal | .denyArcaneDamageIncreases => true
  | .grantInstantDiscardShield amount => decide (0 < amount)
  | .addDamageFromMatching amount _ _ => decide (0 < amount)
  | .addArcaneDamageFromMatching amount => amount.wfBool numSlots env hasX
  | .addEachPowerGain amount | .reduceNextAttackPowerGain amount
  | .improveAttackPowerGain amount _ => decide (0 < amount)
  | .grantKeyword _ | .suppressPhantasm | .suppressPhantasmOnFirstAttack _ | .suppressPhantasmOnFirstAttackSupertype _ | .goAgainUnlessDefendedByEqualPower
  | .firstAttackWithKeywordGoAgain _ _ _ | .firstPlayedAttackActionWithKeywordGoAgain _ | .grantKeywordAboveBasePower _ | .goAgainAtPower _ | .addPowerAtThreshold _ _ | .addPowerAboveBase _
  | .grantKeywordAtPower _ _
  | .goAgainAboveBaseMultiple _
  | .addSupertype _ | .addPowerBelowChainCount _ _
  | .forbidResponsesUnlessDefendedByEqualPower | .prohibitOpposingAnnouncementsOnYourTurn
  | .prohibitOpposingInstantsWhileAttackingOrOnStack => true
  | .grantTrigger _ cond body targets =>
    let slots := if targets.isEmpty then numSlots else targets.length
    targets.all (TargetSpec.wfBool slots) &&
      (match cond with | none => true | some c => c.wfBool slots) &&
      body.wfBool slots env hasX
  | .forbidDefendersDefenseGain
  | .modifyMatchingDefendersDefense _ _ | .modifyMatchingDefendersDefenseAtPower _ _ _
  | .modifyMatchingDefendersPower _ _ | .modifyCombatParticipantPower _ _ _
  | .protectControlledFromOpposingDestruction _ | .setOtherAttackBasePower _
  | .grantSpellvoid _ | .modifyControlledAttackDefenders _ _ _ | .wardByCounter _ | .wardByPitchCount _ _ | .wardWithCounter _ _ _ | .wardByTurn _ _
  | .nextPlayedCardBasePower _ | .nextPlayedCardPowerFromBase | .mayAttackAdditionalHero | .forbidWeaponEquip
  | .twoHandedSwordsAsOneHanded
  | .loseOwnedKeywordAtEndPhase _
  | .loseOwnedBaseProperty _ | .loseOwnedNames
  | .freezeOpposingArsenals
  | .halveBasePowerRoundedUp | .denyAttackKeyword _ | .putOnDeckBottomInsteadOfGraveyard | .putOnDeckBottomInsteadOfTop | .removeSelfInsteadOfGraveyard => true
  | .reduceOpposingActionPhaseDraw amount => 0 < amount
  | .banishInsteadOfActionPhaseDraw | .createTokensInsteadOfActionPhaseDraw _ | .replaceNextGoldAbilityDraw | .doubleGoFishTriggers => true
  | .discountPlayAttackingInfectedHero _ amount | .discountNextAttackTargetingHeroName _ amount
  | .discountNextCardPlayOrActivation _ amount | .discountNextActivation amount
  | .discountNextActivationSubtype _ amount =>
    decide (0 < amount)
  | .conditionalPower c _ | .conditionalKeyword c _ | .conditionalDefenderDefense c _ _ => c.wfBool numSlots
  | .loseAllAbilities | .cantPitchOrPlayBaseCost _ | .disableEquipmentActivations
  | .cantPlayGraveyardNamedDefenseReaction | .forbidDefenseReactionCardPlays
  | .extraBowInstantActivation | .extraArsenalWithFaceUpCard => true
  | .extraBowActivations count => decide (0 < count)
  | .cantGainGoAgain | .cantGainOwnedCardGoAgain | .cantGainAttackActionPower | .cantGainPower
  | .cantGainOwnOrReactionPower | .forbidOpponentWeaponAttacks | .forbidAttackingEffectController
  | .prohibitAttackActionBasePowerLE _ | .prohibitAttacksBasePowerLE _ | .allowActionCategory _
  | .limitActions _ | .limitNonAttackActionCards _ | .limitEachActionCardKind _ | .cantPitchColor _ => true
  | .cantDrawCards | .replaceNextOpposingGoldDraw | .cantGainLife | .preventLifeGain _ | .onlyPlayFromArsenal | .annexFaceUpArsenal | .onlyPlayWithSupertype _ | .cantPlayFromBanished
  | .cantCreateDiseaseTokens | .cantCreateTokenSubtype _ | .cantReceiveOpposingTokens
  | .forbidEffectDrawRevealSearch | .cantDrawDuringActionPhases => true
  | .waiveWeaponAttackBaseResources ordinal _ => decide (0 < ordinal)
  | .additionalWeaponAttack | .allowSecondWeaponAttack | .addPowerPerNonEquipmentDefender _
  | .addPowerPerEquipmentDefender _ | .addPowerPerDefenderWithPower _ _
  | .addPowerPerControlledPermanent _ _ | .addPowerIfOnlyAttackerEquippedMatching _ _ => true
  | .aurasAsWeapons _ _ _ _ | .wardAurasAsWeapons _ | .auraAttacksWithPowerCountersGoAgain => true
  | .doubleDamageToHero | .forbidDamagePrevention | .weaponDamageMayShatter | .suppressHitTriggers
  | .suppressAttackHitsOnHero | .suppressAttackActionHitTriggers | .suppressOpponentsAttackHitTriggers
  | .countsAsRunechant | .countsAsGold | .modifyPlayCostPerRunechant _ => true
  | .nextActivationMayTargetAnyBanished _ | .playOneMatchingFromBanished _ | .playableFromBanished | .playWateryGraveAfterColor _ | .firstWateryGravePlayGoAgain
  | .firstAttackActionOfSupertypePower _ _ | .unpreventableAttackActionByBasePower _ _ _
  | .firstAttackTargetingControllerPower _ | .fixedCombatValues
  | .firstNamedAttackCardGoAgain _ _ | .firstAttackSubtypeGoAgain _ _ | .denyNonAttackActionGoAgain
  | .firstArcaneCardBonusFromSourceDamage | .nextRunechantDamageUnpreventable | .denyArcanePreventionFromController | .denyPhysicalPreventionThisCombatChain
  | .damagePreventionRule (.denyAtLeast _)
  | .denyAttackGainedGoAgain | .endPhaseDamageFromControlledPermanents _ _ => true
  | .discountFirstCardWithPositiveCost amount => decide (0 < amount)
  | .discountFirstHeroActivationAfterSoulEntry name amount => !name.isEmpty && decide (0 < amount)

end

/-- Whether an extra-cost list declares `{x}` (binding `NumExpr.xValue`). -/
def hasXCost (ecs : List ExtraCostSpec) : Bool :=
  ecs.any fun ec => match ec.cost with
    | .payX | .destroyVariablePermanents _ | .tapVariablePermanents _ | .banishVariableFromSoul => true
    | _ => false

/-- Static well-formedness check for a `ModeSpec`. -/
def ModeSpec.wfBool (m : ModeSpec) (hasX : Bool) : Bool :=
  let numSlots := m.targets.length
  m.targets.all (TargetSpec.wfBool numSlots) &&
  m.body.wfBool numSlots [] hasX &&
  (m.onAttack.map (·.wfBool 0 [] false)).getD true

/-- Static well-formedness check for `EffectDef`, allowing inherited `hasX` from an enclosing
ability cost. Checks both direct targets/body and every per-mode `ModeSpec` (CR 5.1.2a). -/
def EffectDef.wfBool (ed : EffectDef) (inheritedHasX : Bool := false) (env : List VarId := []) (eventSlots : Nat := 0) : Bool :=
  let numSlots := ed.targets.length + eventSlots
  let hasX := inheritedHasX || hasXCost ed.extraCosts
  ed.extraCosts.all (fun ec => match ec.cond with | none => true | some c => c.wfBool numSlots) &&
  ed.permanentsInsteadOfResources.all (fun (_, count) => decide (0 < count)) &&
  (ed.additionalAttackTargets == 0 || (ed.modes.isEmpty && ed.targets.isEmpty &&
    match ed.extraCosts with
    | [{ cost := .payResources (_ + 1), optional := true, cond := none }] => true
    | _ => false)) &&
  (ed.attackHeroLimitByEquipped.isNone || (ed.additionalAttackTargets == 0 &&
    ed.modes.isEmpty && ed.targets.isEmpty && ed.extraCosts.isEmpty && ed.variablePlayTargets.isNone)) &&
  (ed.variablePlayTargets.isNone || hasX) &&
  (!ed.concealBanishedTargetsForSoulX || (hasX && ed.targets.isEmpty)) &&
  ed.countedModes.all (fun spec =>
    spec.repeatLimit > 0 && ed.extraCosts.isEmpty && ed.variablePlayTargets.isNone &&
      ed.targets.isEmpty && !ed.modes.isEmpty && ed.modes.all (fun mode =>
        mode.targets.length == 1 && ed.modes.head?.any (fun first => mode.targets == first.targets))) &&
  ed.activationInventoryBanishmentCost.all (fun minimum => decide (0 < minimum)) &&
  ed.activationDistinctBanishedActions.all (fun count =>
    decide (0 < count) && ed.targets.isEmpty && ed.modes.isEmpty) &&
  ed.targets.all (TargetSpec.wfBool numSlots) &&
  ed.body.wfBool numSlots env hasX &&
  ed.invalidActivationTargetEffect.all (·.wfBool 0 [] hasX) &&
  ed.onPayX.all (fun (_, body) => hasX && body.wfBool 0 [] true) &&
  ed.triggerModeCount.all (fun count => !ed.modes.isEmpty && ed.targets.isEmpty &&
    ed.modes.all (·.targets.isEmpty) && count.wfBool 0 [] false) &&
  ed.modes.all (fun m => m.wfBool hasX)

/-- Static well-formedness check for an ability that may read X from its played source. -/
def Ability.wfBool (ability : Ability) (sourceHasX : Bool := false) : Bool :=
  match ability with
  | .activated _ _ _ extraCosts cond _ effect =>
    let hasX := hasXCost extraCosts
    let variables := extraCosts.filterMap fun
      | { cost := .discardSelfAndAnyHandCards total, optional := false, cond := none } => some total
      | _ => none
    (match cond with | none => true | some c => c.wfBool effect.targets.length) &&
    effect.wfBool hasX variables
  | .triggered event _ ordinal cond effect =>
    let eventSlots := match event with
      | .onAnyHeroDrawDuringActionPhase | .onEachActionPhase => 1
      | _ => 0
    (match ordinal with | none => true | some k => decide (0 < k)) &&
    (match cond with | none => true | some c => c.wfBool effect.targets.length) &&
    (eventSlots == 0 || effect.targets.isEmpty) && effect.wfBool sourceHasX (eventSlots := eventSlots)
  | .static_ cond scope mod =>
    (match cond with | none => true | some c => c.wfBool 0) &&
    scope.wfBool 0 [] &&
    mod.wfBool 0 [] false
  | .replacement _ _ effect =>
    effect.wfBool false
  | .setupPermanent _ => true

/-- Static well-formedness check for a `CardFace`. -/
def CardFace.wfBool (f : CardFace) : Bool :=
  !f.name.isEmpty &&
  f.abilities.all (fun ability => ability.wfBool (f.xCostFactor > 0)) &&
  f.activationLimits.all (fun (index, count) =>
    count > 0 && (f.abilities[index]?).any (fun
      | .activated .. => true
      | _ => false)) &&
  (f.activationLimits.map Prod.fst) == (f.activationLimits.map Prod.fst).eraseDups &&
  match f.playEffect with
  | none => true
  | some ed => ed.wfBool (f.xCostFactor > 0)

/-- Static well-formedness check for a `CardDef` (front face and optional back/split faces). -/
def CardDef.wfBool (c : CardDef) : Bool :=
  !c.id.val.isEmpty &&
  c.front.wfBool &&
  (match c.back with | none => true | some b => b.wfBool) &&
  (match c.splitRight with | none => true | some r => r.wfBool)

/-- Static well-formedness proposition for a `CardDef`. -/
def CardDef.WF (c : CardDef) : Prop :=
  c.wfBool = true

instance CardDef.decidableWF (c : CardDef) : Decidable c.WF := by
  unfold CardDef.WF
  infer_instance

/-- `Effect.nop` is always statically well-formed. -/
theorem Effect.wfBool_nop (numSlots : Nat) (env : List VarId) (hasX : Bool) :
    Effect.nop.wfBool numSlots env hasX = true := rfl

/-- A well-formed `Effect.chooseOne` always has at least one mode. -/
theorem Effect.chooseOne_nonEmpty_of_wf {numSlots : Nat} {env : List VarId} {hasX : Bool}
    {modes : EffectList} {chooser : PlayerRef}
    (h : (Effect.chooseOne modes chooser).wfBool numSlots env hasX = true) :
    modes.isNonEmpty = true := by
  unfold Effect.wfBool at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

/-- An out-of-bounds target slot fails `ObjRef.wfBool`. -/
theorem ObjRef.wfBool_slot_false_of_ge {numSlots i : Nat} {env : List VarId}
    (h : numSlots ≤ i) :
    (ObjRef.slot i).wfBool numSlots env = false := by
  unfold ObjRef.wfBool
  simp only [decide_eq_false_iff_not]
  omega

/-- An unbound variable fails `NumExpr.wfBool`. -/
theorem NumExpr.wfBool_varVal_false_of_not_mem {numSlots : Nat} {env : List VarId} {hasX : Bool}
    {v : VarId} (h : env.contains v = false) :
    (NumExpr.varVal v).wfBool numSlots env hasX = false :=
  h

/-- Using `xValue` without an `ExtraCost.payX` declaration fails `NumExpr.wfBool`. -/
theorem NumExpr.wfBool_xValue_false (numSlots : Nat) (env : List VarId) :
    NumExpr.xValue.wfBool numSlots env false = false := rfl

end Fab

end
