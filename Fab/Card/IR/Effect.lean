module

public import Fab.Core.Cost
public import Fab.Card.IR.Filter

/-!
# Effect IR syntax (abilities, primitives, combinators, continuous mods)

Deeply embedded effect IR for Flesh and Blood cards (CR 1.7, 5.1, 6.0-6.6).
Uses `mutual` list types (`EffectList`, `DieBranchList`) instead of nested `List Effect`
so Lean v4.36 derives `DecidableEq` and `Repr` cleanly (design.md §7.1).
-/

@[expose] public section

namespace Fab

/-- Timing speed at which an activated ability can be activated (CR 5.2). -/
inductive ActivationSpeed where
  /-- Action speed: requires an Action Point during own Action Phase with empty stack. -/
  | action
  /-- Instant speed: playable whenever holding priority (CR 5.2). -/
  | instant
  /-- Attack Reaction speed: playable during Reaction Step as attacking player (CR 7.4). -/
  | attackReaction
  /-- Defense Reaction speed: playable during Reaction Step as defending player (CR 7.4). -/
  | defenseReaction
deriving DecidableEq, Repr

/-- Whether a resolving effect adds its source equipment directly or offers a choice first. -/
inductive SourceEquipmentDefense where
  /-- Offer the controller a choice before adding the equipment. -/
  | optional
  /-- Carry out the previously accepted optional defense. -/
  | accepted
  /-- Add the equipment without an additional player choice. -/
  | mandatory
deriving DecidableEq, Repr

/-- A condition on the attacking object at the moment a card becomes a defender (CR 7.0.5a). -/
inductive DefendCriterion where
  /-- The attacker played or activated a reaction on the current link. -/
  | attackerUsedReaction
  /-- The attacking hero dealt arcane damage during this turn. -/
  | attackerDealtArcane
  /-- The attacking player has played or created at least this many Auras this turn. -/
  | attackerAuraActivityGe (minimum : Nat)
  /-- The attack has the indicated keyword. -/
  | attackKeyword (keyword : KeywordInst)
  /-- The attack's effective power exceeds its base power. -/
  | attackAboveBasePower
  /-- The defending attack is above base power and has every listed keyword. -/
  | attackAboveBasePowerWithKeywords (keywords : List KeywordInst)
  /-- The attacker controls this many attacks with power above base power. -/
  | attackerControlsBoostedAttacks (minimum : Nat)
  /-- The attack's effective power is lower than its base power. -/
  | attackBelowBasePower
  /-- The opposing attack is from a hero, including attacks they make with a weapon. -/
  | attackByHero
  /-- The attack has this class or talent when it is defended. -/
  | attackSupertype (supertype : Supertype)
  /-- The attack is made with a weapon of the specified subtype. -/
  | attackWeaponSubtype (subtype : Subtype)
  /-- The attack has this color at the moment it was defended. -/
  | attackColor (color : ColorStrip)
deriving DecidableEq, Repr

/-- Printed characteristics that can fulfill a banishing Contract (CR 8.4.7, 8.5.39). -/
inductive ContractBanishFilter where
  /-- Match the banished card's public face against a card filter. -/
  | matching (filter : CardFilter)
  /-- Match either type of reaction. -/
  | reaction
  /-- Require a defense value no greater than this limit. -/
  | defenseAtMost (maximum : Int)
  /-- Require a card without a class or a talent. -/
  | noClassOrTalent
  /-- Require the owner to be infected when the card is banished. -/
  | infectedOwner
  /-- Require the name chosen for the specific source of this Contract. -/
  | chosenCardName
deriving DecidableEq, Repr

/-- The attacked hero that can fulfill a hit-based Contract (CR 8.4.7, 8.5.39). -/
inductive ContractHitFilter where
  /-- Require an infected opposing hero. -/
  | infected
  /-- Require the hit hero to have this supertype. -/
  | hasSupertype (supertype : Supertype)
  /-- Require the hit hero to be marked and to have this name or moniker. -/
  | markedHeroNamed (name : String)
deriving DecidableEq, Repr

/-- One requirement for other cards in the same group of declared defenses (CR 7.0.5e). -/
structure DefendingCompanion where
  /-- Characteristics of the other cards after they become defending. -/
  filter : CardFilter := .any
  /-- Whether the other cards must have been declared from hand. -/
  fromHand : Bool := false
  /-- How many other cards must satisfy this requirement. -/
  count : Nat := 1
deriving DecidableEq, Repr

/-- Restrict a delayed hit to the weapon chosen for the play. -/
inductive DelayedHitWeapon where
  /-- No restriction on weapon identity. -/
  | any
  /-- Resolve the weapon identity from this play's chosen weapon. -/
  | playTarget
  /-- The weapon declared in this public target slot. -/
  | targetSlot (slot : Nat)
  /-- Only this runtime weapon identity can satisfy the delayed trigger. -/
  | exact (weapon : ObjId)
deriving DecidableEq, Repr

/-- Select hits observed by a delayed effect and control whether it is consumed. -/
structure DelayedAttackHit where
  /-- Characteristics of the attack that actually hit. -/
  filter : CardFilter := .any
  /-- A hit on an Ally does not qualify when this is enabled. -/
  hitsHero : Bool := false
  /-- When present, the hit hero must have this talent. -/
  defenderTalent : Option Talent := none
  /-- The hit hero must have been Marked when hit. -/
  markedHeroOnly : Bool := false
  /-- Only the attacker's own delayed effect observes the hit when enabled. -/
  controllerOnly : Bool := true
  /-- Consume this effect on the first matching hit. -/
  once : Bool := true
  /-- Attribute this delayed damage to the attack that hit. -/
  damageFromAttack : Bool := false
  /-- Check the hit attack's power against its base as the delayed trigger resolves. -/
  requirePowerAboveBase : Bool := false
  /-- An optional identity restriction in addition to the attack filter. -/
  weapon : DelayedHitWeapon := .any
  /-- Also observe qualifying hits dealt by flicked Daggers. -/
  includeFlickedDaggers : Bool := false
deriving DecidableEq, Repr

/-- A property that must match an earlier card banished by the same source. -/
inductive BanishMatchingProperty where
  /-- The two cards have the same defined color. -/
  | color
  /-- The two cards share a name. -/
  | name
deriving DecidableEq, Repr

/-- Trigger condition for a triggered ability (CR 6.6). -/
inductive Trigger where
  /-- When this card is played (CR 5.1). -/
  | onPlay
  /-- Trigger when this permanent's controller completes a Fusion of the specified talent. -/
  | onTalentFusion (talent : Talent)
  /-- When the controller plays a card matching a filter. -/
  | onPlayCard (filter : CardFilter)
  /-- This player played the specified ordinal card with Boost during this turn. -/
  | onPlayNthBoostCard (ordinal : Nat)
  /-- The defending card observes its controller playing a matching card. -/
  | onPlayCardWhileDefending (filter : CardFilter)
  /-- Its controller plays a matching card while this source is attacking on an open link. -/
  | onPlayCardWhileAttacking (filter : CardFilter)
  /-- Observe an instant played by the attacker of the current, unresolved combat link. -/
  | onPlayInstantOnActiveAttackLink
  /-- Observe the first paid card of this supertype during another player's turn. -/
  | onFirstOffTurnPlayWithSupertype (supertype : Supertype)
  /-- An opponent played their first card or ability this turn during another player's turn. -/
  | onOpponentFirstOffTurnPlay
  /-- An opponent activated their first ability this turn during another player's turn. -/
  | onOpponentFirstOffTurnAbility
  /-- The controller opted (Blaze, Firemind). -/
  | onOpt
  /-- Another hero destroys a card they do not control (Theryon). -/
  | onOtherHeroDestroysNotOwned
  /-- Observe the controller's indicated non-attack action card paid this turn. -/
  | onPlayNthNonAttackAction (ordinal : Nat)
  /-- The controller finished paying to play a card with an arcane damage effect. -/
  | onPlayArcaneCard
  /-- The controller finished paying to play an attack action card with sufficient base power. -/
  | onPlayAttackWithBasePower (minimum : Int)
  /-- The controller played a card with at least this much power at payment. -/
  | onPlayCardWithPowerAtLeast (minimum : Int)
  /-- A player completed their first reaction card play on this attack's chain link. -/
  | onFirstReactionCardPlay
  /-- An opponent finished paying for an attack reaction card or ability (CR 7.4.2a). -/
  | onOpposingAttackReaction
  /-- A defense reaction was played or activated on this attack's link. -/
  | onDefenseReactionOnAttackLink
  /-- The attacking hero played or activated a reaction on the link this card defends. -/
  | onAttackerReactionWhileDefending
  /-- When this attacking object's link starts its Reaction Step (CR 7.4). -/
  | onStartOfOwnReactionStep
  /-- An attack controlled by this source's controller gained exactly one power in the Reaction Step. -/
  | onControlledAttackGainsOnePowerInReaction
  /-- When this attacks (CR 7.2). -/
  | onAttack
  /-- Trigger when this object attacks or when it leaves the arena. -/
  | onAttackOrLeaveArena
  /-- The source has the indicated effective keyword as it becomes attacking. -/
  | onAttackWithKeyword (keyword : KeywordInst) (heroOnly : Bool := false)
  /-- When this hits (CR 7.5). -/
  | onHit
  /-- When this hits a hero specifically (CR 7.5). -/
  | onHitHero
  /-- The attack dealt damage to an Ally. -/
  | onHitAlly
  /-- While above base power, this has a hit trigger, optionally limited to heroes (CR 7.5). -/
  | onHitAboveBasePower (heroOnly : Bool)
  /-- This hits a hero with at least the specified live power. -/
  | onHitHeroAtPower (minimum : Nat)
  /-- This hits a hero. Its power must exceed base power only when the trigger resolves. -/
  | onHitHeroCheckPower
  /-- An opposing hero was hit on the link on which this source is the attacking card. -/
  | onHeroHitOnSourceLink
  /-- An object of this subtype owned by the source's controller hit a hero on the same chain. -/
  | onOwnedSubtypeHitHeroOnChain (subtype : Subtype)
  /-- An owned source of this subtype hits a hero. -/
  | onOwnedSubtypeHitHero (subtype : Subtype)
  /-- The controller became the source's demi-hero face. -/
  | onBecomeDemiHero
  /-- Blood Debt reduces the controller's life to exactly this amount. -/
  | onBloodDebtLifeThreshold (life : Nat)
  /-- A card is put into the controller's banished zone. -/
  | onCardInOwnBanishment
  /-- A controlled attack has won its first wager. -/
  | onControlledAttackFirstWagerWin
  /-- The controller's hero won a wager (CR 8.5.46a). -/
  | onWagerWin
  /-- The controller paid a Beat Chest cost (CR 8.3.33). -/
  | onBeatChest
  /-- The controller gained control of an opponent's Gold token. -/
  | onStealGold
  /-- A controlled attack declares a wager. -/
  | onControlledAttackWagers
  /-- When this attack deals at least 4 damage to a hero (CR 8.4.2). -/
  | onCrush
  /-- General damage threshold trigger: deals at least `minDmg` damage. -/
  | onDealDamage (minDmg : Nat) (toHero : Bool)
  /-- The source dealt positive damage to the defending hero of its combat link for the first time. -/
  | onFirstDamageToDefendingHero
  /-- The first event in which this source deals positive damage to any hero. -/
  | onFirstDamageToHero
  /-- The source dealt positive damage to a hero with this talent. -/
  | onDealDamageToHeroWithTalent (talent : Talent)
  /-- Observe a damage event to a hero whose equipment count is at most the damage dealt. -/
  | onDealDamageAtLeastEquipment
  /-- Observe a positive damage event caused by this card to an opposing hero. -/
  | onDealDamageToOpponent
  /-- This living permanent deals or receives positive damage. -/
  | onThisDealsOrReceivesDamage
  /-- When this defends (CR 7.3). -/
  | onDefend
  /-- The controller used Protect to defend another hero. -/
  | onProtectAnotherHero
  /-- This card is the sole card in the event adding it to the chain as a defender. -/
  | onDefendAlone
  /-- When the combat chain closes (CR 7.7). -/
  | onChainClose
  /-- The chain closes while this defends an attack of at most the specified power. -/
  | onChainCloseDefendingPowerAtMost (maximum : Nat)
  /-- When this object's chain link resolves (CR 7.6.2). -/
  | onChainLinkResolves
  /-- When this object moves away from the combat chain (CR 7.7.5). -/
  | onLeaveCombatChain
  /-- When this enters the arena (CR 3.0.5). -/
  | onEnterArena
  /-- Whenever an aura card leaves the controller's graveyard. -/
  | onAuraLeavesGraveyard
  /-- A permanent matching the filter entered the arena under this source's controller. -/
  | onControlledPermanentEnters (filter : CardFilter)
  /-- The crowd cheers or boos this ability's controller. -/
  | onCrowdResponse (response : CrowdResponse)
  /-- This card has just been equipped to an equipment or weapon zone (CR 8.5.41). -/
  | onEquipped
  /-- The card was equipped from a zone other than a graveyard. -/
  | onEquippedOutsideGraveyard
  /-- When this card is put into arsenal face up or is turned face up there. -/
  | onArsenalFaceUp
  /-- When this card is moved into arsenal face up, without turning up in place. -/
  | onPlacedFaceUpIntoArsenal
  /-- An arrow was put face up into the controller's arsenal from their deck. -/
  | onArrowLoadedFromDeck
  /-- An activated ability or action card effect put this card face up from its owner's deck. -/
  | onDeckMoveFaceUp
  /-- When this leaves the arena (CR 3.0.5). -/
  | onLeaveArena
  /-- This Ally permanent ceased to exist (CR 8.2.8a). -/
  | onDeath
  /-- A matching Ally permanent died. The resolving ability may first banish its graveyard object. -/
  | onControlledAllyDeath (filter : CardFilter) (banishFaceDown : Bool := false)
  /-- An Ally currently attacking under the controller dies. -/
  | onControlledAttackingAllyDies
  /-- Phantasm destroys an attack action card under the controller. -/
  | onControlledAttackActionDestroyedByPhantasm
  /-- An Illusionist attack controlled by this object's controller was destroyed by Phantasm. -/
  | onControlledIllusionistAttackDestroyedByPhantasm
  /-- When this is destroyed (CR 1.10). -/
  | onDestroy
  /-- An attack destroyed this Runechant to pay its Usurp cost (CR 8.3.49). -/
  | onUsurped
  /-- When this goes from having counters of the specified kind to having none (CR 6.6.5c). -/
  | onCountersEmptied (kind : CounterKind)
  /-- When this is banished (CR 3.3). -/
  | onBanish
  /-- The controller successfully transcended a card. -/
  | onControllerTranscends
  /-- This card was banished from a hand or deck and arrived face up (CR 6.6.5, 8.5.1). -/
  | onBanishedFromHandOrDeck
  /-- A face-up card with the name chosen by this installed source is banished. -/
  | onChosenNameBanished
  /-- A card with at least this power entered the controller's banished zone (CR 3.0.7a). -/
  | onCardEnteredBanishedAtPower (minimum : Nat)
  /-- A face-up card matching the filter moved from the controller's deck to their banished zone. -/
  | onDeckCardBanished (filter : CardFilter)
  /-- This source's own effect banishes a face-up card matching any supplied filter. -/
  | onThisBanishesCard (filters : List CardFilter)
  /-- The source banishes a card that matches a different card already banished by that source. -/
  | onThisBanishesMatchingCard (property : BanishMatchingProperty)
  /-- When this is pitched, as on Heart of Fyendal (CR 1.14.3). -/
  | onPitch
  /-- The source itself was discarded (CR 3.10). -/
  | onSelfDiscard
  /-- The source itself was discarded by an instruction that specifies a random choice. -/
  | onSelfDiscardAtRandom
  /-- This card was discarded as part of paying for a card matching the filter. -/
  | onSelfDiscardToPayFor (filter : CardFilter)
  /-- The source's controller pitched a matching public card (CR 1.14.3, 6.6.5). -/
  | onControlledPitch (filter : CardFilter)
  /-- The hero won a clash by revealing this particular card (CR 8.5.45a). -/
  | onWinClashRevealing
  /-- Whenever the controller pays the additional cost of Boost (CR 8.3.9). -/
  | onBoost
  /-- The controller paid Boost for an attack action card, even if it did not gain Go Again. -/
  | onBoostAttack
  /-- The source card is banished to pay another card's Boost cost (CR 8.3.9). -/
  | onBanishedForBoost
  /-- Observe the controller banishing a matching card to pay a Boost cost. -/
  | onBoostBanishMatching (filter : CardFilter)
  /-- Observe a matching sub-card being put under the source. -/
  | onMatchingSubcardAttached (filter : CardFilter)
  /-- This card transforms into or from an Evo with a different name. -/
  | onTransformDifferentEvo
  /-- The source card becomes a new object in its owner's graveyard (CR 6.6). -/
  | onEnterGraveyard
  /-- This card entered the graveyard from a zone other than the combat chain. -/
  | onEnterGraveyardOutsideCombat
  /-- An opponent-controlled effect put this card into its owner's graveyard. -/
  | onEnterGraveyardByOpponentEffect
  /-- A defending card enters its controller's graveyard from the arena. -/
  | onDefendingGraveyardEntry
  /-- Whenever controller discards a card matching `f` (Rhinar, Romping Club). -/
  | onDiscard (f : CardFilter) (duringActionPhase : Bool)
  /-- The source's controller discarded a matching card at random. -/
  | onDiscardAtRandom (filter : CardFilter)
  /-- At the start of controller's turn (Fyendal's Spring Tunic). -/
  | onStartOfTurn
  /-- At the start of its owner's turn while this instance is in their graveyard. -/
  | onStartOfTurnInGraveyard
  /-- At the start of the owner's turn while this card is face down in arsenal. -/
  | onStartOfTurnFaceDownInArsenal
  /-- The owner may generate this trigger while the equipment is face down at their start phase. -/
  | onOptionalStartOfTurnFaceDownEquipped
  /-- The owner may reveal face-down equipment when a qualifying attack hits their hero. -/
  | onOptionalHitFaceDownEquipped (criterion : DefendCriterion)
  /-- The source changed from face-down to face-up while equipped. -/
  | onEquippedTurnedFaceUp
  /-- At the start of a turn taken by one of the controller's opponents (CR 4.2.2). -/
  | onOpponentStartOfTurn
  /-- At the beginning of controller's action phase (Guardian Auras, Seismic Surge). -/
  | onStartOfActionPhase
  /-- At the beginning of every hero’s action phase. -/
  | onEachActionPhase
  /-- At the beginning of controller's end phase (Dawnblade, Blood Debt). -/
  | onStartOfEndPhase
  /-- At the start of any player's end phase. -/
  | onEachEndPhase
  /-- Whenever a hero reveals one or more cards in a single event (CR 1.9.3). -/
  | onHeroReveals
  /-- An opponent draws one or more cards as one event during an action phase. -/
  | onOpponentDrawsInActionPhase
  /-- The controller draws cards as one event with an action card as the source. -/
  | onDrawFromActionCard
  /-- One trigger for each card the controller draws during their own action phase. -/
  | onDrawDuringOwnActionPhase
  /-- The controller draws a card during an action phase, including an opponent's. -/
  | onDrawDuringActionPhase
  /-- Whenever any hero draws one card during an action phase. -/
  | onAnyHeroDrawDuringActionPhase
  /-- At the start of any end phase, affect each hero with enough matching pitch cards. -/
  | onEachEndPhaseWithPitch (filter : CardFilter) (minimum : Nat)
  /-- When an attack action card you control hits (Katsu). -/
  | onAttackActionHit
  /-- An attack controlled by this object’s controller hits a hero (CR 7.5.3). -/
  | onControlledAttackHitsHero
  /-- A controlled source hits an opposing hero who was marked before the hit. -/
  | onControlledHitMarkedHero
  /-- An attack with this subtype from a source the controller controls becomes attacking. -/
  | onControlledAttackWithSubtype (subtype : Subtype)
  /-- An attack controlled by this object's controller becomes attacking. -/
  | onControlledAttack
  /-- An attack controlled by this object's controller selects a particular hero. -/
  | onControlledAttackAgainstHero
  /-- The controller reaches the specified attack ordinal this turn. -/
  | onControlledAttackOrdinal (ordinal : Nat)
  /-- When a controlled attack action card with this supertype hits. -/
  | onAttackActionHitWithSupertype (kind : Supertype)
  /-- A controlled attack action card of this supertype hits a hero. -/
  | onAttackActionHitHeroWithSupertype (kind : Supertype)
  /-- The controlling hero was actually dealt positive damage after prevention. -/
  | onControllerDamaged
  /-- This object successfully prevented arcane damage. -/
  | onPreventArcaneDamage
  /-- The controller was dealt damage by an opposing hero for the first time this turn. -/
  | onFirstOpposingHeroDamageThisTurn
  /-- The controller dealt damage or damage was dealt to their hero. -/
  | onControllerDealsOrReceivesDamage
  /-- The source's controller dealt positive damage to a hero or living permanent. -/
  | onControllerDealsDamage
  /-- A hero dealt enough damage to reduce another hero's positive life to zero. -/
  | onHeroDealsLethalDamage
  /-- The controller gained positive life during their own turn (CR 2.5). -/
  | onControllerGainsLifeDuringOwnTurn
  /-- The controller's final result on a die is within this inclusive interval. -/
  | onDieResult (minimum maximum : Nat)
  /-- The controlling hero loses life during their own turn, including from damage. -/
  | onControllerLosesLifeDuringOwnTurn
  /-- A controlled source actually dealt positive damage to an opposing hero. -/
  | onControlledSourceDamagesOpponent
  /-- The controller dealt arcane damage for the first time this turn, including to an ally. -/
  | onFirstArcaneDamageThisTurn
  /-- The controller dealt damage to an opposing hero for the first time this turn. -/
  | onFirstDamageToOpposingHeroThisTurn
  /-- A controlled source deals exactly the indicated damage to an opposing hero. -/
  | onControlledSourceDamagesOpponentFor (amount : Nat)
  /-- Observe damage to an opposing hero from a controlled card satisfying the filter. -/
  | onControlledCardDamagesOpponent (filter : CardFilter)
  /-- A controlled arena object matching any filter was destroyed. Optionally move the
  same card from its destination into soul when the trigger resolves. -/
  | onControlledDestroyed (filters : List CardFilter) (toSoul : Option CardFilter := none)
  /-- The source or a matching permanent its controller controls is destroyed. -/
  | onSelfOrControlledDestroyed (filter : CardFilter)
  /-- The first destruction this turn of a matching arena card the source's controller controls. -/
  | onFirstControlledDestroyed (filter : CardFilter)
  /-- The observing player first destroys an arena object matching the filter this turn. -/
  | onFirstDestroyedByController (filter : CardFilter)
  /-- This is defending a live attack of at least the specified power without the named supertype. -/
  | onDefendingAttackAtLeast (minimum : Nat) (excluded : Supertype)
  /-- When a weapon attack you control hits (Dorinthea, Refraction Bolters). -/
  | onWeaponAttackHit
  /-- A controlled weapon matching this filter hit during the Damage Step. -/
  | onControlledWeaponHitMatching (filter : CardFilter)
  /-- A weapon attack made by the controller hit, matching the source weapon. -/
  | onControlledWeaponAttackHitMatching (filter : CardFilter)
  /-- An attack of the given subtype controlled by the ability's controller hit. -/
  | onAttackHitWithSubtype (subtype : Subtype)
  /-- A matching weapon attack gains the indicated keyword. -/
  | onWeaponAttackGainsKeyword (filter : CardFilter) (keyword : KeywordInst)
  /-- The controller declares an attack with a matching weapon. -/
  | onWeaponAttack (filter : CardFilter)
  /-- When you play an attack action card or activate a weapon attack (Quicken). -/
  | onPlayAttackOrWeapon
  /-- When the controller plays an attack action card. -/
  | onPlayAttackAction
  /-- This hero creates the indicated token. -/
  | onCreateToken (card : CardId)
  /-- The controller creates their first Gold token of the turn from an effect they control. -/
  | onFirstGoldFromOwnEffect
  /-- When the first action card of its kind (attack or non-attack) is played from banishment. -/
  | onFirstActionOfKindPlayedFromBanishment
  /-- The controller pays to play any card from their banished zone. -/
  | onPlayCardFromBanished
  /-- When the controller plays a card with a Contract ability. -/
  | onPlayContractCard
  /-- When the controller plays a card from their hand. -/
  | onPlayCardFromHand
  /-- A Trap controlled by this ability's controller produced a trigger. -/
  | onControlledTrapTriggered
  /-- When an attack action card you control is the `minLink`-th or higher chain link in a row to hit (Mask of Momentum). -/
  | onConsecutiveHitLink (minLink : Nat)
  /-- Whenever controller charges their hero's soul (MON: Boltyn). -/
  | onCharge
  /-- This card was put into its owner's soul by a Charge instruction (CR 8.5.29). -/
  | onChargedToSoul
  /-- A card has entered the controller's soul, including outside of Charge. -/
  | onCardEnteredSoul
  /-- A matching card entered the controller's soul, optionally only during an action phase. -/
  | onMatchingCardEnteredSoul (filter : CardFilter) (actionPhaseOnly : Bool := false)
  /-- When the controller activates and pays for a weapon attack. -/
  | onActivateWeaponAttack
  /-- When this defends and the attack meets the event-time criterion. -/
  | onDefendAttack (criterion : DefendCriterion)
  /-- This became defending simultaneously with other cards satisfying the requirements (CR 7.0.5e). -/
  | onDefendTogether (requirements : List DefendingCompanion)
  /-- At least one card in the same defense event matches the filter (CR 7.0.5e). -/
  | onDefendedBy (filter : CardFilter)
  /-- At least one card from hand joined this attack's link in a single defense event. -/
  | onDefendedFromHand
  /-- Trigger once for each matching defender newly added to this attack's link. -/
  | onEachDefendingCard (filter : CardFilter := .any)
  /-- A matching attack you control is defended by at least one card from hand in the same event. -/
  | onControlledAttackDefendedFromHand (filter : CardFilter)
  /-- The number of cards defending this attack reaches the specified minimum (CR 6.6.5c). -/
  | onDefendedThreshold (minimum : Nat)
  /-- The controller of this permanent has no cards in their soul. -/
  | onOwnSoulEmpty
  /-- A card defending this attack has more defense than the attack's power (CR 6.6.5c). -/
  | onDefendedAbovePower
  /-- A face-up attacking card's controller fulfills its Contract by banishing an opposing card. -/
  | onCompleteBanishContract (criterion : ContractBanishFilter)
  /-- A Contract functional while its source is defending. -/
  | onCompleteDefendingBanishContract (criterion : ContractBanishFilter)
  /-- The source attacks a hero (CR 7.2.3). -/
  | onAttackHero
  /-- The controller fulfills a Contract by hitting a qualifying hero. -/
  | onCompleteHitContract (criterion : ContractHitFilter)
  /-- When the controller finishes paying for any activated ability. -/
  | onActivateAbility
  /-- An activation paid by the controller came from a matching card. -/
  | onActivateAbilityFrom (filter : CardFilter)
  /-- The controller completed their indicated Crank event of the current turn. -/
  | onCranked (ordinal : Nat)
  /-- A player finished paying one of this object's activated abilities. -/
  | onSelfActivateAbility
  /-- This object paid for the indicated ability by pitching one or more matching cards. -/
  | onSelfActivateAbilityMatchingPitch (abilityIndex : Nat) (filter : CardFilter)
  /-- A distinct Contract of this controller was completed (CR 8.5.39). -/
  | onContractCompleted
  /-- A player fulfilled a Contract to create Diseases for opposing heroes. -/
  | onCompleteDiseaseCreationContract
  /-- The source's own Fragment triggered layer resolved (CR 8.3.43a). -/
  | onFragment
deriving DecidableEq, Repr

/-- Applicable talents and whether a Fusion requires all of them (CR 8.3.17). -/
structure FusionRequirement where
  /-- Source-card talents that can contribute to the cost. -/
  talents : List Talent
  /-- Every talent must be present when true. Otherwise any one is sufficient. -/
  requiresAll : Bool
deriving DecidableEq, Repr

/-- Criteria for one category of permanent payable as an additional cost. -/
structure PermanentCostFilter where
  /-- Characteristics required of the permanent. -/
  filter : CardFilter
  /-- Require a physical or created card, excluding token objects regardless of type. -/
  requiresCardObject : Bool := false
deriving DecidableEq, Repr

/-- Additional or activation cost (CR 1.14, 5.1.5). -/
inductive ExtraCost where
  /-- Destroy the source permanent (equipment / item activation cost). -/
  | destroySelf
  /-- Destroy a physical card under the activating permanent (CR 3.0.14). -/
  | destroySubcard
  /-- Banish a physical card held under the source permanent. -/
  | banishSubcard
  /-- Destroy a chosen set of controlled permanents (CR 5.1.5, 5.1.9). -/
  | destroyPermanent (filter : CardFilter) (count : Nat)
  /-- Banish another controlled permanent that has no counter of the indicated kind. -/
  | banishControlledPermanent (filter : CardFilter) (withoutCounter : CounterKind)
  /-- Destroy exactly X chosen matching permanents controlled by the payer. -/
  | destroyVariablePermanents (filter : CardFilter)
  /-- Tap exactly X chosen untapped permanents controlled by the payer. -/
  | tapVariablePermanents (filter : CardFilter)
  /-- Optionally destroy any number of controlled permanents matching any of the filters. -/
  | destroyAnyPermanents (filters : List PermanentCostFilter)
  /-- Destroy matching controlled permanents and/or discard matching cards, with the same limit for each zone.
  A mandatory cost selects exactly one object across the zones. -/
  | destroyOrDiscard (filter : CardFilter) (perZoneLimit : Nat) (modeCap : Nat := 0)
  /-- Remove counters from controlled objects instead of paying the printed resource cost. -/
  | countersInsteadOfResources (filter : CardFilter) (kind : CounterKind) (count : Nat)
  /-- Turn a selected face-down card in the controller’s arsenal face up. -/
  | turnArsenalFaceUp
  /-- Turn a matching face-down card in the payer’s arsenal face up. -/
  | turnMatchingArsenalFaceUp (filter : CardFilter)
  /-- Turn the source equipment face up as part of this activation's payment. -/
  | turnSelfFaceUp
  /-- Add one resource to the activation cost for each controlled permanent of this card ID. -/
  | resourcePerControlledPermanent (card : CardId)
  /-- Pay one resource for each Runechant currently controlled, including special Runechants. -/
  | resourcePerRunechant
  /-- Discard `n` cards at random from controller's hand (Brute cards). -/
  | discardRandom (n : Nat)
  /-- Banish a random sample of the payer's graveyard or hand (CR 5.1.8). -/
  | banishRandom (count : Nat) (fromHand : Bool := false)
  /-- Choose and discard `n` cards matching `f` from hand. -/
  | discardChoice (f : CardFilter) (n : Nat)
  /-- Put a card from hand on the bottom of deck (Enlightened Strike). -/
  | putHandCardOnDeckBottom
  /-- Put a card from hand or arsenal on the bottom of the deck as an activation cost. -/
  | putHeldCardOnDeckBottom
  /-- Put a chosen group of cards from hand and arsenal on the bottom as an activation cost. -/
  | putHeldCardsOnDeckBottom (count : Nat)
  /-- Put a chosen hand card at this deck position as a play cost. -/
  | putHandCardAtDeckIndex (preceding : Nat)
  /-- Move this card to its owner's deck and optionally shuffle as part of the activation cost. -/
  | putSelfOnDeckBottom (shuffleAfter : Bool := false)
  /-- Put a card from arsenal on the bottom of the deck, optionally requiring a face-down card. -/
  | putArsenalCardOnDeckBottom (faceDownOnly : Bool := false)
  /-- Put a chosen hand card on top of the deck as a play cost. -/
  | putHandCardOnDeckTop
  /-- Banish one card selected from the payer's hand face down (CR 3.3, 5.2.2b). -/
  | banishHandCardFaceDown
  /-- Banish one matching card from the payer's hand face up. -/
  | banishHandCard (filter : CardFilter)
  /-- Banish any number of matching hand cards, optionally scheduling their return this end phase. -/
  | banishMatchingHand (filter : CardFilter) (returnAtEndPhase : Bool := false)
  /-- Choose the order in which to banish every card left in the payer's hand after paying assets. -/
  | banishEntireHand
  /-- Create a token as part of paying for an activated ability. -/
  | createToken (token : CardId)
  /-- Reveal a card from hand matching `f` (Demolition Crew, Flock of the Feather Walkers). -/
  | revealHandCard (f : CardFilter)
  /-- Reveal matching hand cards whose combined power meets the given threshold. -/
  | revealHandCardsForPower (filter : CardFilter) (minimum : Nat)
  /-- Reveal the hand cards chosen for a multi-talent Fusion (CR 8.3.17). -/
  | fusion (requirement : FusionRequirement)
  /-- An optional one-talent Fusion that reveals exactly one card (CR 8.3.17). -/
  | singleFusion (talent : Talent)
  /-- Banish `n` cards matching `f` from controller's graveyard (Nimble Strike, Regurgitating Slog). -/
  | banishFromGraveyard (f : CardFilter) (n : Nat)
  /-- Banish exactly X chosen matching cards from the payer's graveyard. -/
  | banishVariableFromGraveyard (filter : CardFilter)
  /-- Banish `n` chosen cards from the payer's Soul. -/
  | banishCardsFromSoul (n : Nat)
  /-- Banish the declared number X of soul cards to activate this ability, including zero. -/
  | banishVariableFromSoul
  /-- Banish the specified number of cards of each stated color from the payer's graveyard. -/
  | banishGraveyardColors (colors : List (ColorStrip × Nat))
  /-- Banish a positive number of cards chosen from the payer's soul. -/
  | banishChosenCardsFromSoul
  /-- Remove `n` counters of kind `k` from the source object (Fyendal's Spring Tunic). -/
  | removeCounters (k : CounterKind) (n : Nat)
  /-- Remove X counters of this kind from the source as a variable additional cost. -/
  | removeCountersX (k : CounterKind)
  /-- Remove counters from a chosen controlled permanent or the attacking card. -/
  | removeCountersFrom (filter : CardFilter) (kind : CounterKind) (amount : Nat) (attacking : Bool := false)
  /-- Put `n` counters of the specified kind on the activation source (CR 5.2.2b). -/
  | addCounters (kind : CounterKind) (n : Nat)
  /-- Pay `n` additional generic resources `{r}` (Staunch Response). -/
  | payResources (n : Nat)
  /-- Pay `{x}` generic resources, binding `NumExpr.xValue` (Lord of Wind). -/
  | payX
  /-- Tap the source permanent to pay for its ability (CR 8.5.55). -/
  | tapSource
  /-- Pay by creating a delayed trigger that destroys the source at combat close. -/
  | destroySelfOnCombatClose
  /-- Pay by scheduling destruction when the resulting attack link resolves. -/
  | destroySelfOnAttackLinkResolution
  /-- Tap the activating player's hero to pay for this ability (CR 8.5.55). -/
  | tapHero
  /-- Tap or untap one chosen matching permanent the activating player controls (CR 8.5.55-56). -/
  | setPermanentTapped (filter : CardFilter) (tapped : Bool)
  /-- Discard the source from its owner's hand (CR 1.7.4b, 3.10). -/
  | discardSelf
  /-- Discard the source and any other hand cards, binding their combined base defense. -/
  | discardSelfAndAnyHandCards (defenseTotal : VarId)
  /-- Banish the source from its owner's hand, face-up. -/
  | banishSelfFromHand
  /-- Banish the source card from the arena, face up, as an activation cost. -/
  | banishSelf
  /-- Charge the player's soul with a chosen hand card (CR 8.5.29). -/
  | chargeHandCard
  /-- Charge any number of cards from hand for one play. -/
  | chargeAnyNumber
  /-- Cure one Disease controlled by the opposing hero controlling the declared attack. -/
  | cureOpposingDisease
deriving DecidableEq, Repr

/-- Specification of an additional cost on a card or activated ability (CR 5.1.5). -/
structure ExtraCostSpec where
  /-- The additional cost to pay. -/
  cost : ExtraCost
  /-- Whether paying this additional cost is optional ("you may ..."). -/
  optional : Bool := false
  /-- Optional condition gating when this additional cost applies (e.g., Lord of Wind Combo). -/
  cond : Option Condition := none
deriving DecidableEq, Repr

/-- Additional payments that can qualify a later attack for a prepared effect. -/
inductive AttackCostKind where
  /-- Successfully paid a Fusion reveal. -/
  | fusion
  /-- Successfully charged a card to play the attack. -/
  | charge
  /-- Successfully paid a Boost banishment. -/
  | boost
  /-- Successfully played from banishment using Rune Gate. -/
  | runeGate
deriving DecidableEq, Repr

/-- Scope to which a continuous modification applies (CR 6.2-6.3). -/
inductive ModScope where
  /-- The source object itself. -/
  | self_
  /-- A specific object reference (e.g., target slot 0 or `currentAttack`). -/
  | obj (ref : ObjRef)
  /-- The paid attack layer bound to an attack-play trigger at runtime (CR 6.6.5). -/
  | paidAttack (id : ObjId)
  /-- The card whose completed play caused this triggered ability or effect. -/
  | playedCard
  /-- The weapon or permanent that produced the attack whose defend event triggered the effect. -/
  | triggerAttackSource
  /-- Attacks made with the weapon that has this static ability (CR 1.4.3). -/
  | sourceWeaponAttacks
  /-- The exact permanent to which this card binds. -/
  | boundPermanent
  /-- Every attack from the weapon declared in the card's target slot. -/
  | targetedWeaponAttacks
  /-- Attacks made with the declared weapon. -/
  | attacksWithWeapon (weapon : ObjRef)
  /-- The next card matching `f` played by controller during the duration. -/
  | nextCardPlayed (f : CardFilter)
  /-- Defending cards controlled by a particular hero. -/
  | controlledDefenders (player : PlayerRef) (filter : CardFilter)
  /-- Affect the actions of every hero. -/
  | allHeroes
  /-- The controller's next attack action card played from their arsenal. -/
  | nextAttackCardFromArsenal (filter : CardFilter)
  /-- The next attack matching `f` made by controller during the duration. -/
  | nextAttack (f : CardFilter)
  /-- The next attack sourced by the referenced permanent, regardless of its controller. -/
  | nextAttackFromPermanent (source : ObjRef)
  /-- Modify the current attacker's next attack this turn. -/
  | nextAttackByActiveAttacker
  /-- The controller's next attack that targets a hero with the specified class. -/
  | nextAttackTargetingHeroClass (class_ : ClassType)
  /-- The next `count` matching attacks made by the controller within the duration. -/
  | nextAttacks (f : CardFilter) (count : Nat)
  /-- A cost modification for the next `count` matching card plays by the controller. -/
  | nextCardCosts (f : CardFilter) (count : Nat)
  /-- The next attack played with the specified additional payment. -/
  | nextAttackWithCost (kind : AttackCostKind)
  /-- Every attack matching `f` made by controller during the duration. -/
  | allAttacks (f : CardFilter)
  /-- Attacks that choose the specified player as their recipient. -/
  | attacksTargetingHero (p : PlayerRef)
  /-- Attacks of one specific hero against a second hero. -/
  | attacksByPlayerTargetingHero (attacker target : PlayerRef)
  /-- All live attacks on the current combat chain, including earlier links. -/
  | chainAttacks
  /-- All live attacks controlled by a player opposing this effect's controller. -/
  | opposingAttacks
  /-- Apply to currently attacking cards, matching the filter by base power. -/
  | attackingCards (filter : CardFilter) (controllerOnly : Bool := true)
  /-- The controller's nth attack matching any listed subtype since the start of the turn. -/
  | attackSubtypeOrdinal (ordinal : Nat) (subtypes : List Subtype)
  /-- The controller's currently active attacks that match this filter. -/
  | liveAttacks (filter : CardFilter) (controllerOnly : Bool := true)
  /-- Paid attacks that were face up in arsenal when announced. -/
  | allFaceUpArsenalAttacks (f : CardFilter)
  /-- The specified attack of this controller in each turn, counting weapons and attack cards. -/
  | attackOrdinal (ordinal : Nat)
  /-- The next card matching `f` controller defends with during the duration (Flic Flak). -/
  | nextDefend (f : CardFilter)
  /-- All matching cards in the affected hero's next matching defense event. -/
  | nextDefendGroup (player : PlayerRef) (filter : CardFilter)
  /-- The affected hero's next individual defending card that meets the filter. -/
  | nextMatchingDefender (player : PlayerRef) (filter : CardFilter)
  /-- All cards/objects matching `f` controlled by player `p` (Forged for War, Stonewall Confidence). -/
  | allMatching (p : PlayerRef) (f : CardFilter)
  /-- Cards matching the filter regardless of their controller. -/
  | allMatchingCards (f : CardFilter)
  /-- Cards controlled by an opponent that match the filter. -/
  | allOpposingMatchingCards (f : CardFilter)
  /-- Cards owned by a given player, regardless of their current controller. -/
  | allOwnedMatchingCards (p : PlayerRef) (f : CardFilter)
  /-- All arena objects of the given type and optional subtype controlled by `p` at resolution. -/
  | arenaObjectsOfType (p : PlayerRef) (kind : CardType) (subtype : Option Subtype := none)
  /-- Player `p`'s hero (Helm of Isen's Peak, Crush Confidence). -/
  | hero (p : PlayerRef)
  /-- Player `p` directly, for restrictions on their choices. -/
  | player (p : PlayerRef)
  /-- Player `p`'s first action during their next turn (Cartilage Crush). -/
  | firstActionNextTurn (p : PlayerRef)
  /-- Player `p`'s first attack during their next turn (Debilitate). -/
  | firstAttackNextTurn (p : PlayerRef)
  /-- The first attack action card this player plays during their next turn. -/
  | firstAttackActionNextTurn (p : PlayerRef)
  /-- Player `p`'s action cards, activated abilities, and attacks (Spinal Crush). -/
  | playerActionsAndAttacks (p : PlayerRef)
  /-- The controller's weapon attacks and attack action cards played from arsenal. -/
  | weaponAndArsenalAttacks
  /-- Cards defending the active attack for the duration of that link. -/
  | defendingCards
  /-- Cards that match the filter while defending on an open combat chain. -/
  | matchingDefenders (filter : CardFilter)
  /-- The next weapon attack with the weapon declared in the card's target slot. -/
  | nextTargetedWeaponAttack
  /-- The next attack with the weapon that is the source of this effect. -/
  | nextSourceWeaponAttack
  /-- The next attack with this exact weapon, including one bound by a hit trigger. -/
  | nextAttackWithWeapon (weapon : ObjRef)
deriving DecidableEq, Repr

/-- The outcome applied to the winner of a wager (CR 8.5.46). -/
inductive WagerPrize where
  /-- Create each of these tokens for the winner. -/
  | tokens (cards : List CardId)
  /-- Have the winner draw a card. -/
  | draw
  /-- Have the winner draw a card, then the other hero discard a card of their choice. -/
  | drawAndOtherDiscards
  /-- Have the winner lose the specified life. -/
  | loseLife (amount : Nat)
  /-- Have the winner discard a card they choose. -/
  | discard
  /-- The winner destroys a card of their choice in their own arsenal. -/
  | destroyOwnArsenal
  /-- The winner gets one intellect during their next End Phase. -/
  | nextEndPhaseIntellect
  /-- The winner may equip a card from their graveyard. -/
  | equipFromGraveyard
  /-- The winner gains control of the other hero's Gold tokens. -/
  | takeAllGold
  /-- The winner searches their deck for a card, shuffles, then puts that card on top. -/
  | searchDeckToTop
deriving DecidableEq, Repr

/-- The ability that follows the destruction of the chosen Item (CR 8.4.12). -/
inductive GalvanizeReward where
  /-- Increase the defense of the current defending card by this amount. -/
  | defense (bonus : Int)
  /-- Create one specified token under the resolver's control. -/
  | token (card : CardId)
  /-- Award defense and give Gold after destroying a Golden Cog, with an optional repetition. -/
  | defenseAndGold (bonus : Int) (gold : CardId) (repeats : Bool)
deriving DecidableEq, Repr

/-- Private zone inspected by an attack reaction that adds a defender. -/
inductive DefenderInspection where
  /-- Choose a matching hand card and draw if it becomes a defender. -/
  | hand (filter : CardFilter)
  /-- Choose a card from a deck prefix, set its base defense to zero on the given color, and order the rest. -/
  | deckTop (count : Nat) (zeroDefenseColor : ColorStrip)
deriving DecidableEq, Repr

/-- Move a controller's own private card through the ordinary selection frame. -/
inductive PrivateCardMove where
  /-- Optionally bottom an arsenal card and draw if it moves. -/
  | cycleArsenal
  /-- Bottom an arsenal card if possible and draw if it moves. -/
  | cycleArsenalMandatory
  /-- Optionally bottom a card from hand or arsenal and draw if it moves. -/
  | cycleHandOrArsenal
  /-- Bottom a hand card if possible and draw if it moves. -/
  | cycleHand
  /-- Return a card from arsenal to the controller's hand. -/
  | recoverArsenal
  /-- Reveal a player's hand and arsenal, then discard and destroy the revealed matches. -/
  | revealHandAndArsenal (owner : PlayerRef) (filter : CardFilter)
  /-- Offer each other living hero a hand exchange in turn order, drawing if no token was gained. -/
  | cycleOtherHeroes (token : CardId)
  /-- Offer a single living hero a hand exchange, rewarding the effect controller for a move. -/
  | offerHandCycle (player : PlayerId) (token : CardId)
  /-- Let another hero decide whether to draw, rewarding the effect controller for the draw. -/
  | offerDrawForToken (player : PlayerRef) (token : CardId)
  /-- Look at the active defending hero’s cards and add the chosen card as a defender. -/
  | inspectForDefender (choice : DefenderInspection)
  /-- Inspect a hero’s hand to select the name shared by the cards to banish. -/
  | chooseBanishNameFromHand (owner : PlayerRef) (count : Nat)
  /-- Search hand, deck, and graveyard for the chosen names, then shuffle that deck. -/
  | searchForChosenBanishNames (owner : PlayerId) (count : Nat) (names : List String)
  /-- Optionally banish a filter-matching graveyard group face down, then load one at random. -/
  | banishForRandomArsenal (filter : CardFilter) (count : Nat)
  /-- Move the random card among this effect's actual face-down banishments into arsenal. -/
  | arsenalRandomBanishment (cards : List ObjId)
  /-- The controller may reveal a matching inventory card and put it into their hand. -/
  | revealInventoryToHand (filter : CardFilter)
  /-- Reveal one random hand card per hero in order, then discard the cards with the chosen color. -/
  | revealRandomHandsByColor (color : ColorStrip) (remaining : Option (List PlayerId) := none)
      (discards : List (PlayerId × ObjId) := []) (selected : Option ObjId := none)
deriving DecidableEq, Repr

/-- Which Disease cards a Cure effect can destroy. -/
inductive CureScope where
  /-- Choose one Disease the resolving effect's controller controls. -/
  | controlled
  /-- Choose one Disease controlled by an opponent. -/
  | opposing
  /-- Choose any number with distinct names, all controlled by the same opponent. -/
  | distinctOpposing
deriving DecidableEq, Repr

/-- Printed follow-up after one or more Disease cards are successfully cured. -/
inductive CureAward where
  /-- Gain the specified amount of life. -/
  | life (amount : Nat)
  /-- Create the named token in the indicated quantity for each Disease cured. -/
  | tokensPerDisease (token : CardId) (amount : Nat)
deriving DecidableEq, Repr

/-- A printed prize or penalty following a two-player Clash. -/
inductive ClashAward where
  /-- The clash has no immediate award. -/
  | noAward
  /-- The winning hero creates the named token. -/
  | winnerToken (token : CardId)
  /-- The other hero discards a card of their choice. -/
  | loserDiscards
  /-- The winner destroys an Aura controlled by the losing hero. -/
  | destroyLosersAura
  /-- The winner destroys the top card of the losing hero's deck. -/
  | destroyLosersDeckTop
  /-- The winner deals damage to the loser, then both heroes may bottom their own reveal. -/
  | winnerDamageAndEachMayBottom (amount : Nat)
  /-- The losing hero penalizes equipped gear of this subtype or loses one life. -/
  | loserEquipmentCounterOrLife (subtype : Subtype)
  /-- If the initiating hero wins, their source gains this defense until the turn ends. -/
  | sourceDefenseOnWin (defense : Nat)
  /-- The initiator destroys the opposing top card on a win or loses weapon power on a loss. -/
  | grindstone
  /-- Bottom both revealed cards, then clash a second time for the named tokens. -/
  | repeatAfterBottom (rewards : List CardId)
  /-- Award the tokens only when this winner also won the preceding clash. -/
  | winBoth (firstWinner : Option PlayerId) (rewards : List CardId)
deriving DecidableEq, Repr

/-- A temporary modifier reserved for the first revealed card in one clash. -/
structure ClashRevealBonus where
  /-- The hero whose revealed card receives power. -/
  benefited : PlayerId
  /-- The effect controller who receives the reward if that hero wins. -/
  beneficiary : PlayerId
  /-- The original source of the delayed reward. -/
  source : ObjId
  /-- The exact card first revealed, if the hero revealed one. -/
  card : Option ObjId
  /-- Additional power for this reveal during the clash. -/
  amount : Int
  /-- Token created by the resulting reward trigger. -/
  reward : CardId
deriving DecidableEq, Repr

/-- Public comparison retained until all applicable Clash outcome replacements are decided. -/
structure ClashComparison where
  /-- Physical card revealed by the Clash initiator. -/
  firstCard : Option ObjId
  /-- Physical card revealed by the other hero. -/
  secondCard : Option ObjId
  /-- Deck from which the first card was revealed. -/
  firstDeck : PlayerId
  /-- Deck from which the second card was revealed. -/
  secondDeck : PlayerId
  /-- Current outcome, before any further replacements. -/
  winner : Option PlayerId
  /-- Controller and original target of the used Switcheroo. -/
  switchAward : Option (PlayerId × PlayerId) := none
  /-- Printed replacements already applied to this comparison. -/
  appliedOutcomeCards : List ObjId := []
  /-- Heroes who declined Gold while resolving this comparison. -/
  skippedGold : List PlayerId := []
  /-- Hero who selected their Gold replacement over another available replacement. -/
  selectedGold : Option PlayerId := none
  /-- Reserved bonuses from the cards actually revealed for this comparison. -/
  revealBonuses : List ClashRevealBonus := []
deriving DecidableEq, Repr

/-- Public zones that can supply cards to turn face down. -/
inductive PublicConcealScope where
  /-- Face-up banished cards belonging to this player. -/
  | banished (player : PlayerRef)
  /-- Face-up cards in any player's banished zone. -/
  | anyBanished
  /-- Face-up cards in this graveyard, or in any graveyard when no player is specified. -/
  | graveyard (player : Option PlayerRef)
  /-- Face-up equipment with Cloaked equipped by this player. -/
  | equippedCloaked (player : PlayerRef)
deriving DecidableEq, Repr

/-- Instructions for turning a selection of public cards face down together. -/
structure PublicConcealChoice where
  /-- Which public zones provide the cards. -/
  scope : PublicConcealScope
  /-- Characteristics required to choose a card. -/
  filter : CardFilter := .any
  /-- Maximum number of distinct objects to turn face down. -/
  limit : Nat := 1
  /-- Whether the controller may resolve without choosing any card. -/
  optional : Bool := false
  /-- Create a token for each actually concealed card matching this additional filter. -/
  reward : Option (CardFilter × CardId) := none
  /-- Create a physical card in banishment for each card actually turned face down. -/
  createdCardReward : Option CardId := none
  /-- Power granted to the source attack for each card actually turned face down. -/
  powerPerCard : Int := 0
  /-- Choose any number of matching cards. -/
  unlimited : Bool := false
  /-- Award an action point per card and a draw at the specified threshold. -/
  actionPointsAndDrawAt : Option Nat := none
deriving DecidableEq, Repr

/-- Stages of a public selection that turns the chosen cards face down. -/
inductive PublicConcealment where
  /-- Pay up to the selection limit, then turn that many eligible cards face down. -/
  | payUpTo (choice : PublicConcealChoice) (amount : Option Nat := none)
  /-- Select eligible cards without modifying them. -/
  | choose (choice : PublicConcealChoice) (selected : List ObjId := [])
  /-- Turn the chosen cards face down and reward their previous properties. -/
  | finish (choice : PublicConcealChoice) (selected : List ObjId)
deriving DecidableEq, Repr

/-- A granted window to play an object created in a banished zone (CR 5.1.1a). -/
inductive CreatedCardPlayPermission where
  /-- This creation effect grants no permission to play the card. -/
  | none
  /-- Permission expires at the end of the current turn. -/
  | thisTurn
  /-- Permission starts at the beginning of its owner's next turn. -/
  | nextTurn
deriving DecidableEq, Repr

/-- Non-arena destinations for cards produced by an effect (CR 8.5.40). -/
inductive CreatedCardDestination where
  /-- Create a new card in the player's hand. -/
  | hand
  /-- Create a new card on top of the player's deck. -/
  | deckTop
  /-- Create a face-up card in the player's banished zone, with any granted play permission and power. -/
  | banished (permission : CreatedCardPlayPermission := .none) (power : Int := 0)
deriving DecidableEq, Repr

/-- A reward for returning a Zombie from banishment to its owner's graveyard. -/
inductive BanishedRecoveryReward where
  /-- Move the card without a reward. -/
  | none
  /-- Gain life if the revealed card is a Zombie. -/
  | life (amount : Nat)
  /-- The next attack gains power if the revealed card is a Zombie. -/
  | power (amount : Int)
  /-- The next attack gains Go Again if the revealed card is a Zombie. -/
  | goAgain
  /-- Destroy the source unless one eligible face-up card reaches the graveyard. -/
  | maintainSource (filter : CardFilter)
deriving DecidableEq, Repr

/-- An optional play permission for a card banished from a privately viewed deck. -/
structure DeckBanishPermission where
  /-- How long the permission lasts. -/
  duration : Duration
  /-- Permit the selected card to be played as though it were an instant. -/
  asInstant : Bool := false
  /-- The selected card must meet this condition to gain the play permission. -/
  filter : CardFilter := .any
deriving DecidableEq, Repr

/-- A modifier attached to the exact attack action card banished by an effect. -/
inductive BanishedAttackBonus where
  /-- Modify the chosen card's power for the rest of the turn. -/
  | power (amount : Int)
  /-- Give the chosen card a keyword for the rest of the turn. -/
  | keyword (keyword : KeywordInst)
  /-- Reduce the chosen card's resource cost when played from banishment this turn. -/
  | resourceDiscount (amount : Nat)
deriving DecidableEq, Repr

/-- Zones and permanent types that a freeze choice can include. -/
inductive FreezeChoices where
  /-- One card in the indicated hero's arsenal. -/
  | arsenal
  /-- One living Ally controlled by the indicated hero. -/
  | ally
  /-- One arsenal card or one controlled Ally, chosen as a single effect. -/
  | arsenalOrAlly
  /-- All previously declared living Ally targets that remain legal at resolution. -/
  | declaredAllies
deriving DecidableEq, Repr

/-- Rewards checked against the selected card that would be put into soul. -/
structure SoulEntryReward where
  /-- Draw a card when the moved card matches this filter. -/
  drawIf : Option CardFilter := none
  /-- Create one token when the moved card matches this filter. -/
  tokenIf : Option (CardFilter × CardId) := none
  /-- The soul placement instruction is a Charge even if its destination is replaced. -/
  countsAsCharge : Bool := false
  /-- Deal arcane damage to this declared target after the selected card actually enters soul. -/
  arcaneDamage : Option (Sum ObjRef PlayerRef × Nat) := none
deriving DecidableEq, Repr

/-- Origin of a draw for effects that replace draws from particular abilities. -/
inductive DrawSource where
  /-- A draw that does not come from a tagged activated ability. -/
  | ordinary
  /-- The draw on a Gold token's activated ability. -/
  | goldTokenAbility
deriving DecidableEq, Repr

/-- A draw instruction while its mandatory replacement effects are being resolved. -/
structure DrawReplacementRequest where
  /-- Player whose draw is being replaced. -/
  recipient : PlayerId
  /-- Number of cards still requested by the event. -/
  count : Nat
  /-- The source stays the same after applying a replacement. -/
  origin : DrawSource := .ordinary
  /-- Replacements already applied to this event. -/
  applied : List ObjId := []
  /-- A replacement selected by the affected player. -/
  chosen : Option ObjId := none
deriving DecidableEq, Repr

/-- How to follow up after the target has revealed the required cards from their hand. -/
inductive HandRevealFollowUp where
  /-- The effect's controller may tuck a revealed card, then the target draws one. -/
  | bottomAndRedraw
  /-- Grant this attack Go Again for a revealed attack action, or draw for a non-attack action. -/
  | attackOrNonAttack
  /-- Discard the revealed card and create a token if it matches. A Cannon activation changes who chooses. -/
  | discardMatchingAfterCannon (filter : CardFilter) (token : CardId)
  /-- Optionally reveal a matching card and create a token if it was revealed. -/
  | optionalTokenFromMatchingCard (filter : CardFilter) (token : CardId)
  /-- Optionally reveal a matching card, then deal one arcane damage to the specified hero. -/
  | optionalArcaneFromMatchingCard (filter : CardFilter) (recipient : PlayerRef)
  /-- Reveal any number of matching cards for Go Again, then power, then a card draw at successive thresholds. -/
  | attackRewards (filter : CardFilter) (power : Int)
  /-- Discard a card unless a card with power above the captured hit damage is revealed. -/
  | discardUnlessPowerAbove (damage : Nat)
  /-- Reveal one card per paid Boost and use that count as the inclusive defense limit. -/
  | defendActionAfterBoost
  /-- Reveal one card per matching equipped card and use that count as the exclusive defense limit. -/
  | defendActionBelowEquippedCount (filter : CardFilter)
  /-- Add one revealed action with a defense value at or below the specified limit. -/
  | defendRevealedAction (maximumDefense : Nat)
  /-- Add the revealed action as a defender, or discard the revealed non-action. -/
  | defendActionOrDiscard
  /-- Reveal the whole hand and offer to copy a revealed attack action. -/
  | copyRevealedAttack
  /-- Apply a copy chosen from the preceding public reveal. -/
  | copyChosenAttack
  /-- Reveal cards covering every required talent to improve the next matching attack. -/
  | talentCoverageAttackBonus (talents : List Talent) (filter : CardFilter) (power : Int)
      (keywords : List KeywordInst)
deriving DecidableEq, Repr

/-- Destination of a card chosen by the effect controller after revealing a hand. -/
inductive RevealedHandDestination where
  /-- Return the chosen card face-down to the top of its owner's deck. -/
  | topOfDeck
  /-- Banish the chosen card face-up. -/
  | banished
deriving DecidableEq, Repr

/-- Scope of the prohibition created by naming a card. -/
inductive NameRestriction where
  /-- Prohibit using the named card while this source remains in the arena. -/
  | whileSourceInArena
  /-- Prohibit playing the named card until the effect controller's next turn starts. -/
  | playUntilNextTurn
  /-- While the source is in the arena, the named card cannot be played from hand. -/
  | playFromHand
  /-- While the source is in the arena, the named card cannot be pitched from any zone or played from hand. -/
  | pitchOrPlayFromHand
  /-- The specified hero cannot play the named card until the end of their next turn. -/
  | playerThroughNextTurn (hero : PlayerRef)
deriving DecidableEq, Repr

/-- The continuous effect that follows naming a card. -/
inductive NamedCardModifier where
  /-- Other attack action cards with the chosen name have +1 power on this combat chain. -/
  | strengthenAttacks
  /-- Cards with the chosen name gain Illusionist until end of turn. -/
  | grantIllusionist
  /-- The next attack action card played this turn gains the chosen name. -/
  | nameNextAttackAction
  /-- The source card gains the chosen name while it remains on the combat chain. -/
  | nameSource
  /-- Give the exact card observed by the play trigger an additional name. -/
  | namePlayedCard (object : Option ObjId := none) (formatLegal : Bool := false)
  /-- Name the exact played card after each matching card play this turn. -/
  | nameMatchingPlaysThisTurn (filter : CardFilter)
  /-- Turn banished cards with the chosen name face down and remember the name while installed. -/
  | concealInBanishment
deriving DecidableEq, Repr

/-- Follow-up selected after the controller counts matching revealed cards. -/
inductive RevealedCountReward where
  /-- Deal a multiple of the count as arcane damage to this hero or an ally they control. -/
  | damageHeroOrAlly (hero : PlayerRef) (multiplier : Nat)
  /-- Put that many defense counters on this hero's equipment, then destroy it if at zero defense. -/
  | weakenEquipment (hero : PlayerRef)
deriving DecidableEq, Repr

/-- Follow-up effects of publicly revealing the top cards of a deck. -/
inductive DeckTopRevealEffect where
  /-- Banish a matching reveal, then search the attacking hero's zones for the same named card. -/
  | banishNamedThenSearchAttacker (limit : Nat)
  /-- Reveal through the first matching card, take it into hand, then shuffle. -/
  | takeFirstMatchThenShuffle (filter : CardFilter)
  /-- Reveal the controller's top card and give this attack a keyword on a match. -/
  | grantAttackKeyword (filter : CardFilter) (keyword : KeywordInst)
  /-- Reveal that hero's top card and strengthen the source on a matching face. -/
  | grantCombatStats (hero : PlayerRef) (filter : CardFilter) (power defense : Int)
  /-- Reveal the top card and pitch it when it matches the filter (CR 8.5.44). -/
  | pitchMatching (filter : CardFilter)
  /-- Pitch the deck top and bottom the source if the pitched card has the indicated color. -/
  | pitchAndKeepSource (color : ColorStrip)
  /-- Reveal a hero's deck top and reward a higher-powered source attack. -/
  | compareAttackPower (p : PlayerRef) (bonus : Int) (attackPower : Option Nat := none)
  /-- Reveal the top card for a defense bonus, bottoming it when it misses the filter. -/
  | grantDefenseOrBottom (filter : CardFilter) (amount : Nat)
  /-- Reveal the top card; a match defends the specified link and requires a discard. -/
  | defendMatchingAndDiscard (filter : CardFilter) (link : Option LinkId := none)
  /-- Reveal one card and move it to the bottom unless it matches `keep`. -/
  | keepOrBottom (p : PlayerRef) (keep : CardFilter)
  /-- Reveal a top card, leave a match on top, and put other revealed cards on the bottom. -/
  | grantNextAttackKeywordOrBottom (filter : CardFilter) (keywordOnMatch : Option KeywordInst := none)
  /-- Reveal the top card, moving a match into soul for life and otherwise putting it on the bottom. -/
  | putInSoulOrBottom (filter : CardFilter) (life : Nat)
  /-- Reveal the top card and move a match into soul, optionally giving the source attack power. -/
  | putMatchInSoul (filter : CardFilter) (mayDecline : Bool) (bonus : Nat := 0)
  /-- Reveal the top card. On a match, take it into hand and then charge a card. -/
  | takeMatchThenCharge (filter : CardFilter)
  /-- Reveal the top card, then apply the independent damage and optional banishment matches. -/
  | damageAndBanish (damageMatch : CardFilter) (amount : Nat) (banishMatch : CardFilter)
  /-- Reveal the controller’s top card. If its power exceeds their damage dealt this turn,
  create the specified token and draw a card. -/
  | rewardDamageDealt (token : CardId)
  /-- Load the revealed card if it is an arrow, then destroy the effect's source. -/
  | loadArrowAndDestroySource
  /-- Damage the attacking hero or ally on a matching reveal; otherwise bottom the revealed card. -/
  | damageAttackerOrBottom (filter : CardFilter) (damage : Nat)
  /-- Reveal the controller's top card and inspect and banish a card from the specified hand on a match. -/
  | banishFromHandOnMatch (owner : PlayerRef) (filter : CardFilter)
  /-- Reveal up to this many of the controller's top cards and count those matching the filter. -/
  | rewardCount (count : Nat) (filter : CardFilter) (reward : RevealedCountReward)
  /-- Deal damage to one declared living target equal to the number matching, then shuffle. -/
  | damageTargetThenShuffle (count : NumExpr) (filter : CardFilter) (kind : DamageKind)
      (target : Sum ObjRef PlayerId)
deriving DecidableEq, Repr

/-- Destination for a batch of private choices made by all heroes (CR 1.8.6a). -/
inductive HeldCardMove where
  /-- Move the selected card face down to the bottom of its owner's deck. -/
  | bottomDeck
  /-- Move the selections to deck bottoms, let each successful chooser draw, and create tokens for actual draws. -/
  | bottomDeckThenDraw (token : CardId)
  /-- Each chooser banishes their selected card face up. -/
  | banish
deriving DecidableEq, Repr

/-- A modifier applied to a card that was placed into arsenal this way. -/
inductive ArsenalEntryBonus where
  /-- Increase the loaded card's power. -/
  | power (amount : Int)
  /-- Grant a keyword to the loaded card. -/
  | keyword (keyword : KeywordInst)
  /-- Increase power and grant an on-hit ability that destroys a card in the defending hero's arsenal. -/
  | powerAndDestroyArsenalOnHit (amount : Int)
  /-- Put an aim counter on the loaded arrow. -/
  | aim
deriving DecidableEq, Repr

/-- Instructions that load one card for each hero and count actual arsenal entries. -/
inductive GroupArsenalLoad where
  /-- Put one attack action card from each hero's graveyard into their arsenal, then discard for successful loads. -/
  | attackFromGraveyard
  /-- Load each hero's deck top. Discard for successful loads unless a Go Again threshold is supplied. -/
  | deckTop (goAgain : Option Nat := none)
  /-- Shuffle all heroes' decks before loading their deck tops. There is no follow-up reward. -/
  | shuffledDeckTop
deriving DecidableEq, Repr

/-- Instructions for cards in the arsenal or entering the arsenal. -/
inductive ArsenalEffect where
  /-- Give the card that was turned face up to pay for this layer Go Again this turn. -/
  | paidFaceUpGoAgain (card : Option ObjId := none)
  /-- The controller may turn a face-down arrow face up and add an aim counter. -/
  | turnFaceUp
  /-- Turn every arsenal card face up, then create tokens if any arsenal has the given color. -/
  | revealAllForColorToken (color : ColorStrip) (token : CardId) (count : Nat)
  /-- Turn one card in the player's arsenal face up, then banish it if it is a cheap attack. -/
  | revealAndBanishOpposingBelowDamage (player : PlayerRef)
  /-- Look at the deck top and optionally load an arrow from hand or that position. -/
  | loadFromHandOrDeck
  /-- The controller may put a card from hand face down into their arsenal. -/
  | loadHandFaceDown
  /-- Optionally load one matching card from hand face up and grant its entry bonus. -/
  | loadHandFaceUp (filter : CardFilter) (bonus : ArsenalEntryBonus)
  /-- Put an aim counter on the face-up arrow identified by the loading event. -/
  | addAim (arrow : Option ObjId := none)
  /-- Load the top card of the controller's deck face up if there is an empty arsenal. -/
  | loadDeckTopFaceUp
  /-- Put one card from the controller's arsenal on the bottom of their deck. -/
  | bottomOneCard
  /-- Put one face-up arsenal card on the bottom, then draw and grant defense if it moved. -/
  | bottomFaceUpForDefense (amount : Int)
  /-- Optionally bottom one arsenal card to improve the source's power and defense. -/
  | bottomForCombatStats (power defense : Int)
  /-- Banish a hero's deck top and optionally an arsenal card in the same instruction. -/
  | banishWithDeckTop (owner : PlayerRef) (choice : Option (Option ObjId) := none)
  /-- Banish one arsenal card and return it if this attack's link resolves without a hit. -/
  | banishUntilLinkMisses (player : PlayerRef) (selected : Option ObjId := none)
  /-- Return that exact banishment if it has stayed face up. -/
  | returnFaceUpBanishment (card : ObjId) (concealments : Nat)
  /-- Optionally banish a hand card to load at the start of the controller's next turn. -/
  | banishToLoadNextTurn (filter : CardFilter) (bonus : ArsenalEntryBonus)
  /-- Schedule the load of the exact card that moved to banishment. -/
  | scheduleBanishmentLoad (card : ObjId) (bonus : ArsenalEntryBonus)
  /-- Put a tracked public banished card face up into arsenal if there is space. -/
  | loadFromBanishment (card : ObjId) (concealments : Nat) (bonus : ArsenalEntryBonus)
  /-- Each hero must put one card from their hand into an empty arsenal, face down. -/
  | eachHeroLoadsHand
  /-- Each hero puts all their arsenal cards on the bottom of their deck and can receive a token. -/
  | bottomEachArsenal (token : Option CardId := none)
  /-- Each hero loads a card in turn order, recording who actually received one. -/
  | loadForEachHero (instruction : GroupArsenalLoad) (remaining : Option (List PlayerId) := none)
      (loaded : List PlayerId := [])
  /-- Commit one public graveyard choice or forced top-deck move and continue loading. -/
  | loadSelectedForHero (instruction : GroupArsenalLoad) (player : PlayerId) (card : ObjId)
      (remaining loaded : List PlayerId)
deriving DecidableEq, Repr

/-- Follow-up after successfully pitching the top card of a deck. -/
inductive DeckTopPitchReward where
  /-- The crowd responds to the hero who pitched the card. -/
  | crowd (response : CrowdResponse)
  /-- The player who pitched the card creates one token. -/
  | token (token : CardId)
deriving DecidableEq, Repr

/-- Choices offered when an effect reads the top card of a deck. -/
inductive DeckTopLook where
  /-- Only the controller of the effect sees the top card. -/
  | look
  /-- Look at the card, then decide whether to bottom it. -/
  | lookThenMayBottom
  /-- Decide independently whether to look at the card and whether to bottom it. -/
  | mayLookAndMayBottom
  /-- Decide whether to bottom the card without looking at it. -/
  | mayBottomBlind
  /-- Privately look, then optionally place the top card into arsenal if it is an Arrow. -/
  | mayLoadArrow (bonus : ArsenalEntryBonus)
  /-- Privately reorder the viewed cards and banish the top card, rewarding a Contract completed by this banish. -/
  | reorderThenBanishForContract (count : Nat) (attacks : CardFilter)
  /-- Look at a deck prefix, offer to pitch one matching card, then put the rest into the graveyard. -/
  | pitchFromPrefix (count : Nat) (filter : CardFilter) (reward : CardFilter × CardId)
  /-- Pitch the top card and issue the reward if the pitched card meets the filter. -/
  | pitchTop (filter : CardFilter) (reward : DeckTopPitchReward)
  /-- Carry out the pitch, if selected, using only the cards actually viewed. -/
  | finishPrefixPitch (viewed : List ObjId) (chosen : Option ObjId) (filter : CardFilter)
      (reward : CardFilter × CardId)
  /-- Put the viewed cards that remain in the deck into the graveyard and reward actual moves. -/
  | buryPrefix (viewed : List ObjId) (reward : CardFilter × CardId)
  /-- Look privately and declare a color for the attacking hero to guess. -/
  | chooseColorToGuess
  /-- Ask the current attacking hero whether the inspected card matches this color. -/
  | askColorGuess (color : ColorStrip) (viewed : Option ObjId)
  /-- Let the guessing hero check the card privately and discard if their guess was wrong. -/
  | checkColorGuess (color : ColorStrip) (viewed : Option ObjId) (guesser : PlayerId) (same : Bool)
deriving DecidableEq, Repr

/-- Ways a resolving effect determines which permanents change tap state. -/
inductive TapInstruction where
  /-- Choose the specified hero or one of their matching permanents. -/
  | heroOrPermanent (player : PlayerRef) (filter : CardFilter) (selected : Option ObjId := none)
  /-- Tap the indicated hero and prevent that hero from untapping as an end-phase turn action once. -/
  | heroSkipNextEndPhaseUntap (player : PlayerRef)
  /-- Change the tap state of a declared object in the arena. -/
  | selected (target : ObjRef) (tapped : Bool)
  /-- Untap the indicated permanent and destroy it at the beginning of the current turn's end phase. -/
  | untapThenDestroyAtEnd (target : ObjRef)
  /-- Pay resources and tap the source to support a new ally's first attack and destroy it at end phase. -/
  | supportEnteringAlly (resources : Nat) (ally : Option ObjId := none)
  /-- Tap all Heroes and Allies, optionally limited to those controlled by one player. -/
  | heroesAndAllies (controller : Option PlayerRef := none)
  /-- Set the tap state of every matching permanent controlled by the named player. -/
  | controlledPermanents (holder : PlayerRef) (filter : CardFilter) (tapped : Bool)
deriving DecidableEq, Repr

/-- Follow-up effects that use the hit recipient, damage, or both. -/
inductive AttackHitReward where
  /-- Create a token for each point of damage dealt. -/
  | createToken (player : PlayerRef) (token : CardId)
  /-- Gain life equal to the damage dealt. -/
  | gainLife (player : PlayerRef)
  /-- Banish one of the defending hero's top cards per point of damage dealt. -/
  | banishTopDeck
  /-- Let the hit hero reveal a card with more power than the damage dealt or discard. -/
  | discardUnlessRevealStronger
  /-- Next turn, the hit hero may only initiate attacks with base power above the actual hit damage. -/
  | restrictNextTurnAttacks
  /-- Deal the actual hit damage to an optional different ally of the hit controller. -/
  | damageAnotherAlly (hit : Option (PlayerId × Option ObjId × Nat) := none)
  /-- Deal the actual hit damage simultaneously to all Allies controlled by the hit hero. -/
  | damageAllAllies (hit : Option (PlayerId × Nat) := none) (first : Option ObjId := none)
  /-- Destroy the Ally hit by this attack (bound when the triggered layer is created). -/
  | destroyHitAlly
  /-- Destroy equipment with a -1 defense counter controlled by this hero. -/
  | destroyEquipmentWithDefenseCounter (player : PlayerRef) (all : Bool := false)
  /-- Optionally destroy the source together with one equipment defending on the combat chain. -/
  | destroySourceAndDefendingEquipment (chosen : Option ObjId := none)
deriving DecidableEq, Repr

/-- Public turn history needed to Traverse a double-faced hero. -/
inductive TraverseRequirement where
  /-- At least the specified number of instances were created this turn. -/
  | creations (card : CardId) (minimum : Nat)
  /-- A matching object was created or had an ability activated. -/
  | creationOrActivation (card : CardId)
deriving DecidableEq, Repr

/-- Transform one or more eligible materials into tokens, or change the face of a permanent. -/
inductive Transformation where
  /-- Choose up to the specified number of materials to transform. -/
  | chooseTokens (filter : CardFilter) (result : CardId) (count : Nat)
  /-- Recheck and transform the selected material, then continue the remaining selections. -/
  | selectedToken (filter : CardFilter) (result : CardId) (selected : ObjId) (remaining : Nat)
  /-- Collect the original legal materials before applying a reduction to the transformation event. -/
  | collectTokenMaterials (filter : CardFilter) (result : CardId) (limit : Nat)
      (selected : List ObjId) (confirmed : Bool)
  /-- Transform the declared target and increase the new permanent's power this turn. -/
  | targetedToken (filter : CardFilter) (result : CardId) (target : ObjRef) (power : Int)
  /-- Resolve a double-faced invocation into the arena with the selected material underneath. -/
  | invocation (filter : CardFilter) (target : ObjRef)
  /-- Resolve a construct using one group of declared materials per printed requirement. -/
  | construct (materials : List (CardFilter × Nat))
  /-- Resolve a construct into its back face equipped in the controller's weapon zone. -/
  | constructEquipped (materials : List (CardFilter × Nat))
  /-- Flip a controlled Figment to its back face without changing its identity. -/
  | awaken (target : ObjRef)
  /-- Copy the printed face of the card banished by the enclosing choice onto this attack. -/
  | copyAttackFace (target : ObjRef) (banishedCard : Option ObjId := none)
  /-- Copy the defending card captured when this attack's trigger was announced. -/
  | copyDefendingFace (triggerLayer : Option ObjId := none)
  /-- Create a token copy of one controlled permanent, chosen when this effect resolves. -/
  | copyPermanentAsToken (filter : CardFilter) (selected : Option ObjId := none) (cranked : Option Nat := none)
  /-- Return the exact card banished in payment for this activation, with a new counter. -/
  | returnActivationBanishedPermanent (counter : CounterKind)
  /-- Become a different demi-hero without changing the existing hero object's identity. -/
  | becomeDemiHero (card : CardId)
  /-- Replace the current hero with this inventory card's given face and reset life. -/
  | installInventoryDemiHero (backFace : Bool)
  /-- Name a Classic Constructed Living Legend and temporarily take that hero's identity. -/
  | becomeLivingLegendHero (names : List String) (chosen : Option CardId := none)
  /-- Remove copied hero forms, revealing the base hero on the same object. -/
  | returnToBaseHero
  /-- Choose the permanent to which this card binds as it enters the arena. -/
  | bindAsEntering (filter : CardFilter) (chosen : Option ObjId := none)
  /-- Become a nameless Phantasm Ally until the turn ends, retaining the same object. -/
  | animateEquipmentAsAlly (counter : CounterKind) (classType : ClassType) (resourcesToAttack : Nat)
  /-- Flip this exact hero if it still shows the expected side and meets the turn requirement. -/
  | traverse (fromBack : Bool) (requirement : TraverseRequirement) (optional : Bool := false)
deriving DecidableEq, Repr

/-- A continuous bonus for a specifically chosen banished card. -/
inductive BanishedCardBonus where
  /-- Increase the chosen card's power. -/
  | power (amount : Int)
  /-- Give the chosen card Go Again. -/
  | goAgain
deriving DecidableEq, Repr

/-- Progress through choosing, banishing, and returning the items of a single effect. -/
inductive ItemResetStage where
  /-- Choose the eligible items in their banishment order. -/
  | select (selected : List ObjId := [])
  /-- Move the completed selection to the banished zones. -/
  | banish (selected : List ObjId)
  /-- Choose the independent return order for the physical cards. -/
  | returnCards (remaining : List ObjId)
deriving DecidableEq, Repr

/-- Progress through an optional pitch during resolution and its alternative instruction. -/
inductive PitchOrBanishHandStage where
  /-- Offer the choice to pitch when enough cards qualify. -/
  | offer
  /-- Choose cards before any of them are pitched. -/
  | select (selected : List ObjId := [])
  /-- Pitch the approved selection in order. -/
  | pitch (remaining : List ObjId)
  /-- Banish all remaining cards from the controller's hand. -/
  | banish
deriving DecidableEq, Repr

/-- Instructions that banish cards or modify cards already in banishment. -/
inductive BanishedCardEffect where
  /-- Search for any card, banish it face down, and privately allow play if it matches. -/
  | banishDeckCardFaceDownForPlay (filter : CardFilter)
  /-- The controller may pitch the indicated number of matching cards, otherwise banish their hand. -/
  | pitchOrBanishHand (filter : CardFilter) (count : Nat) (stage : PitchOrBanishHandStage := .offer)
  /-- Banish the declared X cost-0 or cost-1 controlled Mechanologist items and return the cards. -/
  | resetItems (stage : ItemResetStage := .select)
  /-- Return the equipped ability source paid into banishment, with an entry counter and a tapped state. -/
  | returnTappedWithCounter (counter : CounterKind) (card : Option ObjId := none) (crank : Option Bool := none)
  /-- Banish a declared opposing Aura until the source leaves the arena. -/
  | untilAuraLeaves (target : ObjRef) (maximumCost : Nat)
  /-- Randomly banish one current defender from each link of the open chain. -/
  | randomDefenderFromEachLink
  /-- Randomly choose a defender on this link, or resolve that exact random choice. -/
  | randomDefenderFromLink (link : LinkId) (selected : Option ObjId := none)
  /-- Turn face-up cards in the indicated hero's banished zone face down. -/
  | concealAll (player : PlayerRef)
  /-- Conceal all of this player's banishment, then exchange life for each actual concealment. -/
  | concealAllAndExchangeLife (player : PlayerRef)
  /-- Bottom the resolving card and one matching action from its controller's banishment. -/
  | bottomWithSource (filter : CardFilter)
  /-- Banish the exact card observed by the pitch trigger if it is still in pitch. -/
  | banishPitchedCard (card : Option ObjId := none)
  /-- Banish a matching hand card whose arcane damage equals the declared X and may play it. -/
  | banishHandArcaneX (filter : CardFilter)
  /-- Give a chosen face-up card in banishment power or Go Again until end of turn. -/
  | grant (filter : CardFilter) (bonus : BanishedCardBonus) (chosen : Option ObjId := none)
  /-- Choose power or Go Again for the exact card just banished by this effect. -/
  | chooseExactAttackBonus (power : Nat) (banished : Option ObjId := none)
  /-- Look at one opponent's deck and let the controller play matching cards from their banishment. -/
  | borrowFromOpponent (filter : CardFilter) (chosen : Option PlayerId := none)
  /-- Grant the actual permission after the private deck choice has finished. -/
  | allowZonePlay (owner : PlayerId) (filter : CardFilter)
  /-- Record the selected one-use permission for the source card's in-progress play. -/
  | declarePlayPermission (provider : Option ObjId)
  /-- Permit cards banished to pay for this play, matching their publicly recorded faces, during the next action phase. -/
  | allowCostCardsNextActionPhase (filter : CardFilter)
  /-- Banish a hero's top card, then inspect their hand for another card of that color. -/
  | matchDeckTopInHand (owner : PlayerRef)
  /-- Search for a card sharing the chosen banishment's names, then grant play permission. -/
  | searchDeckForSameName (duration : Duration) (names : Option (List String) := none)
  /-- Reveal through the first attack action, banish it, and reduce the source attack's power. -/
  | revealAttackForPowerLoss (missing : Int)
  /-- Banish cards and lose life until the power threshold is met or the hero is defeated. -/
  | untilPowerOrDefeat (minimum : Int)
  /-- Optionally banish one matching card from each hero's graveyard, reward the source attack, and repeat. -/
  | repeatFromEachGraveyard (filter : CardFilter) (power : Int)
  /-- Put a face-down card banished by Intimidate this turn into its owner's graveyard. -/
  | moveIntimidatedToGraveyard (player : PlayerRef)
  /-- Choose and destroy one card owned by the hero that was banished by Intimidate. -/
  | destroyIntimidated (player : PlayerRef)
deriving DecidableEq, Repr

/-- The deck cards that an instruction banishes and makes playable. -/
inductive BanishedDeckSource where
  /-- The top card of the named hero's deck. -/
  | top (owner : PlayerRef)
  /-- The top cards of the recipient's deck when a draw is replaced. -/
  | topCount (count : Nat)
  /-- Reveal the controller's deck through the first card that matches the instruction's filter. -/
  | revealThroughMatch
  /-- The top card of each living hero's deck. -/
  | eachTop
deriving DecidableEq, Repr

/-- Add counters to an actually created token if no other matching permanent is controlled. -/
structure TokenCounterReward where
  /-- A different controlled permanent that prevents the counter reward. -/
  other : CardFilter
  /-- The kind of counter to place on the new token. -/
  kind : CounterKind
  /-- How many counters the token receives. -/
  count : Nat
deriving DecidableEq, Repr

/-- Separate showing a face to announce a hidden trigger from turning the equipment face up. -/
inductive EquipmentFaceEffect where
  /-- Show the concealed source and create the selected triggered layer. -/
  | announceOptionalEquippedTrigger (ability : Nat)
  /-- Expose the equipment permanently while preserving its identity and counters. -/
  | turnSourceFaceUp
  /-- Turn the target equipment face up, then create the indicated tokens if it has Ward. -/
  | turnTargetFaceUpWithWardReward (target : ObjRef) (token : CardId) (count : Nat)
deriving DecidableEq, Repr

/-- Which exposed armor slots receive a token from an effect. -/
inductive ExposedArmorPlacement where
  /-- Choose one empty armor slot, including the creator's own. -/
  | chooseAny
  /-- Choose one empty armor slot belonging to an opponent. -/
  | chooseOpposing
  /-- Fill every empty armor slot of the indicated hero. -/
  | eachOf (player : PlayerRef)
deriving DecidableEq, Repr

/-- The benefit obtained by destroying a card under an Evo Breaker after Boost. -/
inductive EvoMaterialReward where
  /-- Shuffle two attack action cards from banishment into the deck. -/
  | shuffleAttacks
  /-- Gain two resources. -/
  | resources
  /-- Give the attack action that boosted +2 power. -/
  | attackPower (attack : Option ObjId := none)
  /-- Create a Quicken token. -/
  | quicken
  /-- Gain control of the low-cost item targeted when the trigger was declared. -/
  | gainLowCostItem (previous : PlayerRef) (target : ObjRef)
deriving DecidableEq, Repr

/-- An attached physical card or a token material stored on its top-card. -/
inductive EvoMaterial where
  /-- An independently tracked physical sub-card. -/
  | physical (id : ObjId)
  /-- A token sub-card, identified by its position under this Evo. -/
  | token (index : Nat)
deriving DecidableEq, Repr

/-- Instructions affecting a card or slot in the armor zones. -/
inductive EquipmentOperation where
  /-- Reveal a face or turn the source face up. -/
  | face (change : EquipmentFaceEffect)
  /-- Equip the source to another empty armor slot chosen during resolution. -/
  | moveModular (allowOpponent : Bool) (destination : Option (PlayerId × EquipSlot) := none)
  /-- Optionally return an Ally, then destroy that returned object and discard at the end phase. -/
  | returnAllyUntilEndAndDiscard (selected : Option ObjId := none)
  /-- Destroy this source at the current link's resolution if its attack did not hit. -/
  | destroySourceIfAttackMissed
  /-- Grant Ward for the declared resource amount and schedule the source's destruction. -/
  | wardForDeclaredX (amount : Option Nat := none)
  /-- The resolving player creates tokens as instructed by another player's effect. -/
  | createTokenFromEffect (controller : PlayerId) (token : CardId) (count : Nat)
  /-- Resume a single pending token creation after its recipient declines a replacement. -/
  | resumeTokenEntry (creator : PlayerId) (token : CardId) (count cranked : Nat)
      (counters : List (CounterKind × Nat)) (reward : Option TokenCounterReward) (goAgain : Option Nat)
      (copiedFrom : Option ObjId) (declined : List ObjId) (effectController : Option PlayerId := none)
  /-- Resume the creation of Frostbite in the selected exposed armor slots. -/
  | resumeExposedFrostbite (creator : PlayerId) (slots : List (PlayerId × EquipSlot)) (declined : List ObjId)
      (countAdjusted : Bool := false) (reductionsRemaining : Nat := 0)
  /-- Equip a chosen existing card from another hero's loadout, keeping its current object state. -/
  | takeEquippedEquipment (player : PlayerRef) (selected : Option ObjId := none)
  /-- The indicated hero chooses up to the declared X eligible equipment they control, then the effect's controller chooses one. -/
  | chooseRequiredDefender (player : PlayerRef) (selected : List ObjId := [])
  /-- Require this exact equipment when its controller next defends this source's attacks during the turn. -/
  | requireDefender (player : PlayerId) (equipment : ObjId)
  /-- Equip a Base with Proto in its name to an empty slot from the controller's inventory. -/
  | equipProto (selected : Option ObjId := none)
  /-- Equip up to the declared number of cards from inventory in their legal slots. -/
  | equipFromInventory (remaining : Option Nat := none) (selected : Option (ObjId × Option EquipSlot) := none)
  /-- Equip up to the declared number of matching cards from inventory in their legal slots. -/
  | equipFromInventoryMatching (filter : CardFilter) (remaining : Option Nat := none)
      (selected : Option (ObjId × Option EquipSlot) := none)
  /-- Give each currently controlled Evo permanent +1 defense this turn. -/
  | increaseEvoDefense
  /-- Give one matching controlled permanent an activation discount and a token reward for damaging an opponent. -/
  | preparePermanentDamageAbility (filter : CardFilter) (discount : Nat) (token : CardId)
      (chosen : Option ObjId := none)
  /-- Put the resolving physical source under a controlled Evo permanent. -/
  | putSourceUnderEvo (host : Option ObjId := none)
  /-- Select the additional Hyper Drivers that will transform into an Evo Breaker. -/
  | chooseEvoBreakerMaterials (slot : EquipSlot) (selected : List ObjId := [])
  /-- Transform the Base and chosen Hyper Drivers into the source Evo Breaker. -/
  | equipEvoBreaker (slot : EquipSlot) (selected : List ObjId)
  /-- Optionally destroy a material under this Evo to receive the indicated reward. -/
  | destroyEvoMaterial (reward : EvoMaterialReward) (material : Option EvoMaterial := none)
  /-- Put the exact card banished for a Boost cost under the source permanent. -/
  | attachBoostBanishedCard (card : Option ObjId := none)
  /-- Draw a card if the source has at least this many matching sub-cards as the trigger resolves. -/
  | drawWithMatchingSubcards (filter : CardFilter) (minimum : Nat)
  /-- Optionally put a matching graveyard card below the indicated number of deck cards. -/
  | recoverCardAtDepth (filter : CardFilter) (preceding : Nat)
  /-- Resolve Singularity by transforming a hero, a weapon, and four equipped Evos. -/
  | formMechropotent (weapon : Option ObjId := none)
  /-- The next prevention effect this turn has one less capacity against physical damage. -/
  | reduceNextPhysicalPrevention
  /-- This turn, optionally discard an instant to prevent damage from an opponent source and draw. -/
  | installDiscardInstantPrevention (amount : Nat)
  /-- Equip the exact source from the graveyard and put a counter on it. -/
  | restoreGraveyardWeapon (counter : CounterKind)
  /-- Remove all of the designated counters from up to one opposing object per matching equipped card. -/
  | clearCountersByEquippedCount (player : PlayerRef) (equipped targets : CardFilter) (kind : CounterKind)
  /-- Create Frostbite in exposed armor zones, under the control of their respective heroes. -/
  | createFrostbiteAt (placement : ExposedArmorPlacement) (selected : Option (PlayerId × EquipSlot) := none)
deriving DecidableEq, Repr

/-- Select the cards to destroy together and any reward for their destruction. -/
inductive CardDestruction where
  /-- Destroy every card in the arsenal, optionally rewarding each destruction. -/
  | arsenal (tokenPerCard : Option CardId := none)
  /-- Destroy up to this many cards from the top of the deck. -/
  | deckTop (count : Nat)
  /-- Destroy every controlled permanent that matches the filter. -/
  | permanents (filter : CardFilter)
  /-- Choose and destroy one matching public permanent controlled by any hero. -/
  | onePermanent (filter : CardFilter)
  /-- The controller chooses and destroys a defending card from any open link. -/
  | defendingCard
  /-- Destroy distinct named Aura tokens controlled by one hero and power the source per destruction. -/
  | namedAuraTokensForAttack (count : Nat) (selected : List ObjId := [])
  /-- Destroy all matching permanents and strengthen the specified attack per successful destruction. -/
  | permanentsForAttack (filter : CardFilter) (powerPerDestroyed : Nat) (defeatOnMiss : Option PlayerRef)
      (link : Option LinkId := none)
  /-- Destroy a declared Ally and create tokens for its controller based on its current cost. -/
  | allyAtCost (target : ObjRef) (token : CardId)
  /-- Destroy the target, then the player may put a matching card of no greater cost from hand into the arena. -/
  | replaceFromHand (target : ObjRef) (filter : CardFilter)
  /-- Optionally choose and destroy a frozen arsenal card or non-hero permanent. -/
  | frozenArsenalOrPermanent
  /-- Put defense penalties on one chosen equipment, destroying it at zero defense. -/
  | weakenEquipment (amount : Nat) (filter : CardFilter := .any) (equippedOnly : Bool := false)
  /-- Destroy a chosen Aura token and prohibit that hero from making Auras with the destroyed names. -/
  | banDestroyedAuraNames (selected : Option ObjId := none)
  /-- Optionally destroy one installed Aura controlled by a hero with the given class. -/
  | destroyAuraOfHeroClass (class_ : ClassType) (selected : Option ObjId := none)
  /-- Destroy one non-token Aura owned by the hit hero, bounded by actual damage. -/
  | ownedAuraForHit (dealt : Option Nat := none)
  /-- Destroy an Aura at or below the cost limit, then optionally destroy a matching permanent to repeat. -/
  | repeatAuraDestruction (costLimit : NumExpr) (repeatCost : CardFilter)
  /-- Choose up to one cost-bounded Aura and up to that many Aura tokens, then destroy them together. -/
  | chooseCostBoundedAuraAndTokens (limit : NumExpr) (selected : List ObjId := [])
  /-- Destroy the still-legal Aura token targets declared for the current play. -/
  | declaredAuraTokens
  /-- Each living hero chooses and destroys their own matching permanent in turn order. -/
  | eachHeroChooses (filter : CardFilter)
  /-- Each living hero chooses the required number of permanents, then destroy all selections. -/
  | eachHeroDestroys (filter : CardFilter) (count : NumExpr)
  /-- Choose any number of living heroes whose matching permanents can be destroyed. -/
  | chooseHeroes (filter : CardFilter) (controllerChooses : Bool) (selected : List PlayerId := [])
  /-- Collect the permanents for each remaining hero before destroying the complete selection. -/
  | collectPermanents (filter : CardFilter) (controllerChooses : Bool) (remaining : List PlayerId)
      (selected : List ObjId) (perHero : Nat := 1) (chosenHere : Nat := 0)
deriving DecidableEq, Repr

/-- Follow-up to choosing a card from an inspected hand for the bottom of its owner's deck. -/
inductive HandBottomReward where
  /-- The hand's owner draws a card even if their hand was empty. -/
  | draw
  /-- Reveal the selected card, then its owner creates the token after it moves. -/
  | revealForToken (token : CardId)
deriving DecidableEq, Repr

/-- Source of a card chosen for the bottom of its owner's deck. -/
inductive DeckBottomSource where
  /-- Choose from the arsenal, optionally using its owner as the chooser. -/
  | arsenal (ownerChooses : Bool := false)
  /-- Choose an arsenal card, then draw and create the token if it is put on deck bottom. -/
  | arsenalForDrawAndToken (token : CardId)
  /-- The player chooses a permanent they control matching the filter. -/
  | permanent (filter : CardFilter)
deriving DecidableEq, Repr

/-- Reward after at least one Gold token is stolen from a hero with more Gold. -/
inductive GoldRaidReward where
  /-- The next attack gets additional power. -/
  | power (amount : Int)
  /-- The next attack gains the indicated keyword. -/
  | keyword (keyword : KeywordInst)
deriving DecidableEq, Repr

/-- Choose how to transfer or return arena objects. -/
inductive PermanentControl where
  /-- Gain control of an exact low-cost item in the arena or on the stack. -/
  | gainLowCostItem (previous : PlayerRef) (target : ObjId)
  /-- Take an Aura token controlled by the specified hero until the turn finishes. -/
  | takeAuraTokenUntilEnd (previous : PlayerRef) (chosen : Option ObjId := none)
  /-- Restore the previous controller of this borrowed permanent. -/
  | returnBorrowedPermanent (owner borrower : PlayerId) (target : ObjId)
  /-- Choose and steal a permanent until this action phase ends, optionally untapping it first. -/
  | stealUntilActionPhaseEnd (victim : PlayerRef) (filter : CardFilter)
      (untapFirst : Bool) (chosen : Option ObjId := none)
  /-- Restore an exact stolen object to its previous controller and equipment zone if appropriate. -/
  | returnAfterActionPhase (owner borrower : PlayerId) (target : ObjId) (wasEquipped : Bool)
  /-- Choose the indicated number of a hero’s Items before transferring any of them. -/
  | stealItems (victim : PlayerRef) (amount : Nat := 0) (chosen : List ObjId := [])
  /-- Transfer one already selected Item if it still belongs to the original controller. -/
  | stealSelectedItem (victim : PlayerId) (chosen : ObjId)
  /-- Transfer an already selected item or landmark to the effect controller. -/
  | takeSelectedPermanent (previous : PlayerId) (chosen : ObjId)
  /-- The effect controller chooses a matching permanent. -/
  | transfer (previous next : PlayerRef) (filter : CardFilter)
      (drawIfUnchanged : Bool) (chosen : Option ObjId)
  /-- Take one Gold token, with an optional token or damage reward if it cannot be taken. -/
  | stealGold (previous : PlayerRef) (createIfUnchanged : Option CardId := none)
      (chosen : Option ObjId := none) (damageIfUnchanged : Nat := 0)
  /-- Give a selected Gold token to another hero and put the source on the bottom of its owner's deck. -/
  | giveGold (recipient : Option PlayerId := none) (chosen : Option ObjId := none)
  /-- A hero takes damage unless they give a Gold token. A Thief repeats the instruction. -/
  | demandGold (victim : PlayerRef) (damage : Nat)
      (remaining : Option Nat := none) (chosen : Option ObjId := none)
  /-- Take one Gold token from each player who had more Gold at the start of this instruction. -/
  | raidGold (reward : GoldRaidReward) (remaining : Option (List PlayerId) := none)
      (gained : Bool := false) (chosen : Option ObjId := none)
  /-- Return a matching permanent the effect controller controls to its owner's hand. -/
  | returnControlledToHand (filter : CardFilter)
  /-- Choose a current Aura's live name and return one Aura with that name. -/
  | nameAndReturnAura (owner : PlayerRef) (chosen : Option (ObjId × String) := none)
  /-- Return this hero's Aura permanents with the name previously recorded on the attack. -/
  | returnNamedAuras (owner : PlayerRef)
  /-- The effect controller chooses a matching permanent from any opponent. -/
  | stealOpposing (filter : CardFilter)
deriving DecidableEq, Repr

/-- Ways an effect can let its controller play a card that entered a graveyard. -/
inductive GraveyardPlay where
  /-- Choose your own matching card to play as an instant and banish it again on graveyard entry. -/
  | asInstant (filter : CardFilter)
  /-- Choose a matching public card from the indicated graveyard to play at its usual timing. -/
  | choose (owner : PlayerRef) (filter : CardFilter) (duration : Duration)
  /-- Permit an eligible discarded instant to be played from its graveyard this turn. -/
  | allowDiscardedInstant (card : Option ObjId := none)
  /-- Grant ordinary play timing to a declared face-up card in the controller's graveyard. -/
  | allowTarget (card : ObjRef)
  /-- Choose a public graveyard card and waive only its base resource cost for this turn. -/
  | optionallyPlayWithoutBaseResources (filter : CardFilter) (selected : Option ObjId := none)
  /-- Permit one matching card to be played from the controller's graveyard this turn. -/
  | oneMatching (filter : CardFilter)
deriving DecidableEq, Repr

/-- Mutations and rewards that explicitly refer to the shared Treasure Island macro. -/
inductive TreasureIslandEffect where
  /-- Add a gold counter, optionally chosen by the instruction's controller. -/
  | addGold (optional : Bool := false)
  /-- Remove up to this much gold and award that many Gold tokens. -/
  | claimDamage (amount : Nat)
  /-- Take half, rounded up, or take all the gold when the controller is a Thief. -/
  | divvyUp
  /-- The controller may remove one counter. Only a Thief earns a Gold token. -/
  | takeOne (accepted : Bool := false)
deriving DecidableEq, Repr

/-- The first individual damage event of a mixed arcane damage effect. -/
inductive ArcaneDamageFirst where
  /-- Prepare damage to the declared hero first. -/
  | hero
  /-- Prepare damage to this exact Ally first. -/
  | ally (id : ObjId)
deriving DecidableEq, Repr

/-- Arcane damage to declared recipients, including events with the controller's hero as source. -/
inductive ArcaneDamageInstruction where
  /-- The resolving Runechant deals 1 arcane damage to its chosen hero. -/
  | runechant (target : PlayerRef)
  /-- The controller's hero deals the amount to the declared hero. -/
  | fromHero (target : PlayerRef) (amount : Nat)
  /-- The controller's hero deals the amount to a declared living card. -/
  | fromHeroToLiving (target : ObjRef) (amount : Nat)
  /-- An attack action card on the active link deals arcane damage to that link's defending hero. -/
  | fromActiveAttackAction (source : ObjRef) (amount : Nat)
  /-- Deal the amount to each declared hero. -/
  | pair (first second : PlayerRef) (amount : Nat)
  /-- Deal the amount to every opposing hero, optionally including the controller. -/
  | opponents (amount : Nat) (includeController : Bool := false)
  /-- Choose one opposing hero as this damage effect resolves. -/
  | chosenOpponent (amount : Nat)
  /-- Deal the amount to the declared hero and their selected Allies. -/
  | declaredHeroAndAllies (amount : Nat) (first : Option ArcaneDamageFirst := none)
  /-- Deal the same amount simultaneously to the declared living objects. -/
  | livingObjects (amount : Nat) (targets : List ObjId := []) (first : Option ObjId := none)
  /-- Destroy the declared Aura targets and deal the count actually destroyed to the declared hero. -/
  | afterDestroyingDeclaredAuras
deriving DecidableEq, Repr

/-- Add or transfer counters on public objects. -/
inductive CounterInstruction where
  /-- Optionally move a counter from the resolving source to an entering permanent. -/
  | fromSource (target : Option ObjId := none) (accepted : Bool := false)
  /-- Choose any number of counters from the controller's matching objects. -/
  | gather (filter : CardFilter)
  /-- Transfer the confirmed count from this donor to the source. -/
  | gatherFrom (filter : CardFilter) (donor : ObjId) (count : Nat)
  /-- Add the declared X counters to each still-valid target for this play. -/
  | addToDeclared (filter : CardFilter)
deriving DecidableEq, Repr

/-- Reward after the controller successfully chooses and removes counters from a permanent. -/
inductive CounterRemovalReward where
  /-- Give the controller this many resources. -/
  | resources (amount : Nat)
  /-- Destroy the source, then draw this many cards. -/
  | destroySourceThenDraw (count : Nat)
  /-- Increase the source's defense for the active chain link while it is defending. -/
  | defenseThisLink (amount : Nat)
deriving DecidableEq, Repr

/-- How a source is kept in play for each maintenance counter on it. -/
inductive CounterMaintenance where
  /-- Put one matching pitch card on the bottom of the controller's deck per flow counter. -/
  | channel (supertype : Supertype)
  /-- Banish one matching card from the controller's graveyard per counter. -/
  | graveyard (counter : CounterKind) (filter : CardFilter)
  /-- Destroy one matching controlled permanent per counter, or destroy the source. -/
  | destroyControlled (counter : CounterKind) (filter : CardFilter) (selected : List ObjId := [])
deriving DecidableEq, Repr

/-- Who is frozen and whose next turn ends the freeze. -/
inductive HeroFreezeScope where
  /-- Freeze the hero and their equipment until the effect controller's next turn. -/
  | heroAndEquipment
  /-- Freeze only the hero until the start of their own next turn. -/
  | heroUntilOwnTurn
  /-- Choose up to one equipment, item, and Ally per living hero. -/
  | equipmentItemsAndAllies (remaining : Option (List (PlayerId × CardFilter)) := none)
      (selected : List ObjId := [])
  /-- Freeze the complete set chosen by the effect controller. -/
  | selectedEquipmentItemsAndAllies (selected : List ObjId)
deriving DecidableEq, Repr

/-- Stages of looking, naming, and revealing from a privately viewed hand. -/
inductive NamedHandReveal where
  /-- Privately show the selected opponent's current hand. -/
  | look
  /-- Offer every known card name to the effect controller. -/
  | chooseName
  /-- Announce the chosen name before the first sample. -/
  | declareName (name : String)
  /-- Choose one random card from the opponent's current hand. -/
  | sample (name : String)
  /-- Reveal the sample and check the declared name. -/
  | reveal (name : String) (card : ObjId)
deriving DecidableEq, Repr

/-- Instructions for sampling random cards from a hero's hand. -/
inductive RandomHandDestination where
  /-- Let the owner put the sampled cards on the bottom of their own deck in any order. -/
  | deckBottom
  /-- Banish the sampled cards face-up, then have the hero draw a card. -/
  | banishAndDraw
  /-- Look, name a card, and repeatedly reveal from the same hand to earn a token on a match. -/
  | guessNamedCard (token : CardId) (stage : NamedHandReveal := .look)
deriving DecidableEq, Repr

/-- Public objects to shuffle into the decks of their owners. -/
inductive ShufflePublicScope where
  /-- Choose the given number of matching public cards, or as many as possible if fewer exist. -/
  | selectedFrom (source : ZoneRef) (maximum : Nat := 1) (optional : Bool := false)
  /-- Move every matching permanent controlled by the effect controller. -/
  | allControlledPermanents
  /-- Sample without replacement, then return the matching cards and optionally gain life for them. -/
  | sampleGraveyard (remaining : Nat) (selected : List ObjId := []) (gainLifePerReturn : Bool := false)
deriving DecidableEq, Repr

/-- Select cards to join, leave, or be returned from a combat-chain link. -/
inductive DefendingCardMove where
  /-- Return a defender to its owner, optionally requiring a controlled weapon attack of this subtype. -/
  | returnToHand (includePriorLinks : Bool) (controlledWeaponSubtype : Option Subtype := none)
      (onlyWeaponAttacks : Bool := false)
  /-- Choose a card from hand or arsenal to add as a defending card. -/
  | joinFrom (origin : ZoneRef)
  /-- Banish any number of matching hand cards before adding them as defenders. -/
  | banishFromHandThenJoin
  /-- Add the exact banished objects from the preceding hand selection. -/
  | joinBanishedCards (cards : List ObjId)
  /-- Banish a chosen defender on the active chain link. -/
  | banishActive
  /-- Optionally banish a defender whose defense is below the number of matching controlled links. -/
  | banishBelowChainLinks (tag : Supertype) (resolved : Option (List ObjId) := none)
  /-- Select up to two cards for a delayed return when the current chain link resolves. -/
  | returnAtLinkResolution (selected : List ObjId := []) (confirmed : Bool := false)
deriving DecidableEq, Repr

/-- What a card receives after its target's counters are removed. -/
inductive CounterClearReward where
  /-- Deal two damage to the target's controller if at least two counters were removed. -/
  | damageController
  /-- Make one token per counter removed. -/
  | tokens (token : CardId)
deriving DecidableEq, Repr

/-- Follow-up for spending a counter from the weapon that hit. -/
inductive WeaponCounterReward where
  /-- Destroy one card in the affected hero's arsenal. -/
  | destroyArsenalCard
  /-- Destroy one aura controlled by the affected hero. -/
  | destroyAura
  /-- The affected hero discards a card. -/
  | discardCard
  /-- The affected hero loses life without taking damage. -/
  | loseLife (amount : Nat)
  /-- The affected hero becomes marked. -/
  | markHero
deriving DecidableEq, Repr

/-- Optional upper bound on the resource cost of a card put on deck from a graveyard. -/
inductive GraveyardDeckCostLimit where
  /-- Compare with the triggering attack's power. -/
  | sourceAttackPower
  /-- Compare with the value obtained at resolution. -/
  | resolvedPower (power : Nat)
deriving DecidableEq, Repr

/-- Which action category a hero may play or activate. -/
inductive ActionCategoryAllowance where
  /-- Permit only attacks and weapon actions. -/
  | attackAndWeaponOnly
  /-- Permit only actions that are neither attacks nor weapon actions. -/
  | nonAttackAndNonWeaponOnly
deriving DecidableEq, Repr

/-- An effect applied independently to the heroes in turn order. -/
inductive HeroGroupEffect where
  /-- Search for a card and attack with it without playing that card. -/
  | attackWithSearchedCard (filter : CardFilter)
  /-- The next damage to the declared other hero is dealt to this hero, with fixed prevention. -/
  | redirectNextDamageToSource (target : PlayerRef) (prevent : Nat)
  /-- Each eligible hero draws one card. -/
  | draw (includeController : Bool)
  /-- Each eligible hero draws up to their hero's Intellect (CR 4.4.3f). -/
  | refillHand (includeController : Bool)
  /-- One hero draws up to their hero's Intellect. -/
  | refillHandOf (player : PlayerRef)
  /-- Each other hero chooses an unchosen token, then the controller creates tokens. -/
  | eachOtherHeroChoosesToken (tokens : List CardId) (reward : List CardId)
  /-- Each hero chooses another hero; the chosen hero creates every listed token. -/
  | eachChoosesAnotherHeroForTokens (tokens : List CardId)
  /-- Each hero may search their deck for a matching item into the arena, then shuffle. -/
  | searchItemIntoArenaForEachHero (filter : CardFilter) (remaining : Option (List PlayerId) := none)
      (loaded : List PlayerId := [])
  /-- Resume after one hero's item search, tracking success by arena growth. -/
  | finishItemSearchForHero (filter : CardFilter) (player : PlayerId) (before : Nat)
      (remaining : List PlayerId) (loaded : List PlayerId)
  /-- The opposing hero chooses and destroys a matching non-hero permanent they control. -/
  | opposingHeroDestroysChosenPermanent (filter : CardFilter)
  /-- Each hero may search a named item into the arena; two or more successes grant Go Again. -/
  | searchNamedItemIntoArenaForEachHero (filter : CardFilter) (remaining : Option (List PlayerId) := none)
      (loaded : List PlayerId := [])
  /-- Resume after one hero's named item search, tracking success by arena growth. -/
  | finishNamedItemSearchForHero (filter : CardFilter) (player : PlayerId) (before : Nat)
      (remaining : List PlayerId) (loaded : List PlayerId)
  /-- Each eligible hero gains one life. -/
  | gainLife (includeController : Bool)
  /-- Each hero chooses their permitted action category for their next turn. -/
  | chooseActionCategoryNextTurn
  /-- Make the first opposing hero who draws in this action phase discard one card. -/
  | discardOnNextOpposingDraw
  /-- Choose an opposing hero while the effect resolves, then set up a bonus for their Clash. -/
  | chooseClashRevealBonus (amount : Int) (reward : CardId)
  /-- Privately inspect and reorder the first cards of the shared event deck. -/
  | lookAndOrderPalaceDeck (count : Nat)
  /-- Put the viewed event cards back in the chosen order. -/
  | reorderPalaceDeck (order : List ObjId)
  /-- Shuffle the shared event deck, return this event to its bottom, and flip its new top. -/
  | shuffleAndFlipPalaceEvent (shuffled : Bool := false)
  /-- Equip an eligible event from the stack, after its controller opts in. -/
  | equipPalaceEvent (accepted : Bool := false)
  /-- The next positive, smaller damage event from this hero deals at least this amount. -/
  | raiseNextDamageTo (minimum : Nat)
  /-- Independently clash with every opposing hero clockwise from the controller. -/
  | clashWithEachOpposingHero
  /-- Take an extra turn after the current turn ends. -/
  | scheduleExtraTurn
  /-- Snapshot life totals and have each strictly higher-life hero discard once. -/
  | discardAtHigherLife
  /-- Each living hero with more life than the controller loses this much life. -/
  | loseLifeAtHigherLife (amount : Nat)
  /-- Have a chosen opponent draw, then reduce their attacks against the controller. -/
  | chooseOpponentDrawAndPower (power : Int)
  /-- Have heroes exchange cards from hand or arsenal with the top of their own deck. -/
  | exchangeHeldForDraw (recipient : Option PlayerId := none)
  /-- The chosen hero loses the game. -/
  | defeatHero (player : PlayerRef)
  /-- Each controlled Dagger deals damage to this hero; destroy them after all damage. -/
  | controlledDaggersHitHero (recipient : PlayerRef)
  /-- Each hero secretly chooses a number; the unique highest choice loses life and may find a card. -/
  | secretNumberDeckSearch (maximum : Nat) (remaining : Option (List PlayerId) := none)
      (chosen : List (PlayerId × Nat) := [])
  /-- Each hero banishes from hand in order, then those who did not banish enough power lose life. -/
  | banishHandForPower (minimum : Int) (remaining : Option (List PlayerId) := none)
      (loseLife : List PlayerId := []) (selected : Option ObjId := none)
  /-- Declare a nonnegative number and watch the next physical hero damage at least that large. -/
  | declarePhysicalDamageThreshold (token : CardId) (number : Option Nat := none) (confirmed : Bool := false)
  /-- Commit the chosen order when both a power bonus and a pending reduction can replace this gain. -/
  | settleAttackPowerReplacement (attack : ObjId) (link : LinkId) (raw : Int)
      (ownOrReaction reduceFirst : Bool)
  /-- Continue a live increase after its event order or its replacement order was chosen. -/
  | settleContinuousAttackPowerReplacement (attack : ObjId) (link : LinkId)
      (gains : List (ContinuousPowerGainKey × Int × Int)) (firstChosen : Bool)
      (reduceFirst : Option Bool)
deriving DecidableEq, Repr

/-- Where the equipped weapon comes from and whether the choice costs resources. -/
inductive WeaponRetrievalSource where
  /-- Select an eligible weapon from the graveyard and pay one resource to equip it. -/
  | graveyardAtResourceCost
  /-- Equip up to this many selected weapons from the graveyard without a separate payment. -/
  | graveyardUpTo (maximum : Nat)
  /-- Equip a weapon from inventory without paying a cost. -/
  | inventory
  /-- Equip a weapon from the face-up banished zone without paying a cost. -/
  | banished
deriving DecidableEq, Repr

/-- Recipient choice for creating one token per living hero. -/
inductive HeroTokenRecipients where
  /-- Give the token to all eligible heroes, optionally excluding the effect controller. -/
  | all (includeController : Bool)
  /-- The effect controller chooses any number of living heroes. -/
  | chooseAny
  /-- Continue collecting choices before creating tokens for the chosen heroes. -/
  | choosing (remaining selected : List PlayerId)
  /-- Each selected hero creates the named token under their own control. -/
  | eachCreates (players : List PlayerId)
  /-- Give each living opponent an independent random token from the given options. -/
  | randomForOpponents (otherTokens : List CardId)
deriving DecidableEq, Repr

/-- A life gain instruction or its one-use replacement. -/
inductive LifeGainEffect where
  /-- Gain life after applying the next relevant replacement effect. -/
  | gain (player : PlayerRef) (amount : NumExpr)
  /-- The next positive life gain by any hero this turn becomes life loss. -/
  | installLossReplacement
  /-- Prevent all heroes from gaining life for the remainder of this turn. -/
  | prohibitThisTurn
  /-- Consume the chosen replacement and make this hero lose the proposed amount instead. -/
  | applyLossReplacement (id : Nat) (player : PlayerId) (amount : Nat)
  /-- Replace an opposing gain with loss and token creation for the source controller. -/
  | applyOpposingLossAndTokens (source : ObjId) (abilityIndex : Nat) (controller : PlayerId)
      (amount : Nat) (token : CardId)
deriving DecidableEq, Repr

/-- Life-loss effects can apply to living arena cards independently of damage. -/
inductive LifeLossInstruction where
  /-- Resolve the Blood Debt ability of the exact face-up banished source. -/
  | bloodDebt
  /-- Each opposing hero and ally that damaged the controller this turn loses this amount. -/
  | opposingLivingDamageSources (amount : Nat)
  /-- Choose and pay up to the given life, then create that many tokens in a single event. -/
  | payLifeForTokens (maximum : Nat) (token : CardId)
  /-- Reduce the life of this exact non-hero living object. -/
  | livingCard (card : ObjId) (amount : Nat)
  /-- Lose life for permanents counted at a phase boundary; destroy the source above a threshold. -/
  | forPhasePermanentCount (filter : CardFilter) (destroyAt : Nat) (snapshot : Option (PlayerId × Nat) := none)
deriving DecidableEq, Repr

/-- The public effect of triggering or negating Phantasm on an attack. -/
inductive PhantasmOperation where
  /-- A pending Phantasm trigger for one qualifying defender. -/
  | resolve (attack defender : ObjId)
  /-- Recheck a live attack after it gained Phantasm from a reaction. -/
  | recheckAttack (attack : ObjId)
  /-- Negate every Phantasm trigger for the declared attack. -/
  | negate (attack : ObjRef)
deriving DecidableEq, Repr

/-- Primitive rule effects refer to the public object and player identities in their scope. -/
inductive Prim where
  /-- Put or remove gold counters on the shared macro if it is in play. -/
  | treasureIsland (instruction : TreasureIslandEffect)
  /-- Reveal one card from a deck and perform the specified follow-up. -/
  | revealDeckTop (effect : DeckTopRevealEffect)
  /-- Carry out an instruction involving a card in arsenal or entering the arsenal. -/
  | arsenalEffect (effect : ArsenalEffect)
  /-- Name a card and prohibit its use according to the stated scope (CR 8.5.21). -/
  | restrictNamedCard (name : Option String := none) (scope : NameRestriction := .whileSourceInArena)
  /-- Name a card and remember the declaration for this attack until the combat chain closes. -/
  | nameCardForChain (name : Option String := none)
  /-- Name a card and apply the selected continuous effect to cards with that name. -/
  | modifyCardsByName (modifier : NamedCardModifier) (name : Option String := none)
  /-- Give the source the names of a card chosen on the open combat chain. -/
  | gainNamesFromChain
  /-- Name a card and banish its matches from all opposing graveyards. -/
  | banishNamedOpposingGraveyardCards (name : Option String := none)
  /-- Banish top cards through the first one that lacks the name chosen by this source. -/
  | banishThroughFirstOtherName (p : PlayerRef)
  /-- Initiate a weapon attack using the source weapon (CR 1.4.3, 7.2). -/
  | weaponAttack
  /-- Activate an arena source with this subtype to create an attack proxy (CR 7.2.2b). -/
  | arenaAttack (subtype : Subtype)
  /-- Copy the chosen hero and grant owned cards the resulting hero's class until the next turn. -/
  | copyHeroUntilNextTurn (target : ObjRef)
  /-- Untap the specified player's hero (CR 8.5.56). -/
  | untapHero (p : PlayerRef)
  /-- Process public announcement or a face-up change to an equipped card. -/
  | equipmentOperation (step : EquipmentOperation)
  /-- Tap the indicated hero or a matching permanent they control. -/
  | tapCards (instruction : TapInstruction)
  /-- The crowd cheers or boos the given heroes (CR 8.5.57). -/
  | crowdRespond (audience : CrowdAudience) (response : CrowdResponse)
  /-- Increase every opposing hero's card and ability payments until this turn ends. -/
  | taxOpposingPaymentsThisTurn (amount : Nat)
  /-- Increase the play cost of matching cards through the end of this turn. -/
  | taxCardPlaysThisTurn (amount : Nat) (filter : CardFilter := .any) (opposingOnly : Bool := false)
  /-- Increase the resource cost of the defending hero's next eligible card this turn (CR 5.1.7). -/
  | taxNextDefendingHeroPlay (filter : CardFilter) (amount : Nat)
  /-- Reduce resource costs of matching card plays on the active chain link (CR 5.1.7, 7.0.3d). -/
  | discountCardPlaysOnLink (filter : CardFilter) (amount : Nat) (scope : LinkCardPlayScope)
  /-- Equip equipment from the controller's graveyard to a valid empty slot (CR 8.5.41). -/
  | equipFromGraveyard (target : ObjRef := .self_)
  /-- Transform the equipped Base in this slot into the resolving Evo (CR 8.5.36). -/
  | equipEvo (slot : EquipSlot)
  /-- Choose a matching weapon in your graveyard and optionally pay one resource to equip it. -/
  | retrieveWeapon (filter : CardFilter) (source : WeaponRetrievalSource := .graveyardAtResourceCost)
      (mayDecline : Bool := false)
  /-- Choose controlled matching permanents to untap (CR 8.5.56). -/
  | untapPermanents (p : PlayerRef) (filter : CardFilter) (maximum : Nat) (optional : Bool)
  /-- Runtime continuation carrying one chosen permanent. -/
  | untapSelected (p : PlayerId) (filter : CardFilter) (selected : ObjId) (remaining : Nat)
  /-- Player `p` draws `n` cards (CR 8.5.7). -/
  | draw (p : PlayerRef) (n : NumExpr) (origin : DrawSource := .ordinary)
  /-- Runtime continuation of a draw after a mandatory replacement. -/
  | finishDraw (request : DrawReplacementRequest)
  /-- Draw once when the controller's next attack action card hits during this turn. -/
  | drawOnNextAttackActionHit (amount : Nat)
  /-- Suppress triggered effects from the next attack action card to hit this turn. -/
  | suppressNextAttackActionHit
  /-- Player `p` discards `n` random cards from hand. -/
  | discardRandom (p : PlayerRef) (n : NumExpr)
  /-- Discard the first `n` cards of the controller's hand, optionally after a chance permutation. -/
  | discardHandPrefix (n : Nat) (atRandom : Bool := false)
  /-- Until end of turn, qualifying random discards can be banished to reveal and draw. -/
  | watchRandomDiscardsForReveal (filter : CardFilter)
  /-- Banish the actual discarded card and, if successful, reveal the top card and draw on a match. -/
  | banishDiscardedThenRevealForDraw (discarded : ObjId) (filter : CardFilter)
  /-- Player `p` chooses and discards `n` cards matching `f` from hand. -/
  | discardChoice (p : PlayerRef) (f : CardFilter) (n : NumExpr)
  /-- Discard every card in the affected player's hand. -/
  | discardHand (p : PlayerRef) (drawFewer : Option Nat := none)
  /-- Put the deck's top cards into the graveyard, with an optional life loss using the first name. -/
  | deckTopToGraveyard (p : PlayerRef) (count : Nat) (loseLifeByName : Bool := false)
  /-- Destroy the group of cards specified for this hero. -/
  | destroyCards (p : PlayerRef) (selection : CardDestruction)
  /-- The effect's controller chooses and destroys one card in the specified hero's arsenal. -/
  | destroyOneArsenal (p : PlayerRef) (publicFilter : Option CardFilter := none)
      (tokenOnDestroy : Option CardId := none)
  /-- Choose an arsenal card to turn face-up, keeping the existing object identity. -/
  | chooseArsenalToTurnFaceUp (p : PlayerRef) (mayDecline : Bool) (selected : Option ObjId := none)
      (filter : Option CardFilter := none) (counter : Option CounterKind := none) (permitInstant : Bool := false)
      (bonus : Option (CardFilter × List ArsenalEntryBonus) := none)
  /-- Destroy all controlled Runechants, optionally adding one counter per actual destruction to the source. -/
  | destroyControlledRunechants (counter : Option CounterKind := none)
  /-- Put the controller's top deck card face down in an available arsenal zone. -/
  | putTopIntoArsenal
  /-- Destroy every card in all arsenals in a single instruction. -/
  | destroyAllArsenals
  /-- Destroy one uniformly selected Item in the arena. -/
  | destroyRandomArenaItem
  /-- Destroy the source and up to two other Items, then deal damage equal to the number destroyed. -/
  | destroyItemsForDamage (p : PlayerRef) (selected : List ObjId := []) (confirmed : Bool := false)
  /-- Banish every card in the affected player's arsenal (CR 8.5.1). -/
  | banishArsenal (p : PlayerRef)
  /-- Banish one card chosen by the effect's controller from the specified arsenal. -/
  | banishOneArsenal (p : PlayerRef) (publicFilter : Option CardFilter := none)
  /-- Return every card in the affected player's arsenal to their hand (CR 8.5.15). -/
  | returnArsenalToHand (p : PlayerRef)
  /-- Pay the maintenance cost for all existing counters or destroy the source. -/
  | payCounterMaintenance (maintenance : CounterMaintenance)
  /-- Inspect or modify cards already in the banished zone. -/
  | banishedCardEffect (instruction : BanishedCardEffect)
  /-- Turn the exact source object of Watery Grave face-down if still in its owner's graveyard. -/
  | concealSourceInGraveyard
  /-- Select one or more public cards to turn face down. -/
  | concealPublicCards (instruction : PublicConcealment)
  /-- Choose and turn this many equipped Cloaked cards face down. -/
  | concealCloakedEquipment (count : NumExpr)
  /-- Choose a card in the player's banished zone and return it to its owner's graveyard. -/
  | recoverBanished (player : PlayerRef) (optional : Bool) (reward : BanishedRecoveryReward := .none)
  /-- Resolve the declared return and check the revealed card for a Zombie reward. -/
  | recoverSelectedBanished (player : PlayerId) (card : ObjId) (reward : BanishedRecoveryReward)
  /-- Deal `n` damage of kind `kind` to player `p`'s hero (CR 7.5, 8.5.3). -/
  | dealDamage (kind : DamageKind) (p : PlayerRef) (n : NumExpr) (preventable : Bool := true)
/-- Deal arcane damage to more than one living recipient (CR 1.8.6d, 4.5.4a). -/
  | arcaneDamageToMany (damage : ArcaneDamageInstruction)
  /-- Turn this instance face up in its owner's arsenal. -/
  | revealSelfInArsenal
  /-- Gain life or process a life gain replacement (CR 6.4.9). -/
  | lifeGainEffect (instruction : LifeGainEffect)
  /-- Player `p` loses `n` life `{h}`. -/
  | loseLife (p : PlayerRef) (n : NumExpr)
  /-- Life loss for one or more living sources, independent of damage. -/
  | lifeLossEffect (instruction : LifeLossInstruction)
  /-- Adjust the unique highest- or lowest-life living hero and optionally give them a token. -/
  | adjustExtremeHeroLife (highest : Bool) (delta : Int) (token : Option CardId := none)
  /-- Player `p` gains `n` Action Points (CR 1.14.2). -/
  | gainAP (p : PlayerRef) (n : NumExpr)
  /-- Record a settled die roll after applying rerolls and ignored results. -/
  | recordDieResult (result : Nat)
  /-- Player `p` gains `n` Resource Points `{r}` (CR 1.14.2). -/
  | gainResource (p : PlayerRef) (n : NumExpr)
  /-- Player `p` gains `n` Chi Points `{c}` (CR 1.14.2). -/
  | gainChi (p : PlayerRef) (n : NumExpr)
  /-- Target opposing player `p` is intimidated (random face-down banish until End Phase) (CR 8.5.10). -/
  | intimidate (p : PlayerRef)
  /-- Banish the first card in the targeted hand after an Intimidate chance permutation. -/
  | intimidateHandFront (target : PlayerId)
  /-- Player `p` opts `n` (look at top `n` cards, put any on top or bottom) (CR 8.5.22). -/
  | opt (p : PlayerRef) (n : Nat)
  /-- Opt a count computed during resolution (CR 8.5.14). -/
  | optValue (p : PlayerRef) (n : NumExpr)
  /-- Name an action card, then open boosters for matching cards (CR 1.9.1a). -/
  | openBoosters (name : Option String := none)
  /-- Create `n` copies of token `tokenId` under player `p`'s control (CR 8.5.2). -/
  | createToken (p : PlayerRef) (tokenId : CardId) (n : Nat) (entryCounters : List (CounterKind × Nat) := [])
      (reward : Option TokenCounterReward := none)
  /-- Create and equip up to the indicated number of one-handed weapon tokens (CR 8.5.41d). -/
  | equipWeaponTokens (token : CardId) (limit : Nat := 1)
  /-- Create an independent delayed ability that copies each first Disease destruction this turn. -/
  | copyFirstDestroyedDiseasesThisTurn
  /-- Attach materials to a new permanent (CR 8.5.36). -/
  | transform (effect : Transformation)
  /-- Produce card objects in a non-arena zone (CR 8.5.40). -/
  | createCard (p : PlayerRef) (card : CardId) (count : NumExpr)
      (destination : CreatedCardDestination)
  /-- Create a variable number of tokens, or one token with a variable number of entry counters. -/
  | createTokenAmount (p : PlayerRef) (tokenId : CardId) (n : NumExpr)
      (goAgainThreshold : Option Nat := none) (entryCounter : Option CounterKind := none)
  /-- Make one new token choice per iteration, each as a separate creation event. -/
  | chooseTokenRepeatedly (tokens : List CardId) (count : NumExpr)
  /-- Create one token under the defending hero's control per live defender on this link. -/
  | createTokenForDefendingCards (tokenId : CardId)
  /-- Create tokens proportional to the controller's life gap with a higher-life opponent. -/
  | createTokenForLifeDifference (tokenId : CardId) (multiplier : Nat)
  /-- Resolve a follow-up that observes an actual hit or its damage. -/
  | attackHitReward (reward : AttackHitReward)
  /-- Destroy object `o` (CR 8.5.5). -/
  | destroy (o : ObjRef)
/-- Carry out a transfer of control over a face-up arena object (CR 8.5.35, 8.5.53, 8.5.54). -/
  | permanentControl (instruction : PermanentControl)
  /-- Banish object `o`, optionally face-down (CR 8.5.1). -/
  | banish (o : ObjRef) (faceDown : Bool)
  /-- Move object `o` to zone `dst` with deck position `pos` and facing `faceDown`. -/
  | moveCard (o : ObjRef) (dst : ZoneRef) (pos : DeckPos) (faceDown : Bool)
  /-- Flip the source to its back face and return it to its owner's hand (CR 8.5.48). -/
  | transcendSelf
  /-- Mark the indicated hero (CR 8.5.50, 9.3). -/
  | markHero (player : PlayerRef)
  /-- Player `p` puts a chosen card from hand to deck position `pos` (Sink Below, Stroke of Foresight). -/
  | putHandOnDeck (p : PlayerRef) (pos : DeckPos)
  /-- Put a public card into the resolving player's soul, optionally with their hand.
  A tracked card must still have the recorded number of concealments (CR 3.0.9). -/
  | putCardIntoSoul (card : ObjRef := .self_) (includeHand : Bool := false)
      (observedConcealments : Option Nat := none)
  /-- Put this many cards from hand on top of the deck in a chosen order. -/
  | putHandOnTop (p : PlayerRef) (count : NumExpr)
  /-- Each living hero with an empty arsenal puts their top deck card there face down. -/
  | loadEmptyArsenals
  /-- Place a paid Heave source face up in arsenal, then create the specified tokens. -/
  | heaveToArsenal (surge : CardId) (count : Nat)
  /-- Put a chosen card on the bottom of its owner's deck. -/
  | putSelectedCardOnDeckBottom (p : PlayerRef) (selection : DeckBottomSource)
  /-- Put an arsenal card on the bottom of the deck, then put the new top card face up
  into arsenal. Grant the specified keyword until end of turn if it has the given subtype. -/
  | cycleArsenal (p : PlayerRef) (subtype : Subtype) (keyword : KeywordInst)
      (selected : Option ObjId := none)
  /-- Select a matching card to add to or remove from the chain as a defender. -/
  | chooseDefendingCardMove (movement : DefendingCardMove) (filter : CardFilter)
  /-- Return the defending card picked during resolution. -/
  | returnChosenDefendingCard (id : ObjId) (includePriorLinks : Bool := false)
      (exactLink : Option LinkId := none)
  /-- Search `p`'s deck for up to `maxCount` cards matching `f`, move to `dst`, optionally reveal,
  and normally shuffle; optionally allow playing the banished card for `playableDuration`. -/
  | searchDeck (p : PlayerRef) (f : CardFilter) (maxCount : Option Nat) (dst : ZoneRef)
      (reveal : Bool) (playableDuration : Option Duration) (shuffleAfter : Bool := true)
      (exactCost : Option NumExpr := none) (maxCost : Option NumExpr := none)
      (topCount : Option NumExpr := none) (repetitions : Option NumExpr := none)
  /-- Reveal the top card and recover a matching-color Mechanologist item from banishment. -/
  | revealTopAndRecoverSameColorItem
  /-- Search for one matching card, optionally bounded by resource cost, and put it on top after shuffling. -/
  | searchDeckToTop (p : PlayerRef) (f : CardFilter) (maxCost : Option NumExpr := none)
      (strictMaximum : Bool := false) (reveal : Bool := true)
  /-- Place a selected object still in its player's deck at the top. -/
  | putChosenDeckCardOnTop (p : PlayerRef) (id : ObjId)
  /-- Put a matching card from the player's graveyard at an end of their deck. -/
  | putGraveyardCardOnDeck (p : PlayerRef) (filter : CardFilter) (putOnBottom : Bool := false)
      (mayDecline : Bool := true) (attackBonus : Option Int := none)
      (maxCostExclusive : Option GraveyardDeckCostLimit := none) (reveal : Bool := false)
  /-- Optionally put one matching public card from the player's banished zone on top of their deck. -/
  | putBanishedCardOnDeckTop (p : PlayerRef) (filter : CardFilter)
  /-- Choose a matching card in any graveyard and put it on the bottom of its owner's deck. -/
  | putFromAnyGraveyardOnBottom (filter : CardFilter) (mayDecline : Bool := false)
      (reward : Option CardId := none) (maxCostExclusive : Option NumExpr := none)
  /-- Choose one matching card from the controller's graveyard and return it to their hand. -/
  | recoverGraveyardCard (filter : CardFilter) (mayDecline : Bool)
      (keywordOnRecovery : Option KeywordInst := none) (maxCostExclusive : Option NumExpr := none)
  /-- Freeze the specified hero with the indicated duration and scope. -/
  | freezeHero (p : PlayerRef) (scope : HeroFreezeScope)
  /-- Choose a card to freeze until the effect controller's next turn (CR 8.5.34). -/
  | freezeChosenCard (p : PlayerRef) (choices : FreezeChoices) (mayDecline : Bool := false)
  /-- Resolve a freeze against the exact object chosen by the effect's controller. -/
  | freezeObject (target : ObjRef) (whileSourceInArena : Bool := false) (unfreeze : Bool := false)
  /-- Choose one hero and optionally freeze one arsenal card and one Ally of theirs. -/
  | chooseHeroToFreeze
  /-- During resolution, choose and destroy one frozen card in the specified hero's arsenal. -/
  | destroyFrozenArsenal (player : PlayerRef)
  /-- Destroy the declared living target if it is still a frozen Ally. -/
  | destroyFrozenAlly (target : ObjRef)
  /-- Each other living hero puts a matching graveyard card on the bottom of their deck. -/
  | bottomGraveyardCardForEachOtherHero (filter : CardFilter)
  /-- Order live targets of this play on top of the controller's deck. -/
  | putDeclaredGraveyardOnDeckTop (filter : CardFilter)
  /-- If arsenal is empty, look at up to `count` cards, optionally load one matching
  card face up, then put the rest on the bottom in the chooser's order. -/
  | lookDeckToArsenal (p : PlayerRef) (count : Nat) (f : CardFilter)
  /-- Privately look at up to `count` cards, place one on top and order the others on the bottom. -/
  | lookDeckToTopAndBottom (p : PlayerRef) (count : Nat)
  /-- The effect's controller privately looks at the top card of the specified deck (CR 8.5.11). -/
  | lookAtDeckTop (owner : PlayerRef) (mode : DeckTopLook := .look)
  /-- Privately inspect all cards in the selected player's hand and, when included, their arsenal. -/
  | lookAtHand (owner : PlayerRef) (includeArsenal : Bool := false)
  /-- Optionally select one face-down arsenal or equipment card to look at privately. -/
  | lookAtPrivateEquipmentOrArsenal (owner : PlayerRef)
  /-- Look at this hero's hand and banish a card the hero may play through their next turn. -/
  | inspectAndBanishFromHand (owner : PlayerRef) (playThroughNextTurn : Bool := true)
      (eligible : CardFilter := .any)
  /-- Privately inspect the given hand and choose a matching card for its owner to discard. -/
  | inspectAndDiscardFromHand (owner : PlayerRef) (filter : CardFilter) (drawForChooser : Bool := false)
  /-- Look at this hero's hand and put one card on the bottom of their deck. They then draw a card. -/
  | inspectAndBottomHandCard (owner : PlayerRef) (filter : CardFilter) (reward : HandBottomReward)
  /-- The controller chooses a card to move from hand to soul and receives matching rewards. -/
  | putHandCardIntoSoul (optional : Bool) (reward : SoulEntryReward) (eligible : CardFilter := .any)
  /-- Discard a previously selected object still in the indicated owner's hand. -/
  | discardInspectedCard (owner : PlayerId) (card : ObjId) (drawForChooser : Bool)
      (rewardToken : Option CardId := none)
  /-- Publicly reveal the indicated player's entire hand (CR 8.5.17). -/
  | revealHand (owner : PlayerRef)
  /-- Reveal every opposing hero's hand in one instruction. -/
  | revealOpposingHands
  /-- Reveal the hand, then select one matching card and move it to the stated destination. -/
  | revealHandThenMove (p : PlayerRef) (filter : CardFilter) (destination : RevealedHandDestination)
  /-- Require the target to choose cards from hand to reveal, optionally all cards off-turn. -/
  | revealHandSubset (owner : PlayerRef) (count : Nat) (allOffTurn : Bool)
      (followUp : HandRevealFollowUp)
  /-- Resolve the follow-up with only the hand cards chosen for public reveal. -/
  | finishHandReveal (owner : PlayerId) (chosen : List ObjId) (followUp : HandRevealFollowUp)
  /-- Reveal that hand, discard matching cards, and redraw or lose life per actual discard. -/
  | revealAndDiscardHand (owner : PlayerRef) (filter : CardFilter) (redraw : Bool)
  /-- Privately look at the top card and optionally banish a match to play as an instant this turn.
  With `discountFromDamage`, this requires the source to have dealt positive arcane damage
  and reduces the selected card's resource cost by that amount. -/
  | lookTopToBanishedAsInstant (p : PlayerRef) (filter : CardFilter) (discountFromDamage : Bool := false)
  /-- Privately look at cards from a hero's deck, then choose one matching card to banish face up. -/
  | lookDeckToBanish (owner : PlayerRef) (count : Nat) (eligible : CardFilter) (mayDecline : Bool)
      (permission : Option DeckBanishPermission := none)
  /-- Look at a deck prefix, banish a nonempty set of same-name cards, then order the rest on top. -/
  | banishSameNameFromDeckTop (owner : PlayerRef) (count : Nat)
  /-- Optionally banish an eligible hand card to play as an instant this turn. -/
  | banishHandToPlayAsInstant (p : PlayerRef) (filter : CardFilter) (maxCost : NumExpr)
  /-- Optionally banish a hand attack below the cost limit and allow playing it this turn. -/
  | banishHandAttackForPlay (costLimit : NumExpr) (bonus : BanishedAttackBonus)
  /-- Reveal the top card and, if it is an attack below the cost limit, banish it and allow playing it this turn. -/
  | revealTopAttackForPlay (costLimit : NumExpr)
  /-- Prepare permission to play a selected card from graveyard or banishment. -/
  | prepareGraveyardPlay (instruction : GraveyardPlay)
  /-- Optionally banish one matching hand card and draw only if the move succeeds. -/
  | banishHandThenDraw (p : PlayerRef) (filter : CardFilter) (drawCount : Nat)
  /-- Reveal the top two cards and put them into hand when they satisfy the two filters in either order. -/
  | revealTopPairToHand (p : PlayerRef) (first second : CardFilter)
  /-- Reveal the top X plus offset cards. Choose up to one revealed attack per revealed
  non-attack action, put them into hand, then deal that much arcane damage to the target. -/
  | revealActionPairsForArcane (target : PlayerRef) (offset : Nat)
  /-- Reveal the top card and put it into hand if it matches the specified characteristics. -/
  | revealTopToHandIf (p : PlayerRef) (filter : CardFilter)
      (attackBonus : Option (Int × KeywordInst) := none)
  /-- Reveal the top card and put it into the player's arena if it matches. -/
  | revealTopToArenaIf (p : PlayerRef) (filter : CardFilter)
  /-- Let the player reorder the indicated prefix of their deck. -/
  | orderDeckTop (p : PlayerRef) (count : Nat)
  /-- Apply the chosen top-to-bottom order to the current deck prefix. -/
  | reorderDeckPrefix (p : PlayerRef) (order : List ObjId)
  /-- Banish the top card, granting instant-speed play to the actual banished card if it matches. -/
  | banishTopForInstantIf (p : PlayerRef) (filter : CardFilter)
  /-- Put the chosen deck cards on the bottom in the given order. -/
  | putChosenDeckCardsOnBottom (p : PlayerRef) (cards : List ObjId)
  /-- The controller may put up to this many hand cards on the deck bottom, then draws that many. -/
  | cycleHandOnDeckBottom (maximum : Nat) (liveMaximum : Option NumExpr := none)
  /-- If the arsenal is empty, optionally put a card from hand into it face down. -/
  | reload (p : PlayerRef)
  /-- Optionally put one matching card from hand into the arena with an additional entry counter. -/
  | putHandPermanent (p : PlayerRef) (f : CardFilter) (entryCounter : Option CounterKind := none)
      (maximumCost : Option NumExpr := none)
  /-- Put up to the given number of matching public, owned cards into the arena together. -/
  | putPublicPermanents (p : PlayerRef) (filter : CardFilter) (limit : Nat) (includeGraveyard : Bool := true)
  /-- Optionally move a counter from the source to the permanent that entered. -/
  | instructCounters (kind : CounterKind) (instruction : CounterInstruction)
  /-- Put the specific card referenced by a deck-to-banish trigger into the arena. -/
  | installBanishedEventCard (card : Option ObjId := none)
  /-- If the arsenal is empty, optionally put one matching hand card into it face up
  and apply the requested draw and power bonus if the move succeeds. -/
  | putHandArsenal (p : PlayerRef) (f : CardFilter) (drawAfter : Bool)
      (powerBonus : Option Int := none)
  /-- Load an arrow face up, then let its controller grant either +1 power or the keyword. -/
  | loadArrowWithBonus (keyword : KeywordInst)
  /-- Randomize the order of a player's zone using a chance decision (CR 8.5.20). -/
  | shuffleZone (p : PlayerRef) (z : ZoneRef) (prefixLength : Option Nat := none)
  /-- Player `p` chooses up to `maxCount` cards matching `f` from `src` to shuffle into their deck.
  If `drawSame`, they then draw that many cards (Remembrance, Hope Merchant's Hood). -/
  | shuffleZoneIntoDeck (p : PlayerRef) (src : ZoneRef) (f : CardFilter)
      (maxCount : Option Nat) (drawSame : Bool) (distinctNames : Bool := false)
  /-- Shuffle matching public objects into their owners' decks. -/
  | shufflePublicCards (scope : ShufflePublicScope) (filter : CardFilter)
  /-- Reveal the top card of `p`'s deck; if it matches `f`, put it into `p`'s arsenal (Nature's Path Pilgrimage). -/
  | revealTopToArsenalIf (p : PlayerRef) (f : CardFilter) (withAim : Bool := false)
  /-- Add `n` counters of kind `k` onto object `o`. -/
  | addCounter (o : ObjRef) (k : CounterKind) (n : NumExpr)
  /-- Put counters on the live weapon that is the source of the declared target attack. -/
  | addCounterToAttackWeapon (kind : CounterKind) (count : Nat)
  /-- Remove one counter from the identified weapon, then apply its successful-payment reward. -/
  | removeWeaponCounter (weapon : ObjRef) (kind : CounterKind)
      (tokenAndDraw : Option CardId := none) (optional : Bool := false)
      (onPayment : Option (PlayerRef × WeaponCounterReward) := none)
  /-- Allocate up to the indicated number of counters among the controller's weapons. -/
  | distributeWeaponCounters (kind : CounterKind) (maximum : Nat)
  /-- Clear these counters from all controlled weapons, immediately or at the next own end phase. -/
  | clearWeaponCounters (kind : CounterKind) (atNextEndPhase : Bool) (subtype : Option Subtype := none)
  /-- Choose one matching permanent controlled by the specified hero and put counters on it. -/
  | addCounterToControlledPermanent (filter : CardFilter) (kind : CounterKind) (amount : Nat)
      (includeStack : Bool := false) (optional : Bool := false) (owner : PlayerRef := .controller)
      (every : Bool := false) (maximum : Nat := 1)
  /-- Remove up to n counters of kind k from object o (CR 1.0.1b). -/
  | removeCounter (o : ObjRef) (k : CounterKind) (n : NumExpr)
  /-- Remove all counters of kind `k` from object `o` (Dawnblade). -/
  | removeAllCounters (o : ObjRef) (k : Option CounterKind := none)
  /-- Choose one equipment, item, or weapon of this hero and remove all its steam counters. -/
  | chooseSteamCounterRemoval (p : PlayerRef)
  /-- Clear a target's counters and resolve the corresponding reward. -/
  | clearCountersWithReward (target : ObjRef) (kind : CounterKind) (reward : CounterClearReward)
  /-- Choose a matching permanent and remove the specified number of counters from it. -/
  | choosePermanentCounterRemoval (player : PlayerRef) (kind : CounterKind)
      (filter : CardFilter := .any) (maximumBaseDefense : Option Int := none) (optional : Bool := true)
      (count : NumExpr := .const 1) (equippedOnly : Bool := false)
      (reward : Option CounterRemovalReward := none)
  /-- Create a prevention shield for player `p` preventing the next `n` damage during `dur` (Bone Head Barrier). -/
  | preventNextDamage (p : PlayerRef) (n : NumExpr) (dur : Duration)
      (onlyKind : Option DamageKind := none) (firstToken : Option CardId := none)
      (maximumPerEvent : Option Nat := none)
  /-- Prevent up to `n` damage from the next single event this turn (CR 6.4.10i). -/
  | preventDamageOnce (p : PlayerRef) (n : NumExpr)
      (onlyKind : Option DamageKind := none) (firstToken : Option CardId := none)
      (onlySource : Option CardFilter := none) (chooseLivingHero : Bool := false)
      (additionalLivingRecipients : Option CardFilter := none)
  /-- Prevent the next positive damage event at or below this amount, in full. -/
  | preventDamageAtMost (p : PlayerRef) (maximum : Nat)
  /-- Select a source at resolution and shield the recipient against its damage this turn. -/
  | shieldDamageFromChosenSource (recipient : PlayerRef) (amount : Nat)
      (offerLifeToLowest : Bool := false) (selected : Option ObjId := none)
      (kind : Option DamageKind := none) (declaredSource : Option ObjRef := none)
  /-- Prevent all damage from the next eligible event to this hero, or from one Ally this turn. -/
  | preventAllDamageOnce (p : PlayerRef) (onlySource : Option CardFilter := none)
      (fromAllyUntilEndOfTurn : Option ObjRef := none)
  /-- Each action card the hero plays through the end of their next turn triggers life loss. -/
  | loseLifeForActionPlays (p : PlayerRef) (amount : Nat)
  /-- Create one token under this hero's control after each activation through their next turn. -/
  | tokenForAbilityActivations (p : PlayerRef) (token : CardId)
  /-- Immediately close the combat chain (Phantasm, Spectra) (CR 7.7). -/
  | closeCombatChain
  /-- Runtime marker for a Phantasm layer created when a defender joins during reactions. -/
  | phantasmOperation (operation : PhantasmOperation)
  /-- Charge: put a card from player `p`'s hand into their hero's Soul (CR 3.9, 8.5). -/
  | charge (p : PlayerRef)
  /-- Banish up to `n` cards from player `p`'s Soul (MON: Boltyn / Light) (CR 3.9). -/
  | banishFromSoul (p : PlayerRef) (n : Nat)
  /-- Banish the entire soul and lose one life for each card that moved. -/
  | banishSoulAndLoseLife (p : PlayerRef)
  /-- Choose a card in this player's Soul and banish it face up. -/
  | banishChosenSoulCard (owner : PlayerRef) (mayDecline : Bool)
  /-- Choose matching cards from any graveyard during resolution and banish them face up. -/
  | banishChosenGraveyardCard (count : NumExpr := .const 1) (anyFilters : List CardFilter := [.any])
  /-- Banish up to two cards from one opposing graveyard. A positive amount rewards a pair of different action types. -/
  | banishGraveyardActionsForArcane (amount : Nat) (owner : Option PlayerId := none)
  /-- Choose a face-up banished attack to play this turn, with a bonus against a hero of this talent. -/
  | prepareBanishedAttackAgainstTalent (filter : CardFilter) (talent : Talent) (power : Int)
  /-- Banish the top `n` cards of player `p`'s deck, optionally face-down (MON: Chane / Levia) (CR 3.3). -/
  | banishTopDeck (p : PlayerRef) (n : Nat) (faceDown : Bool)
  /-- Banish the controller's top card and grant the specified play permission if it matches. -/
  | banishTopWithPlayPermission (filter : CardFilter) (duration : Duration)
      (source : BanishedDeckSource := .top .controller)
  /-- Shuffle the controller's matching owned cards on the combat chain into their deck. -/
  | shuffleOwnedCardsOnChain (filter : CardFilter)
  /-- Put every card from the controller's pitch zone on top of their deck in a private order. -/
  | putPitchOnTop
  /-- Shuffle the controller's hand and arsenal into their deck, then draw one per card moved. -/
  | shuffleHandAndArsenalThenDraw
  /-- Shuffle all cards in this player's hand into their deck, then draw that many minus the reduction. -/
  | shuffleHandThenDrawFewer (player : PlayerRef) (reduction : Nat)
  /-- Banish the top cards of each living hero's deck in turn order (CR 1.9.2c, 8.5.9). -/
  | banishTopDeckForEachHero (count : Nat)
  /-- Each living hero who lost life this turn banishes one card from the indicated zone. -/
  | banishFromHeroesWithLifeLoss (zone : ZoneRef) (banishSourceFaceDown : Bool := false)
  /-- Banish up to `n` cards matching `f` from player `p`'s graveyard (MON: Levia / Shadow Brute) (CR 3.3). -/
  | banishFromGraveyard (p : PlayerRef) (f : CardFilter) (n : Nat)
  /-- Move every arsenal card, and optionally the hand, to the deck bottom in the player's chosen order. -/
  | putHeldCardsOnDeckBottom (p : PlayerRef) (includeHand : Bool := false) (limit : Option Nat := none)
  /-- Each hero chooses one card in their specified zone. After all choose, put them on deck bottom. -/
  | eachHeroMovesHeldCard (destination : HeldCardMove) (fromArsenal : Bool)
  /-- Commit the private choices of an effect affecting all heroes' hands or arsenals. -/
  | moveChosenHeldCards (cards : List ObjId) (destination : HeldCardMove)
  /-- Sample cards from a hero's hand as instructed. -/
  | randomHandMove (player : PlayerRef) (count : Nat) (destination : RandomHandDestination)
      (sampled : Bool := false)
  /-- Create one copy of each differently named controlled token with the given subtype. -/
  | createDistinctTokenCopies (sourceController targetController : PlayerRef) (subtype : Subtype)
  /-- Deal damage to a living card selected by object identity (CR 8.5.3). -/
  | dealDamageToLiving (kind : DamageKind) (target : ObjRef) (amount : NumExpr)
      (preventable : Bool := true)
  /-- Increase the next arcane damage event controlled by this player during this turn (CR 8.5.47). -/
  | amp (p : PlayerRef) (amount : Nat)
  /-- Register Amp with an amount calculated when this effect resolves. -/
  | ampAmount (p : PlayerRef) (amount : NumExpr)
  /-- Sharpen the indicated arena card and schedule removal of its power counters (CR 8.5.58). -/
  | sharpen (target : ObjRef)
  /-- Sharpen all face-up permanents that match the filter and are controlled by the player. -/
  | sharpenControlled (filter : CardFilter)
  /-- Create a wager attached to the specified attack before its damage is dealt. -/
  | wager (attack : ObjRef) (prize : WagerPrize) (opponent : Option PlayerId := none)
  /-- Resolve a wager trigger and apply its prize to the determined winner. -/
  | awardWager (attack : ObjId) (winner other : PlayerId) (prize : WagerPrize)
      (attackWinner : Option PlayerId := none)
  /-- Banish the source attack and all defending cards on its hit link. -/
  | banishAttackAndDefendingCards (link : Option LinkId := none)
  /-- Banish every card still defending on the combat chain. -/
  | banishAllDefendingCards (filter : Option CardFilter := none) (link : Option LinkId := none)
      (playWithoutResources : Bool := false)
  /-- Destroy cards still defending the combat link that caused this hit. -/
  | destroyHitLinkDefenders (link : Option LinkId := none)
  /-- Banish the hit hero's top card and a chosen defender on the same link. -/
  | banishTopAndLinkDefender (hero : Option PlayerId := none) (link : Option LinkId := none)
      (selected : Option ObjId := none)
  /-- Banish the controller's top card and give the source attack its banished card's base power. -/
  | banishTopForAttackPower (losePitch : Bool := false)
  /-- Create the named token under each hero indicated by the recipient instruction. -/
  | createTokensForHeroes (token : CardId) (recipients : HeroTokenRecipients)
  /-- Each living hero creates their own token (CR 1.9.2c). -/
  | eachHeroCreatesToken (token : CardId)
  /-- Resolve the chosen effect independently for each eligible hero. -/
  | heroGroup (effect : HeroGroupEffect)
  /-- The effect's controller chooses one opposing hero who receives the indicated token. -/
  | createTokenForChosenOpponent (token : CardId) (includeController : Bool := false)
  /-- The designated hero chooses a token, then creates it under their own control. -/
  | chooseTokenToCreate (p : PlayerRef) (tokens : List CardId)
  /-- Each opponent picks one option. The original controller creates the selected or remaining tokens. -/
  | chooseOpposingTokens (tokens : List CardId) (createUnchosen : Bool)
  /-- Continue collecting opponents' choices, then create rewards in seating order. -/
  | chooseOpposingTokensStep (tokens : List CardId) (createUnchosen : Bool)
      (waiting : List PlayerId) (awards : List (PlayerId × CardId))
  /-- Choose Disease cards during resolution and apply the printed follow-up. -/
  | cure (scope : CureScope) (award : CureAward)
  /-- Destroy the ability's source when the next End Phase begins (CR 4.4.2, 6.6.3). -/
  | destroySelfAtEndPhase
  /-- Offer to pay for a bonus to the card that caused this trigger, then schedule this source's destruction. -/
  | offerArcaneDamageIncrease (layer : Option ObjId) (cost amount : Nat)
  /-- Install the paid damage replacement on the exact card layer. -/
  | increasePlayedArcaneDamage (layer : ObjId) (amount : Nat)
  /-- Multiply or divide the base power of the attack action card that caused this trigger. -/
  | scalePlayedAttackBasePower (layer : Option ObjId) (numerator denominator : Nat)
  /-- Choose matching permanents to destroy together, with optional per-name limits and rewards. -/
  | choosePermanentsToDestroy (filter : CardFilter) (limit : NumExpr) (selected : List ObjId := [])
      (createPerDestroyed : Option CardId := none) (onePerName : Bool := false)
      (sharpenPerDestroyed : Option ObjRef := none)
  /-- Internal continuation adding to the selection of distinct opposing Diseases. -/
  | selectCure (award : CureAward) (selected : List ObjId)
  /-- Internal continuation that destroys the chosen Disease cards together. -/
  | finishCure (scope : CureScope) (award : CureAward) (selected : List ObjId)
  /-- Reveal both decks' top cards and apply an award to the decided heroes (CR 8.5.45). -/
  | clash (opposing : PlayerRef) (award : ClashAward) (mayBottomOwnReveal : Bool := false)
      (comparison : Option ClashComparison := none)
      (switchEffect : Option Nat := none)
  /-- Put a matching hand card into arsenal if any such card is available. -/
  | putRequiredHandArsenal (player : PlayerRef) (filter : CardFilter) (powerBonus : Option Int := none)
      (faceDown : Bool := false)
  /-- Reveal a hero's top card after naming one, banishing a match and making a token. -/
  | banishNamedDeckTop (p : PlayerRef) (token : CardId) (chosen : Option String := none)
  /-- Resolve the automatic Fragment ability for a defended attack (CR 8.3.43). -/
  | resolveFragment (defender : PlayerId)
  /-- Put a -1 life counter on the source if it is still living, as with Decay (CR 8.3.45). -/
  | resolveDecay
  /-- Optionally destroy one controlled Item to produce the printed reward. -/
  | galvanize (reward : GalvanizeReward)
  /-- Resolve the Item chosen for Galvanize and award its reward on destruction. -/
  | finishGalvanize (reward : GalvanizeReward) (chosen : ObjId)
  /-- Commit an already adjusted token batch with the chosen number of Crank payments. -/
  | finishTokenEntry (creator : PlayerId) (token : CardId) (count cranked : Nat)
      (entryCounters : List (CounterKind × Nat) := []) (reward : Option TokenCounterReward := none)
      (goAgainThreshold : Option Nat := none) (recipient : Option PlayerId := none)
  /-- Record an announced Crank payment for the card currently resolving on the stack. -/
  | declareCardCrank (card : ObjId)
  /-- Complete or ask for Crank before a card is put into the arena by an effect. -/
  | putCrankPermanent (card : ObjId) (recipient : PlayerId) (extraCounter : Option CounterKind)
      (pay : Option Bool := none)
  /-- The controller may take a matching face-up item from any banished zone. -/
  | acquireBanishedItem (filter : CardFilter)
  /-- Optionally banish a controlled public aura and return its new card instance with a counter. -/
  | flickerAura (filter : CardFilter) (counter : CounterKind) (selected : Option ObjId := none)
  /-- Turn a chosen face-down arsenal card face up and destroy it if it is a defense reaction. -/
  | exposeArsenalDefenseReaction (selected : Option ObjId := none)
  /-- Lock the target equipment's activations until the end of its controller's next turn. -/
  | lockEquipmentActivations (equipment : ObjRef)
  /-- Choose an equipment that cannot defend for the rest of this turn. -/
  | preventEquipmentDefense (selected : Option ObjId := none)
  /-- Choose a private card for a printed arsenal or hand exchange (CR 8.5.15). -/
  | privateCardMove (mode : PrivateCardMove)
  /-- Finish payment of the selected Runechant as an additional play cost (CR 8.3.49). -/
  | payUsurp (rune : ObjId)
  /-- Turn the reserved payment face up and substitute an eligible attack on the active link (CR 7.0.4a). -/
  | substituteAttack (oldAttack : ObjRef) (paidCard : Option ObjId := none)
  /-- A controlled Dagger deals damage, may hit, and is then destroyed. -/
  | flickDagger (dagger : ObjRef) (target : PlayerRef) (offLink : Bool := true)
      (outcome : DaggerFlickOutcome := .destroy)
  /-- Permit the controller to play the declared banished action this turn. -/
  | permitBanishedAction (card : ObjRef) (duration : Duration := .thisTurn) (rebanishOnGraveyard : Bool := false)
      (suppressedResolutionTrigger : Option Nat := none)
  /-- Banish the chosen card face up and allow play of the resulting object this turn. -/
  | banishCardToPlay (card : ObjRef) (duration : Duration := .thisTurn) (rebanishOnGraveyard : Bool := false)
      (suppressedResolutionTrigger : Option Nat := none)
deriving DecidableEq, Repr

namespace Prim

/-- Resolve Phantasm granted after defenders were declared. -/
@[match_pattern] abbrev reactionPhantasm (attack : ObjId) : Prim := .phantasmOperation (.recheckAttack attack)

/-- Activate this Ally's attack ability to create an attack proxy. -/
@[match_pattern] abbrev allyAttack : Prim := .arenaAttack .ally

/-- Freeze the hero and their equipment through the beginning of the caster's next turn. -/
abbrev freezeHeroAndEquipment (p : PlayerRef) : Prim := .freezeHero p .heroAndEquipment

/-- Banish cards and lose life until the power threshold is met or the hero is defeated. -/
abbrev banishUntilPowerOrDefeat (minimum : Int) : Prim :=
  .banishedCardEffect (.untilPowerOrDefeat minimum)

/-- Keep a Channel aura by paying one matching pitch card per flow counter. -/
abbrev payChannel (supertype : Supertype) : Prim := .payCounterMaintenance (.channel supertype)

/-- Choose a matching card from your graveyard that can be played as an instant after banishment. -/
abbrev banishGraveyardToPlayAsInstant (filter : CardFilter) : Prim :=
  .prepareGraveyardPlay (.asInstant filter)

/-- Choose and change control of a matching face-up aura, Ally, or item permanent. -/
abbrev transferPermanent (previous next : PlayerRef) (filter : CardFilter)
    (drawIfUnchanged : Bool := false) (chosen : Option ObjId := none) : Prim :=
  .permanentControl (.transfer previous next filter drawIfUnchanged chosen)

/-- Sample hand cards and let their owner order them on the bottom of their deck. -/
abbrev putRandomHandCardsOnBottom (player : PlayerRef) (count : Nat) (sampled : Bool := false) : Prim :=
  .randomHandMove player count .deckBottom sampled

/-- Tap the specified hero or one matching permanent they control. -/
abbrev tapHeroOrPermanent (p : PlayerRef) (filter : CardFilter) (selected : Option ObjId := none) : Prim :=
  .tapCards (.heroOrPermanent p filter selected)

/-- Clear a target's steam counters and deal damage to its controller if it lost at least two. -/
abbrev removeSteamCountersAndDamage (target : ObjRef) : Prim :=
  .clearCountersWithReward target .steam .damageController

/-- Choose a matching defending card and return it to its owner's hand. -/
abbrev returnDefendingCardToHand (filter : CardFilter) (includePriorLinks : Bool := false) : Prim :=
  .chooseDefendingCardMove (.returnToHand includePriorLinks) filter

/-- Shuffle exactly one matching face-up card from a public zone, if able. -/
abbrev shuffleOnePublicCard (source : ZoneRef) (filter : CardFilter) : Prim :=
  .shufflePublicCards (.selectedFrom source) filter

/-- Shuffle exactly one matching face-up banished card into the controller's deck, if able. -/
abbrev shuffleOneBanishedCard (filter : CardFilter) : Prim :=
  .shuffleOnePublicCard .banished filter

/-- Deal arcane damage to two declared heroes. -/
abbrev dealArcaneDamageToPair (first second : PlayerRef) (amount : Nat) : Prim :=
  .arcaneDamageToMany (.pair first second amount)

/-- Deal damage to surviving opponents, with an optional event to the controller. -/
abbrev dealArcaneDamageToOpponents (amount : Nat) (includeController : Bool := false) : Prim :=
  .arcaneDamageToMany (.opponents amount includeController)

/-- Destroy a hero's arsenal and optionally create a token for each destroyed card. -/
abbrev destroyArsenal (p : PlayerRef) (tokenPerCard : Option CardId := none) : Prim :=
  .destroyCards p (.arsenal tokenPerCard)

/-- Draw one card for each eligible hero. -/
@[match_pattern] abbrev drawForEachHero (includeController : Bool := true) : Prim :=
  .heroGroup (.draw includeController)

/-- Gain one life for each eligible hero. -/
@[match_pattern] abbrev gainLifeForEachHero (includeController : Bool := true) : Prim :=
  .heroGroup (.gainLife includeController)

/-- Create one token under each living hero's control. -/
@[match_pattern] abbrev createTokenForEachHero (token : CardId) (includeController : Bool := true) : Prim :=
  .createTokensForHeroes token (.all includeController)

/-- Give the specified hero life (CR 8.5). -/
@[match_pattern] abbrev gainLife (player : PlayerRef) (amount : NumExpr) : Prim :=
  .lifeGainEffect (.gain player amount)

/-- Inspect a hand, put a card on deck bottom, and have its owner draw. -/
abbrev inspectAndBottomHandCardThenDraw (player : PlayerRef) : Prim :=
  .inspectAndBottomHandCard player .any .draw

/-- The effect controller chooses an arsenal card of this hero to put on the bottom. -/
abbrev putArsenalOnDeckBottom (p : PlayerRef) : Prim :=
  .putSelectedCardOnDeckBottom p (.arsenal)

/-- Equip the source card from the controller's graveyard. -/
abbrev equipSelfFromGraveyard : Prim := .equipFromGraveyard

/-- Describe the optional transfer from the resolving source to a new permanent. -/
@[match_pattern] abbrev moveCounterToEnteringPermanent (kind : CounterKind)
    (target : Option ObjId := none) (accepted : Bool := false) : Prim :=
  .instructCounters kind (.fromSource target accepted)

/-- Describe a visibility change using the shared equipment operation. -/
@[match_pattern] abbrev equipmentFace (step : EquipmentFaceEffect) : Prim :=
  .equipmentOperation (.face step)

/-- Freeze the exact object picked by a resolving choice. -/
@[match_pattern] abbrev freezeChosenObject (id : ObjId) : Prim := .freezeObject (.declared id)

/-- Choose matching permanents to transform into the given token. -/
abbrev transformTokens (filter : CardFilter) (result : CardId) (count : Nat) : Prim :=
  .transform (.chooseTokens filter result count)

/-- Put one matching face-up card from banishment into the arena. -/
abbrev putBanishedPermanent (player : PlayerRef) (filter : CardFilter) : Prim :=
  .putPublicPermanents player filter 1 false

/-- Create tokens equal to the amount of damage dealt. -/
abbrev createTokenForAttackDamage (player : PlayerRef) (token : CardId) : Prim :=
  .attackHitReward (.createToken player token)

/-- Gain life equal to the damage dealt by the hit. -/
abbrev gainLifeForAttackDamage (player : PlayerRef) : Prim := .attackHitReward (.gainLife player)

/-- Banish the defending hero's top cards equal to the damage dealt by the hit. -/
abbrev banishTopDeckForAttackDamage : Prim := .attackHitReward .banishTopDeck

/-- Privately look at the top card of the controller's own deck (CR 8.5.11). -/
abbrev lookAtOwnDeckTop : Prim :=
  .lookAtDeckTop .controller

/-- Each hero puts a card from hand or arsenal at the bottom of their deck. -/
def eachHeroBottomsCard (fromArsenal : Bool := false) : Prim :=
  .eachHeroMovesHeldCard .bottomDeck fromArsenal

/-- Each hero banishes a card from hand or arsenal. -/
def eachHeroBanishesCard (fromArsenal : Bool := false) : Prim :=
  .eachHeroMovesHeldCard .banish fromArsenal

@[inherit_doc DeckTopRevealEffect.grantAttackKeyword]
abbrev revealDeckTopForKeyword (filter : CardFilter) (keyword : KeywordInst) : Prim :=
  .revealDeckTop (.grantAttackKeyword filter keyword)

@[inherit_doc DeckTopRevealEffect.grantDefenseOrBottom]
abbrev revealDeckTopForDefense (filter : CardFilter) (amount : Nat) : Prim :=
  .revealDeckTop (.grantDefenseOrBottom filter amount)

@[inherit_doc DeckTopRevealEffect.keepOrBottom]
abbrev revealDeckTopOrBottom (p : PlayerRef) (keep : CardFilter) : Prim :=
  .revealDeckTop (.keepOrBottom p keep)

@[inherit_doc DeckTopRevealEffect.grantNextAttackKeywordOrBottom]
abbrev revealDeckTopForNextAttack (filter : CardFilter) (keyword : Option KeywordInst := none) : Prim :=
  .revealDeckTop (.grantNextAttackKeywordOrBottom filter keyword)

@[inherit_doc DeckTopRevealEffect.putInSoulOrBottom]
abbrev revealTopToSoulOrBottom (filter : CardFilter) (life : Nat) : Prim :=
  .revealDeckTop (.putInSoulOrBottom filter life)

@[inherit_doc DeckTopRevealEffect.damageAndBanish]
abbrev revealTopWithArcaneAndBanish (damageMatch : CardFilter) (amount : Nat) (banishMatch : CardFilter) : Prim :=
  .revealDeckTop (.damageAndBanish damageMatch amount banishMatch)

@[inherit_doc DeckTopRevealEffect.rewardDamageDealt]
abbrev revealTopForDamageReward (token : CardId) : Prim :=
  .revealDeckTop (.rewardDamageDealt token)

end Prim

/-- Event pattern watched by a static replacement ability (CR 6.4). -/
inductive ReplacementWatch where
  /-- Source object would be put into its owner's graveyard from `fromZone` (Drone of Brutality). -/
  | selfWouldGoToGraveyard (fromZone : ZoneRef)
  /-- Source object would deal damage to a hero (Pounding Gale). -/
  | selfWouldDealDamageToHero
  /-- A hero's six-sided dice have been rolled and may be rerolled (CR 6.4.11, 8.5.28). -/
  | wouldRollDie6
  /-- The controller would sharpen a weapon matching this filter (Reverent Rerebrace). -/
  | wouldSharpen (filter : CardFilter)
deriving DecidableEq, Repr

/-- The two original zones that can be restricted by a prepared arrow attack. -/
inductive DefenseReactionOrigin where
  /-- Restrict defense reaction cards played from hand. -/
  | hand
  /-- Restrict defense reaction cards played from arsenal. -/
  | arsenal
deriving DecidableEq, Repr

/-- How a continuous ability determines its source's Spellvoid value. -/
inductive SpellvoidAmount where
  /-- Give this source Spellvoid only while it is untapped. -/
  | whileUntapped (amount : Nat)
  /-- Count the open combat chain links whose attacker is the controller. -/
  | controlledChainLinks
deriving DecidableEq, Repr


/-- Damage events observed by an ability during the turn it resolves. -/
inductive HeroDamageWatch where
  /-- Each hero damaged by an attack, including damage from its ability. -/
  | eachAttack
  /-- The first damage to an opposing hero from any source. -/
  | firstOpposing
  /-- Return the next positive damage no greater than the limit from the chosen weapon. -/
  | reflectFromWeapon (weapon : ObjRef) (limit : NumExpr)
deriving DecidableEq, Repr

/-- Eligibility and requirements affecting which cards can defend. -/
inductive DefenseDeclarationRule where
  /-- Equipment cannot defend this attack while the ability is functional (CR 7.3.2c). -/
  | forbidEquipmentDefenseOnAttack
  /-- Cards with this subtype cannot defend this attack (CR 7.3.2c). -/
  | forbidDefendingSubtype (subtype : Subtype)
  /-- Cards with any of these types cannot defend this attack. -/
  | forbidDefendingTypes (types : List CardType)
  /-- Cards matching this filter cannot be added as defenders of this attack. -/
  | forbidMatchingDefender (filter : CardFilter)
  /-- Cards with a name in the defending hero's public banishment cannot defend this attack. -/
  | forbidDefendersNamedInBanishment
  /-- This card can defend only an attack with no more than this base power. -/
  | onlyDefendAttackBasePowerAtMost (maximum : Int)
  /-- This card can defend only if the attacking player destroyed a matching permanent this turn. -/
  | onlyDefendIfAttackerDestroyed (filter : CardFilter)
  /-- Controlled attack action cards at or below this power cannot be defended from hand. -/
  | forbidHandDefenseAtPowerAtMost (maximum : Nat)
  /-- Require up to one equipment defender for each of the attacker's Boosts on this chain. -/
  | requireEquipmentDefenseForBoosts
  /-- Require one equipment if the attacker controls a boosted card on the combat chain. -/
  | requireEquipmentDefenseAfterBoost
  /-- The defending hero must defend with one eligible equipped card. -/
  | requireEquipmentDefense
  /-- Require equipment with -1 Defense counters up to the attacker's matching equipped count. -/
  | requireCounterEquipmentDefenseByEquipped (filter : CardFilter)
  /-- Only attack or only non-attack action cards can defend this link. -/
  | onlyActionDefenders (attackCards : Bool)
  /-- An attack action card cannot defend with base power above the attacker's link count. -/
  | capDefenderBasePowerByChainLinks
  /-- A card with a cost below the attacker's link count cannot defend this link. -/
  | minimumDefenderCostByChainLinks
  /-- Only attack action cards below the attacker's matching equipped count are barred. -/
  | minimumAttackDefenderCostByEquipped (filter : CardFilter)
  /-- Restrict the number of defending cards whose type is not Block. -/
  | nonBlockDefenseLimit (maximum : Nat)
deriving DecidableEq, Repr

/-- Restrictions on announcing cards, attacks, and activated abilities. -/
inductive AnnouncementRestriction where
  /-- The defending hero cannot use instants or defense reactions unless a defender matches this power. -/
  | forbidResponsesUnlessDefendedByEqualPower
  /-- Opponents cannot play cards or activate abilities during this source's controller's turn. -/
  | prohibitOpposingAnnouncementsOnYourTurn
  /-- Opponents cannot play instant cards or activate instant abilities while this card attacks or is on the stack. -/
  | prohibitOpposingInstantsWhileAttackingOrOnStack
  /-- Prohibit playing defense reactions sharing a name with a card in the player's graveyard. -/
  | cantPlayGraveyardNamedDefenseReaction
  /-- No hero may play a defense reaction card while this effect is active. -/
  | forbidDefenseReactionCardPlays
  /-- The affected player cannot play cards from their banished zone. -/
  | cantPlayFromBanished
  /-- The affected player cannot play attack action cards with this much base power or less. -/
  | prohibitAttackActionBasePowerLE (limit : Int)
  /-- Prohibit initiating attacks whose base power is absent or no higher than this limit. -/
  | prohibitAttacksBasePowerLE (limit : Nat)
  /-- Opponents of the specified player cannot initiate a weapon attack. -/
  | forbidOpponentWeaponAttacks
  /-- The affected weapon cannot be used to declare an attack on this effect's controller. -/
  | forbidAttackingEffectController
  /-- Defense reactions cannot be played to this card's attack link. -/
  | forbidDefenseReactionsOnAttack
  /-- Defense reaction cards cannot be played from the indicated zone on this attack. -/
  | forbidDefenseReactionsFrom (origin : DefenseReactionOrigin)
deriving DecidableEq, Repr

/-- Rules that offer or constrain damage prevention. -/
inductive DamagePreventionRule where
  /-- Destroy this permanent to prevent up to the given amount of damage to its controller. -/
  | destroySelfToPreventDamage (amount : Nat)
  /-- The affected hero may banish this permanent to prevent part of one damage event. -/
  | banishSelfToPreventDamage (amount : Nat)
  /-- Prevent this much damage per event to the controller, optionally only in combat or on the stack. -/
  | preventDamagePerEvent (amount : Nat) (kind : Option DamageKind := none) (combatOrStackOnly : Bool := false)
  /-- Prevent a damage event if exactly this amount would reach the controller. -/
  | preventExactDamage (amount : Nat)
  /-- Prevent this much on the first damage event this source replaces each turn (CR 6.4.2b). -/
  | preventFirstDamageEachTurn (amount : Nat) (earlierDamageCounts : Bool := false)
  /-- Remove counters from the source to reduce damage dealt to its controller. -/
  | removeCountersToPreventDamage (kind : CounterKind)
  /-- Spend one counter from a matching controlled permanent to prevent one arcane damage. -/
  | preventArcaneWithControlledCounter (filter : CardFilter) (kind : CounterKind)
  /-- Banish a soul card to prevent one damage and destroy the source at the end phase. -/
  | preventWithSoulAndDestroyAtEnd
  /-- On each damage event, the controller must banish a soul card to prevent one damage. -/
  | mandatorySoulPrevention
  /-- May banish one held card with this name to prevent the next lethal damage this turn. -/
  | preventNextLethalWithHeldCard (name : String)
  /-- Remove one counter to prevent this amount of damage to this living permanent. -/
  | preventOwnDamageWithCounter (kind : CounterKind) (amount : Nat)
  /-- Destroy controlled Runechants to prevent one damage per Runechant destroyed. -/
  | destroyRunechantsToPreventDamage
  /-- Prevent effects from reducing damage that this attack would deal (CR 6.4.10h). -/
  | forbidDamagePrevention
  /-- The affected hero cannot prevent arcane damage from this modifier's controller. -/
  | denyArcanePreventionFromController
  /-- Physical damage during the open combat chain cannot be prevented. -/
  | denyPhysicalPreventionThisCombatChain
  /-- Damage from the affected source cannot be prevented when it is at least this much. -/
  | denyAtLeast (minimum : Nat)
  /-- The controller’s next Runechant damage event this turn cannot be prevented. -/
  | nextRunechantDamageUnpreventable
deriving DecidableEq, Repr

mutual

/-- Deeply embedded discrete effect syntax (CR 1.7, 6.0). -/
inductive Effect where
  /-- Do nothing. -/
  | nop
  /-- Execute an atomic primitive. -/
  | prim (p : Prim)
  /-- Execute a sequence of effects in order. -/
  | seq (es : EffectList)
  /-- Conditional branch on `cond`. -/
  | ifThen (cond : Condition) (thenBranch : Effect) (elseBranch : Effect)
  /-- Optional choice: controller may perform `body`; if performed, execute `ifDone` (I18). -/
  | may (body : Effect) (ifDone : Effect)
  /-- Another player may resolve `body`; if they do, the effect controller resolves `ifDone`. -/
  | mayForPlayer (player : PlayerRef) (body ifDone : Effect)
  /-- Modal choice: choose 1 branch from `modes` (Enlightened Strike, Pummel, Razor Reflex). -/
  | chooseOne (modes : EffectList) (chooser : PlayerRef := .controller)
  /-- Perform exactly one of these effects, selected uniformly without rolling a die. -/
  | randomOne (modes : EffectList)
  /-- Roll a 6-sided die, bind the result (1-6) to `bindVar`, run matching `branches`, then `cont`. -/
  | rollDie6 (bindVar : VarId) (branches : DieBranchList) (cont : Effect)
  /-- Reveal the top `n` cards of `p`'s deck, bind the count matching `f` to `bindVar`, then run `cont` (Blessing of Deliverance). -/
  | bindRevealTopCount (p : PlayerRef) (n : Nat) (f : CardFilter) (bindVar : VarId) (cont : Effect)
  /-- Banish up to n cards from the top of a deck face up, then bind the number that match f (CR 8.5.1). -/
  | bindBanishTopCount (p : PlayerRef) (n : Nat) (f : CardFilter) (bindVar : VarId) (cont : Effect)
      (onlyIfMatched : Bool := false)
  /-- Evaluate a number now and bind it for a later instruction. -/
  | bindNumber (bindVar : VarId) (value : NumExpr) (cont : Effect)
  /-- Offer to pitch one matching face-up card from the controller's graveyard. -/
  | pitchGraveyardCard (filter : CardFilter) (selected : Option ObjId := none)
  /-- Add this equipment to the active link, asking first if the defense is optional. -/
  | defendWithSourceEquipment (choice : SourceEquipmentDefense := .optional)
  /-- Reveal the top deck card and run the continuation with its pitch. An empty deck skips the
  continuation unless the effect supplies a fallback value. -/
  | bindRevealTopPitch (p : PlayerRef) (bindVar : VarId) (cont : Effect)
      (fallbackPitch : Option Nat := none)
  /-- Trigger this body each time the controller boosts later in the same turn (CR 6.6.3, 8.3.9). -/
  | onBoostThisTurn (body : Effect)
  /-- When the controller next banishes a matching card as a Boost cost, put it into the arena. -/
  | installNextBoostBanishThisTurn (filter : CardFilter)
  /-- Run after the first or each matching weapon attack when it enters the chain this turn. -/
  | onWeaponAttackThisTurn (body : Effect) (filter : CardFilter := .any) (once : Bool := false)
  /-- Until end of turn, whenever the controller plays a matching card, resolve this effect. -/
  | onPlayCardThisTurn (filter : CardFilter) (body : Effect)
  /-- The player banishes a chosen card from hand face down and returns it at their next end phase. -/
  | banishChosenHandUntilEndPhase (player : PlayerRef)
  /-- Each opponent chooses a matching item or landmark they control; the controller gains it. -/
  | opponentsChoosePermanentToSteal (filter : CardFilter)
  /-- Observe the controller's next or every attack targeting a marked hero this turn. -/
  | onAttackMarkedHeroThisTurn (once : Bool) (body : Effect)
  /-- Delay the effect until an attack with the specified characteristics hits this turn. -/
  | onAttackHitThisTurn (watch : DelayedAttackHit) (body : Effect)
  /-- Observe every attack action card that hits on the open combat chain. -/
  | onAttackActionHitsThisChain (body : Effect)
  /-- Delay an effect until a qualifying hero damage event this turn. -/
  | onHeroDamageThisTurn (watch : HeroDamageWatch) (body : Effect)
  /-- Generate a delayed effect for the next end phase of the specified player. -/
  | onPlayerEndPhase (player : PlayerRef) (body : Effect)
  /-- Generate a delayed trigger for the next combat-chain Close Step (CR 6.6.3a). -/
  | onCombatClose (body : Effect)
  /-- Destroy the arena object represented by a targeted attack proxy when the chain closes. -/
  | destroyAttackSourceOnCombatClose (attack : ObjRef)
  /-- Trigger whenever the controller gains an action point from Go Again this turn. -/
  | onGoAgainThisTurn (body : Effect) (livingTarget : TargetSpec)
  /-- Choose an opponent whose end phase and attacks against the source's controller are observed. -/
  | chooseArenaOpponent (onEndPhase onTargeted : Effect) (selected : Option PlayerId := none)
  /-- Trigger once after the controller next plays an action card meeting the base cost threshold. -/
  | onNextActionCardThisTurn (minCost : Nat) (body : Effect)
  /-- Trigger once when the controller next plays an instant card on this link. -/
  | onNextInstantCardThisLink (body : Effect) (auraTarget : Option CardFilter := none)
  /-- Trigger on the controller's next Fusion of this talent, declaring a hero target at that time. -/
  | onNextTalentFusionThisTurn (talent : Talent) (heroEffect : Effect)
  /-- When the controller next deals arcane damage to a hero this turn, give that hero one token per damage. -/
  | onNextHeroArcaneDamageCreate (token : CardId)
  /-- The next time the controller deals positive arcane damage this turn, they create one token. -/
  | onNextArcaneDamageCreate (token : CardId)
  /-- Amp when a matching controlled aura leaves the arena during this turn. -/
  | ampOnAuraDepartureThisTurn (filter : CardFilter) (amount : Nat)
  /-- Resolve once when the controller next plays a matching card from banishment this turn. -/
  | onNextBanishedCardThisTurn (filter : CardFilter) (body : Effect)
  /-- Discard the first card in a randomized hand, then execute the branch matching its face. -/
  | discardTopOfHand (p : PlayerRef) (f : CardFilter) (ifMatches otherwise : Effect)
  /-- Pitch the first card in a randomized hand and reward a successful matching pitch. -/
  | pitchTopOfHand (p : PlayerRef) (filter : CardFilter) (reward : Effect)
  /-- Choose a card to discard, then branch on the characteristics of the discarded card. -/
  | discardChosen (p : PlayerRef) (eligible classify : CardFilter) (ifMatches otherwise : Effect)
      (bindPitch : Option VarId := none)
  /-- Optionally banish two Earth cards and one separate action card from the controller's graveyard. -/
  | decompose (reward : Effect)
  /-- Choose and banish an eligible card, then branch on the face of the card that moved. -/
  | banishChosen (p : PlayerRef) (zone : ZoneRef) (optional : Bool) (classify : CardFilter)
      (ifMatches otherwise : Effect) (eligible : CardFilter := .any) (excluded : Option ObjRef := none)
  /-- The chooser selects a matching permanent controlled by the specified player (CR 1.8.6, 8.5.4). -/
  | destroyPermanentChoice (player : PlayerRef) (filter : CardFilter) (optional : Bool)
      (ifDestroyed otherwise : Effect) (controller : Option PlayerRef := none)
  /-- Complete a declared permanent destruction choice during resolution. -/
  | finishDestroyPermanentChoice (player : PlayerId) (filter : CardFilter) (selected : ObjId)
      (ifDestroyed otherwise : Effect) (destroyer : PlayerId)
  /-- Destroy the specified object and execute the reward only if it was destroyed. -/
  | destroyThen (object : ObjRef) (reward : Effect)
  /-- Destroy the top card of a deck and apply the reward if the destroyed card matches. -/
  | destroyDeckTop (player : PlayerRef) (filter : CardFilter) (reward : Effect)
      (onlyIfMatching : Bool := false)
  /-- Each opponent chooses a matching permanent they control and destroys it. -/
  | opponentsDestroyPermanent (filter : CardFilter)
  /-- Choose two distinct names in the controller's graveyard. An opponent selects one to banish. -/
  | chooseGraveyardSplit (filter : CardFilter) (first : Option ObjId := none)
  /-- Deal one simultaneous damage event to each opposing living hero. -/
  | damageOpposingHeroes (kind : DamageKind) (amount : Nat)
  /-- Optionally pay by destroying a chosen set of controlled permanents. -/
  | mayDestroyPermanentsToPay (player : PlayerRef) (filter : CardFilter) (count : Nat) (reward : Effect)
  /-- Optionally tap one matching permanent the effect's controller controls, then resolve the reward. -/
  | mayTapPermanent (filter : CardFilter) (reward : Effect)
  /-- Settle the declared destruction payment, executing the reward on success. -/
  | payDestroyedPermanents (player : PlayerId) (filter : CardFilter) (count : Nat)
      (selected : List ObjId) (reward : Effect)
  /-- Apply a continuous modification `mod` over `scope` for duration `dur` (CR 6.2). -/
  | grant (scope : ModScope) (mod : ContinuousMod) (dur : Duration)
  /-- Rare escape hatch for card-specific logic that does not yet fit IR (design.md §7.1). -/
  | custom (id : CustomId) (args : List String)
  /-- The affected player may pay generic resources to skip this effect. -/
  | unlessPayResources (payer : PlayerRef) (cost : Nat) (otherwise : Effect)
  /-- The player may pay generic resources to resolve the following instruction. -/
  | mayPayResources (payer : PlayerRef) (cost : Nat) (whenPaid : Effect)
  /-- Resolve the optional paired resource and arsenal payment for a hidden Heave trigger. -/
  | heave (cost : Nat) (surge : CardId)
  /-- Generate a delayed effect for one or every later Contract completion this turn. -/
  | onContractCompletedThisTurn (once : Bool) (body : Effect)
  /-- Optionally banish one card under the host, then grant keywords to the current attack. -/
  | banishSubcardForAttack (host : ObjRef := .self_) (keywords : List KeywordInst)
deriving DecidableEq, Repr

/-- Monomorphic list of effects (avoids nested `List Effect` for `DecidableEq`). -/
inductive EffectList where
  /-- Empty effect sequence. -/
  | nil
  /-- Head effect followed by tail sequence. -/
  | cons (head : Effect) (tail : EffectList)
deriving DecidableEq, Repr

/-- Outcome range branches for a 6-sided die roll (e.g., Crazy Brew 1-2 / 3-4 / 5-6). -/
inductive DieBranchList where
  /-- No further die branches. -/
  | nil
  /-- If rolled value is in `[lo, hi]` (inclusive), execute `body`. -/
  | cons (lo hi : Nat) (body : Effect) (tail : DieBranchList)
deriving DecidableEq, Repr

/-- Continuous modification applied by static abilities or `Effect.grant` (CR 6.2-6.3). -/

inductive ContinuousMod where
  /-- Set the number of weapon zones belonging to this hero. -/
  | weaponZoneCapacity (count : Nat)
  /-- While outside the combat chain, the controller's owned matching cards gain this much power. -/
  | ownedCardPowerOutsideCombat (filter : CardFilter) (amount : Int)
  /-- Modify the play cost once for each Charge this turn. -/
  | modifyPlayCostPerCharge (amount : Int)
  /-- Pay one less resource per damage dealt by a Dagger on the current chain. -/
  | discountByDaggerDamage
  /-- Modify the play cost per counter of this kind on a matching controlled permanent. -/
  | modifyPlayCostPerCounter (filter : CardFilter) (kind : CounterKind) (amount : Int)
  /-- Pitching a matching card gives its pitch value plus this amount in resources. -/
  | replacePitchWithResources (filter : CardFilter) (additional : Nat)
  /-- Destroy this source and replace a pitch gaining one resource with a gain of three. -/
  | replaceOneResourcePitch
  /-- Increase each positive power gain of the source by this amount. -/
  | addToEachPowerGain (amount : Nat)
  /-- This sub-card gives its top-card the indicated keyword while it remains underneath (CR 8.4.5). -/
  | materialKeyword (keyword : KeywordInst)
  /-- Give the top-card a keyword unless it has the stated name. -/
  | materialKeywordUnlessNamed (keyword : KeywordInst) (name : String)
  /-- Modify the top-card's power while this card is underneath it. -/
  | materialPower (amount : Int)
  /-- Give a matching ally a once-per-turn attack ability with the specified resource cost. -/
  | grantAllyAttack (filter : CardFilter) (resources : Nat)
  /-- Controlled matching allies can pay the specified resources and tap to attack. -/
  | grantTappedAllyAttack (filter : CardFilter) (resources : Nat) (goAgain : Bool)
  /-- Matching late-zone plays enter tapped and gain a triggered attack during the controller's action phase. -/
  | graveyardOrBanishedAllyAttackOnEntry (filter : CardFilter)
  /-- While the attack has the given keyword, increase its live power. -/
  | addPowerWithKeyword (keyword : KeywordInst) (amount : Int)
  /-- Give power to an attack that has established a wager on its hit. -/
  | addPowerIfWagered (amount : Int)
  /-- Give this attack one power for each named token its controller controls. -/
  | addPowerPerControlledToken (name : String)
  /-- Gain Go Again unless a defending card's power equals or exceeds this attack's. -/
  | goAgainUnlessDefendedByEqualPower
  /-- Grant a keyword while the attack's effective power exceeds its base power. -/
  | grantKeywordAboveBasePower (keyword : KeywordInst)
  /-- Grant a keyword while the attack's live power reaches the threshold. -/
  | grantKeywordAtPower (keyword : KeywordInst) (minimum : Nat)
  /-- Grant Go Again while this attack's live power reaches the threshold. -/
  | goAgainAtPower (minimum : Nat)
  /-- Give the matching attack Go Again only while its power exceeds a multiple of its base. -/
  | goAgainAboveBaseMultiple (multiple : Nat)
  /-- Give this object a power bonus if it reaches the threshold before this bonus. -/
  | addPowerAtThreshold (minimum : Nat) (amount : Int)
  /-- While attacking above its live base power before this bonus, give this attack more power. -/
  | addPowerAboveBase (amount : Int)
  /-- Add to each positive power increase, independently of base changes and counters. -/
  | addEachPowerGain (amount : Nat)
  /-- Increase a positive attack-power gain next time, or every time, this turn. -/
  | improveAttackPowerGain (amount : Nat) (once : Bool)
  /-- Reduce the next positive power increase on the active link. -/
  | reduceNextAttackPowerGain (amount : Nat)
  /-- Add a supertype to an object without replacing its existing supertypes. -/
  | addSupertype (supertype : Supertype)
  /-- Increase matching attacks whose base power is below the controller's matching link count. -/
  | addPowerBelowChainCount (supertype : Supertype) (amount : Int)
  /-- While attacking a hero, remove abilities from their owned non-equipment cards. -/
  | suppressDefendingHeroOwnedAbilities
  /-- This object's controller cannot play or activate cards they own while it is functional. -/
  | forbidControllerOwnedAnnouncements
  /-- Define the card's base power through a property-static ability (CR 5.4.5). -/
  | definePower (value : PropertyValue)
  /-- Define the card's base defense through a property-static ability (CR 5.4.5). -/
  | defineDefense (value : PropertyValue)
  /-- Modify power `{p}` by `delta` (positive or negative). -/
  | addPower (delta : NumExpr)
  /-- Modify defense `{d}` by `delta`. -/
  | addDefense (delta : NumExpr)
  /-- The specified permanent gets this defense bonus when it next defends this turn. -/
  | addDefenseOnNextDefend (delta : NumExpr)
  /-- Set base defense, before defense counters and modifiers (CR 6.3.2g). -/
  | setBaseDefense (value : Int)
  /-- Halve the current base defense with upward rounding. -/
  | halveBaseDefenseRoundedUp
  /-- Give the affected card additional names without replacing its other names. -/
  | addNames (names : List String)
  /-- Modify a matching card's defense while it defends the source attack (CR 6.3.2h). -/
  | modifyMatchingDefendersDefense (filter : CardFilter) (delta : Int)
  /-- Cards defending this attack cannot receive modifiers that increase their defense. -/
  | forbidDefendersDefenseGain
  /-- Modify the defense of matching defenders while the source attack meets this power threshold. -/
  | modifyMatchingDefendersDefenseAtPower (minimum : Nat) (filter : CardFilter) (delta : Int)
  /-- Modify the defense of cards defending matching attacks controlled by this source's controller. -/
  | modifyControlledAttackDefenders (attack defender : CardFilter) (delta : Int)
  /-- Change the power of matching cards while they defend this attack. -/
  | modifyMatchingDefendersPower (filter : CardFilter) (delta : Int)
  /-- Change matching opposing cards' power while they are attacking or defending. -/
  | modifyCombatParticipantPower (filter : CardFilter) (delta : Int) (opponentsOnly : Bool := true)
  /-- Matching objects controlled by the source's controller survive opponents' destruction effects. -/
  | protectControlledFromOpposingDestruction (filter : CardFilter)
  /-- While attacking, set the base power of the controller's other attacks. -/
  | setOtherAttackBasePower (power : Int)
  /-- Static defense bonus that applies only while the affected card is defending (CR 7.3). -/
  | addDefenseWhileDefending (delta : Int)
  /-- While this is defending, increase the defense of cards with more power than their attack. -/
  | improveDefendersWithPowerAboveAttack
  /-- Controlled equipment skips Temper and Battleworn for attacks at or below this power. -/
  | suppressEquipmentWearAtAttackPower (maximum : Nat)
  /-- Add defense while defending for each token of this name controlled by the source's controller. -/
  | addDefensePerControlledTokenWhileDefending (name : String)
  /-- Give this permanent a Spellvoid ability with a value determined from the current state. -/
  | grantSpellvoid (amount : SpellvoidAmount)
  /-- Ward has the current number of these counters as its value (CR 8.3.21). -/
  | wardByCounter (kind : CounterKind)
  /-- Ward value is a multiple of the controller's matching pitches this turn. -/
  | wardByPitchCount (filter : CardFilter) (factor : Nat)
  /-- A single Ward ability with a value that depends on whether a counter is present. -/
  | wardWithCounter (kind : CounterKind) (present absent : Nat)
  /-- Give this permanent one Ward value on its controller's turn and another otherwise. -/
  | wardByTurn (ownTurn otherTurn : Nat)
  /-- Modify hero intellect `{i}` by `delta` (Helm of Isen's Peak). -/
  | addIntellect (delta : Int)
  /-- Change a hero's base intellect for the duration of the effect. -/
  | setBaseIntellect (value : NumExpr)
  /-- Modify resource cost `{r}` by `delta` (negative reduces, positive increases; Seismic Surge, Cartilage Crush). -/
  | modifyCost (delta : Int)
  /-- The source remains tapped during its controller's end-phase untap. -/
  | skipEndPhaseUntapWhileTapped
  /-- Capture the amount in the current layer and reduce a later card's resource cost. -/
  | reduceCostBy (amount : NumExpr)
  /-- Adjust the cost of matching plays or attack activations per living opposing hero. -/
  | modifyCostPerOpposingHero (delta : Int)
  /-- Reduce the resource cost to activate the first weapon attack with this name each turn. -/
  | discountFirstNamedWeaponAttack (name : String) (amount : Nat)
  /-- Modify the power of matching objects per living opposing hero. -/
  | addPowerPerOpposingHero (delta : Int)
  /-- Multiply the base power after effects that set a base value (CR 6.3.2g). -/
  | multiplyBasePower (factor : Nat)
  /-- Set a public object's base power before multiplicative modifiers. -/
  | setBasePower (amount : Int)
  /-- Let matching attacks target any opposing hero, bypassing multiplayer adjacency. -/
  | attackAnyOpposingHero
  /-- Let matching attacks target any opposing hero or ally, bypassing multiplayer adjacency. -/
  | attackAnyOpposingHeroOrAlly
  /-- Allow the hero's controller to play matching cards from their own banished zone. -/
  | playMatchingFromBanished (filter : CardFilter)
  /-- Privately view the current top card of the hero's own deck. -/
  | lookAtOwnDeckTop
  /-- Once per turn, play a matching top card of the deck as an instant with a resource surcharge. -/
  | playDeckTopAsInstant (filter : CardFilter) (resourceSurcharge : Nat)
  /-- Include this hero in the number of equipped Evos without making it equipped. -/
  | countsAsEquippedEvos (amount : Nat)
  /-- Modify this card's play cost per face-up permanent of the given card ID that its player controls. -/
  | modifyPlayCostPerPermanent (card : CardId) (delta : Int)
  /-- Adjust the resource cost per matching controlled permanent (CR 5.1.7). -/
  | modifyPlayCostPerMatchingPermanent (filter : CardFilter) (delta : Int)
  /-- Adjust the resource cost per matching equipped card (CR 5.1.7). -/
  | modifyPlayCostPerEquipped (filter : CardFilter) (delta : Int)
  /-- Adjust this card's resource cost per card defending the active link when it is played. -/
  | modifyPlayCostPerActiveDefender (delta : Int)
  /-- Adjust this card's resource cost per controlled chain link of the indicated supertype (CR 5.1.7, 7.0.3c). -/
  | modifyPlayCostPerChainLink (supertype : Supertype) (delta : Int)
  /-- Adjust this card's resource cost for each controlled Runechant. -/
  | modifyPlayCostPerRunechant (delta : Int)
  /-- Discount matching attack action cards paid toward an infected hero. -/
  | discountPlayAttackingInfectedHero (filter : CardFilter) (amount : Nat)
  /-- Discount the next attack the player pays for which targets this hero name. -/
  | discountNextAttackTargetingHeroName (name : String) (amount : Nat)
  /-- Discount the next card of this supertype played or activated in this combat chain. -/
  | discountNextCardPlayOrActivation (supertype : Supertype) (amount : Nat)
  /-- Reduce the resource cost of a player's next paid ability activation. -/
  | discountNextActivation (amount : Nat)
  /-- Discount the next paid activation from a source with the specified subtype. -/
  | discountNextActivationSubtype (subtype : Subtype) (amount : Nat)
  /-- A face-up arena object counts as a Runechant without changing name or other properties. -/
  | countsAsRunechant
  /-- A face-up arena object counts as Gold without gaining that name or type. -/
  | countsAsGold
  /-- The opponent must select this permanent when it is a legal attack-target. -/
  | mustBeAttackTarget
  /-- An equipped source becomes unequipped when its activated attack enters the chain. -/
  | unequipOnAttack
  /-- Increase a nonempty creation of the given token by this amount. -/
  | addTokenCreation (token : CardId) (amount : Nat)
  /-- Increase a positive creation of tokens matching the specified properties. -/
  | addTokenCreationMatching (filter : CardFilter) (amount : Nat)
  /-- Create this many additional copies of each positive aura-token batch. -/
  | addAuraTokenCreation (amount : Nat)
  /-- For each single die roll by the player, roll an additional die and ignore the lowest. -/
  | extraDieIgnoreLowest
  /-- Increase the arcane damage dealt by the next eligible card played this turn. -/
  | addToNextArcaneCard (amount : NumExpr) (filter : CardFilter := .any)
      (consumeWithoutArcane : Bool := false)
  /-- Increase the first damage event from the next matching card played this turn. -/
  | addToFirstDamageOfNextCard (filter : CardFilter) (amount : Nat)
  /-- Increase each eligible damage event from a matching source. -/
  | addDamageFromMatching (amount : Nat) (kind : Option DamageKind := none) (attacksOnly : Bool := false)
  /-- Increase each matching arcane damage event by an amount evaluated when the effect resolves. -/
  | addArcaneDamageFromMatching (amount : NumExpr)
  /-- Give the next played arcane damage card a trigger to destroy a frozen arsenal card. -/
  | nextArcaneCardDestroysFrozenArsenal
  /-- Grant owned Instant cards an activated hand-discard damage shield. -/
  | grantInstantDiscardShield (amount : Nat)
  /-- Restrict all arcane damage increases from the selected card. -/
  | denyArcaneDamageIncreases
  /-- Permit the next matching action card to be played as though it were an instant. -/
  | nextCardAsInstant (filter : CardFilter) (arcaneBonus : Nat := 0) (drawOnUse : Bool := false)
  /-- The next matching card may be played at instant speed with an entry counter for using that timing. -/
  | nextCardAsInstantWithEntryCounter (filter : CardFilter) (counter : CounterKind)
  /-- Permit every matching action card to be played at instant speed while this effect is active. -/
  | playMatchingCardsAsInstant (filter : CardFilter)
  /-- The hero may play matching arsenal cards as instants during an opponent's turn. -/
  | playArsenalAsInstantOffTurn (filter : CardFilter)
  /-- Put this card in the arena when it would enter a hero's soul. -/
  | enterArenaInsteadOfSoul
  /-- On the first would-be clash loss, the hero may pay Gold and replace its outcome. -/
  | goldToRepeatFirstFailedClash
  /-- Win a failed Clash after revealing this card from its owner's deck, then receive boos. -/
  | winOwnRevealedClashInstead
  /-- The controller and target reverse whose deck each reveals in their next mutual Clash. -/
  | replaceNextClashReveals
  /-- Grant Go Again to the next non-attack action the affected player plays. -/
  | nextNonAttackActionGoAgain
  /-- Give Go Again to the next action card or activated action paid by this player. -/
  | nextActionGoAgain
  /-- Give Go Again to future paid card plays that have this card type. -/
  | cardTypePlayGoAgain (kind : CardType)
  /-- Enhance the next qualifying attack that wagers this turn. -/
  | nextWagerPower (amount : Nat) (anyAttack : Bool := false) (keyword : Option KeywordInst := none)
  /-- The player may discard a card instead of losing their next wager. -/
  | replaceNextLostWagerForDiscard
  /-- Add this many tokens of each kind to batches created as a wager prize. -/
  | wagerTokenBonus (amount : Nat)
  /-- Grant Go Again to the next action whose source has one of the given supertypes. -/
  | nextMatchingActionGoAgain (supertypes : List Supertype)
  /-- Prevent an object from untapping unless it has the indicated live supertype. -/
  | cantUntapUnless (supertype : Supertype)
  /-- Prevent a specific object from untapping while the effect’s source remains in the arena. -/
  | cantUntap
  /-- Hero abilities cannot create cards or tokens while this permanent is in the arena. -/
  | forbidHeroCreation
  /-- Give the affected player's next successfully played card the given supertype. -/
  | nextPlayedCardSupertype (supertype : Supertype)
  /-- The next matching card enters the arena with an additional counter of this kind. -/
  | playedCardEntryCounter (kind : CounterKind)
  /-- Assign the printed base power of the next played card matching the scope. -/
  | nextPlayedCardBasePower (power : Int)
  /-- Halve an attack action card's base power, rounding up. -/
  | halveBasePowerRoundedUp
  /-- Attacks the affected player controls lose and cannot gain this keyword. -/
  | denyAttackKeyword (keyword : KeywordInst)
  /-- The next matching attack gets an additive bonus equal to its base power when played. -/
  | nextPlayedCardPowerFromBase
  /-- The next matching attack action card may be declared against an additional hero. -/
  | mayAttackAdditionalHero
  /-- This hero cannot equip weapons. -/
  | forbidWeaponEquip
  /-- Two-handed swords may be equipped as though they were one-handed. -/
  | twoHandedSwordsAsOneHanded
  /-- Cards owned by the source's controller lose this keyword during the end phase. -/
  | loseOwnedKeywordAtEndPhase (keyword : KeywordInst)
  /-- Cards owned by the affected player lose this base property. -/
  | loseOwnedBaseProperty (property : OwnedBaseProperty)
  /-- Cards and tokens owned by the affected hero lose and cannot gain names. -/
  | loseOwnedNames
  /-- Freeze arsenals of opposing heroes controlling Frostbite or a frozen permanent. -/
  | freezeOpposingArsenals
  /-- This card can only defend attacks controlled by a player who drew during this turn. -/
  | onlyDefendIfAttackerDrew
  /-- The affected player may defend with attack action cards from arsenal. -/
  | allowAttackActionDefendFromArsenal
  /-- This attack action card can itself defend from its controller's arsenal. -/
  | mayDefendSelfFromArsenal
  /-- A hero tied with this controller counts as having less life than this controller. -/
  | equalLifeCountsAsHigher
  /-- Replace the first opposing life gain each turn with matching life loss and token creation. -/
  | replaceFirstOpposingLifeGain (token : CardId)
  /-- This hero's owned cards lose Blood Debt. -/
  | ownedCardsLoseBloodDebt
  /-- Each turn this hero may play one face-up card with Blood Debt from their banishment. -/
  | playOneBloodDebtFromBanishment
  /-- Replace this hero's Blood Debt life loss with banishing the top card of their deck. -/
  | replaceBloodDebtLifeLoss
  /-- The controller may destroy this source instead of creating a batch of Frostbite tokens. -/
  | replaceFrostbiteCreationByDestroyingSelf
  /-- From the graveyard, optionally banish the source instead of creating Frostbite tokens. -/
  | replaceFrostbiteCreationByBanishFromGraveyard
  /-- Reduce each positive token group created by an action card effect. -/
  | reduceTokensFromActionEffects
  /-- Enter the arena with one of these counters for each Boost paid this turn. -/
  | entersWithTurnBoostCounters (kind : CounterKind)
  /-- Enter with this counter if the controller pitched a matching card this turn. -/
  | entersWithPitchCounter (filter : CardFilter) (kind : CounterKind)
  /-- Additional arena entry counters for pitching a qualifying card to play this exact layer. -/
  | entersWithPlayPitchCounters (filter : CardFilter) (kind : CounterKind) (count : Nat)
  /-- The permanent enters with one counter if it was played from banishment. -/
  | entersWithBanishedPlayCounter (kind : CounterKind)
  /-- Matching cards this controller puts into the arena enter with this many counters. -/
  | entersWithCounterMatching (filter : CardFilter) (kind : CounterKind) (count : Nat)
  /-- Grant a keyword such as `goAgain` or `dominate`. -/
  | grantKeyword (kw : KeywordInst)
  /-- Give matching controlled equipment a keyword while its live defense meets a threshold. -/
  | giveEquipmentKeywordAtDefense (keyword : KeywordInst) (minimum : Int)
  /-- Modify one hero's next clash reveal and reward this effect's controller if they win. -/
  | nextClashRevealBonus (amount : Int) (reward : CardId)
  /-- Whenever any hero wins a clash, that hero draws a card. -/
  | drawOnEachClashWin (eventCard : CardId)
  /-- This hero can attack any opposing hero and earns an extra turn for lethal damage. -/
  | extraTurnOnLethalDamage (eventCard : CardId)
  /-- Whenever this hero attacks a hero, wager with that recipient. -/
  | wagerOnHeroAttacks (eventCard : CardId) (prize : WagerPrize) (createGold : Bool := false)
  /-- The affected card loses and cannot gain Phantasm. -/
  | suppressPhantasm
  /-- The controller's first attack of the subtype each turn loses and cannot gain Phantasm. -/
  | suppressPhantasmOnFirstAttack (subtype : Subtype)
  /-- The first attack of the specified supertype loses and cannot gain Phantasm. -/
  | suppressPhantasmOnFirstAttackSupertype (supertype : Supertype)
  /-- Give the first attack with this keyword of the turn Go Again. -/
  | firstAttackWithKeywordGoAgain (keyword : KeywordInst) (controllerOnly : Bool := true)
      (powerAgainst : Option (Supertype × Int) := none)
  /-- The first paid attack action that had this keyword gets Go Again while the ability is functional. -/
  | firstPlayedAttackActionWithKeywordGoAgain (keyword : KeywordInst)
  /-- The affected card goes to the bottom of its owner's deck instead of a graveyard. -/
  | putOnDeckBottomInsteadOfGraveyard
  /-- Replace placement on top of any deck with placement on the bottom. -/
  | putOnDeckBottomInsteadOfTop
  /-- Remove the source from the game instead of moving it to a graveyard. -/
  | removeSelfInsteadOfGraveyard
  /-- Destroy this source to reduce an opponent's draw during the controller's action phase. -/
  | reduceOpposingActionPhaseDraw (byAmount : Nat)
  /-- Replace each card drawn during an action phase with a playable banished card. -/
  | banishInsteadOfActionPhaseDraw
  /-- Replace an action-phase draw event with token creation for the drawing hero. -/
  | createTokensInsteadOfActionPhaseDraw (token : CardId)
  /-- Replace the next draw from a Gold token's ability this turn with drawing two cards. -/
  | replaceNextGoldAbilityDraw
  /-- Each Go Fish effect of this hero triggers twice. -/
  | doubleGoFishTriggers
  /-- Grant a triggered ability to the affected object(s) (Pummel, Razor Reflex, Whelming Gustwave, Steelblade Supremacy). -/
  | grantTrigger (trigger : Trigger) (cond : Option Condition) (body : Effect) (targets : List TargetSpec := [])
  /-- Change the power of attacks against a hero with the given talent. -/
  | addPowerAgainstHeroTalent (talent : Talent) (amount : Int)
  /-- Modify attacks while they target a hero currently marked. -/
  | addPowerAgainstMarkedHero (amount : Int)
  /-- Grant a conditional power modifier (Barraging Beatdown). -/
  | conditionalPower (cond : Condition) (delta : Int)
  /-- Grant a keyword to the prepared attack if its play meets the condition. -/
  | conditionalKeyword (cond : Condition) (keyword : KeywordInst)
  /-- Give a prepared attack a modifier on matching defenders if the attack meets the condition. -/
  | conditionalDefenderDefense (cond : Condition) (filter : CardFilter) (delta : Int)
  /-- Affected hero loses all abilities (Crush Confidence). -/
  | loseAllAbilities
  /-- Affected objects lose and cannot gain Go Again (Spinal Crush). -/
  | cantGainGoAgain
  /-- Cards owned by the specified player lose and cannot gain Go Again. -/
  | cantGainOwnedCardGoAgain
  /-- The affected player cannot pitch or play cards with the given base resource cost. -/
  | cantPitchOrPlayBaseCost (cost : Nat)
  /-- Equipment the affected player controls loses and cannot gain activated abilities. -/
  | disableEquipmentActivations
  /-- This arena card grants another arsenal zone while its controller has a face-up arsenal card. -/
  | extraArsenalWithFaceUpCard
  /-- Add a separate instant-speed use to each of the player's bow abilities this turn. -/
  | extraBowInstantActivation
  /-- Share these additional activations across the specified bow's limited abilities. -/
  | extraBowActivations (count : Nat)
  /-- The affected player's attack action cards cannot gain power. -/
  | cantGainAttackActionPower
  /-- One exact attack cannot gain power, including gains it already has. -/
  | cantGainPower
  /-- Attack actions cannot gain power from themselves or from Attack Reaction cards. -/
  | cantGainOwnOrReactionPower
  /-- Permit the chosen action category only during the scheduled turn. -/
  | allowActionCategory (category : ActionCategoryAllowance)
  /-- Limit how many actions the affected player may play or activate. -/
  | limitActions (count : Nat)
  /-- The hero may play at most this many attack and this many non-attack action cards. -/
  | limitEachActionCardKind (maximum : Nat)
  /-- The hero cannot pitch a card of this color. -/
  | cantPitchColor (color : ColorStrip)
  /-- Limit each hero's played non-attack action cards while this permanent is functional. -/
  | limitNonAttackActionCards (count : Nat)
  /-- The affected player may only play cards from their arsenal. -/
  | onlyPlayFromArsenal
  /-- The grant's controller gains access to the affected player's face-up arsenal cards. -/
  | annexFaceUpArsenal
  /-- The affected player may only play cards with this supertype. -/
  | onlyPlayWithSupertype (supertype : Supertype)
  /-- Affected player cannot draw cards (Cranial Crush). -/
  | cantDrawCards
  /-- Replace the next card an opposing hero would draw from a Gold token this turn. -/
  | replaceNextOpposingGoldDraw
  /-- Heroes cannot draw during any action phase while this arena source is functional. -/
  | cantDrawDuringActionPhases
  /-- Heroes cannot draw, reveal cards, or search decks through effects. -/
  | forbidEffectDrawRevealSearch
  /-- The affected hero's life gain is zero during the designated action phase. -/
  | cantGainLife
  /-- Heroes cannot gain life, optionally restricted to the hero with strictly the most life. -/
  | preventLifeGain (leaderOnly : Bool)
  /-- An affected weapon or ally may attack an additional time this turn. -/
  | additionalWeaponAttack
  /-- Damage dealt by affected attack to a hero is doubled (Pounding Gale). -/
  | doubleDamageToHero
  /-- Offer to destroy a defending equipment card in place of a weapon's positive physical damage. -/
  | weaponDamageMayShatter
  /-- Hit effects cannot create triggered layers on this chain link. -/
  | suppressHitTriggers
  /-- Combat hits on the affected hero do not create triggered layers. -/
  | suppressAttackHitsOnHero
  /-- Attack action card effects cannot trigger from a hit while this is functional. -/
  | suppressAttackActionHitTriggers
  /-- The affected hero's opponents cannot trigger their own attack damage and hit effects. -/
  | suppressOpponentsAttackHitTriggers
  /-- Affected card may be played from its owner's banished zone during duration (MON: Shadow). -/
  | playableFromBanished
  /-- Permit one face-up matching card to be played from your banished zone. -/
  | playOneMatchingFromBanished (filter : CardFilter)
  /-- Expand one matching activation's banished-zone target to any player's banishment. -/
  | nextActivationMayTargetAnyBanished (source : CardId)
  /-- The controller may play Watery Grave cards from their graveyard after a matching color entered. -/
  | playWateryGraveAfterColor (color : ColorStrip)
  /-- The controller's first paid Watery Grave card from the graveyard each turn gains Go Again. -/
  | firstWateryGravePlayGoAgain
  /-- The first matching attack action card played each turn has a live power bonus. -/
  | firstAttackActionOfSupertypePower (supertype : Supertype) (amount : Int)
  /-- Grant power and unpreventable damage to the specified low-base-power attack action played this turn. -/
  | unpreventableAttackActionByBasePower (ordinal : Nat) (maximum amount : Int)
  /-- Grant a live ability to the first attack action sharing any listed supertype. -/
  | firstMatchingAttackGetsTrigger (supertypes : List Supertype) (trigger : Trigger) (body : Effect)
  /-- Modify the first attack that targeted this card's controller this turn. -/
  | firstAttackTargetingControllerPower (amount : Int)
  /-- The card's resource cost to play, power, and defense cannot be modified in any zone. -/
  | fixedCombatValues
  /-- With the required pitch color present, grant Go Again to the first named attack action card played. -/
  | firstNamedAttackCardGoAgain (name : String) (pitch : ColorStrip)
  /-- Grant Go Again to the first attack with this subtype while the colored pitch is present. -/
  | firstAttackSubtypeGoAgain (subtype : Subtype) (pitch : ColorStrip)
  /-- Add this installed source's arcane damage this turn to the first arcane damage card played. -/
  | firstArcaneCardBonusFromSourceDamage
  /-- Discount the first card with a positive cost property played each turn. -/
  | discountFirstCardWithPositiveCost (amount : Nat)
  /-- Discount the first hero ability on the owner's turn after a card with this name phrase entered their Soul. -/
  | discountFirstHeroActivationAfterSoulEntry (namePhrase : String) (amount : Nat)
  /-- Non-attack action cards cannot have Go Again while this permanent is in the arena. -/
  | denyNonAttackActionGoAgain
  /-- Attacks this Affliction's controller controls cannot gain Go Again. -/
  | denyAttackGainedGoAgain
  /-- Give matching permanents a separate end-phase arcane damage ability. -/
  | endPhaseDamageFromControlledPermanents (filter : CardFilter) (amount : Nat)
  /-- The affected weapon may be used twice during the turn. -/
  | allowSecondWeaponAttack
  /-- Offer to waive the base resources of the specified weapon attack ordinal this turn. -/
  | waiveWeaponAttackBaseResources (ordinal : Nat) (subtype : Subtype)
  /-- Matching auras are weapons in this source's controller's action phase. -/
  | aurasAsWeapons (power : Int) (resourceCost : Nat) (goAgain : Bool) (always : Bool := false)
  /-- Controlled auras with Ward are weapons during the controller’s turn, with power equal to Ward. -/
  | wardAurasAsWeapons (resourceCost : Nat)
  /-- Aura attacks with a +1 power counter have Go Again while this source is installed. -/
  | auraAttacksWithPowerCountersGoAgain
  /-- Disease tokens cannot be created under the affected player's control. -/
  | cantCreateDiseaseTokens
  /-- Prevent creation of matching tokens by the affected player or all heroes on an arena source. -/
  | cantCreateTokenSubtype (subtype : Subtype)
  /-- Opponents cannot create tokens under control of the affected player. -/
  | cantReceiveOpposingTokens
  /-- The next batch of ephemeral cards created by the affected player produces extra copies. -/
  | addToNextEphemeralCreation (copies : Nat)
  /-- Sharpen the next object of this subtype an additional time. -/
  | extraNextSharpen (subtype : Subtype)
  /-- Increase the resource cost the player pays to play cards and activate abilities. -/
  | addPaymentCost (amount : Nat)
  /-- Opponents pay this additional amount to play cards and activate abilities. -/
  | addOpposingPaymentCost (amount : Nat)
  /-- Add this much power per live non-equipment defender on the same attack. -/
  | addPowerPerNonEquipmentDefender (amount : Int)
  /-- Add this much power for each live equipment defending this attack. -/
  | addPowerPerEquipmentDefender (amount : Int)
  /-- Add this much power per live controlled permanent that matches the filter. -/
  | addPowerPerControlledPermanent (filter : CardFilter) (amount : Int)
  /-- Modify this attack when only its attacker has matching equipment equipped. -/
  | addPowerIfOnlyAttackerEquippedMatching (filter : CardFilter) (amount : Int)
  /-- Add power for every live defender with at least the specified effective power. -/
  | addPowerPerDefenderWithPower (minimum : Nat) (amount : Int)
  /-- Apply a restriction or requirement to the declaration of defending cards. -/
  | defenseDeclaration (rule : DefenseDeclarationRule)
  /-- Restrict announcing cards, attacks, or activated abilities. -/
  | announcementRestriction (rule : AnnouncementRestriction)
  /-- Modify or restrict prevention of a damage event. -/
  | damagePreventionRule (rule : DamagePreventionRule)
  /-- Meta-static permission to include cards with any hero's Specialization. -/
  | allowAnyHeroSpecialization
  /-- This hero's deck cards must each have the given printed color. -/
  | deckCardsMustBeColor (color : ColorStrip)
  /-- Waive the ordinary format copy limit for this named card. -/
  | allowAdditionalDeckCopies (name : String)
  /-- Allow cards matching this filter in the deck regardless of class or talent. -/
  | allowDeckCardsMatching (filter : CardFilter)
deriving DecidableEq, Repr

end

namespace ContinuousMod

@[inherit_doc DamagePreventionRule.destroySelfToPreventDamage, match_pattern]
abbrev destroySelfToPreventDamage (amount : Nat) : ContinuousMod :=
  .damagePreventionRule (.destroySelfToPreventDamage amount)

@[inherit_doc DamagePreventionRule.banishSelfToPreventDamage, match_pattern]
abbrev banishSelfToPreventDamage (amount : Nat) : ContinuousMod :=
  .damagePreventionRule (.banishSelfToPreventDamage amount)

@[inherit_doc DamagePreventionRule.preventDamagePerEvent, match_pattern]
abbrev preventDamagePerEvent (amount : Nat) (kind : Option DamageKind := none)
    (combatOrStackOnly : Bool := false) : ContinuousMod :=
  .damagePreventionRule (.preventDamagePerEvent amount kind combatOrStackOnly)

@[inherit_doc DamagePreventionRule.preventExactDamage, match_pattern]
abbrev preventExactDamage (amount : Nat) : ContinuousMod :=
  .damagePreventionRule (.preventExactDamage amount)

@[inherit_doc DamagePreventionRule.preventFirstDamageEachTurn, match_pattern]
abbrev preventFirstDamageEachTurn (amount : Nat) (earlierDamageCounts : Bool := false) : ContinuousMod :=
  .damagePreventionRule (.preventFirstDamageEachTurn amount earlierDamageCounts)

@[inherit_doc DamagePreventionRule.removeCountersToPreventDamage, match_pattern]
abbrev removeCountersToPreventDamage (kind : CounterKind) : ContinuousMod :=
  .damagePreventionRule (.removeCountersToPreventDamage kind)

@[inherit_doc DamagePreventionRule.preventArcaneWithControlledCounter, match_pattern]
abbrev preventArcaneWithControlledCounter (filter : CardFilter) (kind : CounterKind) : ContinuousMod :=
  .damagePreventionRule (.preventArcaneWithControlledCounter filter kind)

@[inherit_doc DamagePreventionRule.preventWithSoulAndDestroyAtEnd, match_pattern]
abbrev preventWithSoulAndDestroyAtEnd : ContinuousMod :=
  .damagePreventionRule .preventWithSoulAndDestroyAtEnd

@[inherit_doc DamagePreventionRule.mandatorySoulPrevention, match_pattern]
abbrev mandatorySoulPrevention : ContinuousMod :=
  .damagePreventionRule .mandatorySoulPrevention

@[inherit_doc DamagePreventionRule.preventNextLethalWithHeldCard, match_pattern]
abbrev preventNextLethalWithHeldCard (name : String) : ContinuousMod :=
  .damagePreventionRule (.preventNextLethalWithHeldCard name)

@[inherit_doc DamagePreventionRule.preventOwnDamageWithCounter, match_pattern]
abbrev preventOwnDamageWithCounter (kind : CounterKind) (amount : Nat) : ContinuousMod :=
  .damagePreventionRule (.preventOwnDamageWithCounter kind amount)

@[inherit_doc DamagePreventionRule.destroyRunechantsToPreventDamage, match_pattern]
abbrev destroyRunechantsToPreventDamage : ContinuousMod :=
  .damagePreventionRule .destroyRunechantsToPreventDamage

@[inherit_doc DamagePreventionRule.forbidDamagePrevention, match_pattern]
abbrev forbidDamagePrevention : ContinuousMod :=
  .damagePreventionRule .forbidDamagePrevention

@[inherit_doc DamagePreventionRule.denyArcanePreventionFromController, match_pattern]
abbrev denyArcanePreventionFromController : ContinuousMod :=
  .damagePreventionRule .denyArcanePreventionFromController

@[inherit_doc DamagePreventionRule.denyPhysicalPreventionThisCombatChain, match_pattern]
abbrev denyPhysicalPreventionThisCombatChain : ContinuousMod :=
  .damagePreventionRule .denyPhysicalPreventionThisCombatChain

@[inherit_doc DamagePreventionRule.nextRunechantDamageUnpreventable, match_pattern]
abbrev nextRunechantDamageUnpreventable : ContinuousMod :=
  .damagePreventionRule .nextRunechantDamageUnpreventable

@[inherit_doc AnnouncementRestriction.forbidResponsesUnlessDefendedByEqualPower, match_pattern]
abbrev forbidResponsesUnlessDefendedByEqualPower : ContinuousMod :=
  .announcementRestriction .forbidResponsesUnlessDefendedByEqualPower

@[inherit_doc AnnouncementRestriction.prohibitOpposingAnnouncementsOnYourTurn, match_pattern]
abbrev prohibitOpposingAnnouncementsOnYourTurn : ContinuousMod :=
  .announcementRestriction .prohibitOpposingAnnouncementsOnYourTurn

@[inherit_doc AnnouncementRestriction.prohibitOpposingInstantsWhileAttackingOrOnStack, match_pattern]
abbrev prohibitOpposingInstantsWhileAttackingOrOnStack : ContinuousMod :=
  .announcementRestriction .prohibitOpposingInstantsWhileAttackingOrOnStack

@[inherit_doc AnnouncementRestriction.cantPlayGraveyardNamedDefenseReaction, match_pattern]
abbrev cantPlayGraveyardNamedDefenseReaction : ContinuousMod :=
  .announcementRestriction .cantPlayGraveyardNamedDefenseReaction

@[inherit_doc AnnouncementRestriction.forbidDefenseReactionCardPlays, match_pattern]
abbrev forbidDefenseReactionCardPlays : ContinuousMod :=
  .announcementRestriction .forbidDefenseReactionCardPlays

@[inherit_doc AnnouncementRestriction.cantPlayFromBanished, match_pattern]
abbrev cantPlayFromBanished : ContinuousMod :=
  .announcementRestriction .cantPlayFromBanished

@[inherit_doc AnnouncementRestriction.prohibitAttackActionBasePowerLE, match_pattern]
abbrev prohibitAttackActionBasePowerLE (limit : Int) : ContinuousMod :=
  .announcementRestriction (.prohibitAttackActionBasePowerLE limit)

@[inherit_doc AnnouncementRestriction.prohibitAttacksBasePowerLE, match_pattern]
abbrev prohibitAttacksBasePowerLE (limit : Nat) : ContinuousMod :=
  .announcementRestriction (.prohibitAttacksBasePowerLE limit)

@[inherit_doc AnnouncementRestriction.forbidOpponentWeaponAttacks, match_pattern]
abbrev forbidOpponentWeaponAttacks : ContinuousMod :=
  .announcementRestriction .forbidOpponentWeaponAttacks

@[inherit_doc AnnouncementRestriction.forbidAttackingEffectController, match_pattern]
abbrev forbidAttackingEffectController : ContinuousMod :=
  .announcementRestriction .forbidAttackingEffectController

@[inherit_doc AnnouncementRestriction.forbidDefenseReactionsOnAttack, match_pattern]
abbrev forbidDefenseReactionsOnAttack : ContinuousMod :=
  .announcementRestriction .forbidDefenseReactionsOnAttack

@[inherit_doc AnnouncementRestriction.forbidDefenseReactionsFrom, match_pattern]
abbrev forbidDefenseReactionsFrom (origin : DefenseReactionOrigin) : ContinuousMod :=
  .announcementRestriction (.forbidDefenseReactionsFrom origin)

@[inherit_doc DefenseDeclarationRule.forbidEquipmentDefenseOnAttack, match_pattern]
abbrev forbidEquipmentDefenseOnAttack : ContinuousMod :=
  .defenseDeclaration .forbidEquipmentDefenseOnAttack

@[inherit_doc DefenseDeclarationRule.forbidDefendingSubtype, match_pattern]
abbrev forbidDefendingSubtype (subtype : Subtype) : ContinuousMod :=
  .defenseDeclaration (.forbidDefendingSubtype subtype)

@[inherit_doc DefenseDeclarationRule.forbidDefendingTypes, match_pattern]
abbrev forbidDefendingTypes (types : List CardType) : ContinuousMod :=
  .defenseDeclaration (.forbidDefendingTypes types)

@[inherit_doc DefenseDeclarationRule.forbidMatchingDefender, match_pattern]
abbrev forbidMatchingDefender (filter : CardFilter) : ContinuousMod :=
  .defenseDeclaration (.forbidMatchingDefender filter)

@[inherit_doc DefenseDeclarationRule.forbidDefendersNamedInBanishment, match_pattern]
abbrev forbidDefendersNamedInBanishment : ContinuousMod :=
  .defenseDeclaration .forbidDefendersNamedInBanishment

@[inherit_doc DefenseDeclarationRule.onlyDefendAttackBasePowerAtMost, match_pattern]
abbrev onlyDefendAttackBasePowerAtMost (maximum : Int) : ContinuousMod :=
  .defenseDeclaration (.onlyDefendAttackBasePowerAtMost maximum)

@[inherit_doc DefenseDeclarationRule.onlyDefendIfAttackerDestroyed, match_pattern]
abbrev onlyDefendIfAttackerDestroyed (filter : CardFilter) : ContinuousMod :=
  .defenseDeclaration (.onlyDefendIfAttackerDestroyed filter)

@[inherit_doc DefenseDeclarationRule.forbidHandDefenseAtPowerAtMost, match_pattern]
abbrev forbidHandDefenseAtPowerAtMost (maximum : Nat) : ContinuousMod :=
  .defenseDeclaration (.forbidHandDefenseAtPowerAtMost maximum)

@[inherit_doc DefenseDeclarationRule.requireEquipmentDefenseForBoosts, match_pattern]
abbrev requireEquipmentDefenseForBoosts : ContinuousMod :=
  .defenseDeclaration .requireEquipmentDefenseForBoosts

@[inherit_doc DefenseDeclarationRule.requireEquipmentDefenseAfterBoost, match_pattern]
abbrev requireEquipmentDefenseAfterBoost : ContinuousMod :=
  .defenseDeclaration .requireEquipmentDefenseAfterBoost

@[inherit_doc DefenseDeclarationRule.requireEquipmentDefense, match_pattern]
abbrev requireEquipmentDefense : ContinuousMod :=
  .defenseDeclaration .requireEquipmentDefense

@[inherit_doc DefenseDeclarationRule.requireCounterEquipmentDefenseByEquipped, match_pattern]
abbrev requireCounterEquipmentDefenseByEquipped (filter : CardFilter) : ContinuousMod :=
  .defenseDeclaration (.requireCounterEquipmentDefenseByEquipped filter)

@[inherit_doc DefenseDeclarationRule.onlyActionDefenders, match_pattern]
abbrev onlyActionDefenders (attackCards : Bool) : ContinuousMod :=
  .defenseDeclaration (.onlyActionDefenders attackCards)

@[inherit_doc DefenseDeclarationRule.capDefenderBasePowerByChainLinks, match_pattern]
abbrev capDefenderBasePowerByChainLinks : ContinuousMod :=
  .defenseDeclaration .capDefenderBasePowerByChainLinks

@[inherit_doc DefenseDeclarationRule.minimumDefenderCostByChainLinks, match_pattern]
abbrev minimumDefenderCostByChainLinks : ContinuousMod :=
  .defenseDeclaration .minimumDefenderCostByChainLinks

@[inherit_doc DefenseDeclarationRule.minimumAttackDefenderCostByEquipped, match_pattern]
abbrev minimumAttackDefenderCostByEquipped (filter : CardFilter) : ContinuousMod :=
  .defenseDeclaration (.minimumAttackDefenderCostByEquipped filter)

@[inherit_doc DefenseDeclarationRule.nonBlockDefenseLimit, match_pattern]
abbrev nonBlockDefenseLimit (maximum : Nat) : ContinuousMod :=
  .defenseDeclaration (.nonBlockDefenseLimit maximum)

end ContinuousMod

/-- Convert a standard `List Effect` into `EffectList`. -/
def EffectList.ofList : List Effect → EffectList
  | [] => .nil
  | e :: es => .cons e (EffectList.ofList es)

/-- Convenience constructor for `Effect.seq` from a `List Effect`. -/
def Effect.seqL (es : List Effect) : Effect :=
  .seq (EffectList.ofList es)

mutual
/-- Bind the attack referenced by an attack-play triggered effect. -/
def Effect.bindPlayedAttack (attack : ObjId) (bindCurrent : Bool := true) : Effect → Effect
  | .grant (.obj .currentAttack) mod duration =>
    .grant (if bindCurrent then .paidAttack attack else .obj .currentAttack) mod duration
  | .grant .playedCard mod duration => .grant (.paidAttack attack) mod duration
  | .prim (.modifyCardsByName (.namePlayedCard none formatLegal) chosen) =>
    .prim (.modifyCardsByName (.namePlayedCard (some attack) formatLegal) chosen)
  | .prim (.equipmentOperation (.destroyEvoMaterial (.attackPower none) material)) =>
    .prim (.equipmentOperation (.destroyEvoMaterial (.attackPower (some attack)) material))
  | .mayPayResources player amount paid => .mayPayResources player amount (paid.bindPlayedAttack attack bindCurrent)
  | .may yes no => .may (yes.bindPlayedAttack attack bindCurrent) (no.bindPlayedAttack attack bindCurrent)
  | .prim (.scalePlayedAttackBasePower none numerator denominator) =>
    .prim (.scalePlayedAttackBasePower (some attack) numerator denominator)
  | .seq effects => .seq (effects.bindPlayedAttack attack bindCurrent)
  | .randomOne effects => .randomOne (effects.bindPlayedAttack attack bindCurrent)
  | .ifThen cond yes no =>
    .ifThen cond (yes.bindPlayedAttack attack bindCurrent) (no.bindPlayedAttack attack bindCurrent)
  | .decompose reward => .decompose (reward.bindPlayedAttack attack bindCurrent)
  | .mayDestroyPermanentsToPay player filter count reward =>
    .mayDestroyPermanentsToPay player filter count (reward.bindPlayedAttack attack bindCurrent)
  | .bindNumber var value body => .bindNumber var value (body.bindPlayedAttack attack bindCurrent)
  | .destroyThen object reward => .destroyThen object (reward.bindPlayedAttack attack bindCurrent)
  | .rollDie6 var branches after =>
    .rollDie6 var (branches.bindPlayedAttack attack bindCurrent) (after.bindPlayedAttack attack bindCurrent)
  | .bindBanishTopCount p count filter var body onlyIfMatched =>
    .bindBanishTopCount p count filter var (body.bindPlayedAttack attack bindCurrent) onlyIfMatched
  | effect => effect

/-- Bind an attack reference throughout a sequence of triggered effects. -/
def EffectList.bindPlayedAttack (attack : ObjId) (bindCurrent : Bool) : EffectList → EffectList
  | .nil => .nil
  | .cons first rest => .cons (first.bindPlayedAttack attack bindCurrent) (rest.bindPlayedAttack attack bindCurrent)

/-- Bind the played attack in each outcome of a die roll. -/
def DieBranchList.bindPlayedAttack (attack : ObjId) (bindCurrent : Bool) : DieBranchList → DieBranchList
  | .nil => .nil
  | .cons lo hi body rest =>
    .cons lo hi (body.bindPlayedAttack attack bindCurrent) (rest.bindPlayedAttack attack bindCurrent)
end

mutual

/-- Bind the single hero target declared for an effect (CR 5.1.4a). -/
def Effect.bindHeroTarget (effect : Effect) (hero : PlayerId) (slot : Nat := 0) : Option Effect :=
  match effect with
  | .prim (.heroGroup (.redirectNextDamageToSource (.ownerOfSlot index) prevent)) =>
    if index == slot then some (.prim (.heroGroup (.redirectNextDamageToSource (.seated hero) prevent))) else none
  | .prim op => (bindPrimitive op).map .prim
  | .seq effects => (effects.bindHeroTarget hero slot).map .seq
  | .grant (.player (.ownerOfSlot index)) mod duration =>
    if index == slot then some (.grant (.player (.seated hero)) mod duration) else none
  | .grant (.hero (.ownerOfSlot index)) mod duration =>
    if index == slot then some (.grant (.hero (.seated hero)) mod duration) else none
  | .chooseOne effects (.ownerOfSlot index) =>
    if index != slot then none else
      some (.chooseOne ((effects.bindHeroTarget hero slot).getD effects) (.seated hero))
  | .ifThen (.zoneEmpty (.ownerOfSlot index) zone) yes no =>
    if index != slot then none else
      some (.ifThen (.zoneEmpty (.seated hero) zone)
        ((yes.bindHeroTarget hero slot).getD yes) ((no.bindHeroTarget hero slot).getD no))
  | .bindNumber bindVar value body => (body.bindHeroTarget hero slot).map (.bindNumber bindVar value)
  | .bindBanishTopCount (.ownerOfSlot index) count filter var body onlyIfMatched =>
    if index != slot then none else
    let bound := (body.bindHeroTarget hero slot).getD body
    some (.bindBanishTopCount (.seated hero) count filter var bound onlyIfMatched)
  | .destroyDeckTop (.ownerOfSlot index) filter reward onlyIfMatching =>
    if index == slot then
      some (.destroyDeckTop (.seated hero) filter ((reward.bindHeroTarget hero slot).getD reward) onlyIfMatching)
    else none
  | .destroyPermanentChoice chooser filter optional yes no (some (.ownerOfSlot index)) =>
    if index != slot then none else
    let yes := (yes.bindHeroTarget hero slot).getD yes
    let no := (no.bindHeroTarget hero slot).getD no
    some (.destroyPermanentChoice chooser filter optional yes no (some (.seated hero)))
  | .banishChosen (.ownerOfSlot index) zone optional classify yes no eligible excluded =>
    if index != slot then none else
      some (.banishChosen (.seated hero) zone optional classify
        ((yes.bindHeroTarget hero slot).getD yes) ((no.bindHeroTarget hero slot).getD no) eligible excluded)
  | .unlessPayResources (.ownerOfSlot index) amount otherwise =>
    if index != slot then none else
    some (.unlessPayResources (.seated hero) amount ((otherwise.bindHeroTarget hero slot).getD otherwise))
  | .ifThen (.zoneCountGe (.ownerOfSlot index) zone filter count) yes no =>
    if index != slot then none else
    some (.ifThen (.zoneCountGe (.seated hero) zone filter count)
      ((yes.bindHeroTarget hero slot).getD yes) ((no.bindHeroTarget hero slot).getD no))
  | .ifThen (.attackedHeroThisTurn (.ownerOfSlot index)) yes no =>
    if index != slot then none else
    some (.ifThen (.attackedHeroThisTurn (.seated hero))
      ((yes.bindHeroTarget hero slot).getD yes) ((no.bindHeroTarget hero slot).getD no))
  | .ifThen (.heroRefNamed (.ownerOfSlot index) moniker) yes no =>
    if index != slot then none else
    some (.ifThen (.heroRefNamed (.seated hero) moniker)
      ((yes.bindHeroTarget hero slot).getD yes) ((no.bindHeroTarget hero slot).getD no))
  | .ifThen (.heroInGame (.ownerOfSlot index)) yes no =>
    if index != slot then none else
    some (.ifThen (.heroInGame (.seated hero))
      ((yes.bindHeroTarget hero slot).getD yes) ((no.bindHeroTarget hero slot).getD no))
  | .banishChosen player zone optional classify yes no eligible excluded =>
    let matched := yes.bindHeroTarget hero slot
    let unmatched := no.bindHeroTarget hero slot
    if matched.isNone && unmatched.isNone then none
    else some (.banishChosen player zone optional classify (matched.getD yes) (unmatched.getD no) eligible excluded)
  | .discardTopOfHand player filter yes no =>
    let matched := yes.bindHeroTarget hero slot
    let unmatched := no.bindHeroTarget hero slot
    if matched.isNone && unmatched.isNone then none
    else some (.discardTopOfHand player filter (matched.getD yes) (unmatched.getD no))
  | .may yes no =>
    let chosen := yes.bindHeroTarget hero slot
    let declined := no.bindHeroTarget hero slot
    if chosen.isNone && declined.isNone then none
    else some (.may (chosen.getD yes) (declined.getD no))
  | .onPlayerEndPhase (.ownerOfSlot index) body =>
    if index == slot then
      some (.onPlayerEndPhase (.seated hero) ((body.bindHeroTarget hero slot).getD body))
    else none
  | .ifThen (.handCountLess first (.ownerOfSlot index)) yes no =>
    if index != slot then none else
    some (.ifThen (.handCountLess first (.seated hero))
      ((yes.bindHeroTarget hero slot).getD yes) ((no.bindHeroTarget hero slot).getD no))
  | .ifThen condition body .nop =>
    (body.bindHeroTarget hero slot).map (fun bound => .ifThen condition bound .nop)
  | .ifThen condition .nop body =>
    (body.bindHeroTarget hero slot).map (fun bound => .ifThen condition .nop bound)
  | .ifThen condition yes no => do
    let boundYes ← yes.bindHeroTarget hero slot
    let boundNo ← no.bindHeroTarget hero slot
    some (.ifThen condition boundYes boundNo)
  | _ => none
where
  bindPrimitive : Prim → Option Prim
  | .equipmentOperation (.chooseRequiredDefender (.ownerOfSlot index) selected) =>
    if index == slot then some (.equipmentOperation (.chooseRequiredDefender (.seated hero) selected)) else none
  | .tapCards (.heroSkipNextEndPhaseUntap (.ownerOfSlot index)) =>
    if index == slot then some (.tapCards (.heroSkipNextEndPhaseUntap (.seated hero))) else none
  | .revealHandSubset (.ownerOfSlot index) count allOffTurn followUp =>
    if index == slot then some (.revealHandSubset (.seated hero) count allOffTurn followUp) else none
  | .shieldDamageFromChosenSource (.ownerOfSlot index) amount life selected kind declared =>
    if index == slot then some (.shieldDamageFromChosenSource (.seated hero) amount life selected kind declared) else none
  | .preventNextDamage (.ownerOfSlot index) amount duration kind firstToken maximum =>
    if index == slot then some (.preventNextDamage (.seated hero) amount duration kind firstToken maximum) else none
  | .shuffleHandThenDrawFewer (.ownerOfSlot index) reduction =>
    if index == slot then some (.shuffleHandThenDrawFewer (.seated hero) reduction) else none
  | .choosePermanentCounterRemoval (.ownerOfSlot index) kind filter maximum optional count equippedOnly reward =>
    if index == slot then
      some (.choosePermanentCounterRemoval (.seated hero) kind filter maximum optional count equippedOnly reward)
    else none
  | .revealHand (.ownerOfSlot index) =>
    if index == slot then some (.revealHand (.seated hero)) else none
  | .revealHandThenMove (.ownerOfSlot index) filter destination =>
    if index == slot then some (.revealHandThenMove (.seated hero) filter destination) else none
  | .lookAtDeckTop (.ownerOfSlot index) mode =>
    if index == slot then some (.lookAtDeckTop (.seated hero) mode) else none
  | .inspectAndBottomHandCard (.ownerOfSlot index) filter reward =>
    if index == slot then some (.inspectAndBottomHandCard (.seated hero) filter reward) else none
  | .lookAtHand (.ownerOfSlot index) includeArsenal =>
    if index == slot then some (.lookAtHand (.seated hero) includeArsenal) else none
  | .discardHand (.ownerOfSlot index) drawFewer =>
    if index == slot then some (.discardHand (.seated hero) drawFewer) else none
  | .destroyCards (.ownerOfSlot index) (.arsenal reward) =>
    if index == slot then some (.destroyCards (.seated hero) (.arsenal reward)) else none
  | .randomHandMove (.ownerOfSlot index) count destination sampled =>
    if index == slot then some (.randomHandMove (.seated hero) count destination sampled) else none
  | .intimidate (.ownerOfSlot index) =>
    if index == slot then some (.intimidate (.seated hero)) else none
  | .markHero (.ownerOfSlot index) =>
    if index == slot then some (.markHero (.seated hero)) else none
  | .gainLife (.ownerOfSlot index) amount =>
    if index == slot then some (.gainLife (.seated hero) amount) else none
  | .gainAP (.ownerOfSlot index) amount =>
    if index == slot then some (.gainAP (.seated hero) amount) else none
  | .draw (.ownerOfSlot index) amount origin =>
    if index == slot then some (.draw (.seated hero) amount origin) else none
  | .destroyFrozenArsenal (.ownerOfSlot index) =>
    if index == slot then some (.destroyFrozenArsenal (.seated hero)) else none
  | .destroyOneArsenal (.ownerOfSlot index) filter reward =>
    if index == slot then some (.destroyOneArsenal (.seated hero) filter reward) else none
  | .banishOneArsenal (.ownerOfSlot index) filter =>
    if index == slot then some (.banishOneArsenal (.seated hero) filter) else none
  | .chooseArsenalToTurnFaceUp (.ownerOfSlot index) mayDecline selected filter counter permitInstant bonus =>
    if index == slot then
      some (.chooseArsenalToTurnFaceUp (.seated hero) mayDecline selected filter counter permitInstant bonus)
    else none
  | .freezeHero (.ownerOfSlot index) scope =>
    if index == slot then some (.freezeHero (.seated hero) scope) else none
  | .freezeChosenCard (.ownerOfSlot index) choices mayDecline =>
    if index == slot then some (.freezeChosenCard (.seated hero) choices mayDecline) else none
  | .loseLife (.ownerOfSlot index) amount =>
    if index == slot then some (.loseLife (.seated hero) amount) else none
  | .discardRandom (.ownerOfSlot index) amount =>
    if index == slot then some (.discardRandom (.seated hero) amount) else none
  | .discardChoice (.ownerOfSlot index) filter amount =>
    if index != slot then none else
    some (.discardChoice (.seated hero) filter amount)
  | .createToken (.ownerOfSlot index) token count counters reward =>
    if index != slot then none else
    some (.createToken (.seated hero) token count counters reward)
  | .createTokenAmount (.ownerOfSlot index) token amount goAgainThreshold entryCounter =>
    if index == slot then some (.createTokenAmount (.seated hero) token amount goAgainThreshold entryCounter) else none
  | .chooseTokenToCreate (.ownerOfSlot index) tokens =>
    if index == slot then some (.chooseTokenToCreate (.seated hero) tokens) else none
  | .arcaneDamageToMany (.runechant (.ownerOfSlot index)) =>
    if index == slot then some (.arcaneDamageToMany (.runechant (.seated hero))) else none
  | .arcaneDamageToMany (.fromHero (.ownerOfSlot index) amount) =>
    if index == slot then some (.arcaneDamageToMany (.fromHero (.seated hero) amount)) else none
  | .dealDamage kind (.ownerOfSlot index) amount preventable =>
    if index != slot then none else
    let amount := match amount with
      | .arcaneDamageDealtTo (.ownerOfSlot i) =>
        .arcaneDamageDealtTo (if i == slot then .seated hero else .ownerOfSlot i)
      | .controlledCardCountPlus (.ownerOfSlot i) filters includeFrozen base =>
        .controlledCardCountPlus (if i == slot then .seated hero else .ownerOfSlot i) filters includeFrozen base
      | other => other
    some (.dealDamage kind (.seated hero) amount preventable)
  | .revealActionPairsForArcane (.ownerOfSlot index) offset =>
    if index != slot then none else
    some (.revealActionPairsForArcane (.seated hero) offset)
  | _ => none

/-- Bind that same declared hero in every step that uses it. -/
def EffectList.bindHeroTarget (effects : EffectList) (hero : PlayerId) (slot : Nat := 0) : Option EffectList :=
  match effects with
  | .nil => none
  | .cons effect rest =>
    let first := effect.bindHeroTarget hero slot
    let remaining := rest.bindHeroTarget hero slot
    if first.isNone && remaining.isNone then none
    else some (.cons (first.getD effect) (remaining.getD rest))

end

/-- Convenience constructor for `Effect.chooseOne` from a `List Effect`. -/
def Effect.chooseOneL (modes : List Effect) (chooser : PlayerRef := .controller) : Effect :=
  .chooseOne (EffectList.ofList modes) chooser

mutual

/-- Whether resolving this effect can deal arcane damage from its source. -/
def Effect.hasArcaneDamage : Effect → Bool
  | .prim (.dealDamage .arcane _ _ _) | .prim (.arcaneDamageToMany _)
  | .prim (.revealDeckTop (.damageAndBanish _ _ _))
  | .prim (.revealActionPairsForArcane _ _)
  | .prim (.dealDamageToLiving .arcane _ _ _) => true
  | .prim (.banishGraveyardActionsForArcane amount _) => decide (0 < amount)
  | .seq effects | .chooseOne effects _ | .randomOne effects => effects.hasArcaneDamage
  | .ifThen _ first second | .may first second
  | .discardTopOfHand _ _ first second | .discardChosen _ _ _ first second _
  | .banishChosen _ _ _ _ first second _ _ =>
    first.hasArcaneDamage || second.hasArcaneDamage
  | .bindRevealTopCount _ _ _ _ next | .bindBanishTopCount _ _ _ _ next _ | .bindNumber _ _ next
  | .bindRevealTopPitch _ _ next _ =>
    next.hasArcaneDamage
  | .rollDie6 _ branches next => branches.hasArcaneDamage || next.hasArcaneDamage
  | .mayDestroyPermanentsToPay _ _ _ reward | .payDestroyedPermanents _ _ _ _ reward | .mayTapPermanent _ reward
  | .destroyThen _ reward | .destroyDeckTop _ _ reward _ | .pitchTopOfHand _ _ reward =>
    reward.hasArcaneDamage
  | .destroyPermanentChoice _ _ _ ifDestroyed otherwise _
  | .finishDestroyPermanentChoice _ _ _ ifDestroyed otherwise _ =>
    ifDestroyed.hasArcaneDamage || otherwise.hasArcaneDamage
  | .unlessPayResources _ _ body | .mayPayResources _ _ body => body.hasArcaneDamage
  | _ => false

/-- Whether any effect in the sequence can deal arcane damage. -/
def EffectList.hasArcaneDamage : EffectList → Bool
  | .nil => false
  | .cons effect rest => effect.hasArcaneDamage || rest.hasArcaneDamage

/-- Whether resolving this effect deals arcane damage exactly equal to `amount`. -/
def Effect.hasArcaneDamageEqualTo (amount : Int) : Effect → Bool
  | .prim (.dealDamage .arcane _ (.const value) _) => value == amount
  | .prim (.dealDamageToLiving .arcane _ (.const value) _) => value == amount
  | .seq effects | .chooseOne effects _ | .randomOne effects =>
    effects.hasArcaneDamageEqualTo amount
  | .ifThen _ first second | .may first second
  | .discardTopOfHand _ _ first second | .discardChosen _ _ _ first second _
  | .banishChosen _ _ _ _ first second _ _ =>
    first.hasArcaneDamageEqualTo amount || second.hasArcaneDamageEqualTo amount
  | .bindRevealTopCount _ _ _ _ next | .bindBanishTopCount _ _ _ _ next _ | .bindNumber _ _ next
  | .bindRevealTopPitch _ _ next _ => next.hasArcaneDamageEqualTo amount
  | .rollDie6 _ branches next => branches.hasArcaneDamageEqualTo amount || next.hasArcaneDamageEqualTo amount
  | .mayDestroyPermanentsToPay _ _ _ reward | .payDestroyedPermanents _ _ _ _ reward | .mayTapPermanent _ reward
  | .destroyThen _ reward | .destroyDeckTop _ _ reward _ | .pitchTopOfHand _ _ reward =>
    reward.hasArcaneDamageEqualTo amount
  | .destroyPermanentChoice _ _ _ ifDestroyed otherwise _
  | .finishDestroyPermanentChoice _ _ _ ifDestroyed otherwise _ =>
    ifDestroyed.hasArcaneDamageEqualTo amount || otherwise.hasArcaneDamageEqualTo amount
  | .unlessPayResources _ _ body | .mayPayResources _ _ body => body.hasArcaneDamageEqualTo amount
  | _ => false

/-- Whether any effect in the sequence deals arcane damage exactly equal to `amount`. -/
def EffectList.hasArcaneDamageEqualTo (amount : Int) : EffectList → Bool
  | .nil => false
  | .cons effect rest =>
    effect.hasArcaneDamageEqualTo amount || rest.hasArcaneDamageEqualTo amount

/-- Whether any die result deals arcane damage exactly equal to `amount`. -/
def DieBranchList.hasArcaneDamageEqualTo (amount : Int) : DieBranchList → Bool
  | .nil => false
  | .cons _ _ effect rest =>
    effect.hasArcaneDamageEqualTo amount || rest.hasArcaneDamageEqualTo amount

/-- Whether resolving this effect performs a Clash (Brutus deck-building allowance). -/
def Effect.hasClashInstruction : Effect → Bool
  | .prim (.clash ..) => true
  | .seq effects | .chooseOne effects _ | .randomOne effects => effects.hasClashInstruction
  | .ifThen _ first second | .may first second =>
    first.hasClashInstruction || second.hasClashInstruction
  | .bindRevealTopCount _ _ _ _ next | .bindBanishTopCount _ _ _ _ next _ | .bindNumber _ _ next
  | .bindRevealTopPitch _ _ next _ => next.hasClashInstruction
  | .destroyPermanentChoice _ _ _ ifDestroyed otherwise _
  | .finishDestroyPermanentChoice _ _ _ ifDestroyed otherwise _ =>
    ifDestroyed.hasClashInstruction || otherwise.hasClashInstruction
  | _ => false

/-- Whether any effect in the sequence performs a Clash. -/
def EffectList.hasClashInstruction : EffectList → Bool
  | .nil => false
  | .cons effect rest => effect.hasClashInstruction || rest.hasClashInstruction

/-- Whether any die result can deal arcane damage. -/
def DieBranchList.hasArcaneDamage : DieBranchList → Bool
  | .nil => false
  | .cons _ _ effect rest => effect.hasArcaneDamage || rest.hasArcaneDamage

end

/-- A single modal branch declaring its own play-time target slots and resolution body;
modes are declared before targets, as on Pummel and Razor Reflex (CR 5.1.2a, 5.1.2c). -/
structure ModeSpec where
  /-- A short description of the mode to show during announcement. -/
  label : Option String := none
  /-- Number of additional materials required by this mode's selection. -/
  materialCount : Option Nat := none
  /-- Require or forbid another play of this color before this mode can be declared. -/
  otherPlayedColor : Option (ColorStrip × Bool) := none
  /-- Add a color to the card when declaring this choice, before paying for the card. -/
  addedPlayColor : Option ColorStrip := none
  /-- Number of modes required by one plus the active weapon's power counters, capped at four. -/
  weaponPowerCounterModeCount : Option Nat := none
  /-- Target slots specific to this mode. -/
  targets : List TargetSpec := []
  /-- Resolution effect body for this mode. -/
  body : Effect := .nop
  /-- A triggered ability created by this mode and checked when the attack becomes attacking. -/
  onAttack : Option Effect := none
  /-- Bounds on the number of controlled chain links matching the stated supertype. -/
  chainLinkCount : Option (Supertype × Nat × Option Nat) := none
deriving DecidableEq, Repr

/-- A group of distinct public targets whose size is the X declared for a card play. -/
inductive VariablePlayTargets where
  /-- Public objects controlled by the casting player that match the filter. -/
  | controlled (filter : CardFilter)
  /-- Aura tokens and Auras with printed cost zero controlled by a separately declared hero. -/
  | zeroCostAurasOfTargetHero
  /-- All face-up Aura tokens currently in the arena. -/
  | auraTokens
deriving DecidableEq, Repr

/-- Additional cost paid once for every declared mode. -/
inductive CountedModePayment where
  /-- Destroy one controlled permanent matching the filter for each declared mode. -/
  | destroyPermanents (filter : CardFilter)
  /-- Banish one card from soul for each declared mode. -/
  | banishSoul
deriving DecidableEq, Repr

/-- Constraints on a play that selects one mode per card committed to its additional cost. -/
structure CountedModePlay where
  /-- The cost paid for each mode. -/
  payment : CountedModePayment
  /-- How many times the same mode may be selected. -/
  repeatLimit : Nat
deriving DecidableEq, Repr

/-- The instructions, declarations, and alternate payments of a printed ability. -/
structure EffectDef where
  /-- This activated ability may be used by a hero who does not control its source. -/
  anyHeroMayActivate : Bool := false
  /-- When this shared event flips, it attacks every living hero including the active hero. -/
  palaceAttackAllHeroes : Bool := false
  /-- Optional play-time modal choices, each with its own target slots (CR 5.1.2a). -/
  modes : List ModeSpec := []
  /-- Declare X first, then select up to X + 1 distinct modes in order, sharing their attack target. -/
  playModesXPlusOne : Bool := false
  /-- Declare X bounded by the attacking weapon's counters and remove that many (Polished Blade). -/
  variableCounterCost : Option CounterKind := none
  /-- Number of distinct untargeted modes chosen in order when declaring a triggered layer. -/
  triggerModeCount : Option NumExpr := none
  /-- Target slots declared at play/activation time (used when `modes` is empty), referenced via `ObjRef.slot i`. -/
  targets : List TargetSpec := []
  /-- Declare the single attack target only if the player has charged this turn. -/
  attackTargetRequiresCharge : Bool := false
  /-- Clear this card layer if its declared public object is no longer a legal target. -/
  requiresValidObjectTarget : Bool := false
  /-- Gain the base abilities of matching cards on the chain when this card is played or defends. -/
  replicateChainAbilities : Option CardFilter := none
  /-- Independent activation instructions that still resolve if the chosen target becomes invalid. -/
  invalidActivationTargetEffect : Option Effect := none
  /-- Reduce the resource cost if the selected public object matches this filter. -/
  resourceDiscountForObjectTarget : Option (CardFilter × Nat) := none
  /-- Reduce this ability's activation cost for each controlled link with the matching supertype. -/
  activationDiscountPerChainLink : Option (Supertype × Nat) := none
  /-- Reduce this activation's resource cost once if the player controls a matching permanent. -/
  activationDiscountForPermanent : Option (CardFilter × Nat) := none
  /-- Add this many resources per point of the declared object's base resource cost. -/
  activationResourcesPerTargetCost : Nat := 0
  /-- Announce this many differently named Action cards in your banishment and randomly allow one to play. -/
  activationDistinctBanishedActions : Option Nat := none
  /-- Inventory activation that conceals your banishment and requires this many face-up Blood Debt cards. -/
  activationInventoryBanishmentCost : Option Nat := none
  /-- Choose X before a public object target whose resource cost must equal the declared X. -/
  requiresExactXObjectCost : Bool := false
  /-- Select exactly X distinct public objects in the declared group. -/
  variablePlayTargets : Option VariablePlayTargets := none
  /-- An activation with an X-soul cost declares X distinct face-up banished cards to conceal. -/
  concealBanishedTargetsForSoulX : Bool := false
  /-- Declare a count, then modes and their targets before paying their additional cost. -/
  countedModes : Option CountedModePlay := none
  /-- Limit an optional living target group to the number of matching controlled permanents at play. -/
  livingTargetCapByPermanents : Option CardFilter := none
  /-- Additional non-asset or optional costs declared at play time. -/
  extraCosts : List ExtraCostSpec := []
  /-- Extra distinct attack targets allowed after paying the declared optional resource cost. -/
  additionalAttackTargets : Nat := 0
  /-- The attack selects up to this many matching equipped cards' worth of opposing heroes. -/
  attackHeroLimitByEquipped : Option CardFilter := none
  /-- Let the payer order the cards selected at random for this additional cost. -/
  orderRandomBanishCost : Bool := false
  /-- Once per payment, allow one of its banished cards to be played this turn if enough matched. -/
  playOnePaidBanishment : Option (CardFilter × Nat) := none
  /-- May put a hand card on top of the deck instead of paying this card's base resource cost (CR 5.4.4b). -/
  handCardInsteadOfResources : Bool := false
  /-- May discard one matching card from hand instead of the base resource cost (CR 5.4.4b). -/
  discardInsteadOfResources : Option CardFilter := none
  /-- May banish one or more hand cards instead of paying this card's base resource cost (CR 5.4.4b). -/
  banishHandInsteadOfResources : Bool := false
  /-- Choose one set of controlled permanents to destroy in place of the base resource cost (CR 5.4.4b). -/
  permanentsInsteadOfResources : List (CardFilter × Nat) := []
  /-- A conditional power bonus installed when paying for this weapon's attack ability. -/
  weaponAttackPowerIfWagered : Int := 0
  /-- After paying X, shuffle X matching target cards from the controller's graveyard,
  then resolve the attached effect. The targets are declared when the trigger is stacked. -/
  onPayX : Option (CardFilter × Effect) := none
  /-- Discrete effect body executed on resolution (used when `modes` is empty). -/
  body : Effect := .nop
deriving DecidableEq, Repr

/-- An ability printed on a card face (CR 1.7, 5.2, 6.2, 6.4, 6.6). -/
inductive Ability where
  /-- Activated ability with timing speed, cost, optional once-per-turn cap, and resolution effect (CR 5.2). -/
  | activated
      (speed : ActivationSpeed)
      (oncePerTurn : Bool := false)
      (cost : AssetCost := {})
      (extraCosts : List ExtraCostSpec := [])
      (cond : Option Condition := none)
      (grantsGoAgain : Bool := false)
      (effect : EffectDef)
  /-- Triggered ability firing on `trigger` when `cond` holds (CR 6.6).
  `ordinal := some k` restricts firing to the `k`-th occurrence per turn (e.g., 1 for Katsu/Dorinthea, 2 for Dawnblade). -/
  | triggered
      (trigger : Trigger)
      (oncePerTurn : Bool := false)
      (ordinal : Option Nat := none)
      (cond : Option Condition := none)
      (effect : EffectDef)
  /-- Static ability generating a continuous effect while active (CR 6.2). -/
  | static_
      (cond : Option Condition := none)
      (scope : ModScope := .self_)
      (mod : ContinuousMod)
  /-- Static replacement ability intercepting matching events (CR 6.4). -/
  | replacement
      (stage : ReplacementStage)
      (watch : ReplacementWatch)
      (effect : EffectDef)
  /-- May place one matching main-deck card into the arena during setup (CR 4.1.5b). -/
  | setupPermanent (filter : CardFilter)
deriving DecidableEq, Repr

/-- An instant ability that discards its own card after paying its assets (CR 1.7.4b, 5.2.2b). -/
def Ability.discardFromHand (effect : EffectDef) (resources : Nat := 0) : Ability :=
  .activated .instant false { resources } [{ cost := .discardSelf }] none false effect

/-- An instant ability that banishes its own source from hand to resolve the given effect. -/
def Ability.banishFromHand (body : Effect) : Ability :=
  .activated .instant false {} [{ cost := .banishSelfFromHand }] none false { body }

end Fab

end
