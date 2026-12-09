module

public import Fab.State.Zone
public import Fab.State.Object
public import Fab.State.GameConfig
public import Fab.State.Event
public import Fab.State.Phase
public import Fab.State.Decision
public import Fab.Tournament.TimeLimit
public import Fab.Rules.Continuous
public import Fab.Rules.Replacement
public import Fab.Rules.Triggers
public import Fab.Core.Cost
public import Fab.Card.CardDB
public import Std.Data.ExtTreeMap

/-!
# Game state and structural invariants

The game state holds the fixed `config` and `cards` (`CardDB`), the object table (`Std.ExtTreeMap`),
the zone lists (source of truth for object locations), per-player asset pools, hero life totals,
and monotonic counters (design.md §5.2-5.3).

Structural well-formedness `WF` and Non-Arena ownership `OwnerOk` are defined here so every
primitive can state and prove its preservation independently.
-/

@[expose] public section

namespace Fab

/-- Destination of an independently reserved card paid from hand (CR 5.2.2b). -/
inductive ActivationHandDestination where
  /-- Put the selected card on the bottom of its owner's deck. -/
  | deckBottom
  /-- Banish the selected card face down before an activation is passed priority. -/
  | banishedFaceDown
  /-- Banish the selected card face up before an activation is passed priority. -/
  | banishedFaceUp
  /-- Discard the selected card before the activation is passed priority. -/
  | discard
  /-- Charge the reserved card to the activating hero's soul. -/
  | charge
deriving DecidableEq, Repr

/-- An arena permanent reserved at announcement to pay an activation cost. -/
structure ActivationPermanentBanishment where
  /-- The selected permanent before payment. -/
  object : ObjId
  /-- Its required live characteristics. -/
  filter : CardFilter
  /-- The selected permanent may not have this kind of counter. -/
  withoutCounter : CounterKind
deriving DecidableEq, Repr

/-- Targets declared after choosing the number of cards to banish from soul. -/
inductive VariableSoulActivation where
  /-- The operation already declared its fixed-size targets. -/
  | fixedTargets
  /-- Choosing X also determines how many face-up banished cards to target. -/
  | banishedCards
deriving DecidableEq, Repr

/-- Source and effect-cost declared for an activation before asset payment (CR 5.2.2b). -/
structure ActivationPayment where
  /-- Object activating the ability. -/
  source : ObjId
  /-- Index of the printed ability on its source. -/
  index : Nat
  /-- Zone of the activation source at declaration. -/
  origin : Zone
  /-- Owner whose graveyard takes the source if destroyed. -/
  owner : PlayerId
  /-- Whether paying for the ability requires destroying its source. -/
  destroySource : Bool
  /-- Printed resource payment and reductions before the declared X is applied. -/
  resourceX : Option (Nat × Nat) := none
  /-- This paid activation schedules destruction of this exact object during Close Step. -/
  destroySourceOnCombatClose : Bool := false
  /-- This paid activation schedules destruction after the resulting attack deals damage. -/
  destroySourceOnAttackLinkResolution : Bool := false
  /-- Whether paying for the ability moves the source to the owner's deck bottom. -/
  bottomSource : Bool := false
  /-- Whether the owner's deck is shuffled to complete payment of the ability. -/
  shuffleSource : Bool := false
  /-- Credit this player for banishing the physical source from the arena as payment. -/
  banishArenaSource : Option PlayerId := none
  /-- Conceal all of the activating hero's banished cards while paying this activation. -/
  concealBanishment : Bool := false
  /-- Whether a successful payment counts toward a per-turn limit. -/
  tracksTurnUsage : Bool
  /-- Grant timestamp and original ability index for an additional bow activation. -/
  extraBowUse : Option (Nat × Nat) := none
  /-- This declaration spends one grant for an additional attack with the source. -/
  spendsAdditionalAttack : Bool := false
  /-- Counters removed from the source as an additional cost. -/
  removeCounters : Option (CounterKind × Nat) := none
  /-- Declare X bounded by the source's counters and remove that many as an additional cost. -/
  removeCountersX : Option CounterKind := none
  /-- The payer, declared object, filter, counters, and whether the object must be attacking. -/
  removeDeclaredCounters : Option (PlayerId × ObjId × CardFilter × CounterKind × Nat × Bool) := none
  /-- Whether the announced ability is an Action (CR 8.1.1). -/
  isAction : Bool := false
  /-- Player and the face-down arsenal card to expose as an activation cost. -/
  turnArsenalFaceUp : Option (PlayerId × ObjId) := none
  /-- This activation turns its face-down equipment source face up. -/
  turnEquipmentFaceUp : Bool := false
  /-- Player, reserved arsenal card, and whether it must remain face down until payment. -/
  bottomArsenalCard : Option (PlayerId × ObjId × Bool) := none
  /-- Whether the announced ability is an Attack Reaction (CR 7.4). -/
  isAttackReaction : Bool := false
  /-- Whether the announced ability is a Defense Reaction (CR 7.4). -/
  isDefenseReaction : Bool := false
  /-- The payer and each permanent whose tap state changes as an additional cost. -/
  tapTargets : List (PlayerId × ObjId × Bool) := []
  /-- Banish the source in hand instead of discarding it. -/
  banishHandSource : Bool := false
  /-- Controlled permanents required to pay for this activation. -/
  destroyPermanents : Option (CardFilter × Nat) := none
  /-- Another controlled permanent reserved for banishment during payment. -/
  banishPermanent : Option ActivationPermanentBanishment := none
  /-- Exact material chosen for an activation's combined destruction/discard declaration. -/
  mixedMaterial : Option ObjId := none
  /-- Physical sub-card reserved to pay the activation cost. -/
  destroySubcard : Option ObjId := none
  /-- Paid by banishing the selected material from under the activating permanent. -/
  subcardPaymentBanishes : Bool := false
  /-- If present, the required permanent destruction is a Cure of this opponent's Disease. -/
  cureController : Option PlayerId := none
  /-- Destination of an additional card reserved from the payer's hand. -/
  handDestination : Option ActivationHandDestination := none
  /-- Required characteristics of the reserved hand card. -/
  handFilter : CardFilter := .any
  /-- Distinct matching hand cards to discard as an activation cost. -/
  discardHandCost : Option (CardFilter × Nat) := none
  /-- A variable hand discard captures the combined base defense in this lexical variable. -/
  discardDefenseVar : Option VarId := none
  /-- Distinct cards to banish from the payer's soul as an activation cost. -/
  banishSoulCost : Option Nat := none
  /-- Declaration step pending for an activation whose soul cost is X. -/
  variableSoulCost : Option VariableSoulActivation := none
  /-- Required groups to banish from the payer's graveyard as an activation cost. -/
  banishGraveyardColorCost : Option (List (ColorStrip × Nat)) := none
  /-- Distinct cards from the payer's hand and arsenal to put on the bottom of their deck. -/
  bottomHeldCardCost : Option Nat := none
  /-- Counters put on the source to pay for its activation. -/
  addCounters : Option (CounterKind × Nat) := none
  /-- Token created before the ability can resolve or receive responses. -/
  createToken : Option CardId := none
deriving DecidableEq, Repr

/-- A hero's permission to play the visible top card of their deck. -/
structure DeckTopPlayGrant where
  /-- The hero providing the static permission. -/
  source : ObjId
  /-- The printed ability whose once-per-turn use is recorded. -/
  abilityIndex : Nat
  /-- The additional resources required when this permission is used. -/
  resourceSurcharge : Nat
deriving DecidableEq, Repr

/-- Information preserved while a card or ability is announced and resolves. -/
structure LayerInfo where
  /-- Copiable properties of a defender captured at the triggering defense event. -/
  capturedDefenderFace : Option CardFace := none
  /-- Distinct play modes in the order the player declared them. -/
  orderedPlayModes : List Nat := []
  /-- Opponent chosen during resolution to control the entering Affliction (CR 8.2.11c). -/
  afflictionController : Option PlayerId := none
  /-- Combat link number when payment of this card finished, zero outside combat. -/
  paidChainLink : Nat := 0
  /-- Card plays made in response to this attack before it became an active link. -/
  attackLayerCardSupertypes : List (PlayerId × Supertype) := []
  /-- Player who played or activated this layer. -/
  controller : PlayerId
  /-- Whether the controller chose to remove a steam counter as this card enters. -/
  crankOnEntry : Bool := false
  /-- Whether this card-layer was played from the player's arsenal (Tome of Fyendal, Unmovable). -/
  fromArsenal : Bool := false
  /-- Whether this card-layer was announced from the player's hand. -/
  fromHand : Bool := false
  /-- Whether this card was played using instant timing and paid no action point. -/
  playedAsInstant : Bool := false
  /-- Timing permission chosen during announcement, for effects that reward using it. -/
  instantTimingGrant : Option Nat := none
  /-- The repeat limit and surcharge for an announcement from the deck. -/
  deckTopPlayGrant : Option DeckTopPlayGrant := none
  /-- The top card each player could know before the current layer started resolving. -/
  deckTopsAtResolution : List (PlayerId × ObjId) := []
  /-- The card was face up just before it was announced from arsenal. -/
  faceUpFromArsenal : Bool := false
  /-- Whether the card was announced from a public banished zone (CR 5.1.1a). -/
  fromBanished : Bool := false
  /-- Source grouping one-use permissions for the announced card's banished play. -/
  banishedPlayGroup : Option ObjId := none
  /-- Whether this card was played from a graveyard. -/
  fromGraveyard : Bool := false
  /-- This was the player's first Watery Grave play from the graveyard this turn. -/
  firstWateryGravePlay : Bool := false
  /-- Chosen modal index when the card has play-time `ModeSpec`s (CR 5.1.2a). -/
  modeIdx : Option Nat := none
  /-- Number of additional objects declared for the card's selected modes. -/
  countedModeCount : Option Nat := none
  /-- Modes in declaration order, with repetitions if allowed. -/
  countedModeIndices : List Nat := []
  /-- Corresponding declared target for each mode, in the same order. -/
  countedModeTargets : List ObjId := []
  /-- The right side of this melded layer has resolved and the layer is waiting to resolve again. -/
  meldRightResolved : Bool := false
  /-- Hero declared as a target before paying for a card-layer (CR 5.1.4a). -/
  heroTarget : Option PlayerId := none
  /-- Second hero of an effect that declares two separate hero target slots. -/
  secondHeroTarget : Option PlayerId := none
  /-- Resource discount attached to the permission used to play this layer from banished. -/
  banishedResourceDiscount : Nat := 0
  /-- The player used a banished-zone permission that waives the printed resource cost. -/
  waivesBaseResources : Bool := false
  /-- The player can choose a resource waiver because another play permission also applies. -/
  banishedWaiverAlternative : Option AssetCost := none
  /-- The chosen recipient of the attack represented by this layer (CR 1.4.5). -/
  attackRecipient : Option AttackTarget := none
  /-- Further distinct recipients declared for the same attack layer (CR 1.4.5c). -/
  additionalAttackRecipients : List AttackTarget := []
  /-- Some attacks declare all their recipients explicitly and may declare none (CR 1.4.5c). -/
  attackTargetsExplicit : Bool := false
  /-- A weapon proxy queued by resolving a separate card's attack effect. -/
  generatedAttack : Bool := false
  /-- Attack declared in target slot 0 before paying for a card-layer (CR 5.1.4a). -/
  attackTarget : Option ObjId := none
  /-- The active attack declared for a resolving triggered layer. -/
  triggerAttackTarget : Option (TargetSpec × ObjId) := none
  /-- A defending card declared for the triggered layer, with its required properties. -/
  triggerDefenseTarget : Option (CardFilter × ObjId) := none
  /-- Weapon declared in target slot 0 before paying for a card-layer (CR 5.1.4a). -/
  weaponTarget : Option ObjId := none
  /-- Exact ally that a resolving arena-entry trigger will cause to attack. -/
  allyEntryAttackSource : Option ObjId := none
  /-- Target and its filter saved before paying for an activated layer (CR 5.2.2b). -/
  activationTarget : Option (TargetSpec × ObjId) := none
  /-- This declared target is used by a conditional sub-effect of the activation. -/
  activationTargetConditional : Bool := false
  /-- Graveyard targets declared before paying for an activated layer (CR 5.2.2b). -/
  activationGraveyardTargets : List (TargetSpec × ObjId) := []
  /-- The activating player's differently named Action cards targeted in banishment. -/
  activationBanishedActions : List ObjId := []
  /-- Activation awaiting the payment of assets and effect-costs (CR 5.2.2b). -/
  activationPayment : Option ActivationPayment := none
  /-- The source’s use number for this paid activation, independent of later activations. -/
  activationUseOrdinal : Option Nat := none
  /-- The chosen hand card while the payer is still paying. -/
  activationHandCard : Option ObjId := none
  /-- Cards privately reserved for the activation's hand or soul cost. -/
  activationCostCards : List ObjId := []
  /-- Object ID of the face-down banished card used to pay for this layer. -/
  activationBanishedCard : Option ObjId := none
  /-- Whether to include the optional resources when paying for this layer (CR 5.1.5). -/
  payAdditionalResources : Bool := false
  /-- The controller declared the hand-to-deck alternative to base resource payment (CR 5.1.3c). -/
  payHandCardInsteadOfResources : Bool := false
  /-- The controller chose to banish hand cards in place of the base resource cost. -/
  payHandBanishInsteadOfResources : Bool := false
  /-- Whether the card's additional cost requires a hand card on top of the deck. -/
  payTopDeckAdditionalCost : Bool := false
  /-- The chosen destruction payment replacing this card's base resource cost. -/
  permanentResourceAlternative : Option (CardFilter × Nat) := none
  /-- The announced replacement of base resources with removals from several controlled objects. -/
  counterResourceAlternative : Option (CardFilter × CounterKind × Nat) := none
  /-- The layer paid its alternative destruction or discard cost in place of base resources. -/
  resourceAlternativePaid : Bool := false
  /-- The layer's controller chose to pay its boost cost (CR 8.3.9). -/
  boostsChosen : Nat := 0
  /-- The additional Usurp cost was processed before finishing card payment (CR 8.3.49). -/
  usurpProcessed : Bool := false
  /-- Declared X for the selected variable additional cost (including X = 0). -/
  variableResources : Option Nat := none
  /-- Selected graveyard card, held until the play pays its assets (CR 5.1.6, 5.1.9). -/
  graveyardCost : Option ObjId := none
  /-- Permanents declared for a mandatory additional cost on this play (CR 5.1.5). -/
  permanentCost : Option (List ObjId) := none
  /-- Permanents actually destroyed to pay for this card. -/
  permanentsDestroyedForPlay : List CardFace := []
  /-- Whether the optional additional cost has actually been paid (CR 5.1.9). -/
  additionalCostPaid : Bool := false
  /-- Number of Scrap costs actually paid for this play. -/
  cardsScrapped : Nat := 0
  /-- An optional reveal cost the player chose while announcing this layer. -/
  optionalRevealCost : Option CardFilter := none
  /-- Total-power reveal declared as an additional cost to play this layer. -/
  optionalPowerRevealCost : Option (CardFilter × Nat) := none
  /-- Matching hand card reserved to pay a declared optional discard. -/
  optionalDiscardCost : Option CardFilter := none
  /-- The accepted additional cost requires banishing a matching hand card. -/
  optionalBanishCost : Option CardFilter := none
  /-- Multi-talent Fusion accepted before selecting the relevant hand cards. -/
  fusionRequirement : Option FusionRequirement := none
  /-- Talents on the hand cards actually revealed as the Fusion cost. -/
  fusedTalents : List Talent := []
  /-- Whether the player declared the optional Charge cost for this card. -/
  chargeChosen : Bool := false
  /-- Color of the card actually charged to play this card. -/
  chargedColor : Option ColorStrip := none
  /-- A charge payment occurred, including a card without a color. -/
  chargedForPlay : Bool := false
  /-- The public faces of cards charged as part of paying for the play. -/
  chargedCards : List CardFace := []
  /-- Face of the last card discarded to pay for this layer (CR 5.1.9). -/
  discardedForPlay : Option CardFace := none
  /-- Face of the card actually banished to pay for this layer's Boost (CR 8.3.9). -/
  boostBanishedForPlay : List CardFace := []
  /-- Public card faces actually pitched to pay for this layer. -/
  pitchedForPlay : List CardFace := []
  /-- Faces of cards actually banished to pay this layer's effect-cost (CR 5.1.8). -/
  effectCostBanished : List CardFace := []
  /-- Exact new identities paired in order with the faces of cards banished for this play. -/
  effectCostBanishedIds : List ObjId := []
  /-- Whether this layer has Go Again on resolution (CR 5.3.4, 8.3.5). -/
  goAgain : Bool := false
  /-- Power granted to an attack before it enters the combat chain. -/
  attackPowerBonus : Int := 0
  /-- The queued attack already consumed its next-attack effects while its cost was paid. -/
  nextAttackEffectsConsumed : Bool := false
  /-- Sum of the positive contributions to the pending attack. -/
  attackPowerGains : Nat := 0
  /-- Positive contributions from the attack itself or Attack Reaction cards. -/
  attackOwnOrReactionPowerGains : Nat := 0
  /-- Source, defender limit, power, and restriction of each conditional power effect. -/
  attackPowerForFewerDefenders : List (ContinuousPowerGainKey × Nat × Int × Bool) := []
  /-- Keywords granted to an attack before it enters the combat chain. -/
  attackKeywords : List KeywordInst := []
  /-- This attack loses and cannot gain Go Again on entering the combat chain. -/
  attackGoAgainForbidden : Bool := false
  /-- Triggered abilities granted to an attack before it enters the combat chain. -/
  attackAbilities : List Ability := []
  /-- Base faces of chain cards captured by the play or defend event. -/
  replicatedChainFaces : List CardFace := []
  /-- Conditional power modifiers and whether they come from a restricted source. -/
  attackPowerAbilities : List (Ability × Bool) := []
  /-- Sources of the granted conditional power abilities, in the same order. -/
  attackPowerAbilityOrigins : List ContinuousPowerGainKey := []
  /-- Optional explicit effect body for triggered/activated ability layers (CR 6.6). -/
  triggerEffect : Option Effect := none
  /-- The origin of a triggered damage effect that specifies its own damage source (CR 1.8.1a). -/
  triggerDamageOrigin : Option (PlayerId × ObjId) := none
  /-- Player receiving the relative effects of a selected triggered mode. -/
  triggerModalBeneficiary : Option PlayerId := none
  /-- Attack and last known result for a delayed comparison before resolving this layer. -/
  triggerAttackPowerCheck : Option (ObjId × Bool) := none
  /-- Exact attack and last live power for effects that read it during resolution. -/
  triggerSourceAttackPower : Option (ObjId × Nat) := none
  /-- A paid activation whose attack reaction layer is cleared when combat closes. -/
  isAttackReactionActivation : Bool := false
  /-- A paid Defense Reaction activation, applicable while the hero is being attacked. -/
  isDefenseReactionActivation : Bool := false
  /-- Filter and targets of a triggered graveyard shuffle (CR 6.6.6a). -/
  triggerGraveyard : Option (CardFilter × List ObjId) := none
  /-- Controller and equipment declared on a trigger, rechecked on resolution (CR 1.8.9). -/
  triggerEquipment : Option (Option PlayerId × ObjId × Option CounterKind) := none
  /-- The exact Dagger this triggered effect declared as a target. -/
  triggerDagger : Option (ObjId × Bool) := none
  /-- Exact hero object jointly targeted by a triggered Dagger damage effect. -/
  triggerDaggerHero : Option ObjId := none
  /-- Aura target and controller restriction rechecked when the triggered layer resolves. -/
  triggerAura : Option (Option PlayerId × CardFilter × ObjId) := none
  /-- Permanent and filter to recheck when the triggered layer resolves. -/
  triggerPermanent : Option (CardFilter × ObjId) := none
  /-- Public object declared for the selected mode of a triggered layer. -/
  triggerModeTarget : Option (TargetSpec × ObjId) := none
  /-- Low-cost item target and the attacking hero who must still control it at resolution. -/
  triggerItem : Option (PlayerId × ObjId) := none
  /-- Declared living object and its opposing-target restriction (CR 1.8.9). -/
  triggerLivingTarget : Option (ObjId × TargetSpec) := none
  /-- Multiple living targets are checked independently at resolution. -/
  triggerLivingTargets : Option (TargetSpec × List ObjId) := none
  /-- Independent instructions that still resolve after the declared target is no longer legal. -/
  invalidTargetEffect : Option Effect := none
  /-- Opposing hero target of a triggered layer, rechecked on resolution. -/
  triggerOpposingHero : Option PlayerId := none
  /-- A public object target, rechecked when the card resolves. -/
  playObjectTarget : Option ObjId := none
  /-- Controller recorded for an independent consequence of a stack target leaving before resolution. -/
  playStackTargetController : Option PlayerId := none
  /-- The second public object when the play requires two separate targets. -/
  secondPlayObjectTarget : Option ObjId := none
  /-- Targets chosen separately for a play with three or more public permanent targets. -/
  declaredPublicPlayTargets : List ObjId := []
  /-- Public graveyard objects chosen when this card was announced. -/
  playGraveyardTargets : List ObjId := []
  /-- Public living targets chosen when this card was announced. -/
  playLivingTargets : List ObjId := []
  /-- Exactly X publicly declared, distinct controlled objects. -/
  playControlledTargets : List ObjId := []
  /-- Was Rune Gate declared to play this layer from banishment (CR 8.3.27a). -/
  runeGated : Bool := false
  /-- The waived base cost when another banished play permission also exists. -/
  runeGateAlternative : Option AssetCost := none
deriving DecidableEq, Repr

/-- A resolved arcane damage event credited to its originating effect. -/
structure ArcaneDamage where
  /-- Player controlling the damage source. -/
  controller : PlayerId
  /-- Originating object of the damage event. -/
  source : ObjId
  /-- Hero receiving the damage, or the controller of the non-hero recipient. -/
  target : PlayerId
  /-- Arcane damage dealt after applying replacements. -/
  amount : Nat
  /-- Identifier of a non-hero living card that took the damage. -/
  permanentTarget : Option ObjId := none
deriving DecidableEq, Repr

/-- Public characteristics when a card's play was paid for. -/
structure CardPlayRecord where
  /-- The player who played the card. -/
  player : PlayerId
  /-- The card-layer or the matching attack on the combat chain. -/
  object : ObjId
  /-- The functional names of the face or meld that was played. -/
  names : List String := []
  /-- The functional types of the face or meld that was played. -/
  types : List CardType
  /-- The functional subtypes of the face or meld that was played. -/
  subtypes : List Subtype := []
  /-- The supertypes of the face or meld that was played. -/
  supertypes : List Supertype
  /-- The card's cost property, including declared X but before payment modifiers (CR 2.2.4). -/
  baseResourceCost : Nat := 0
  /-- Base power after applicable property settings and before power bonuses. -/
  basePower : Option Int := none
  /-- Functional keywords when this card was played. -/
  keywords : List KeywordInst := []
  /-- The declared face and mode included an arcane damage effect when played. -/
  arcaneEffect : Bool := false
deriving DecidableEq, Repr

/-- Whether this play was an attack action card with the given word in its name. -/
def CardPlayRecord.matchesAttackName (play : CardPlayRecord) (name : String) : Bool :=
  play.types.contains .action && play.subtypes.contains .attack &&
    (CardFace.containsNameWords { name := "", splitNames := play.names } name)

/-- Public facts recorded when a Sharpen effect applies (CR 8.5.58a). -/
structure Sharpening where
  /-- The player who applied Sharpen. -/
  player : PlayerId
  /-- The exact weapon affected by the effect. -/
  target : ObjId
  /-- Whether the target was a sword at the time. -/
  wasSword : Bool
deriving DecidableEq, Repr

/-- Shared Treasure Island macro, outside every player's card objects (CR 1.5). -/
structure TreasureIsland where
  /-- Reserved identity used only as the source of triggered layers. -/
  source : ObjId
  /-- Gold counters currently on the shared macro. -/
  gold : Nat := 0
deriving DecidableEq, Repr

/-- Snapshot of mutable board state saved at the start of playing a card so illegal or unpayable
plays roll back cleanly to the exact pre-play state (CR 5.1.1). -/
structure BoardSnapshot where
  /-- Saved object table. -/
  objects : Std.ExtTreeMap Nat Object
  /-- Saved zone contents. -/
  zones : Std.ExtTreeMap Nat (List ObjId)
  /-- Saved per-player asset pools. -/
  pools : Std.ExtTreeMap Nat AssetPool
  /-- Saved per-player hero life totals. -/
  heroLife : Std.ExtTreeMap Nat Int
  /-- Seats whose original hero has been replaced by a demi-hero. -/
  replacedHeroes : List PlayerId
  /-- Saved `nextId` counter. -/
  nextId : Nat
  /-- Saved `nextTimestamp` counter. -/
  nextTimestamp : Nat
  /-- Saved continuation stack (starts with the `priority` frame where play was announced). -/
  pending : List Frame
  /-- Saved stack layer metadata. -/
  layerMeta : Std.ExtTreeMap Nat LayerInfo
  /-- Saved combat chain state. -/
  combat : Option CombatChain := none
  /-- Saved active continuous effects. -/
  activeEffects : List ContinuousEffect := []
  /-- Recorded continuous replacement results before a card play started. -/
  continuousPowerGainBonuses : List (ObjId × List (ContinuousPowerGainKey × Int)) := []
  /-- Saved pending triggered abilities. -/
  pendingTriggers : List PendingTrigger := []
  /-- Saved delayed triggered abilities. -/
  delayedTriggers : List DelayedTrigger := []
  /-- Saved recorded replacement-effect choices. -/
  chosenReplacements : List (Option Nat) := []
  /-- Saved list of currently Marked players (CR 8.5.48). -/
  markedPlayers : List PlayerId := []
  /-- Saved active replacement / prevention effects (CR 6.4-6.5). -/
  activeReplacements : List ReplacementEffect := []
  /-- Source instances whose first-damage prevention has applied during this turn. -/
  firstDamagePreventionsThisTurn : List ObjId := []
  /-- Hero damage events that were positive before prevention during this turn. -/
  heroesWithDamageProposedThisTurn : List PlayerId := []
  /-- Saved Charge history, with one entry per completed Charge. -/
  chargedThisTurn : List PlayerId := []
  /-- Saved Fusion talents paid for by each player this turn. -/
  fusedTalentsThisTurn : List (PlayerId × Talent) := []
  /-- Players who have completed at least one Contract this turn (CR 8.5.39). -/
  completedContractsThisTurn : List PlayerId := []
  /-- One entry for each card that entered a player's banished zone this turn. -/
  cardsEnteredBanishedThisTurn : List PlayerId := []
  /-- Players who banished a publicly identified card of each supertype this turn. -/
  banishedCardSupertypesThisTurn : List (PlayerId × Supertype) := []
  /-- Players who banished a publicly identified Blood Debt card this turn. -/
  bloodDebtBanishersThisTurn : List PlayerId := []
  /-- Arena sources whose once-per-turn play permission has already been chosen. -/
  usedBanishedPlaySources : List ObjId := []
  /-- Players who have had a card put into their hero's Soul this turn. -/
  cardsEnteredSoulThisTurn : List PlayerId := []
  /-- Public colors of cards put into each hero's soul this turn. -/
  colorsEnteredSoulThisTurn : List (PlayerId × ColorStrip) := []
  /-- Public names of cards put into each hero's Soul during the current turn. -/
  soulEntryNamesThisTurn : List (PlayerId × String) := []
  /-- Colors of cards that actually entered each player's graveyard face up this turn. -/
  colorsEnteredGraveyardThisTurn : List (PlayerId × ColorStrip) := []
  /-- Players who already paid for a Watery Grave card from their graveyard this turn. -/
  playedWateryGraveFromGraveyardThisTurn : List PlayerId := []
  /-- Owners whose graveyard received an Ally card this turn. -/
  alliesEnteredGraveyardThisTurn : List PlayerId := []
  /-- Players who have paid to play a card from banishment on this turn. -/
  playedFromBanishmentThisTurn : List PlayerId := []
  /-- Players whose graveyard received an instant card this turn. -/
  instantsEnteredGraveyardThisTurn : List PlayerId := []
  /-- Whether a card has entered any graveyard this turn. -/
  cardEnteredGraveyardThisTurn : Bool := false
  /-- One entry per card successfully drawn in the current turn. -/
  drewCardThisTurn : List PlayerId := []
  /-- Controllers who paid a boost cost this turn, with one entry per cost (CR 8.3.9). -/
  boostsThisTurn : List PlayerId := []
  /-- One entry for each card with Boost successfully played, including declined Boost costs. -/
  boostCardsPlayedThisTurn : List PlayerId := []
  /-- Players that paid a Crank entry cost this turn. -/
  crankedThisTurn : List PlayerId := []
  /-- One entry per resolved Crank event in the current turn. -/
  crankEventsThisTurn : List PlayerId := []
  /-- Paid Boost costs on the open combat chain, including its announced attack. -/
  boostsOnChain : List PlayerId := []
  /-- Public faces and identities of the cards successfully banished for Boost this turn (CR 8.3.9). -/
  boostBanishedThisTurn : List (ObjId × CardFace) := []
  /-- Saved players who banished a 6+ power card this turn. -/
  banishedSixPowerThisTurn : List PlayerId := []
  /-- Players who successfully paid an Usurp cost this turn. -/
  usurpersThisTurn : List PlayerId := []
  /-- Players who discarded a card with at least six power this turn (CR 3.10). -/
  discardedSixPowerThisTurn : List PlayerId := []
  /-- Controllers of items the rules destroyed during this turn. -/
  itemsDestroyedThisTurn : List PlayerId := []
  /-- Public faces of arena cards destroyed this turn, with their last known controllers. -/
  destroyedCardsThisTurn : List (PlayerId × CardFace) := []
  /-- Destruction events attributed to the player who destroyed an arena card, with its prior face. -/
  destroyedCardsByPlayerThisTurn : List (PlayerId × CardFace) := []
  /-- Heroes who controlled an Illusionist attack action card destroyed by Phantasm this turn. -/
  illusionistAttackDestroyedByPhantasmThisTurn : List PlayerId := []
  /-- The last public name of each token that left the arena this turn. -/
  tokensLeftArenaThisTurn : List (ObjId × String) := []
  /-- One entry for each clash a hero has won during this turn. -/
  clashesWonThisTurn : List PlayerId := []
  /-- Heroes who would have failed to win a clash this turn, including a replaced result. -/
  failedClashThisTurn : List PlayerId := []
  /-- Heroes who created a Gold token from an effect they control this turn. -/
  ownEffectGoldThisTurn : List PlayerId := []
  /-- Heroes who intimidated another hero in this turn (CR 8.5.10a). -/
  intimidatedOpponentsThisTurn : List PlayerId := []
  /-- Players who activated an ability during the current turn, one entry per activation. -/
  abilityActivationsThisTurn : List PlayerId := []
  /-- Public faces as pitched, retained even if the pitched cards leave that zone. -/
  pitchedCardFacesThisTurn : List (PlayerId × CardFace) := []
  /-- Heroes who completed a Beat Chest additional cost during this turn. -/
  beatenChestThisTurn : List PlayerId := []
  /-- Names of Disease tokens already destroyed by any player during this turn. -/
  destroyedDiseaseNamesThisTurn : List String := []
  /-- Independent public cheers and boos recorded for each hero this turn (CR 8.5.57a). -/
  crowdResponsesThisTurn : List (PlayerId × CrowdResponse) := []
  /-- Final die results during this turn. -/
  dieResultsThisTurn : List (PlayerId × Nat) := []
  /-- Saved once-per-turn activated ability usages `(objId, abilityIdx)`. -/
  activatedThisTurn : List (ObjId × Nat) := []
  /-- Players who have paid for an ability activation this turn. -/
  paidAbilityActivationsThisTurn : List PlayerId := []
  /-- Players who completed the activation of a hero ability during this turn. -/
  heroAbilityActivatedThisTurn : List PlayerId := []
  /-- Extra bow activations already used, keyed by bow, grant, and original ability index. -/
  extraBowActivationsUsed : List (ObjId × Nat × Nat) := []
  /-- Saved weapon hit history, one entry for each successful hit. -/
  weaponHitsThisTurn : List ObjId := []
  /-- Weapon subtypes at the moment of successful hits this turn. -/
  weaponHitSubtypesThisTurn : List Subtype := []
  /-- Saved weapon attacks and their subtypes at the attack event. -/
  weaponAttacksThisTurn : List (PlayerId × List Subtype) := []
  /-- Players who completed a Cannon activation during the current turn. -/
  cannonActivatedThisTurn : List PlayerId := []
  /-- Players who paid for a weapon activation during the current turn. -/
  weaponActivatedThisTurn : List PlayerId := []
  /-- Players who changed control of a Gold token by stealing it this turn. -/
  stoleGoldThisTurn : List PlayerId := []
  /-- Weapon sources counted at attack declaration, including earlier combat chains. -/
  weaponSourcesAttackedThisTurn : List ObjId := []
  /-- Weapon objects that gained Go Again during the current turn. -/
  weaponsGainedGoAgainThisTurn : List ObjId := []
  /-- Saved controllers of successful weapon attack links. -/
  weaponAttackHitsThisTurn : List PlayerId := []
  /-- Saved attack action hit history, one entry for its controller per hit. -/
  attackActionHitsThisTurn : List PlayerId := []
  /-- Controller for each non-attack action card paid for during the turn. -/
  nonAttackActionsThisTurn : List PlayerId := []
  /-- Players who played an action or activated an action ability this turn. -/
  tookActionThisTurn : List PlayerId := []
  /-- Controller for each attack action card paid for during the turn. -/
  attackActionCardsPlayedThisTurn : List PlayerId := []
  /-- One entry per paid play of a card with Blood Debt during this turn. -/
  bloodDebtCardsPlayedThisTurn : List PlayerId := []
  /-- Each player's names of cards played this turn (CR 5.1.10). -/
  cardNamesPlayedThisTurn : List (PlayerId × String) := []
  /-- Players who have played or created at least one Aura this turn. -/
  auraActivityThisTurn : List PlayerId := []
  /-- Players under whose control an aura entered the arena with a holo counter this turn. -/
  holoAuraEnteredThisTurn : List PlayerId := []
  /-- One entry per Aura created by each player this turn. -/
  auraCreationsThisTurn : List PlayerId := []
  /-- Public card and token creations by actor and card identity this turn. -/
  objectsCreatedThisTurn : List (PlayerId × CardId) := []
  /-- Public card identities whose abilities the indicated player activated this turn. -/
  objectAbilitiesActivatedThisTurn : List (PlayerId × CardId) := []
  /-- Token identities controlled by each player at any point this turn. -/
  tokensControlledThisTurn : List (PlayerId × CardId) := []
  /-- The shared High Seas macro and its visible gold counters, when in use. -/
  treasureIsland : Option TreasureIsland := none
  /-- Public supertypes of cards when their announced play completed this turn. -/
  supertypesPlayedThisTurn : List (PlayerId × Supertype) := []
  /-- Paid non-attack action card layers by controller and effective supertype. -/
  nonAttackActionSupertypesThisTurn : List (PlayerId × Supertype × ObjId) := []
  /-- Paid card layers by controller and color for other-card conditions. -/
  cardColorsPlayedThisTurn : List (PlayerId × ColorStrip × ObjId) := []
  /-- Paid card plays, newest first, independent of the timing used to play them. -/
  cardPlaysThisTurn : List CardPlayRecord := []
  /-- Players whose Transcend effect succeeded this turn. -/
  transcendedThisTurn : List PlayerId := []
  /-- Arcane damage dealt during the current turn after all prevention (CR 6.4-6.5). -/
  arcaneDamageThisTurn : List ArcaneDamage := []
  /-- Positive non-arcane damage points credited to each source controller this turn. -/
  nonArcaneDamageThisTurn : List (PlayerId × Nat) := []
  /-- Players who dealt damage with an attack in the damage step this turn. -/
  combatDamageDealersThisTurn : List PlayerId := []
  /-- Controllers and hero recipients of resolved positive damage this turn (CR 8.5.3). -/
  heroDamageThisTurn : List (Option PlayerId × PlayerId) := []
  /-- Players who actually hit a hero by combat or a distinct hit effect this turn. -/
  heroesHitByPlayerThisTurn : List PlayerId := []
  /-- Public heroes and allies that dealt positive damage to the specified heroes this turn. -/
  livingSourcesDamagingHeroesThisTurn : List (ObjId × PlayerId) := []
  /-- Players who dealt or received physical damage during the turn. -/
  physicalDamageParticipantsThisTurn : List PlayerId := []
  /-- Each positive gain of life by player during this turn (CR 8.5.8). -/
  lifeGainsThisTurn : List (PlayerId × Nat) := []
  /-- A card effect granted at least one resource point this turn. -/
  effectResourceGainedThisTurn : Bool := false
  /-- A hero-controlled card's modified power or defense increased this turn. -/
  combatStatGainedThisTurn : Bool := false
  /-- Heroes whose totals actually decreased during the current turn (CR 6.5.2). -/
  lifeLostThisTurn : List PlayerId := []
  /-- Saved turn attack history, including attacks that did not hit. -/
  attacksThisTurn : List PlayerId := []
  /-- Names of attacks this turn, latest first, including attacks on closed chains. -/
  attackNamesThisTurn : List String := []
  /-- Live names recorded for each paid weapon attack activation, including negated layers. -/
  paidWeaponAttackNamesThisTurn : List (PlayerId × String) := []
  /-- Exact attacks that have already won a wager in this turn. -/
  attacksWithWagerWinThisTurn : List ObjId := []
  /-- Controller and subtypes captured at each attack declaration in this turn. -/
  attackSubtypesThisTurn : List (PlayerId × List Subtype) := []
  /-- Supertypes that appeared on a particular player's attacks this turn. -/
  attackSupertypesThisTurn : List (PlayerId × Supertype) := []
  /-- The keyword and attacker pairs observed on attacks declared this turn. -/
  attackKeywordsThisTurn : List (PlayerId × KeywordInst) := []
  /-- The attacked hero for every actual hero-targeted attack during this turn. -/
  attackRecipientsThisTurn : List PlayerId := []
  /-- The first attack object that targeted each hero after a successful declaration this turn. -/
  firstAttacksTargetingThisTurn : List (PlayerId × ObjId) := []
  /-- Attacker and recipient of every attack targeting a hero this turn. -/
  heroAttacksThisTurn : List (PlayerId × PlayerId) := []
  /-- Controllers whose weapons have entered the combat chain this turn. -/
  weaponAttackersThisTurn : List PlayerId := []
  /-- Controllers whose attack action cards have entered the combat chain this turn. -/
  attackCardAttackersThisTurn : List PlayerId := []
  /-- Players who defended with an attack action card this turn. -/
  attackCardDefendersThisTurn : List PlayerId := []
  /-- Exact objects which defended on a combat chain this turn. -/
  defendedThisTurn : List ObjId := []
  /-- The controller and public color of each kind of card used to defend this turn. -/
  defendedCardColorsThisTurn : List (PlayerId × ColorStrip) := []
  /-- Attack objects whose Fragment effect resolved during this turn. -/
  attacksFragmentedThisTurn : List ObjId := []
  /-- Saved private cards to place in the starting graveyards once decks are shuffled. -/
  startingGraveyardCards : List (PlayerId × ObjId) := []
  /-- Saved unopened outside-game boosters (CR 1.9.1a). -/
  unopenedBoosters : List (PlayerId × List ObjId) := []
  /-- Saved once-per-turn triggered ability usages `(objId, abilityIdx)`. -/
  triggeredThisTurn : List (ObjId × Nat) := []
  /-- Saved Sharpen events from this turn. -/
  sharpenedThisTurn : List Sharpening := []
deriving DecidableEq, Repr

set_option maxRecDepth 4096 in
/-- Complete state of a Flesh and Blood game (M2-M5 core). -/
structure GameState where
  /-- Fixed ruleset, format, mode, and ban list (design.md §6.1). -/
  config : GameConfig
  /-- Fixed logical card database read by the engine (design.md §6.1). -/
  cards : CardDB
  /-- Object attribute table keyed by `ObjId.n` (extensional map for `DecidableEq`). -/
  objects : Std.ExtTreeMap Nat Object := ∅
  /-- Contents of every zone keyed by `Zone.key`. Missing entry means empty list. -/
  zones : Std.ExtTreeMap Nat (List ObjId) := ∅
  /-- Per-player turn-scoped asset pools (AP, Resource, Chi) keyed by `PlayerId.n` (CR 1.14.2). -/
  pools : Std.ExtTreeMap Nat AssetPool := ∅
  /-- Per-player hero life totals keyed by `PlayerId.n` (CR 2.5). -/
  heroLife : Std.ExtTreeMap Nat Int := ∅
  /-- Seats whose original hero has been replaced by a demi-hero. -/
  replacedHeroes : List PlayerId := []
  /-- Weapon-zone capacities fixed when the opening heroes were selected. -/
  startingWeaponZones : List (PlayerId × Nat) := []
  /-- Next `ObjId` counter (CR 3.0.9). -/
  nextId : Nat := 0
  /-- Next `Timestamp` counter (CR 6.3.3). -/
  nextTimestamp : Nat := 0
  /-- Turn counter (0 before first turn begins). -/
  turn : Nat := 0
  /-- Current turn-player, once the game has started (CR 4.0). -/
  active : Option PlayerId := none
  /-- Continuation stack; head is the active frame (design.md §6.2). -/
  pending : List Frame := []
  /-- Clockwise turn order starting from the first-turn player (CR 4.1.3). -/
  turnOrder : List PlayerId := []
  /-- Current phase of the game (CR 4.1-4.4). -/
  phase : Phase := .setup
  /-- Final game outcome once the game has ended, `none` while ongoing (CR 4.5). -/
  result : Option GameResult := none
  /-- Metadata for layers currently on the stack, keyed by `ObjId.n` (CR 5.1, 5.3). -/
  layerMeta : Std.ExtTreeMap Nat LayerInfo := ∅
  /-- Saved pre-play snapshot while playing a card, used for play rollback (CR 5.1.1). -/
  playRollback : Option BoardSnapshot := none
  /-- Active Combat Chain state when a combat chain is open, `none` when closed (CR 3.5, 7.0). -/
  combat : Option CombatChain := none
  /-- Per-game tournament clock and intentional-draw state (TRP 4). -/
  tournament : TournamentState := {}
  /-- Active continuous effects evaluated by the 8-stage `characteristics` engine (CR 6.2-6.3). -/
  activeEffects : List ContinuousEffect := []
  /-- Continuous effect bonuses persist until that effect stops applying to the object. -/
  continuousPowerGainBonuses : List (ObjId × List (ContinuousPowerGainKey × Int)) := []
  /-- Pending triggered abilities waiting to be stacked via `flushTriggers` (CR 6.6). -/
  pendingTriggers : List PendingTrigger := []
  /-- Active delayed triggers waiting for future phases/events (CR 6.6.3). -/
  delayedTriggers : List DelayedTrigger := []
  /-- Replacement-effect choices recorded via `chooseReplacement` (CR 6.5.1). -/
  chosenReplacements : List (Option Nat) := []
  /-- Players currently Marked by Mark effects (CR 8.5.48). -/
  markedPlayers : List PlayerId := []
  /-- Active replacement and damage-prevention effects evaluated on proposed events (CR 6.4-6.5). -/
  activeReplacements : List ReplacementEffect := []
  /-- Source instances whose first-damage prevention has applied during this turn. -/
  firstDamagePreventionsThisTurn : List ObjId := []
  /-- Hero damage events that were positive before prevention during this turn. -/
  heroesWithDamageProposedThisTurn : List PlayerId := []
  /-- Who charged their hero's soul this turn, with one entry per completed Charge (CR 8.5.29). -/
  chargedThisTurn : List PlayerId := []
  /-- The talents that each player revealed to complete Fusion costs this turn (CR 8.3.17). -/
  fusedTalentsThisTurn : List (PlayerId × Talent) := []
  /-- Players who have completed at least one Contract this turn (CR 8.5.39). -/
  completedContractsThisTurn : List PlayerId := []
  /-- Saved per-card banished entries for the current turn. -/
  cardsEnteredBanishedThisTurn : List PlayerId := []
  /-- Players who banished a publicly identified card of each supertype this turn. -/
  banishedCardSupertypesThisTurn : List (PlayerId × Supertype) := []
  /-- Players who banished a publicly identified Blood Debt card this turn. -/
  bloodDebtBanishersThisTurn : List PlayerId := []
  /-- Arena sources whose once-per-turn play permission has already been chosen. -/
  usedBanishedPlaySources : List ObjId := []
  /-- Players who have had a card put into their hero's Soul this turn. -/
  cardsEnteredSoulThisTurn : List PlayerId := []
  /-- Public colors of cards put into each hero's soul this turn. -/
  colorsEnteredSoulThisTurn : List (PlayerId × ColorStrip) := []
  /-- Public names of cards put into each hero's Soul during the current turn. -/
  soulEntryNamesThisTurn : List (PlayerId × String) := []
  /-- Colors of cards that actually entered each player's graveyard face up this turn. -/
  colorsEnteredGraveyardThisTurn : List (PlayerId × ColorStrip) := []
  /-- Players who already paid for a Watery Grave card from their graveyard this turn. -/
  playedWateryGraveFromGraveyardThisTurn : List PlayerId := []
  /-- Owners whose graveyard received an Ally card this turn. -/
  alliesEnteredGraveyardThisTurn : List PlayerId := []
  /-- Players who have paid to play a card from banishment on this turn. -/
  playedFromBanishmentThisTurn : List PlayerId := []
  /-- Players whose graveyard received an instant card this turn. -/
  instantsEnteredGraveyardThisTurn : List PlayerId := []
  /-- Whether a card has entered any graveyard this turn. -/
  cardEnteredGraveyardThisTurn : Bool := false
  /-- One entry per card successfully drawn in the current turn. -/
  drewCardThisTurn : List PlayerId := []
  /-- Controllers who paid a boost cost this turn, with one entry per cost (CR 8.3.9). -/
  boostsThisTurn : List PlayerId := []
  /-- One entry for each card with Boost successfully played, including declined Boost costs. -/
  boostCardsPlayedThisTurn : List PlayerId := []
  /-- Players that paid a Crank entry cost this turn. -/
  crankedThisTurn : List PlayerId := []
  /-- One entry per resolved Crank event in the current turn. -/
  crankEventsThisTurn : List PlayerId := []
  /-- Paid Boost costs on the open combat chain, including its announced attack. -/
  boostsOnChain : List PlayerId := []
  /-- Public faces and identities of the cards successfully banished for Boost this turn (CR 8.3.9). -/
  boostBanishedThisTurn : List (ObjId × CardFace) := []
  /-- Players who have banished a card with `≥ 6{p}` this turn (MON: Levia / Shadow Brute). -/
  banishedSixPowerThisTurn : List PlayerId := []
  /-- Players who successfully paid an Usurp cost this turn. -/
  usurpersThisTurn : List PlayerId := []
  /-- Players who discarded a card with at least six power this turn (CR 3.10). -/
  discardedSixPowerThisTurn : List PlayerId := []
  /-- Controllers of items the rules destroyed during this turn. -/
  itemsDestroyedThisTurn : List PlayerId := []
  /-- Public faces of arena cards destroyed this turn, with their last known controllers. -/
  destroyedCardsThisTurn : List (PlayerId × CardFace) := []
  /-- Destruction events attributed to the player who destroyed an arena card, with its prior face. -/
  destroyedCardsByPlayerThisTurn : List (PlayerId × CardFace) := []
  /-- Heroes who controlled an Illusionist attack action card destroyed by Phantasm this turn. -/
  illusionistAttackDestroyedByPhantasmThisTurn : List PlayerId := []
  /-- The last public name of each token that left the arena this turn. -/
  tokensLeftArenaThisTurn : List (ObjId × String) := []
  /-- One entry for each clash a hero has won during this turn. -/
  clashesWonThisTurn : List PlayerId := []
  /-- Heroes who would have failed to win a clash this turn, including a replaced result. -/
  failedClashThisTurn : List PlayerId := []
  /-- Heroes who created a Gold token from an effect they control this turn. -/
  ownEffectGoldThisTurn : List PlayerId := []
  /-- Heroes who intimidated another hero in this turn (CR 8.5.10a). -/
  intimidatedOpponentsThisTurn : List PlayerId := []
  /-- Players who activated an ability during the current turn, one entry per activation. -/
  abilityActivationsThisTurn : List PlayerId := []
  /-- Public faces as pitched, retained even if the pitched cards leave that zone. -/
  pitchedCardFacesThisTurn : List (PlayerId × CardFace) := []
  /-- Heroes who completed a Beat Chest additional cost during this turn. -/
  beatenChestThisTurn : List PlayerId := []
  /-- Names of Disease tokens already destroyed by any player during this turn. -/
  destroyedDiseaseNamesThisTurn : List String := []
  /-- Independent public cheers and boos recorded for each hero this turn (CR 8.5.57a). -/
  crowdResponsesThisTurn : List (PlayerId × CrowdResponse) := []
  /-- Final die results during this turn. -/
  dieResultsThisTurn : List (PlayerId × Nat) := []
  /-- Once-per-turn activated abilities already used this turn (CR 5.2). -/
  activatedThisTurn : List (ObjId × Nat) := []
  /-- Players who have paid for an ability activation this turn. -/
  paidAbilityActivationsThisTurn : List PlayerId := []
  /-- Players who completed the activation of a hero ability during this turn. -/
  heroAbilityActivatedThisTurn : List PlayerId := []
  /-- Extra bow activations already used, keyed by bow, grant, and original ability index. -/
  extraBowActivationsUsed : List (ObjId × Nat × Nat) := []
  /-- Weapon objects that have hit this turn, one entry per hit (CR 7.5.3). -/
  weaponHitsThisTurn : List ObjId := []
  /-- Weapon subtypes at the moment of successful hits this turn. -/
  weaponHitSubtypesThisTurn : List Subtype := []
  /-- Controller and subtypes of each actual weapon attack this turn (CR 7.2.3). -/
  weaponAttacksThisTurn : List (PlayerId × List Subtype) := []
  /-- Players who completed a Cannon activation during the current turn. -/
  cannonActivatedThisTurn : List PlayerId := []
  /-- Players who paid for a weapon activation during the current turn. -/
  weaponActivatedThisTurn : List PlayerId := []
  /-- Players who changed control of a Gold token by stealing it this turn. -/
  stoleGoldThisTurn : List PlayerId := []
  /-- Weapon sources counted at attack declaration, including earlier combat chains. -/
  weaponSourcesAttackedThisTurn : List ObjId := []
  /-- Weapon objects that gained Go Again during the current turn. -/
  weaponsGainedGoAgainThisTurn : List ObjId := []
  /-- Controller of each actual weapon attack that hit this turn (CR 7.5.3). -/
  weaponAttackHitsThisTurn : List PlayerId := []
  /-- Controllers of attack action cards that hit this turn (CR 6.6.5d, 7.5.3). -/
  attackActionHitsThisTurn : List PlayerId := []
  /-- Controller for each non-attack action card paid for during the turn. -/
  nonAttackActionsThisTurn : List PlayerId := []
  /-- Players who played an action or activated an action ability this turn. -/
  tookActionThisTurn : List PlayerId := []
  /-- Controller for each attack action card paid for during the turn. -/
  attackActionCardsPlayedThisTurn : List PlayerId := []
  /-- One entry per paid play of a card with Blood Debt during this turn. -/
  bloodDebtCardsPlayedThisTurn : List PlayerId := []
  /-- Each player's names of cards played this turn (CR 5.1.10). -/
  cardNamesPlayedThisTurn : List (PlayerId × String) := []
  /-- Players who have played or created at least one Aura this turn. -/
  auraActivityThisTurn : List PlayerId := []
  /-- Players under whose control an aura entered the arena with a holo counter this turn. -/
  holoAuraEnteredThisTurn : List PlayerId := []
  /-- One entry per Aura created by each player this turn. -/
  auraCreationsThisTurn : List PlayerId := []
  /-- Public card and token creations by actor and card identity this turn. -/
  objectsCreatedThisTurn : List (PlayerId × CardId) := []
  /-- Public card identities whose abilities the indicated player activated this turn. -/
  objectAbilitiesActivatedThisTurn : List (PlayerId × CardId) := []
  /-- Token identities controlled by each player at any point this turn. -/
  tokensControlledThisTurn : List (PlayerId × CardId) := []
  /-- The shared High Seas macro and its visible gold counters, when in use. -/
  treasureIsland : Option TreasureIsland := none
  /-- Public supertypes of cards when their announced play completed this turn. -/
  supertypesPlayedThisTurn : List (PlayerId × Supertype) := []
  /-- Paid non-attack action card layers by controller and effective supertype. -/
  nonAttackActionSupertypesThisTurn : List (PlayerId × Supertype × ObjId) := []
  /-- Paid card layers by controller and color for other-card conditions. -/
  cardColorsPlayedThisTurn : List (PlayerId × ColorStrip × ObjId) := []
  /-- Paid card plays, newest first, independent of the timing used to play them. -/
  cardPlaysThisTurn : List CardPlayRecord := []
  /-- Players whose Transcend effect succeeded this turn. -/
  transcendedThisTurn : List PlayerId := []
  /-- Arcane damage dealt during the current turn after all prevention (CR 6.4-6.5). -/
  arcaneDamageThisTurn : List ArcaneDamage := []
  /-- Positive non-arcane damage points credited to each source controller this turn. -/
  nonArcaneDamageThisTurn : List (PlayerId × Nat) := []
  /-- Players who dealt damage with an attack in the damage step this turn. -/
  combatDamageDealersThisTurn : List PlayerId := []
  /-- Controllers and hero recipients of resolved positive damage this turn (CR 8.5.3). -/
  heroDamageThisTurn : List (Option PlayerId × PlayerId) := []
  /-- Players who actually hit a hero by combat or a distinct hit effect this turn. -/
  heroesHitByPlayerThisTurn : List PlayerId := []
  /-- Public heroes and allies that dealt positive damage to the specified heroes this turn. -/
  livingSourcesDamagingHeroesThisTurn : List (ObjId × PlayerId) := []
  /-- Players who dealt or received physical damage during the turn. -/
  physicalDamageParticipantsThisTurn : List PlayerId := []
  /-- Each positive gain of life by player during this turn (CR 8.5.8). -/
  lifeGainsThisTurn : List (PlayerId × Nat) := []
  /-- A card effect granted at least one resource point this turn. -/
  effectResourceGainedThisTurn : Bool := false
  /-- A hero-controlled card's modified power or defense increased this turn. -/
  combatStatGainedThisTurn : Bool := false
  /-- Heroes whose totals actually decreased during the current turn (CR 6.5.2). -/
  lifeLostThisTurn : List PlayerId := []
  /-- Players who attacked this turn, with one entry per attack. -/
  attacksThisTurn : List PlayerId := []
  /-- Names of attacks this turn, latest first, including attacks on closed chains. -/
  attackNamesThisTurn : List String := []
  /-- Live names recorded for each paid weapon attack activation, including negated layers. -/
  paidWeaponAttackNamesThisTurn : List (PlayerId × String) := []
  /-- Exact attacks that have already won a wager in this turn. -/
  attacksWithWagerWinThisTurn : List ObjId := []
  /-- Controller and subtypes captured at each attack declaration in this turn. -/
  attackSubtypesThisTurn : List (PlayerId × List Subtype) := []
  /-- Supertypes that appeared on a particular player's attacks this turn. -/
  attackSupertypesThisTurn : List (PlayerId × Supertype) := []
  /-- The keyword and attacker pairs observed on attacks declared this turn. -/
  attackKeywordsThisTurn : List (PlayerId × KeywordInst) := []
  /-- The attacked hero for every actual hero-targeted attack during this turn. -/
  attackRecipientsThisTurn : List PlayerId := []
  /-- The first attack object that targeted each hero after a successful declaration this turn. -/
  firstAttacksTargetingThisTurn : List (PlayerId × ObjId) := []
  /-- Attacker and recipient of every attack targeting a hero this turn. -/
  heroAttacksThisTurn : List (PlayerId × PlayerId) := []
  /-- Controllers whose weapons have entered the combat chain this turn. -/
  weaponAttackersThisTurn : List PlayerId := []
  /-- Controllers whose attack action cards have entered the combat chain this turn. -/
  attackCardAttackersThisTurn : List PlayerId := []
  /-- Players who defended with an attack action card this turn. -/
  attackCardDefendersThisTurn : List PlayerId := []
  /-- Exact objects which defended on a combat chain this turn. -/
  defendedThisTurn : List ObjId := []
  /-- The controller and public color of each kind of card used to defend this turn. -/
  defendedCardColorsThisTurn : List (PlayerId × ColorStrip) := []
  /-- Attack objects whose Fragment effect resolved during this turn. -/
  attacksFragmentedThisTurn : List ObjId := []
  /-- Private cards to place in the starting graveyards once decks are shuffled. -/
  startingGraveyardCards : List (PlayerId × ObjId) := []
  /-- Unopened outside-game boosters, in supplied order, each with its tracked physical cards. -/
  unopenedBoosters : List (PlayerId × List ObjId) := []
  /-- Once-per-turn triggered abilities already triggered this turn (CR 6.6). -/
  triggeredThisTurn : List (ObjId × Nat) := []
  /-- Successful Sharpen effects during the current turn (CR 8.5.58a). -/
  sharpenedThisTurn : List Sharpening := []
deriving DecidableEq, Repr

/-- Whether player `p` is currently **Marked** (CR 9.3). -/
def isPlayerMarked (s : GameState) (p : PlayerId) : Bool :=
  s.markedPlayers.contains p

/-- Mark player `p` (idempotent) (CR 9.3). -/
def markPlayer (s : GameState) (p : PlayerId) : GameState :=
  if s.markedPlayers.contains p then s
  else { s with markedPlayers := p :: s.markedPlayers }

/-- Remove the Marked condition from player `p` (CR 9.3). -/
def clearMark (s : GameState) (p : PlayerId) : GameState :=
  { s with markedPlayers := s.markedPlayers.filter (· != p) }

/-- Total arcane damage one player has dealt to a particular hero this turn. -/
def GameState.arcaneDamageDealtTo (s : GameState) (controller target : PlayerId) : Nat :=
  s.arcaneDamageThisTurn.foldl (fun acc damage =>
    if damage.controller == controller && damage.target == target && damage.permanentTarget.isNone then
      acc + damage.amount else acc) 0

/-- Total arcane damage dealt by this source during the current turn. -/
def GameState.arcaneDamageFrom (s : GameState) (source : ObjId) : Nat :=
  s.arcaneDamageThisTurn.foldl (fun acc damage =>
    if damage.source == source then acc + damage.amount else acc) 0

/-- Whether the player has dealt positive arcane damage this turn. -/
def GameState.hasDealtArcaneDamage (s : GameState) (player : PlayerId) (opposingHeroOnly : Bool) : Bool :=
  s.arcaneDamageThisTurn.any fun damage =>
    damage.controller == player && damage.amount > 0 &&
      (!opposingHeroOnly || (damage.permanentTarget.isNone && damage.target != player))

/-- Total damage credited to this player, including damage to living permanents (CR 8.5.3). -/
def GameState.damageDealtThisTurn (s : GameState) (p : PlayerId) : Nat :=
  let arcane := s.arcaneDamageThisTurn.foldl (fun sum damage =>
    if damage.controller == p then sum + damage.amount else sum) 0
  s.nonArcaneDamageThisTurn.foldl (fun sum (controller, amount) =>
    if controller == p then sum + amount else sum) arcane

/-- True after this player creates a card, excluding token creation. -/
def GameState.createdCardThisTurn (s : GameState) (player : PlayerId) : Bool :=
  s.objectsCreatedThisTurn.any fun (creator, card) =>
    creator == player && (s.cards.find? card).any (fun definition => !definition.front.hasType .token)

/-- Check who was actually dealt damage, independently of other life loss. -/
def GameState.tookDamage (s : GameState) (hero : PlayerId) : Bool :=
  s.heroDamageThisTurn.any (·.2 == hero)

/-- Check whether the hero associated with this attack received damage from the attacker this turn. -/
def GameState.attackControllerDamagedDefendingHero (s : GameState) (attack : ObjId) : Bool :=
  s.combat.any fun chain => chain.links.any fun link =>
    link.attack == some attack && s.heroDamageThisTurn.contains (some link.attacker, link.defender)

/-- List of every valid zone in an `n`-player game (CR 3.0). -/
def allZones (n : Nat) : List Zone :=
  Zone.combatChain :: Zone.stack :: Zone.eventDeck ::
    (List.range n).flatMap (fun i => ZoneKind.all.map (Zone.player ⟨i⟩))

/-- Whether `z` is a valid zone in an `n`-player game. -/
def Zone.Valid (n : Nat) (z : Zone) : Prop :=
  z ∈ allZones n

instance Zone.decidableValid (n : Nat) (z : Zone) : Decidable (z.Valid n) := by
  unfold Zone.Valid
  infer_instance

/-- Every zone appears once in `allZones n`. -/
theorem allZones_nodup (n : Nat) : (allZones n).Nodup := by
  unfold allZones
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · show List.Pairwise (· ≠ ·) _
      refine List.Pairwise.map (Zone.player ⟨i⟩) ?_ ZoneKind.all_nodup
      intro a b hab h
      simp only [Zone.player.injEq, true_and] at h
      exact hab h
    · refine List.Pairwise.imp ?_ List.nodup_range
      intro a b hab x hxa y hxb
      simp only [List.mem_map] at hxa hxb
      obtain ⟨k, -, rfl⟩ := hxa
      obtain ⟨l, -, rfl⟩ := hxb
      intro h
      simp only [Zone.player.injEq, PlayerId.mk.injEq] at h
      exact hab h.1

/-- Every player zone of a seated player is valid. -/
theorem Zone.valid_player {n : Nat} {p : PlayerId} (h : p.n < n) (k : ZoneKind) :
    (Zone.player p k).Valid n := by
  unfold Zone.Valid allZones
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
  right; right; right
  exact ⟨p.n, h, k, ZoneKind.mem_all k, rfl⟩

/-- The shared Combat Chain zone is valid. -/
theorem Zone.valid_combatChain (n : Nat) : Zone.combatChain.Valid n := by
  simp [Zone.Valid, allZones]

/-- The shared Stack zone is valid. -/
theorem Zone.valid_stack (n : Nat) : Zone.stack.Valid n := by
  simp [Zone.Valid, allZones]

/-- The event deck is a shared zone independently of the current event contents. -/
theorem Zone.valid_eventDeck (n : Nat) : Zone.eventDeck.Valid n := by
  simp [Zone.Valid, allZones]

namespace GameState

/-- Number of seated players in the game. -/
def playerCount (s : GameState) : Nat :=
  s.config.mode.playerCount

/-- Contents of zone `z`. -/
def zone (s : GameState) (z : Zone) : List ObjId :=
  s.zones.getD z.key []

end GameState

/-- Zones holding installed arena objects, excluding cards underneath a hero (CR 3.0.14b). -/
def installedArenaZones (s : GameState) : List Zone :=
  (allZones s.playerCount).filter fun
    | .player _ kind => kind.isArena && kind != .soul
    | _ => false

/-- Zones where public arena sources can supply functional abilities (CR 1.7.4). -/
def activationArenaZones (s : GameState) : List Zone :=
  .combatChain :: installedArenaZones s

namespace GameState

/-- Replace the contents of zone `z`. -/
def setZone (s : GameState) (z : Zone) (l : List ObjId) : GameState :=
  { s with zones := s.zones.insert z.key l }

/-- Look up an object's attributes by `ObjId`. -/
def obj? (s : GameState) (id : ObjId) : Option Object :=
  s.objects[id.n]?

/-- Look up the registered definition, before selecting a split-card view. -/
def baseCardDefOf? (s : GameState) (id : ObjId) : Option CardDef := do
  let obj ← s.obj? id
  let card ← obj.kind.cardId?
  let original ← s.cards.find? card
  return match obj.copiedTokenFace with
  | some copied => { original with front := copied, back := none, splitRight := none }
  | none => original

/-- Select the declared face of a split card before applying class grants (CR 9.2.2, 9.2.3). -/
def declaredCardDefOf? (s : GameState) (id : ObjId) : Option CardDef := do
  let obj ← s.obj? id
  let card ← s.baseCardDefOf? id
  if card.splitRight.isNone then return card
  return { card with front := card.declaredSplitFace (obj.splitPlay.getD .both) }

/-- Look up the printed face before evaluating property-static abilities. -/
def printedObjectFace? (s : GameState) (id : ObjId) : Option CardFace := do
  let obj ← s.obj? id
  let card ← s.declaredCardDefOf? id
  let face ← match obj.faceState with | .front => some card.front | .back => card.back
  return match obj.demiHeroBaseLife with
  | some life => { face with types := insertUnique .hero face.types, life := some life }
  | none => face

/-- The latest direct copy of an object's face at Stage 1 (CR 6.3.2a). -/
def copiedObjectFace? (s : GameState) (id : ObjId) : Option CardFace :=
  let copies := s.activeEffects.filterMap fun effect =>
    match effect.target, effect.op with
    | .obj target, .copyFace face => if target == id then some (effect, face) else none
    | _, _ => none
  (copies.foldl (fun best next =>
    if best.all (fun (effect, _) => effect.earlierThan next.1) then some next else best) none).map Prod.snd

/-- A face after copying, before non-copying effects modify its properties or abilities. -/
def copiableObjectFace? (s : GameState) (id : ObjId) : Option CardFace :=
  (s.copiedObjectFace? id).orElse (fun _ => s.printedObjectFace? id)

/-- Armor slots exclude weapon zones (CR 8.3.30a). -/
def armorZoneKinds : List ZoneKind := [.head, .chest, .arms, .legs]

/-- Equipment subtype supplied by an armor slot. -/
def armorZoneSubtype : ZoneKind → Option Subtype
  | .head => some .head
  | .chest => some .chest
  | .arms => some .arms
  | .legs => some .legs
  | _ => none

/-- The armor zone a card is equipped to, including its zone while it defends. -/
def equippedArmorZone? (s : GameState) (id : ObjId) : Option (PlayerId × ZoneKind) :=
  let installed := (allPlayers s.playerCount).findSome? fun player =>
    (armorZoneKinds.find? fun kind => (s.zone (.player player kind)).contains id).map (player, ·)
  installed.orElse fun _ =>
    if !(s.zone .combatChain).contains id then none else
    (s.combat.toList.flatMap (·.links)).findSome? fun link =>
      link.defendingEquipmentOrigins.findSome? fun (source, origin) =>
        match origin with
        | .player player kind =>
          if source == id && link.defending.contains id && armorZoneKinds.contains kind then some (player, kind)
          else none
        | _ => none

/-- Modular equipment has the subtype of the armor zone it currently occupies (CR 8.3.30). -/
def withModularSubtype (s : GameState) (id : ObjId) (face : CardFace) : CardFace :=
  if !face.keywords.contains .modular then face else
  { face with subtypes :=
      face.subtypes.filter (fun subtype => (Subtype.toEquipSlot? subtype).isNone) ++
        ((s.equippedArmorZone? id).bind (armorZoneSubtype ∘ Prod.snd)).toList }

/-- Whether the hero's cards and tokens currently lack names. -/
def losesOwnedNames (s : GameState) (owner : PlayerId) : Bool :=
  s.activeEffects.any fun effect =>
    effect.target == .player owner && effect.op == .loseOwnedNames && !effect.waitsForNextTurn

/-- An active effect removes a particular printed property from cards owned by this hero. -/
def losesOwnedBaseProperty (s : GameState) (owner : PlayerId) (property : OwnedBaseProperty) : Bool :=
  s.activeEffects.any fun effect =>
    effect.target == .player owner && effect.op == .loseOwnedBaseProperty property && !effect.waitsForNextTurn

/-- Remove owned base properties before independently granted properties are added (CR 6.3.6). -/
def withOwnedBasePropertyLoss (s : GameState) (object : Object) (face : CardFace) : CardFace :=
  if s.activeEffects.isEmpty then face else
  let face := if object.kind.cardId?.isSome && s.losesOwnedNames object.owner then
    { face with name := "", splitNames := [] }
    else face
  if !object.kind.isCard then face else
  let loses := s.losesOwnedBaseProperty object.owner
  let face := if loses .printedAbilities then face.withoutPrintedAbilities else face
  { face with
    color := if face.color.isSome && loses .color then none else face.color
    supertypes := if loses .classAndTalent then face.supertypes.filter (· == .generic)
      else face.supertypes }

/-- Effects and classes granted to this card by live hero abilities, including outside the arena. -/
def ownedCardHeroClassGrants (s : GameState) (object : Object) : List (ContinuousEffect × List Supertype) :=
  if !object.kind.isCard || s.activeEffects.isEmpty then [] else
  s.activeEffects.filterMap fun effect =>
    if effect.op != .grantOwnedCardHeroClass then none else
    let hero := effect.source
    match s.obj? hero, s.copiableObjectFace? hero with
    | some source, some face =>
      if source.faceDown || !(s.zone (.player source.owner .hero)).contains hero then none else
      let live := evalCharacteristics s.activeEffects source (s.withOwnedBasePropertyLoss source face) hero
      if live.abilitiesLost || live.controller != object.owner || !live.types.contains .hero then none
      else some (effect, live.supertypes.filter fun
        | .class_ _ => true
        | _ => false)
    | _, _ => none

/-- Add the live hero's granted classes to a face before a rule filters it. -/
def withOwnedHeroClasses (s : GameState) (id : ObjId) (face : CardFace) : CardFace :=
  let classes := ((s.obj? id).toList.flatMap s.ownedCardHeroClassGrants).flatMap Prod.snd
  { face with supertypes := classes.foldl (fun kinds kind => insertUnique kind kinds) face.supertypes }

/-- The public face-up objects in a hero's banished zone. -/
def faceUpBanishedContents (s : GameState) (player : PlayerId) : List ObjId :=
  (s.zone (.player player .banished)).filter fun id => (s.obj? id).any (!·.faceDown)

/-- The public cards in an arsenal, independently of any face-down cards there. -/
def faceUpArsenalContents (s : GameState) (owner : PlayerId) : List ObjId :=
  (s.zone (.player owner .arsenal)).filter fun id => (s.obj? id).any (!·.faceDown)

/-- Face-up characteristics are visible in public zones and on public cards in mixed zones. -/
def hasPublicFace (s : GameState) (id : ObjId) : Bool :=
  (s.obj? id).any fun obj =>
    !obj.faceDown &&
      (((activationArenaZones s).flatMap s.zone).contains id || (s.zone .stack).contains id ||
       (allPlayers s.playerCount).any (fun player => (s.zone (.player player .soul)).contains id) ||
       (s.zone (.player obj.owner .pitch)).contains id ||
       (s.zone (.player obj.owner .graveyard)).contains id ||
       (s.zone (.player obj.owner .subcards)).contains id ||
       (s.faceUpArsenalContents obj.owner).contains id ||
       (s.faceUpBanishedContents obj.owner).contains id)

/-- Apply the intrinsic talents of a card currently showing its public face. -/
def withPublicFaceUpTalents (s : GameState) (id : ObjId) (face : CardFace) : CardFace :=
  { face with supertypes :=
      if !face.faceUpTalents.isEmpty && s.hasPublicFace id then face.withFaceUpTalents.supertypes
      else face.supertypes }

/-- Colors declared during the card play itself survive from the stack to the combat chain. -/
def withDeclaredPlayColors (s : GameState) (id : ObjId) (face : CardFace) : CardFace :=
  s.activeEffects.foldl (fun current effect =>
    match effect.target, effect.op with
    | .playTrackedCard card, .addPlayColor color =>
      if card == id && !current.hasColor color then
        { current with extraColors := insertUnique color current.extraColors }
      else current
    | _, _ => current) face

/-- Read an ability restriction from attacks that still occupy links against this owner. -/
def suppressesOwnedNonEquipmentAbilities (s : GameState) (owner : PlayerId) : Bool :=
  s.combat.any fun chain => chain.links.any fun link =>
    link.attackedHeroes.contains owner && link.attack.any fun id =>
      (s.zone .combatChain).contains id &&
        (s.obj? id).any fun obj => !obj.faceDown &&
          (s.copiableObjectFace? id).any fun face =>
            face.abilities.contains (.static_ none .self_ .suppressDefendingHeroOwnedAbilities) &&
              !(evalCharacteristics s.activeEffects obj face id).abilitiesLost

/-- Hide the functional text of a card while its owner is affected by the attack. -/
def withOwnedAbilitySuppression (s : GameState) (id : ObjId) (face : CardFace) : CardFace :=
  if !face.hasType .equipment && (s.obj? id).any (fun obj =>
      obj.kind.cardId?.isSome && s.suppressesOwnedNonEquipmentAbilities obj.owner) then
    { face with abilities := [], keywords := [], activationLimits := [], entryCounters := [],
                playEffect := none, playRequirement := none, instantTiming := none }
  else face

/-- The rules-visible definition of a card or token, including supertype grants and the declared split. -/
def cardDefOf? (s : GameState) (id : ObjId) : Option CardDef :=
  do
    let object ← s.obj? id
    let card ← s.declaredCardDefOf? id
    let visible := fun face => s.withDeclaredPlayColors id <| s.withOwnedAbilitySuppression id <| s.withOwnedHeroClasses id
      (s.withPublicFaceUpTalents id (s.withModularSubtype id (s.withOwnedBasePropertyLoss object face)))
    return { card with front := visible card.front, back := card.back.map visible }

/-- Current turn-scoped asset pool of player `p` (CR 1.14.2). -/
def poolOf (s : GameState) (p : PlayerId) : AssetPool :=
  s.pools.getD p.n AssetPool.empty

/-- Replace the asset pool of player `p`. -/
def setPool (s : GameState) (p : PlayerId) (pool : AssetPool) : GameState :=
  { s with pools := s.pools.insert p.n pool }

/-- Current hero life total of player `p` (CR 2.5). -/
def lifeOf (s : GameState) (p : PlayerId) : Int :=
  s.heroLife.getD p.n 0

/-- Count the living opponents still seated in the game. -/
def opposingHeroCount (s : GameState) (p : PlayerId) : Nat :=
  s.turnOrder.countP fun hero => hero != p && decide (0 < s.lifeOf hero)

/-- Hero objects in their usual zone or participating in combat without leaving the arena. -/
def heroZoneObjects (s : GameState) (player : PlayerId) : List ObjId :=
  let zone := Zone.player player .hero
  let remote := (s.combat.toList.flatMap (·.links)).flatMap fun link =>
    let attacking := if link.attackSourceOrigin == some zone then link.attackSource.toList else []
    let defending := link.defendingEquipmentOrigins.filterMap fun (id, origin) =>
      if origin == zone then some id else none
    attacking ++ defending
  s.zone zone ++ (remote.filter (s.zone .combatChain).contains).eraseDups

/-- Whether this face-up object can currently be selected as the player's hero. -/
def isHeroTarget (s : GameState) (player : PlayerId) (id : ObjId) : Bool :=
  s.turnOrder.contains player && decide (0 < s.lifeOf player) &&
    (s.heroZoneObjects player).contains id &&
    (s.obj? id).any (fun obj => !obj.faceDown) &&
    (s.copiableObjectFace? id).any (·.hasType .hero)

/-- Find the player's eligible hero object when declaring a hero target. -/
def heroTargetObject? (s : GameState) (player : PlayerId) : Option ObjId :=
  (s.heroZoneObjects player).find? (s.isHeroTarget player)

/-- Check names and control in the arena without using recursively derived numeric properties. -/
def controlsNamedArenaObject (s : GameState) (player : PlayerId) (names : List String) : Bool :=
  ((activationArenaZones s).flatMap s.zone).any fun id =>
    match s.obj? id, s.printedObjectFace? id with
    | some object, some face =>
      let live := evalCharacteristics s.activeEffects object face id
      !object.faceDown && live.controller == player &&
        (if live.name == face.name then face.names.any names.contains else names.contains live.name)
    | _, _ => false

/-- Whether an installed ability gives this controller the higher-life result on a tie. -/
def equalLifeCountsAsHigher (s : GameState) (controller : PlayerId) : Bool :=
  ((activationArenaZones s).flatMap s.zone).any fun id =>
    match s.obj? id, s.copiableObjectFace? id with
    | some object, some face =>
      if object.faceDown ||
          !face.abilities.contains (.static_ none .self_ .equalLifeCountsAsHigher) then false
      else
        let live := evalCharacteristics s.activeEffects object face id
        live.controller == controller && !live.abilitiesLost
    | _, _ => false

/-- Compare two heroes' life for conditional effects, with any live tie permissions. -/
def lifeLessThan (s : GameState) (lower higher : PlayerId) : Bool :=
  let first := s.lifeOf lower
  let second := s.lifeOf higher
  decide (first < second) ||
    (lower != higher && first == second && s.equalLifeCountsAsHigher higher)

/-- Check a life comparison; numeric equality remains a comparison of actual totals. -/
def matchesLifeOrdering (s : GameState) (first second : PlayerId) : Ordering → Bool
  | .lt => s.lifeLessThan first second
  | .eq => s.lifeOf first == s.lifeOf second
  | .gt => s.lifeLessThan second first

/-- Whether every other hero still in the game has more life than the player. -/
def lessLifeThanEachOpponent (s : GameState) (player : PlayerId) : Bool :=
  (allPlayers s.playerCount).all fun other =>
    other == player || s.lifeOf other ≤ 0 || s.lifeLessThan player other

/-- Read controlled arena card types and base properties without evaluating dependent definitions. -/
def controlledArenaFaces (s : GameState) (controller : PlayerId) (type : CardType) :
    List (CardFace × DerivedChars) :=
  (((activationArenaZones s).flatMap s.zone).eraseDups).filterMap fun id => do
    let object ← s.obj? id
    if object.faceDown then none else
    let face ← s.copiableObjectFace? id
    let live := evalCharacteristics s.activeEffects object face id
    if live.controller == controller && live.types.contains type then some (face, live) else none

/-- Count controlled equipment whose current name contains the specified whole words. -/
def controlledEquipmentWithName (s : GameState) (controller : PlayerId) (words : String) : Nat :=
  (s.controlledArenaFaces controller .equipment).countP fun (face, live) =>
    let named := if face.name == live.name then face else { face with name := live.name, splitNames := [] }
    named.containsNameWords words

/-- Face-up chain cards matching their live public characteristics before recursive values. -/
def matchingChainBaseFaces (s : GameState) (source : ObjId) (filter : CardFilter) :
    List (ObjId × Object × CardFace) :=
  (s.zone .combatChain).filterMap fun id => do
    let object ← s.obj? id
    if id == source || object.faceDown || !object.kind.isCard then none else
    let base ← s.copiableObjectFace? id
    let card := evalCharacteristics s.activeEffects object base id
    let current := { base with
      types := card.types
      subtypes := card.subtypes
      supertypes := card.supertypes
      name := card.name
      color := card.color
      keywords := card.keywords }
    if cardFaceMatches filter current then some (id, object, base) else none

/-- Evaluate an intrinsic property definition independent of the recursive maximum. -/
def ordinaryPropertyStaticValue (s : GameState) (controller : PlayerId) (source : ObjId) : PropertyValue → Int
  | .boostCountPlus base => Int.ofNat (base + s.boostsOnChain.count controller)
  | .distinctPitchCostsTimes factor =>
    let costs := (s.zone (.player controller .pitch)).filterMap fun id =>
      (s.printedObjectFace? id).bind (fun face => face.cost.map (·.resources))
    Int.ofNat (costs.eraseDups.length * factor)
  | .controlledPermanentNames name =>
    let permanents := (allPlayers s.playerCount).flatMap (fun player => s.zone (.player player .permanent))
    Int.ofNat (permanents.countP fun id =>
      match s.obj? id, s.printedObjectFace? id with
      | some object, some face =>
        let live := evalCharacteristics s.activeEffects object face id
        !object.faceDown && live.controller == controller && live.name == name
      | _, _ => false)
  | .controlledEquipmentWithName words =>
    Int.ofNat (s.controlledEquipmentWithName controller words)
  | .highestControlledWeaponBasePower =>
    ((s.controlledArenaFaces controller .weapon).filterMap (·.2.basePower)).max?.getD 0
  | .maximumMatchingChainBaseStat _ _ => 0
  | .ifBanishedSixPowerThisTurn present absent =>
    if s.banishedSixPowerThisTurn.contains controller then present else absent
  | .ifControlsNamedArenaObject names present absent =>
    if s.controlsNamedArenaObject controller names then present else absent
  | .opposingHigherLife =>
    Int.ofNat ((allPlayers s.playerCount).countP fun player =>
      player != controller && decide (0 < s.lifeOf player) && s.lifeLessThan controller player)
  | .ifLessLifeThanEachOpponent lowest otherwise =>
    if s.lessLifeThanEachOpponent controller then lowest else otherwise
  | .defendingActionsOnActiveLink =>
    let defenders := ((s.combat.bind CombatChain.activeLink?).map (·.defending)).getD []
    Int.ofNat (defenders.countP fun id =>
      (s.zone .combatChain).contains id &&
        match s.obj? id, s.printedObjectFace? id with
        | some object, some face =>
          !object.faceDown && (evalCharacteristics s.activeEffects object face id).types.contains .action
        | _, _ => false)
  | .playPitchTiers filter tiers =>
    let paying := (s.layerMeta.get? source.n).map (·.pitchedForPlay)
    let onChain := (s.combat.bind fun chain => chain.links.find? (·.attack == some source)).map (·.pitchedForPlay)
    let count := ((paying.or onChain).getD []).countP (cardFaceMatches filter)
    if count == 0 then 0 else tiers[(min count tiers.length) - 1]?.getD 0

/-- Evaluate an intrinsic property definition using public board state (CR 5.4.5). -/
def propertyStaticValue (s : GameState) (controller : PlayerId) (source : ObjId) : PropertyValue → Int
  | .maximumMatchingChainBaseStat filter property =>
    ((s.matchingChainBaseFaces source filter).filterMap fun (id, object, face) =>
      let printed := if property == .power then face.power else face.defense
      let intrinsic := face.abilities.findSome? fun ability => match ability, property with
        | .static_ none .self_ (.definePower (.maximumMatchingChainBaseStat _ _)), _
        | .static_ none .self_ (.defineDefense (.maximumMatchingChainBaseStat _ _)), _ => none
        | .static_ none .self_ (.definePower expression), .power
        | .static_ none .self_ (.defineDefense expression), .defense => some expression
        | _, _ => none
      let base := (intrinsic.map (s.ordinaryPropertyStaticValue object.controller id)).or printed
      let set := if property == .power then { face with power := base } else { face with defense := base }
      let live := evalCharacteristics s.activeEffects object set id
      if property == .power then live.basePower else live.baseDefense).max?.getD 0
  | value => s.ordinaryPropertyStaticValue controller source value

/-- Whether the active action phase currently restricts this player's actions (CR 4.3). -/
def hasActionPhaseEffect (s : GameState) (p : PlayerId) (op : EffectOp) : Bool :=
  s.phase == .actionPhase && s.active == some p &&
    s.activeEffects.any (fun e => e.duration == .thisActionPhase && e.target == .player p && e.op == op)

/-- Determine whether a current hero supplies this particular unconditional static modifier. -/
def heroHasStaticModifier (s : GameState) (player : PlayerId) (modifier : ContinuousMod) : Bool :=
  !s.losesOwnedBaseProperty player .printedAbilities &&
    !s.hasActionPhaseEffect player .loseAllAbilities &&
    (s.heroZoneObjects player).any fun id =>
      match s.obj? id, s.copiableObjectFace? id with
      | some object, some face =>
        !object.faceDown && !(evalCharacteristics s.activeEffects object face id).abilitiesLost &&
          face.abilities.contains (.static_ none .self_ modifier)
      | _, _ => false

/-- Apply changes to printed properties before evaluating other continuous effects (CR 5.4.5). -/
def propertyStaticFace (s : GameState) (object : Object) (face : CardFace) (id : ObjId) : CardFace :=
  let face := if object.kind.isCard && s.losesOwnedBaseProperty object.owner .printedAbilities then
      face.withoutPrintedAbilities
    else if face.hasType .hero && (s.zone (.player object.owner .hero)).contains id &&
      s.hasActionPhaseEffect object.owner .loseAllAbilities then { face with abilities := [], keywords := [] }
    else s.withOwnedAbilitySuppression id face
  let face := if object.kind.isCard && face.keywords.contains .bloodDebt &&
      s.heroHasStaticModifier object.owner .ownedCardsLoseBloodDebt then
      { face with keywords := face.keywords.erase .bloodDebt }
    else face
  let (power, defense) := face.abilities.foldl (fun (power, defense) ability =>
    match ability with
    | .static_ none .self_ (.definePower value) => (some value, defense)
    | .static_ none .self_ (.defineDefense value) => (power, some value)
    | _ => (power, defense)) (none, none)
  if power.isNone && defense.isNone then face else
    let controller := (evalCharacteristics s.activeEffects object face id).controller
    { face with
      power := (power.map (s.propertyStaticValue controller id)).or face.power
      defense := (defense.map (s.propertyStaticValue controller id)).or face.defense }

/-- Read the base abilities gained by this exact stack or combat-chain object. -/
def gainedChainAbilities (s : GameState) (id : ObjId) (face : CardFace) : CardFace :=
  let gains := ((s.layerMeta.get? id.n).map (·.replicatedChainFaces)).getD []
  if gains.isEmpty then face
  else
    { face with
      abilities := face.abilities ++ gains.flatMap (·.abilities)
      keywords := face.keywords ++ gains.flatMap (·.keywords) }

/-- Look up the current rules-visible face, including intrinsic power and defense. -/
def objectFace? (s : GameState) (id : ObjId) : Option CardFace := do
  let object ← s.obj? id
  let face ← s.copiableObjectFace? id
  let face := s.gainedChainAbilities id (s.propertyStaticFace object ((object.animatedAllyFace? s.turn).getD face) id)
  return s.withDeclaredPlayColors id <| s.withOwnedHeroClasses id
    (s.withPublicFaceUpTalents id (s.withModularSubtype id (s.withOwnedBasePropertyLoss object face)))

/-- Whether one of this hero's living opponents has a card in their soul. -/
def opposingSoulNonempty (s : GameState) (p : PlayerId) : Bool :=
  s.turnOrder.any fun other =>
    other != p && 0 < s.lifeOf other && !(s.zone (.player other .soul)).isEmpty

/-- Whether the player pitched a matching public face during this turn. -/
def pitchedMatchingThisTurn (s : GameState) (player : PlayerId) (filter : CardFilter) : Bool :=
  s.pitchedCardFacesThisTurn.any fun (pitcher, face) => pitcher == player && cardFaceMatches filter face

/-- Count pitches of a matching public face, including cards that later left pitch. -/
def pitchedMatchingCountThisTurn (s : GameState) (player : PlayerId) (filter : CardFilter) : Nat :=
  s.pitchedCardFacesThisTurn.countP fun (pitcher, face) => pitcher == player && cardFaceMatches filter face

/-- Whether an opponent has strictly more life than this player. -/
def lessLifeThanOpponent (s : GameState) (p : PlayerId) : Bool :=
  (allPlayers s.playerCount).any fun opponent => opponent != p && s.lifeLessThan p opponent

/-- Replace the hero life total of player `p`. -/
def setLife (s : GameState) (p : PlayerId) (life : Int) : GameState :=
  { s with heroLife := s.heroLife.insert p.n life }

/-- Deduct resolved damage or direct life loss and record a positive change. -/
def loseLife (s : GameState) (p : PlayerId) (amount : Nat) : GameState :=
  { s.setLife p (s.lifeOf p - Int.ofNat amount) with
    lifeLostThisTurn := if amount == 0 then s.lifeLostThisTurn else insertUnique p s.lifeLostThisTurn }

/-- Living heroes whose life actually decreased this turn, in turn order. -/
def heroesWithLifeLossThisTurn (s : GameState) : List PlayerId :=
  s.turnOrder.filter fun player => s.lifeOf player > 0 && s.lifeLostThisTurn.contains player

/-- Concatenation of all object identifiers across all valid zones. -/
def zoneIds (s : GameState) : List ObjId :=
  (allZones s.playerCount).flatMap s.zone

/-- All physical card identifiers across all zones. Tokens, layers, and attack-proxies have none
(I1: design.md §5.1). -/
def physIds (s : GameState) : List PhysId :=
  s.zoneIds.filterMap (fun id => (s.obj? id).bind (·.kind.phys?))

/-- Reading a zone just written yields the written list. -/
theorem zone_setZone_self (s : GameState) (z : Zone) (l : List ObjId) :
    (s.setZone z l).zone z = l := by
  simp [zone, setZone]

/-- Writing a zone does not change any other zone. -/
theorem zone_setZone_ne (s : GameState) {z z' : Zone} (h : z' ≠ z) (l : List ObjId) :
    (s.setZone z l).zone z' = s.zone z' := by
  have hk : z'.key ≠ z.key := fun e => h (Zone.key_inj e)
  have hk' : z.key ≠ z'.key := fun e => hk e.symm
  simp [zone, setZone, Std.ExtTreeMap.getD_insert, hk']

/-- Reading a pool just written yields the written pool. -/
theorem poolOf_setPool_self (s : GameState) (p : PlayerId) (pool : AssetPool) :
    (s.setPool p pool).poolOf p = pool := by
  simp [poolOf, setPool]

/-- Writing player `p`'s pool does not change another player `q`'s pool. -/
theorem poolOf_setPool_ne (s : GameState) {p q : PlayerId} (h : q ≠ p) (pool : AssetPool) :
    (s.setPool p pool).poolOf q = s.poolOf q := by
  have hn : p.n ≠ q.n := fun e => h (by cases p; cases q; simp_all)
  simp [poolOf, setPool, Std.ExtTreeMap.getD_insert, hn]

/-- Structural well-formedness `WF` holding in every intermediate state (design.md §5.3):
1. Each `ObjId` appears in at most one zone (I2 position uniqueness).
2. Every `ObjId` on a zone has an entry in `objects`.
3. Every entry in `objects` appears on some zone.
4. Every `ObjId` on a zone is strictly below `nextId`.
5. Every key in `zones` corresponds to a valid zone in `allZones s.playerCount`. -/
structure WF (s : GameState) : Prop where
  /-- Each `ObjId` sits in exactly one place (`zoneIds` has no duplicates). -/
  nodup : s.zoneIds.Nodup
  /-- Every `ObjId` on a zone exists in `objects`. -/
  table_of_zone : ∀ id ∈ s.zoneIds, id.n ∈ s.objects
  /-- Every key in `objects` appears on some zone. -/
  zone_of_table : ∀ k, k ∈ s.objects → ∃ id ∈ s.zoneIds, id.n = k
  /-- Every `ObjId` on a zone is below `nextId`. -/
  lt_nextId : ∀ id ∈ s.zoneIds, id.n < s.nextId
  /-- Only valid zones of the game are stored in `zones`. -/
  zones_valid : ∀ k, k ∈ s.zones → ∃ z ∈ allZones s.playerCount, z.key = k

/-- `WF` depends only on `config`, the domain of `objects`, `zones`, and `nextId`. -/
theorem WF.congr_mem {s s2 : GameState} (hwf : s.WF) (hc : s2.config = s.config)
    (ho : ∀ k, k ∈ s2.objects ↔ k ∈ s.objects) (hz : s2.zones = s.zones)
    (hn : s2.nextId = s.nextId) : s2.WF := by
  have hcount : s2.playerCount = s.playerCount := by simp [playerCount, hc]
  have hzone : ∀ z, s2.zone z = s.zone z := fun z => by simp [zone, hz]
  have hids : s2.zoneIds = s.zoneIds := by
    unfold zoneIds
    rw [hcount]
    have : s2.zone = s.zone := funext hzone
    rw [this]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hids]; exact hwf.nodup
  · intro x hx; rw [hids] at hx; exact (ho _).mpr (hwf.table_of_zone x hx)
  · intro k hk; rw [hids]; exact hwf.zone_of_table k ((ho k).mp hk)
  · intro x hx; rw [hids] at hx; rw [hn]; exact hwf.lt_nextId x hx
  · intro k hk; rw [hz] at hk; rw [hcount]; exact hwf.zones_valid k hk

/-- `WF` preserved when `config`, `objects`, `zones`, and `nextId` are unchanged. -/
theorem WF.congr {s s2 : GameState} (hwf : s.WF) (hc : s2.config = s.config)
    (ho : s2.objects = s.objects) (hz : s2.zones = s.zones) (hn : s2.nextId = s.nextId) :
    s2.WF :=
  WF.congr_mem hwf hc (fun k => by rw [ho]) hz hn

/-- Non-Arena ownership invariant `OwnerOk`: every object in a player's Non-Arena zone is owned
by that player (CR 3.0). -/
structure OwnerOk (s : GameState) : Prop where
  /-- Every object in a Non-Arena zone of player `p` has `owner = p`. -/
  owner : ∀ (p : PlayerId) (k : ZoneKind), k.isArena = false →
    ∀ id ∈ s.zone (.player p k), ∀ o, s.obj? id = some o → o.owner = p

/-- `OwnerOk` depends only on `objects` and `zones`. -/
theorem OwnerOk.congr {s s2 : GameState} (h : s.OwnerOk) (ho : s2.objects = s.objects)
    (hz : s2.zones = s.zones) : s2.OwnerOk := by
  refine ⟨fun p k hk id hid o hobj => ?_⟩
  have hzone : s2.zone (.player p k) = s.zone (.player p k) := by simp [zone, hz]
  have hobj' : s2.obj? id = s.obj? id := by simp [obj?, ho]
  rw [hzone] at hid
  rw [hobj'] at hobj
  exact h.owner p k hk id hid o hobj

/-- An empty game state with no objects satisfies `WF`. -/
theorem empty_wf (cfg : GameConfig) (db : CardDB) :
    ({ config := cfg, cards := db } : GameState).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold zoneIds zone
    have : ∀ z ∈ allZones cfg.mode.playerCount,
        (∅ : Std.ExtTreeMap Nat (List ObjId)).getD z.key [] = [] := by
      intro z _; rfl
    have hnil : (allZones cfg.mode.playerCount).flatMap
        (fun z => (∅ : Std.ExtTreeMap Nat (List ObjId)).getD z.key []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      exact this
    change ((allZones cfg.mode.playerCount).flatMap
        (fun z => (∅ : Std.ExtTreeMap Nat (List ObjId)).getD z.key [])).Nodup
    rw [hnil]
    exact List.nodup_nil
  · intro id hid
    exfalso
    unfold zoneIds zone at hid
    rw [List.mem_flatMap] at hid
    obtain ⟨z, _, hz⟩ := hid
    change id ∈ (∅ : Std.ExtTreeMap Nat (List ObjId)).getD z.key [] at hz
    simp at hz
  · intro k hk
    simp at hk
  · intro id hid
    exfalso
    unfold zoneIds zone at hid
    rw [List.mem_flatMap] at hid
    obtain ⟨z, _, hz⟩ := hid
    change id ∈ (∅ : Std.ExtTreeMap Nat (List ObjId)).getD z.key [] at hz
    simp at hz
  · intro k hk
    simp at hk

/-- An empty game state satisfies `OwnerOk`. -/
theorem empty_ownerOk (cfg : GameConfig) (db : CardDB) :
    ({ config := cfg, cards := db } : GameState).OwnerOk := by
  refine ⟨fun p k _ id hid _ _ => ?_⟩
  unfold zone at hid
  change id ∈ (∅ : Std.ExtTreeMap Nat (List ObjId)).getD (Zone.player p k).key [] at hid
  simp at hid

/-- Capture the current board state for potential card-play rollback (CR 5.1.1). -/
def snapshot (s : GameState) : BoardSnapshot :=
  { objects := s.objects
    zones := s.zones
    pools := s.pools
    heroLife := s.heroLife
    replacedHeroes := s.replacedHeroes
    nextId := s.nextId
    nextTimestamp := s.nextTimestamp
    pending := s.pending
    layerMeta := s.layerMeta
    combat := s.combat
    activeEffects := s.activeEffects
    continuousPowerGainBonuses := s.continuousPowerGainBonuses
    pendingTriggers := s.pendingTriggers
    delayedTriggers := s.delayedTriggers
    chosenReplacements := s.chosenReplacements
    markedPlayers := s.markedPlayers
    activeReplacements := s.activeReplacements
    firstDamagePreventionsThisTurn := s.firstDamagePreventionsThisTurn
    heroesWithDamageProposedThisTurn := s.heroesWithDamageProposedThisTurn
    chargedThisTurn := s.chargedThisTurn
    fusedTalentsThisTurn := s.fusedTalentsThisTurn
    completedContractsThisTurn := s.completedContractsThisTurn
    cardsEnteredBanishedThisTurn := s.cardsEnteredBanishedThisTurn
    banishedCardSupertypesThisTurn := s.banishedCardSupertypesThisTurn
    bloodDebtBanishersThisTurn := s.bloodDebtBanishersThisTurn
    usedBanishedPlaySources := s.usedBanishedPlaySources
    cardsEnteredSoulThisTurn := s.cardsEnteredSoulThisTurn
    colorsEnteredSoulThisTurn := s.colorsEnteredSoulThisTurn
    soulEntryNamesThisTurn := s.soulEntryNamesThisTurn
    colorsEnteredGraveyardThisTurn := s.colorsEnteredGraveyardThisTurn
    playedWateryGraveFromGraveyardThisTurn := s.playedWateryGraveFromGraveyardThisTurn
    alliesEnteredGraveyardThisTurn := s.alliesEnteredGraveyardThisTurn
    playedFromBanishmentThisTurn := s.playedFromBanishmentThisTurn
    instantsEnteredGraveyardThisTurn := s.instantsEnteredGraveyardThisTurn
    cardEnteredGraveyardThisTurn := s.cardEnteredGraveyardThisTurn
    drewCardThisTurn := s.drewCardThisTurn
    boostsThisTurn := s.boostsThisTurn
    boostCardsPlayedThisTurn := s.boostCardsPlayedThisTurn
    crankedThisTurn := s.crankedThisTurn
    crankEventsThisTurn := s.crankEventsThisTurn
    boostsOnChain := s.boostsOnChain
    boostBanishedThisTurn := s.boostBanishedThisTurn
    banishedSixPowerThisTurn := s.banishedSixPowerThisTurn
    usurpersThisTurn := s.usurpersThisTurn
    discardedSixPowerThisTurn := s.discardedSixPowerThisTurn
    itemsDestroyedThisTurn := s.itemsDestroyedThisTurn
    destroyedCardsThisTurn := s.destroyedCardsThisTurn
    destroyedCardsByPlayerThisTurn := s.destroyedCardsByPlayerThisTurn
    illusionistAttackDestroyedByPhantasmThisTurn := s.illusionistAttackDestroyedByPhantasmThisTurn
    tokensLeftArenaThisTurn := s.tokensLeftArenaThisTurn
    clashesWonThisTurn := s.clashesWonThisTurn
    failedClashThisTurn := s.failedClashThisTurn
    ownEffectGoldThisTurn := s.ownEffectGoldThisTurn
    intimidatedOpponentsThisTurn := s.intimidatedOpponentsThisTurn
    abilityActivationsThisTurn := s.abilityActivationsThisTurn
    pitchedCardFacesThisTurn := s.pitchedCardFacesThisTurn
    beatenChestThisTurn := s.beatenChestThisTurn
    destroyedDiseaseNamesThisTurn := s.destroyedDiseaseNamesThisTurn
    crowdResponsesThisTurn := s.crowdResponsesThisTurn
    dieResultsThisTurn := s.dieResultsThisTurn
    activatedThisTurn := s.activatedThisTurn
    paidAbilityActivationsThisTurn := s.paidAbilityActivationsThisTurn
    heroAbilityActivatedThisTurn := s.heroAbilityActivatedThisTurn
    extraBowActivationsUsed := s.extraBowActivationsUsed
    weaponHitsThisTurn := s.weaponHitsThisTurn
    weaponHitSubtypesThisTurn := s.weaponHitSubtypesThisTurn
    weaponAttacksThisTurn := s.weaponAttacksThisTurn
    cannonActivatedThisTurn := s.cannonActivatedThisTurn
    weaponActivatedThisTurn := s.weaponActivatedThisTurn
    stoleGoldThisTurn := s.stoleGoldThisTurn
    weaponSourcesAttackedThisTurn := s.weaponSourcesAttackedThisTurn
    weaponsGainedGoAgainThisTurn := s.weaponsGainedGoAgainThisTurn
    weaponAttackHitsThisTurn := s.weaponAttackHitsThisTurn
    attackActionHitsThisTurn := s.attackActionHitsThisTurn
    nonAttackActionsThisTurn := s.nonAttackActionsThisTurn
    tookActionThisTurn := s.tookActionThisTurn
    attackActionCardsPlayedThisTurn := s.attackActionCardsPlayedThisTurn
    bloodDebtCardsPlayedThisTurn := s.bloodDebtCardsPlayedThisTurn
    cardNamesPlayedThisTurn := s.cardNamesPlayedThisTurn
    auraActivityThisTurn := s.auraActivityThisTurn
    holoAuraEnteredThisTurn := s.holoAuraEnteredThisTurn
    auraCreationsThisTurn := s.auraCreationsThisTurn
    objectsCreatedThisTurn := s.objectsCreatedThisTurn
    objectAbilitiesActivatedThisTurn := s.objectAbilitiesActivatedThisTurn
    tokensControlledThisTurn := s.tokensControlledThisTurn
    treasureIsland := s.treasureIsland
    supertypesPlayedThisTurn := s.supertypesPlayedThisTurn
    nonAttackActionSupertypesThisTurn := s.nonAttackActionSupertypesThisTurn
    cardColorsPlayedThisTurn := s.cardColorsPlayedThisTurn
    cardPlaysThisTurn := s.cardPlaysThisTurn
    transcendedThisTurn := s.transcendedThisTurn
    arcaneDamageThisTurn := s.arcaneDamageThisTurn
    nonArcaneDamageThisTurn := s.nonArcaneDamageThisTurn
    combatDamageDealersThisTurn := s.combatDamageDealersThisTurn
    heroDamageThisTurn := s.heroDamageThisTurn
    heroesHitByPlayerThisTurn := s.heroesHitByPlayerThisTurn
    livingSourcesDamagingHeroesThisTurn := s.livingSourcesDamagingHeroesThisTurn
    physicalDamageParticipantsThisTurn := s.physicalDamageParticipantsThisTurn
    lifeGainsThisTurn := s.lifeGainsThisTurn
    effectResourceGainedThisTurn := s.effectResourceGainedThisTurn
    combatStatGainedThisTurn := s.combatStatGainedThisTurn
    lifeLostThisTurn := s.lifeLostThisTurn
    attacksThisTurn := s.attacksThisTurn
    attackNamesThisTurn := s.attackNamesThisTurn
    paidWeaponAttackNamesThisTurn := s.paidWeaponAttackNamesThisTurn
    attacksWithWagerWinThisTurn := s.attacksWithWagerWinThisTurn
    attackSubtypesThisTurn := s.attackSubtypesThisTurn
    attackSupertypesThisTurn := s.attackSupertypesThisTurn
    attackKeywordsThisTurn := s.attackKeywordsThisTurn
    attackRecipientsThisTurn := s.attackRecipientsThisTurn
    firstAttacksTargetingThisTurn := s.firstAttacksTargetingThisTurn
    heroAttacksThisTurn := s.heroAttacksThisTurn
    weaponAttackersThisTurn := s.weaponAttackersThisTurn
    attackCardAttackersThisTurn := s.attackCardAttackersThisTurn
    attackCardDefendersThisTurn := s.attackCardDefendersThisTurn
    defendedThisTurn := s.defendedThisTurn
    defendedCardColorsThisTurn := s.defendedCardColorsThisTurn
    attacksFragmentedThisTurn := s.attacksFragmentedThisTurn
    startingGraveyardCards := s.startingGraveyardCards
    unopenedBoosters := s.unopenedBoosters
    sharpenedThisTurn := s.sharpenedThisTurn
    triggeredThisTurn := s.triggeredThisTurn }

/-- Restore a saved `BoardSnapshot` and clear `playRollback` (CR 5.1.1). -/
def restore (s : GameState) (snap : BoardSnapshot) : GameState :=
  { s with
    objects := snap.objects
    zones := snap.zones
    pools := snap.pools
    heroLife := snap.heroLife
    replacedHeroes := snap.replacedHeroes
    nextId := snap.nextId
    nextTimestamp := snap.nextTimestamp
    pending := snap.pending
    layerMeta := snap.layerMeta
    combat := snap.combat
    activeEffects := snap.activeEffects
    continuousPowerGainBonuses := snap.continuousPowerGainBonuses
    pendingTriggers := snap.pendingTriggers
    delayedTriggers := snap.delayedTriggers
    chosenReplacements := snap.chosenReplacements
    markedPlayers := snap.markedPlayers
    activeReplacements := snap.activeReplacements
    firstDamagePreventionsThisTurn := snap.firstDamagePreventionsThisTurn
    heroesWithDamageProposedThisTurn := snap.heroesWithDamageProposedThisTurn
    chargedThisTurn := snap.chargedThisTurn
    fusedTalentsThisTurn := snap.fusedTalentsThisTurn
    completedContractsThisTurn := snap.completedContractsThisTurn
    cardsEnteredBanishedThisTurn := snap.cardsEnteredBanishedThisTurn
    banishedCardSupertypesThisTurn := snap.banishedCardSupertypesThisTurn
    bloodDebtBanishersThisTurn := snap.bloodDebtBanishersThisTurn
    usedBanishedPlaySources := snap.usedBanishedPlaySources
    cardsEnteredSoulThisTurn := snap.cardsEnteredSoulThisTurn
    colorsEnteredSoulThisTurn := snap.colorsEnteredSoulThisTurn
    soulEntryNamesThisTurn := snap.soulEntryNamesThisTurn
    colorsEnteredGraveyardThisTurn := snap.colorsEnteredGraveyardThisTurn
    playedWateryGraveFromGraveyardThisTurn := snap.playedWateryGraveFromGraveyardThisTurn
    alliesEnteredGraveyardThisTurn := snap.alliesEnteredGraveyardThisTurn
    playedFromBanishmentThisTurn := snap.playedFromBanishmentThisTurn
    instantsEnteredGraveyardThisTurn := snap.instantsEnteredGraveyardThisTurn
    cardEnteredGraveyardThisTurn := snap.cardEnteredGraveyardThisTurn
    drewCardThisTurn := snap.drewCardThisTurn
    boostsThisTurn := snap.boostsThisTurn
    boostCardsPlayedThisTurn := snap.boostCardsPlayedThisTurn
    crankedThisTurn := snap.crankedThisTurn
    crankEventsThisTurn := snap.crankEventsThisTurn
    boostsOnChain := snap.boostsOnChain
    boostBanishedThisTurn := snap.boostBanishedThisTurn
    banishedSixPowerThisTurn := snap.banishedSixPowerThisTurn
    usurpersThisTurn := snap.usurpersThisTurn
    discardedSixPowerThisTurn := snap.discardedSixPowerThisTurn
    itemsDestroyedThisTurn := snap.itemsDestroyedThisTurn
    destroyedCardsThisTurn := snap.destroyedCardsThisTurn
    destroyedCardsByPlayerThisTurn := snap.destroyedCardsByPlayerThisTurn
    illusionistAttackDestroyedByPhantasmThisTurn := snap.illusionistAttackDestroyedByPhantasmThisTurn
    tokensLeftArenaThisTurn := snap.tokensLeftArenaThisTurn
    clashesWonThisTurn := snap.clashesWonThisTurn
    failedClashThisTurn := snap.failedClashThisTurn
    ownEffectGoldThisTurn := snap.ownEffectGoldThisTurn
    intimidatedOpponentsThisTurn := snap.intimidatedOpponentsThisTurn
    abilityActivationsThisTurn := snap.abilityActivationsThisTurn
    pitchedCardFacesThisTurn := snap.pitchedCardFacesThisTurn
    beatenChestThisTurn := snap.beatenChestThisTurn
    destroyedDiseaseNamesThisTurn := snap.destroyedDiseaseNamesThisTurn
    crowdResponsesThisTurn := snap.crowdResponsesThisTurn
    dieResultsThisTurn := snap.dieResultsThisTurn
    activatedThisTurn := snap.activatedThisTurn
    paidAbilityActivationsThisTurn := snap.paidAbilityActivationsThisTurn
    heroAbilityActivatedThisTurn := snap.heroAbilityActivatedThisTurn
    extraBowActivationsUsed := snap.extraBowActivationsUsed
    weaponHitsThisTurn := snap.weaponHitsThisTurn
    weaponHitSubtypesThisTurn := snap.weaponHitSubtypesThisTurn
    weaponAttacksThisTurn := snap.weaponAttacksThisTurn
    cannonActivatedThisTurn := snap.cannonActivatedThisTurn
    weaponActivatedThisTurn := snap.weaponActivatedThisTurn
    stoleGoldThisTurn := snap.stoleGoldThisTurn
    weaponSourcesAttackedThisTurn := snap.weaponSourcesAttackedThisTurn
    weaponsGainedGoAgainThisTurn := snap.weaponsGainedGoAgainThisTurn
    weaponAttackHitsThisTurn := snap.weaponAttackHitsThisTurn
    attackActionHitsThisTurn := snap.attackActionHitsThisTurn
    nonAttackActionsThisTurn := snap.nonAttackActionsThisTurn
    tookActionThisTurn := snap.tookActionThisTurn
    attackActionCardsPlayedThisTurn := snap.attackActionCardsPlayedThisTurn
    bloodDebtCardsPlayedThisTurn := snap.bloodDebtCardsPlayedThisTurn
    cardNamesPlayedThisTurn := snap.cardNamesPlayedThisTurn
    auraActivityThisTurn := snap.auraActivityThisTurn
    holoAuraEnteredThisTurn := snap.holoAuraEnteredThisTurn
    auraCreationsThisTurn := snap.auraCreationsThisTurn
    objectsCreatedThisTurn := snap.objectsCreatedThisTurn
    objectAbilitiesActivatedThisTurn := snap.objectAbilitiesActivatedThisTurn
    tokensControlledThisTurn := snap.tokensControlledThisTurn
    treasureIsland := snap.treasureIsland
    supertypesPlayedThisTurn := snap.supertypesPlayedThisTurn
    nonAttackActionSupertypesThisTurn := snap.nonAttackActionSupertypesThisTurn
    cardColorsPlayedThisTurn := snap.cardColorsPlayedThisTurn
    cardPlaysThisTurn := snap.cardPlaysThisTurn
    transcendedThisTurn := snap.transcendedThisTurn
    arcaneDamageThisTurn := snap.arcaneDamageThisTurn
    nonArcaneDamageThisTurn := snap.nonArcaneDamageThisTurn
    combatDamageDealersThisTurn := snap.combatDamageDealersThisTurn
    heroDamageThisTurn := snap.heroDamageThisTurn
    heroesHitByPlayerThisTurn := snap.heroesHitByPlayerThisTurn
    livingSourcesDamagingHeroesThisTurn := snap.livingSourcesDamagingHeroesThisTurn
    physicalDamageParticipantsThisTurn := snap.physicalDamageParticipantsThisTurn
    lifeGainsThisTurn := snap.lifeGainsThisTurn
    effectResourceGainedThisTurn := snap.effectResourceGainedThisTurn
    combatStatGainedThisTurn := snap.combatStatGainedThisTurn
    lifeLostThisTurn := snap.lifeLostThisTurn
    attacksThisTurn := snap.attacksThisTurn
    attackNamesThisTurn := snap.attackNamesThisTurn
    paidWeaponAttackNamesThisTurn := snap.paidWeaponAttackNamesThisTurn
    attacksWithWagerWinThisTurn := snap.attacksWithWagerWinThisTurn
    attackSubtypesThisTurn := snap.attackSubtypesThisTurn
    attackSupertypesThisTurn := snap.attackSupertypesThisTurn
    attackKeywordsThisTurn := snap.attackKeywordsThisTurn
    attackRecipientsThisTurn := snap.attackRecipientsThisTurn
    firstAttacksTargetingThisTurn := snap.firstAttacksTargetingThisTurn
    heroAttacksThisTurn := snap.heroAttacksThisTurn
    weaponAttackersThisTurn := snap.weaponAttackersThisTurn
    attackCardAttackersThisTurn := snap.attackCardAttackersThisTurn
    attackCardDefendersThisTurn := snap.attackCardDefendersThisTurn
    defendedThisTurn := snap.defendedThisTurn
    defendedCardColorsThisTurn := snap.defendedCardColorsThisTurn
    attacksFragmentedThisTurn := snap.attacksFragmentedThisTurn
    startingGraveyardCards := snap.startingGraveyardCards
    unopenedBoosters := snap.unopenedBoosters
    sharpenedThisTurn := snap.sharpenedThisTurn
    triggeredThisTurn := snap.triggeredThisTurn
    playRollback := none }

/-- Cards equipped to the player's slots, including equipment defending on the chain. -/
def equippedCardIds (s : GameState) (player : PlayerId) : List ObjId :=
  let remote := ((s.combat.map (·.links)).getD []).flatMap fun link =>
    link.defendingEquipmentOrigins.filter fun (id, origin) => match origin with
      | .player owner kind =>
        owner == player && kind != .hero && link.defending.contains id && (s.zone .combatChain).contains id
      | _ => false
  let installed := ZoneKind.equipmentSlots.flatMap fun slot =>
    let zone := Zone.player player slot
    let capacity := if slot == .weapon then 2 else 1
    let occupied := remote.countP (·.2 == zone)
    (s.zone zone).take (capacity - occupied)
  (installed ++ remote.map Prod.fst).eraseDups

/-- The activating player's face-down equipment, including equipment in an off-hand slot. -/
def isEquippedFaceDownEquipment (s : GameState) (player : PlayerId) (id : ObjId) : Bool :=
  (s.equippedCardIds player).contains id &&
    (s.obj? id).any (fun object => object.faceDown && object.controller == player) &&
    (s.objectFace? id).any (·.hasType .equipment)

/-- Count equipped cards by public properties before combat modifications. -/
def countMatchingEquippedCards (s : GameState) (player : PlayerId) (filter : CardFilter) : Nat :=
  let equipped := (s.equippedCardIds player).countP fun id =>
    match s.obj? id, s.copiableObjectFace? id with
    | some obj, some printed =>
      let face := s.withOwnedHeroClasses id
        (s.withModularSubtype id (s.withOwnedBasePropertyLoss obj (s.propertyStaticFace obj printed id)))
      let live := evalCharacteristics s.activeEffects obj face id
      !obj.faceDown && live.controller == player && cardFaceMatches filter {
        face with
        name := live.name
        types := live.types
        subtypes := live.subtypes
        supertypes := live.supertypes
        keywords := live.keywords }
    | _, _ => false
  let virtualEvos := if !filter.subtypes.contains .evo then 0 else
    ((s.heroTargetObject? player).toList.flatMap fun hero =>
      (((s.copiableObjectFace? hero).filter (cardFaceMatches filter)).map (·.abilities)).getD []).foldl
        (fun count ability => match ability with
          | .static_ none .self_ (.countsAsEquippedEvos amount) => count + amount
          | _ => count) 0
  equipped + virtualEvos

/-- Match the required cards and represent the numeric adjustment in its usual stage. -/
def combatParticipantPowerAdjustment (controller : PlayerId) (filter : CardFilter)
    (delta : Int) (opponentsOnly : Bool) : EffectTarget × EffectOp :=
  let target := if opponentsOnly then EffectTarget.matchingOpposingCards controller filter
    else EffectTarget.matchingAllCards filter
  (target, if delta < 0 then .subPower (-delta).toNat else .addPower delta)

/-- Constant matching-card combat effects of a public source (CR 6.2.3, 6.3.2). -/
def arenaCombatSourceEffects (s : GameState) (defending participating : Bool) (source : ObjId)
    (inArsenal : Bool := false) :
    List ContinuousEffect :=
  match s.obj? source, s.cardDefOf? source with
  | some obj, some card =>
    if obj.faceDown then [] else
    let face := match obj.faceState with
      | .front => card.front
      | .back => card.back.getD card.front
    let materialize : Ability → Option (PlayerId → EffectTarget × EffectOp) := fun
      | .static_ (some .sourceInFaceUpArsenal) (.allMatching .controller filter) (.addPower (.const bonus)) =>
        if inArsenal then some (fun player => (.matchingCard player filter, .addPower bonus)) else none
      | .static_ none (.allMatching .controller filter) (.addPower (.const bonus)) =>
        if inArsenal then none else some (fun player => (.matchingControlledCard player filter, .addPower bonus))
      | .static_ none (.allMatching .controller filter) .halveBasePowerRoundedUp =>
        if inArsenal then none else some (fun player => (.matchingControlledCard player filter, .halveBasePowerRoundedUp))
      | .static_ none (.allMatching .controller filter) .halveBaseDefenseRoundedUp =>
        if inArsenal then none else some (fun player => (.matchingControlledCard player filter, .halveBaseDefenseRoundedUp))
      | .static_ none (.allMatching .controller filter) (.addPowerPerOpposingHero amount) =>
        if inArsenal then none else some (fun player =>
          (.matchingControlledCard player filter, .addPower (amount * Int.ofNat (s.opposingHeroCount player))))
      | .static_ none (.allMatching .controller filter) (.addDefense (.const bonus)) =>
        if inArsenal then none else some (fun player => (.matchingCard player filter, .addDefense bonus))
      | .static_ none (.allMatching .controller filter) (.addDefenseWhileDefending bonus) =>
        if !inArsenal && defending then some (fun player => (.matchingCard player filter, .addDefense bonus)) else none
      | .static_ none (.allMatching .controller filter) (.addDefensePerControlledTokenWhileDefending name) =>
        if !inArsenal && defending then some (fun player =>
          let count := (s.controlledArenaFaces player .token).countP fun (_, live) => live.allNames.contains name
          (.matchingControlledCard player filter, .addDefense (Int.ofNat count))) else none
      | .static_ none (.allMatching .controller filter) (.grantKeyword keyword) =>
        if inArsenal then none else some (fun player => (.matchingControlledCard player filter, .grantKeyword keyword))
      | .static_ none (.hero .controller) (.addSupertype supertype) =>
        if inArsenal then none else
          some (fun player => (.matchingControlledCard player { types := [.hero] }, .addSupertype supertype))
      | .static_ none (.allMatchingCards filter) (.addIntellect delta) =>
        if inArsenal then none else some (fun _ => (.matchingAllCards filter, .addIntellect delta))
      | .static_ none .self_ (.addPower (.pitchedMatchingCountThisTurn filter)) =>
        if inArsenal then none else some (fun player =>
          (.obj source, .addPower (Int.ofNat (s.pitchedMatchingCountThisTurn player filter))))
      | .static_ none .self_ (.addDefense (.pitchedMatchingCountThisTurn filter)) =>
        if inArsenal then none else some (fun player =>
          (.obj source, .addDefense (Int.ofNat (s.pitchedMatchingCountThisTurn player filter))))
      | .static_ (some .sourceDefending) .self_ (.addDefense (.clashWinsThisTurn factor)) =>
        if inArsenal || !defending then none else some (fun player =>
          (.obj source, .addDefense (Int.ofNat (factor * s.clashesWonThisTurn.count player))))
      | .static_ none .self_ (.addDefense (.departedTokenCountThisTurn name)) =>
        if inArsenal then none else some (fun _ =>
          (.obj source, .addDefense (Int.ofNat (s.tokensLeftArenaThisTurn.countP (fun (_, token) => token == name)))))
      | .static_ none .self_ (.wardByPitchCount filter factor) =>
        if inArsenal then none else some (fun player =>
          (.obj source, .grantKeyword (.ward (factor * s.pitchedMatchingCountThisTurn player filter))))
      | .static_ none .self_ (.grantSpellvoid (.whileUntapped amount)) =>
        if inArsenal || obj.tapped then none else some (fun _ =>
          (.obj source, .grantKeyword (.spellvoid amount)))
      | .static_ none .self_ (.grantSpellvoid .controlledChainLinks) =>
        if inArsenal then none else some (fun player =>
          let count := ((s.combat.map (·.links)).getD []).countP (·.attacker == player)
          (.obj source, .grantKeyword (.spellvoid count)))
      | .static_ none .self_ (.wardByCounter kind) =>
        if inArsenal then none else some (fun _ => (.obj source, .grantKeyword (.ward (obj.counterCount kind))))
      | .static_ none .self_ (.wardWithCounter kind present absent) =>
        let amount := if obj.counterCount kind > 0 then present else absent
        if inArsenal then none else some (fun _ => (.obj source, .grantKeyword (.ward amount)))
      | .static_ none .self_ (.wardByTurn own other) =>
        if inArsenal then none else some (fun player =>
          (.obj source, .grantKeyword (.ward (if s.active == some player then own else other))))
      | .static_ (some .sourceAttacking) (.matchingDefenders filter) (.addDefense (.const delta)) =>
        if !inArsenal && defending && (s.zone .combatChain).contains source &&
            s.combat.any (fun chain => chain.links.any (·.attack == some source)) then
          some (fun _ => (.matchingAllCards filter, .addDefense delta))
        else none
      | .static_ none .self_ (.modifyCombatParticipantPower filter delta opponentsOnly) =>
        if !inArsenal && participating then
          some (fun player => combatParticipantPowerAdjustment player filter delta opponentsOnly)
        else none
      | _ => none
    let mods := face.abilities.zipIdx.filterMap fun (ability, index) =>
      (materialize ability).map (·, index)
    if mods.isEmpty then [] else
    let chars := evalCharacteristics s.activeEffects obj face source
    if chars.abilitiesLost then [] else
    mods.map fun (apply, index) =>
      let (target, op) := apply chars.controller
      { id := 0
        source := source
        printedAbilityIndex := some index
        controller := chars.controller
        timestamp := obj.timestamp
        target := target
        op := op
        duration := .whileSourceInArena }
  | _, _ => []

/-- Collect static power modifiers from the live attack that this card is defending (CR 6.2.3). -/
def defendingAgainstPowerEffects (s : GameState) (id : ObjId) : List ContinuousEffect :=
  ((s.combat.map (·.links)).getD []).flatMap fun link =>
    if !link.defending.contains id then [] else
    match link.attack with
    | none => []
    | some source =>
      if !(s.zone .combatChain).contains source then [] else
      match s.obj? source, s.objectFace? source with
      | some obj, some face =>
        if obj.faceDown then [] else
        let modifiers := face.abilities.filterMap fun
          | .static_ none .self_ (.modifyMatchingDefendersPower filter delta) => some (filter, delta)
          | _ => none
        if modifiers.isEmpty then [] else
        let chars := evalCharacteristics s.activeEffects obj face source
        if chars.abilitiesLost then [] else
        modifiers.map fun (filter, delta) =>
          let op := if delta < 0 then EffectOp.subPower (-delta).toNat else .addPower delta
          { id := 0, source, controller := chars.controller, target := .matchingAllCards filter
            op, timestamp := obj.timestamp, duration := .whileSourceInArena }
      | _, _ => []

/-- Match the public card being defended and the live arena sources that modify its defenders. -/
def controlledAttackDefenderEffects (s : GameState) (arena : List ObjId) (id : ObjId) :
    List ContinuousEffect :=
  ((s.combat.map (·.links)).getD []).flatMap fun link =>
    if !link.defending.contains id || link.attackSource.isSome then [] else
    let attacked := link.attack.bind fun attack => do
      if !(s.zone .combatChain).contains attack then none else
      let obj ← s.obj? attack
      let printed ← s.copiableObjectFace? attack
      if obj.faceDown || !obj.kind.isCard then none else
      let face := s.withOwnedHeroClasses attack (s.propertyStaticFace obj printed attack)
      let live := evalCharacteristics s.activeEffects obj face attack
      some (live.controller, { face with
        name := live.name, splitNames := live.names, types := live.types, subtypes := live.subtypes, supertypes := live.supertypes
        keywords := live.keywords, power := live.power, defense := live.defense, cost := live.baseCost })
    match attacked with
    | none => []
    | some (controller, attack) =>
      arena.flatMap fun source =>
        match s.obj? source, s.copiableObjectFace? source with
        | some obj, some face =>
          let sourceChars := evalCharacteristics s.activeEffects obj face source
          if obj.faceDown || sourceChars.abilitiesLost || sourceChars.controller != controller then []
          else face.abilities.filterMap fun
            | .static_ none .self_ (.modifyControlledAttackDefenders filter defender delta) =>
              if cardFaceMatches filter attack then some {
                id := 0, source, controller, timestamp := obj.timestamp
                target := .matchingAllCards defender, op := .addDefense delta, duration := .whileSourceInArena }
              else none
            | _ => none
        | _, _ => []

/-- Compute an aura's Ward before applying the Ward-based weapon grant. -/
def auraWardValue? (s : GameState) (object : Object) (face : CardFace) (id : ObjId) : Option Nat :=
  let wardEffects := (((activationArenaZones s).flatMap s.zone).flatMap
    (s.arenaCombatSourceEffects false false ·)).filter fun effect =>
      match effect.op with
      | .grantKeyword (.ward _) => true
      | _ => false
  let nextId := s.activeEffects.foldl (fun n effect => max n (effect.id + 1)) 0
  let numbered := wardEffects.zipIdx.map fun (effect, i) => { effect with id := nextId + i }
  let chars := evalCharacteristics (s.activeEffects ++ numbered) object face id
  chars.keywords.foldl (fun highest keyword =>
    match keyword with
    | .ward amount => some (max amount (highest.getD 0))
    | _ => highest) none

/-- Read the active printed weapon grant for an aura, using characteristics before this grant. -/
def auraWeaponGrant? (s : GameState) (id : ObjId) : Option (ObjId × Int × Nat × Bool) := do
  let object ← s.obj? id
  let printed ← s.copiableObjectFace? id
  let face := s.withOwnedHeroClasses id (s.propertyStaticFace object printed id)
  let live := evalCharacteristics s.activeEffects object face id
  if object.faceDown || !live.subtypes.contains .aura ||
      !((activationArenaZones s).flatMap s.zone).contains id then none else
  let ownActionPhase := s.phase == .actionPhase && s.active == some live.controller
  let aura := { face with
    types := live.types, subtypes := live.subtypes, supertypes := live.supertypes
    keywords := live.keywords, power := live.power }
  let providers := (allPlayers s.playerCount).flatMap (fun owner => s.zone (.player owner .weapon))
  providers.findSome? fun provider => do
    let gear ← s.obj? provider
    let gearFace ← s.copiableObjectFace? provider
    let chars := evalCharacteristics s.activeEffects gear gearFace provider
    if gear.faceDown || chars.abilitiesLost || chars.controller != live.controller then none else
    gearFace.abilities.findSome? fun
      | .static_ none (.allMatching .controller filter) (.aurasAsWeapons power cost goAgain always) =>
        if (always || ownActionPhase) && cardFaceMatches filter aura then some (provider, power, cost, goAgain)
        else none
      | .static_ none .self_ (.wardAurasAsWeapons cost) => do
        if s.active != some live.controller then none else
        let ward ← s.auraWardValue? object face id
        some (provider, Int.ofNat ward, cost, false)
      | _ => none

/-- The aura's live weapon type and base power occupy their usual characteristic layers. -/
def auraWeaponEffects (s : GameState) (id : ObjId) : List ContinuousEffect :=
  match s.auraWeaponGrant? id with
  | some (provider, power, _, _) =>
    let source := s.obj? provider
    [.addType .weapon, .setBasePower power].map fun op =>
      { id := 0, source := provider, controller := (source.map (·.controller)).getD ⟨0⟩
        target := .obj id, op, timestamp := (source.map (·.timestamp)).getD ⟨0⟩ }
  | none => []

/-- Active unconditioned static abilities, with the printed occurrence of each modifier. -/
def installedStaticModifierEntries (s : GameState) (id : ObjId) :
    List (PlayerId × ContinuousPowerGainKey × ModScope × ContinuousMod) :=
  match s.obj? id, s.objectFace? id with
  | some obj, some face =>
    if obj.faceDown then [] else
    let modifiers := face.abilities.zipIdx.filterMap fun (ability, index) =>
      match ability with
      | .static_ none scope modifier => some (index, scope, modifier)
      | _ => none
    if modifiers.isEmpty then [] else
    let chars := evalCharacteristics s.activeEffects obj face id
    if chars.abilitiesLost then [] else
    modifiers.map fun (index, scope, modifier) =>
      (chars.controller, (id, obj.timestamp, 2 * index + 1), scope, modifier)
  | _, _ => []

/-- Active unconditioned static modifiers with their sources' controllers and timestamps. -/
def installedStaticModifiers (s : GameState) (id : ObjId) :
    List (PlayerId × Timestamp × ModScope × ContinuousMod) :=
  (s.installedStaticModifierEntries id).map fun (controller, key, scope, modifier) =>
    (controller, key.2.1, scope, modifier)

/-- Installed abilities that grant the ordinal paid attack action power and unpreventable damage. -/
def ordinalAttackActionBonuses (s : GameState) (id : ObjId) : List (ObjId × PlayerId × Timestamp × Int) :=
  ((installedArenaZones s).flatMap s.zone).flatMap fun source =>
    (installedStaticModifiers s source).filterMap fun
      | (controller, timestamp, .self_, .unpreventableAttackActionByBasePower ordinal maximum amount) =>
        let matching := s.cardPlaysThisTurn.reverse.filter fun play =>
          play.player == controller && play.types.contains .action && play.subtypes.contains .attack &&
            play.basePower.any (· ≤ maximum)
        if ordinal > 0 && (matching[ordinal - 1]?).any (·.object == id) then
          some (source, controller, timestamp, amount)
        else none
      | _ => none

/-- Modifiers from active permanents bound to this exact host (CR 8.3.44). -/
def boundPermanentModifiers (s : GameState) (id : ObjId) :
    List (ObjId × PlayerId × Timestamp × ContinuousMod) :=
  ((installedArenaZones s).flatMap s.zone).flatMap fun source =>
    if !(s.obj? source).any (fun object => object.boundTo == some id) then []
    else (installedStaticModifiers s source).filterMap fun
      | (controller, timestamp, .boundPermanent, modifier) => some (source, controller, timestamp, modifier)
      | _ => none

/-- Power modifiers applied by permanents bound to this object. -/
def boundPermanentPowerEffects (s : GameState) (id : ObjId) : List ContinuousEffect :=
  (boundPermanentModifiers s id).filterMap fun (source, controller, timestamp, modifier) =>
    match modifier with
    | .addPower (.const amount) =>
      some { id := timestamp.n, source, controller, timestamp, target := .obj id, op := .addPower amount }
    | _ => none

/-- Number of active effects granting a late-zone play a triggered attack on arena entry. -/
def graveyardOrBanishedAllyEntryAttacks (s : GameState) (id : ObjId) (info : LayerInfo) : Nat :=
  if s.phase != .actionPhase || s.active != some info.controller ||
      !(info.fromGraveyard || info.fromBanished) then 0
  else match s.obj? id, s.objectFace? id with
    | some object, some face =>
      let live := evalCharacteristics s.activeEffects object face id
      if object.faceDown || !live.subtypes.contains .ally then 0 else
      let effective := { face with
        name := live.name, splitNames := live.names, types := live.types, subtypes := live.subtypes,
        supertypes := live.supertypes, color := live.color, extraColors := live.extraColors, keywords := live.keywords, power := live.power }
      ((installedArenaZones s).flatMap s.zone).foldl (fun count source =>
        count + (s.installedStaticModifiers source).countP (fun
          | (controller, _, .self_, .graveyardOrBanishedAllyAttackOnEntry filter) =>
            controller == info.controller && cardFaceMatches filter effective
          | _ => false)) 0
    | _, _ => 0

/-- Live power granted to a particular paid attack action this turn (CR 6.2.3). -/
def firstPlayedAttackPowerEffects (s : GameState) (id : ObjId) : List ContinuousEffect :=
  let ordinal := (s.ordinalAttackActionBonuses id).map fun (source, controller, timestamp, amount) =>
    { id := 0, source, controller, timestamp, target := .obj id
      op := .addPower amount, duration := .whileSourceInArena }
  ordinal ++ match s.cardPlaysThisTurn.find? (·.object == id) with
  | none => []
  | some play =>
    if !play.types.contains .action || !play.subtypes.contains .attack then []
    else ((installedArenaZones s).flatMap s.zone).flatMap fun source =>
      (installedStaticModifiers s source).filterMap fun
        | (controller, timestamp, .self_, .firstAttackActionOfSupertypePower supertype amount) =>
          if controller == play.player && play.supertypes.contains supertype &&
              (s.cardPlaysThisTurn.reverse.find? fun earlier =>
                earlier.player == controller && earlier.types.contains .action &&
                earlier.subtypes.contains .attack && earlier.supertypes.contains supertype).any
                (·.object == id) then
            some {
              id := 0, source, controller, timestamp, target := .obj id
              op := .addPower amount, duration := .whileSourceInArena }
          else none
        | _ => none

/-- Whether a live installed card prevents all non-attack action cards from having Go Again. -/
def nonAttackActionGoAgainDenied (s : GameState) : Bool :=
  ((installedArenaZones s).flatMap s.zone).any fun source =>
    (installedStaticModifiers s source).any fun
      | (_, _, .self_, .denyNonAttackActionGoAgain) => true
      | _ => false

/-- Read the weapon-zone capacity printed on the original hero selected for the game. -/
def weaponZoneCapacity (s : GameState) (player : PlayerId) : Nat :=
  ((s.startingWeaponZones.find? (·.1 == player)).map Prod.snd).getD
    (((s.zone (.player player .hero)).head?.bind fun id =>
      (s.baseCardDefOf? id).map (·.front.weaponZoneCapacity)).getD 2)

/-- Whether this player's hero currently forbids equipping weapons. -/
def forbidsWeaponEquip (s : GameState) (player : PlayerId) : Bool :=
  ((s.zone (.player player .hero)).head?.bind fun id => do
    let object ← s.obj? id
    let face ← s.objectFace? id
    if object.faceDown || (evalCharacteristics s.activeEffects object face id).abilitiesLost then none
    else some face.forbidsWeaponEquip).getD false

/-- Whether this player's hero allows two-handed swords to be equipped as one-handed. -/
def allowsTwoHandedSwordAsOneHanded (s : GameState) (player : PlayerId) : Bool :=
  ((s.zone (.player player .hero)).head?.bind fun id => do
    let object ← s.obj? id
    let face ← s.objectFace? id
    if object.faceDown || (evalCharacteristics s.activeEffects object face id).abilitiesLost then none
    else some face.allowsTwoHandedSwordAsOneHanded).getD false

/-- Test only the restriction specific to new weapons; off-hands still occupy the same zone. -/
def allowsWeaponEquip (s : GameState) (destination : Zone) (card : Option CardDef) : Bool :=
  match destination with
  | .player player .weapon => !card.any CardDef.isWeapon || !s.forbidsWeaponEquip player
  | _ => true

/-- Live modifications that follow a card's owner across zones and changes of controller. -/
def installedOwnedCardEffects (s : GameState) (owner : PlayerId) (id : ObjId) : List ContinuousEffect :=
  ((activationArenaZones s).flatMap s.zone).flatMap fun source =>
    (s.installedStaticModifiers source).filterMap fun
      | (controller, timestamp, .allOwnedMatchingCards .controller filter, .grantKeyword keyword) =>
        if owner != controller then none else
          some {
            id := 0, source, controller, timestamp, target := .matchingAllCards filter,
            op := .grantKeyword keyword, duration := .whileSourceInArena }
      | (controller, timestamp, .self_, .ownedCardPowerOutsideCombat filter amount) =>
        if owner != controller || (s.zone .combatChain).contains id then none else
          some {
            id := 0, source, controller, timestamp, target := .matchingAllCards filter,
            op := .addPower amount, duration := .whileSourceInArena }
      | _ => none

/-- Remember the first attack declared against a hero, including any attack stopped on the stack. -/
def firstAttackTargetsIncluding (s : GameState) (hero : PlayerId) (attack : ObjId) : List (PlayerId × ObjId) :=
  if (s.firstAttacksTargetingThisTurn.lookup hero).isSome then s.firstAttacksTargetingThisTurn else
    (hero, attack) :: s.firstAttacksTargetingThisTurn

/-- Apply a live continuous effect to the exact attack that first targeted the source's controller. -/
def firstTargetedAttackPowerEffects (s : GameState) (id : ObjId) : List ContinuousEffect :=
  let defenders := s.firstAttacksTargetingThisTurn.filterMap fun (hero, attack) =>
    if attack == id then some hero else none
  if defenders.isEmpty then [] else
  ((installedArenaZones s).flatMap s.zone).flatMap fun source =>
    (installedStaticModifiers s source).filterMap fun
      | (controller, timestamp, .self_, .firstAttackTargetingControllerPower amount) =>
        if defenders.contains controller then
          some {
            id := 0
            source := source
            controller := controller
            timestamp := timestamp
            target := .obj id
            op := .addPower amount
            duration := .whileSourceInArena }
        else none
      | _ => none

/-- Read whether this physical card still has a name matching the phrase in a static effect. -/
def liveAttackNameMatches (s : GameState) (id : ObjId) (name : String) : Bool :=
  (s.obj? id).any fun obj =>
    obj.kind.isCard && !obj.faceDown && !s.losesOwnedNames obj.owner &&
      (s.objectFace? id).any fun face =>
        let live := evalCharacteristics s.activeEffects obj face id
        (CardFace.containsNameWords { name := "", splitNames := live.allNames } name)

/-- Provide Go Again to the first qualifying attacks while their controller has the required pitch. -/
def firstAttackGoAgainEffects (s : GameState) (id : ObjId) : List ContinuousEffect :=
  let played := s.cardPlaysThisTurn.find? (·.object == id)
  let link := s.combat.bind fun chain => chain.links.find? (·.attack == some id)
  if played.isNone && link.isNone then [] else
  let hasPitch (player : PlayerId) (color : ColorStrip) :=
    (s.zone (.player player .pitch)).any fun pitched =>
      (s.objectFace? pitched).any (·.color == some color)
  ((installedArenaZones s).flatMap s.zone).flatMap fun source =>
    (installedStaticModifiers s source).filterMap fun (controller, timestamp, scope, modifier) =>
      if scope != .self_ then none else
      let applies : Bool := match modifier with
        | .firstNamedAttackCardGoAgain name color =>
          played.any (fun play => play.player == controller && play.matchesAttackName name) &&
            (s.cardPlaysThisTurn.reverse.find? fun play =>
              play.player == controller && play.matchesAttackName name).any (·.object == id) &&
            s.liveAttackNameMatches id name && hasPitch controller color
        | .firstAttackSubtypeGoAgain subtype color =>
          link.any (fun attack => attack.attacker == controller &&
            attack.attackLki.subtypes.contains subtype &&
            attack.priorAttackSubtypes.any (fun previous => !(previous.any (·.contains subtype)))) &&
            hasPitch controller color
        | _ => false
      if applies then
        some {
          id := 0, source, controller, timestamp, target := .obj id
          op := .grantKeyword .goAgain, duration := .whileSourceInArena }
      else none

/-- Collect live static combat modifications from arena sources (CR 6.2.3, 6.3.2). -/
def arenaCombatEffects (s : GameState) (id : ObjId) : List ContinuousEffect :=
  let arena := (activationArenaZones s).flatMap s.zone
  if !arena.contains id && !(s.zone .stack).contains id then [] else
  let defending := s.combat.any (fun chain => chain.links.any (fun link => link.defending.contains id))
  let attacking := s.combat.any (fun chain => chain.links.any (fun link => link.attack == some id))
  let participating := (s.zone .combatChain).contains id && (attacking || defending)
  let arsenals := if (s.copiableObjectFace? id).any (·.hasType .weapon) then
    (allPlayers s.playerCount).flatMap (fun owner => s.zone (.player owner .arsenal)) else []
  let temporary := if !participating then [] else s.activeEffects.filterMap fun effect => do
    let .combatParticipantPower filter delta opponentsOnly := effect.op | none
    if effect.waitsForNextTurn then none else
    let (target, op) := combatParticipantPowerAdjustment effect.controller filter delta opponentsOnly
    some { effect with target, op }
  let effects := temporary ++ arena.flatMap (s.arenaCombatSourceEffects defending participating ·) ++
    arsenals.flatMap (s.arenaCombatSourceEffects defending participating · true) ++
    s.defendingAgainstPowerEffects id ++ s.controlledAttackDefenderEffects arena id ++
    s.auraWeaponEffects id ++ firstPlayedAttackPowerEffects s id ++ firstTargetedAttackPowerEffects s id ++
    firstAttackGoAgainEffects s id
  if effects.isEmpty then [] else
  let nextId := s.activeEffects.foldl (fun n effect => max n (effect.id + 1)) 0
  effects.zipIdx.map fun (effect, i) => { effect with id := nextId + i }

/-- Number of aura plays and creations credited to the specified player this turn. -/
def auraActivityCount (s : GameState) (p : PlayerId) : Nat :=
  let plays := s.cardPlaysThisTurn.countP fun record => record.player == p && record.subtypes.contains .aura
  plays + s.auraCreationsThisTurn.count p

/-- Live continuous abilities provided by Afflictions under a player's control. -/
def afflictionModifiers (s : GameState) (player : PlayerId) : List ContinuousMod :=
  (s.zone (.player player .permanent)).flatMap fun id =>
    match s.obj? id, s.objectFace? id with
    | some obj, some face =>
      if obj.faceDown || !face.hasSubtype .affliction then [] else
      let chars := evalCharacteristics s.activeEffects obj face id
      if chars.abilitiesLost || chars.controller != player then [] else
      face.abilities.filterMap fun
        | .static_ none .self_ modifier => some modifier
        | _ => none
    | _, _ => []

/-- Cards owned by the affected hero are unable to have Go Again during their action phase. -/
def ownedCardGoAgainDenied (s : GameState) (id : ObjId) : Bool :=
  (s.obj? id).any fun object =>
    object.kind.isCard && s.hasActionPhaseEffect object.owner .cantGainOwnedCardGoAgain

/-- Whether another attack or non-attack action card would exceed a limit for this phase. -/
def actionCardKindLimitReached (s : GameState) (p : PlayerId) (attacks : Bool) : Bool :=
  let count := (if attacks then s.attackActionCardsPlayedThisTurn else s.nonAttackActionsThisTurn).count p
  s.phase == .actionPhase && s.active == some p &&
    s.activeEffects.any (fun effect =>
      effect.duration == .thisActionPhase && effect.target == .player p &&
        match effect.op with
        | .limitEachActionCardKind maximum => decide (maximum ≤ count)
        | _ => false)

/-- Whether a player still has an action available under the active action-phase effects. -/
def canTakeAction (s : GameState) (p : PlayerId) : Bool :=
  !s.hasActionPhaseEffect p (.limitActions 0)

/-- Whether an active restriction prohibits a play at the declared attack action's base power. -/
def prohibitsAttackActionPower (s : GameState) (p : PlayerId) (basePower : Int) : Bool :=
  s.phase == .actionPhase && s.active == some p && s.activeEffects.any fun effect =>
    effect.duration == .thisActionPhase && effect.target == .player p &&
      match effect.op with
      | .prohibitAttackActionBasePowerLE limit => decide (basePower ≤ limit)
      | _ => false

/-- Whether an attack's base power, including its absence, fails a current attack restriction. -/
def prohibitsAttacksAtPower (s : GameState) (p : PlayerId) (basePower : Option Int) : Bool :=
  s.active == some p && s.activeEffects.any fun effect =>
    effect.target == .player p && !effect.waitsForNextTurn &&
      match effect.op with
      | .prohibitAttacksBasePowerLE limit => basePower.all (fun power => decide (power ≤ Int.ofNat limit))
      | _ => false

/-- A scheduled turn restricts action cards or abilities by whether they attack or are weapon actions. -/
def prohibitsActionCategory (s : GameState) (p : PlayerId) (attackOrWeapon : Bool) : Bool :=
  s.active == some p && s.activeEffects.any fun effect =>
    effect.target == .player p && !effect.waitsForNextTurn &&
      match effect.op with
      | .allowActionCategory .attackAndWeaponOnly => !attackOrWeapon
      | .allowActionCategory .nonAttackAndNonWeaponOnly => attackOrWeapon
      | _ => false

/-- The declared play origin of a card on the public stack (CR 5.1). -/
def stackPlayFromArsenal (s : GameState) (id : ObjId) : Bool :=
  (s.zone .stack).contains id && (s.layerMeta.get? id.n).any (·.fromArsenal)

/-- The publicly declared value of X on a card being played (CR 5.1.3). -/
def declaredCardX (s : GameState) (id : ObjId) : Nat :=
  ((s.layerMeta.get? id.n).bind (·.variableResources)).getD 0

/-- Recover the cards pitched for this specific card, including after it joins its combat link. -/
def pitchedForCard (s : GameState) (id : ObjId) : List CardFace :=
  let paying := (s.layerMeta.get? id.n).map (·.pitchedForPlay)
  let onChain := (s.combat.bind fun chain => chain.links.find? (·.attack == some id)).map (·.pitchedForPlay)
  let activation := do
    let layer ← (s.zone .stack).head?
    let source ← s.obj? layer
    let .layer origin _ _ false := source.kind | none
    if origin == id then (s.layerMeta.get? layer.n).map (·.pitchedForPlay) else none
  (paying.or onChain |>.or activation).getD []

/-- Whether this exact card was announced from banished, on the stack or its chain link. -/
def playedCardFromBanished (s : GameState) (id : ObjId) : Bool :=
  ((s.zone .stack).contains id && (s.layerMeta.get? id.n).any (·.fromBanished)) ||
    s.combat.any (fun chain => chain.links.any (fun link =>
      link.attack == some id && link.playedFromBanished))

/-- An attack qualifies when neither hand nor arsenal was the origin of its play. -/
def attackEnteredOutsideHandOrArsenal (s : GameState) (id : ObjId) : Bool :=
  s.playedCardFromBanished id || s.combat.any fun chain => chain.links.any fun link =>
    link.attack == some id && link.attackSource.isNone &&
      !link.playedFromHand && !link.playedFromArsenal

/-- The public face discarded as an additional cost of this card, on the stack or chain. -/
def discardedCardForPlay (s : GameState) (id : ObjId) : Option CardFace :=
  if (s.zone .stack).contains id then
    (s.layerMeta.get? id.n).bind (·.discardedForPlay)
  else
    (s.combat.bind fun chain => chain.links.find? (·.attack == some id)).bind (·.discardedForPlay)

/-- Read the public faces banished for this play, on its stack layer or chain link. -/
def effectCostBanishedForCard (s : GameState) (id : ObjId) : List CardFace :=
  let paid := (s.layerMeta.get? id.n).map (·.effectCostBanished)
  let attacking := (s.combat.bind (fun chain => chain.links.find? (·.attack == some id))).map
    (·.effectCostBanished)
  (paid.or attacking).getD []

/-- The public faces of the cards actually charged as this card's play cost. -/
def chargedCardsForCard (s : GameState) (id : ObjId) : List CardFace :=
  let paid := (s.layerMeta.get? id.n).map (·.chargedCards)
  (paid.or ((s.combat.bind fun chain => chain.links.find? (·.attack == some id)).map (·.chargedCards))).getD []

/-- Read the optional Charge color of the exact card on the stack or its chain link. -/
def chargedColorForCard (s : GameState) (id : ObjId) : Option ColorStrip :=
  if (s.zone .stack).contains id then
    (s.layerMeta.get? id.n).bind (·.chargedColor)
  else
    (s.combat.bind fun chain => chain.links.find? (·.attack == some id)).bind (·.chargedColor)

/-- Whether this player played a different object with the required color. -/
def playedOtherColorThisTurn (s : GameState) (p : PlayerId) (color : ColorStrip) (source : ObjId) : Bool :=
  s.cardColorsPlayedThisTurn.any fun (player, playedColor, other) =>
    player == p && playedColor == color && other != source

/-- A hero is infected while they control a public Disease permanent. -/
def isInfected (s : GameState) (p : PlayerId) : Bool :=
  (s.zone (.player p .permanent)).any fun id =>
    (s.obj? id).any (fun obj => !obj.faceDown && obj.controller == p) &&
      (s.objectFace? id).any (fun face => face.hasSubtype .disease)

/-- Count face-up permanents controlled by the player that match a printed filter. -/
def visibleControlledPermanentCount (s : GameState) (p : PlayerId) (filter : CardFilter)
    (exclude : Option ObjId := none) : Nat :=
  let owningZones := (allPlayers s.playerCount).flatMap fun owner => s.zone (.player owner .permanent)
  owningZones.countP fun id =>
    exclude != some id && (s.obj? id).any (fun obj => !obj.faceDown && obj.controller == p) &&
      (s.objectFace? id).any (cardFaceMatches filter)

/-- Count named, face-up cards currently controlled on the stack or in the arena. -/
def controlledNamedCardCount (s : GameState) (p : PlayerId) (name : String) : Nat :=
  let sources := (((activationArenaZones s).flatMap s.zone) ++ s.zone .stack).eraseDups
  sources.countP fun id =>
    match s.obj? id, s.objectFace? id with
    | some obj, some face =>
      let live := evalCharacteristics s.activeEffects obj face id
      obj.kind.isCard && !obj.faceDown && live.controller == p && live.allNames.contains name
    | _, _ => false

/-- Supertypes granted to this exact attack by an effect tracking its play or activation. -/
def attackScopedSupertypes (s : GameState) (attack : ObjId) : List Supertype :=
  s.activeEffects.filterMap fun effect =>
    match effect.target, effect.op with
    | .playTrackedCard id, .addSupertype supertype =>
      if id == attack && !effect.waitsForNextTurn then some supertype else none
    | _, _ => none

/-- Supertypes granted to one player's attacks on the open combat chain. -/
def chainAttackSupertypes (s : GameState) (controller : PlayerId) : List Supertype :=
  if s.combat.isNone then [] else
    s.activeEffects.filterMap fun effect =>
      match effect.target, effect.op with
      | .chainAttacks, .addSupertype supertype =>
        if effect.controller == controller && effect.duration == .thisCombatChain then some supertype else none
      | _, _ => none

/-- Evaluate the live properties of a chain link's attack or weapon (CR 7.0.3c). -/
def liveChainLinkChars (s : GameState) (link : ChainLink) : Option DerivedChars := do
  let attack ← link.attack
  let source := link.attackSource.getD attack
  let object ← s.obj? source
  let face ← s.objectFace? source
  let proxySupertypes := if source == attack then [] else s.attackScopedSupertypes attack
  let live := evalCharacteristics s.activeEffects object face source
  let grants := proxySupertypes ++ s.chainAttackSupertypes live.controller
  some { live with supertypes := grants.foldl (fun current tag => insertUnique tag current) live.supertypes }

/-- Read the link's supertype from the attack or its final available snapshot (CR 7.0.3c). -/
def linkHasSupertype (s : GameState) (link : ChainLink) (supertype : Supertype) : Bool :=
  match s.liveChainLinkChars link with
  | some live => live.supertypes.contains supertype
  | none => link.attackLki.supertypes.contains supertype ||
    (s.chainAttackSupertypes link.attackLki.controller).contains supertype

/-- Count defending cards that are still on the specified chain link. -/
def liveDefenderCount (s : GameState) (link : ChainLink) : Nat :=
  link.defending.countP (s.zone .combatChain).contains

/-- Count one hero's attacks with the same physical weapon during the current turn. -/
def attacksWithWeaponThisTurn (s : GameState) (hero : PlayerId) (weapon : ObjId) : Nat :=
  (s.weaponSourcesAttackedThisTurn.zip s.weaponAttacksThisTurn).countP fun (source, player, _) =>
    source == weapon && player == hero

/-- Count controlled links of a particular supertype on the open chain (CR 7.0.3c). -/
def controlledChainLinkCount (s : GameState) (controller : PlayerId) (supertype : Supertype) : Nat :=
  ((s.combat.map (·.links)).getD []).countP fun link =>
    match s.liveChainLinkChars link with
    | some live => live.controller == controller && live.supertypes.contains supertype
    | none => link.attackLki.controller == controller &&
      (link.attackLki.supertypes.contains supertype || (s.chainAttackSupertypes controller).contains supertype)

/-- Count Gold among public arena objects, including cards that count as Gold (CR 1.8.8). -/
def controlledGoldCount (s : GameState) (player : PlayerId) : Nat :=
  ((activationArenaZones s).flatMap s.zone).eraseDups.countP fun id =>
    match s.obj? id, s.objectFace? id with
    | some object, some face =>
      if object.faceDown then false else
      let live := evalCharacteristics s.activeEffects object face id
      live.controller == player && ({ face with
        name := live.name
        splitNames := live.names
        abilities := if live.abilitiesLost then [] else face.abilities }).isGold
    | _, _ => false

/-- Compare the player's Gold with each living opponent. -/
def lessGoldThanOpponent (s : GameState) (player : PlayerId) : Bool :=
  let own := s.controlledGoldCount player
  (allPlayers s.playerCount).any fun other =>
    other != player && s.lifeOf other > 0 && own < s.controlledGoldCount other

/-- Check the attack before this card on the open chain, including while it is on the stack. -/
def precedingAttackHasSupertype (s : GameState) (source : ObjId) (supertype : Supertype) : Bool :=
  let preceding := s.combat.bind fun chain =>
    if (s.zone .stack).contains source then chain.activeLink? else chain.prevLinkOf? source
  preceding.any (fun link => s.linkHasSupertype link supertype)

/-- The optional hand reveal reserved by this layer, if any. -/
def optionalRevealForPlay (s : GameState) (id : ObjId) : Option CardFilter :=
  (s.layerMeta.get? id.n).bind (·.optionalRevealCost)

/-- Combined-power reveal required by an announced play. -/
def optionalPowerRevealForPlay (s : GameState) (id : ObjId) : Option (CardFilter × Nat) :=
  (s.layerMeta.get? id.n).bind (·.optionalPowerRevealCost)

/-- Whether announcing this play committed one hand card to its additional cost. -/
def topDeckAdditionalCostForPlay (s : GameState) (id : ObjId) : Bool :=
  (s.layerMeta.get? id.n).any (·.payTopDeckAdditionalCost)

/-- Whether the current payment must leave at least one hand card available for banishment. -/
def handBanishAlternativeForPlay (s : GameState) (id : ObjId) : Bool :=
  (s.layerMeta.get? id.n).any (·.payHandBanishInsteadOfResources)

/-- Current publicly declared filter for an optional discard cost. -/
def optionalDiscardForPlay (s : GameState) (id : ObjId) : Option CardFilter :=
  (s.layerMeta.get? id.n).bind (·.optionalDiscardCost)

/-- The eligible hand cards for an accepted optional banishment cost. -/
def optionalBanishForPlay (s : GameState) (id : ObjId) : Option CardFilter :=
  (s.layerMeta.get? id.n).bind (·.optionalBanishCost)

/-- The multi-talent reveal requested by an announced play. -/
def fusionRequirementForPlay (s : GameState) (id : ObjId) : Option FusionRequirement :=
  (s.layerMeta.get? id.n).bind (·.fusionRequirement)

/-- Read the complete set of Fusion materials recorded on a card or attack. -/
def fusedTalentsForCard (s : GameState) (id : ObjId) : List Talent :=
  match s.layerMeta.get? id.n with
  | some info => info.fusedTalents
  | none =>
    let linked := s.combat.bind (fun chain => chain.links.find? (fun link => link.attack == some id))
    (linked.map (·.fusedTalents)).getD []

/-- Check a Fusion talent on the stack or the combat chain after payment. -/
def fusedWith (s : GameState) (id : ObjId) (talent : Talent) : Bool :=
  (s.fusedTalentsForCard id).contains talent

/-- Check completed Fusion costs for a player, including layers that already resolved. -/
def hasFusedThisTurn (s : GameState) (p : PlayerId) (talent : Option Talent := none) : Bool :=
  s.fusedTalentsThisTurn.any fun (player, revealed) => player == p && talent.all (· == revealed)

/-- A supported optional play cost was paid for this card on the stack or combat chain. -/
def additionalCostPaidForCard (s : GameState) (id : ObjId) : Bool :=
  match s.layerMeta.get? id.n with
  | some info => info.additionalCostPaid
  | none => s.combat.any fun chain =>
    chain.links.any (fun link => link.attack == some id && link.additionalCostPaid)

/-- Read the Scrap payments from the original layer or the attack it became. -/
def cardsScrappedForPlay (s : GameState) (id : ObjId) : Nat :=
  match s.layerMeta.get? id.n with
  | some info => info.cardsScrapped
  | none =>
    let linked := s.combat.bind fun chain => chain.links.find? (·.attack == some id)
    (linked.map (·.cardsScrapped)).getD 0

/-- The current defending hero has played a defense reaction card on this chain link. -/
def defenseReactionPlayedOnLink (s : GameState) : Bool :=
  (s.combat.bind CombatChain.activeLink?).any fun link =>
    link.reactionCardPlayers.contains link.defender

/-- Read an instant play from the link to which this attacking or defending object belongs. -/
def playedInstantCardOnLink (s : GameState) (id : ObjId) (p : PlayerId) (defending : Bool) : Bool :=
  s.combat.any fun chain => chain.links.any fun link =>
    link.instantCardPlayers.contains p &&
      (if defending then link.defending.contains id else link.attack == some id)

/-- Whether this object is still an attacker on an open chain link. -/
def isSourceAttacking (s : GameState) (id : ObjId) : Bool :=
  (s.zone .combatChain).contains id && s.combat.any fun chain =>
    chain.links.any (fun link => link.attack == some id || link.attackSource == some id)

/-- Whether the damage comes from an attack card or attack proxy (CR 1.4.1). -/
def isAttackDamageSource (s : GameState) (source : ObjId) : Bool :=
  if (s.zone .stack).contains source then
    match (s.obj? source).map Object.kind with
    | some (.attackProxy _ _) => true
    | some kind => kind.isCard && (s.objectFace? source).any (·.hasSubtype .attack)
    | none => false
  else
    (s.zone .combatChain).contains source &&
      s.combat.any (fun chain => chain.links.any (·.attack == some source))

/-- Base power set by other live attacks controlled by the same player (CR 6.3.2g). -/
def otherAttackBasePowerEffects (s : GameState) (id : ObjId) : List ContinuousEffect :=
  if !s.isAttackDamageSource id then [] else
  let source := match (s.obj? id).map Object.kind with
    | some (.attackProxy source _) => source
    | _ => id
  let controller := ((s.obj? source).map fun obj =>
    ((s.objectFace? source).map fun face => (evalCharacteristics s.activeEffects obj face source).controller)
      |>.getD obj.controller).or ((s.obj? id).map (·.controller))
  let attacks := (s.combat.toList.flatMap (·.links)).filterMap fun link =>
    link.attack.filter fun source => source != id && (s.zone .combatChain).contains source &&
      link.attackSource.all (s.zone .combatChain).contains
  attacks.eraseDups.flatMap fun source =>
    (s.installedStaticModifiers source).filterMap fun
      | (owner, timestamp, .self_, .setOtherAttackBasePower power) =>
        if controller == some owner then some ({
          id := 0, source, controller := owner, target := .obj id
          op := .setBasePower power, timestamp, duration := .whileSourceInArena } : ContinuousEffect)
        else none
      | _ => none

/-- Whether this object is still a defender on an open chain link. -/
def isSourceDefending (s : GameState) (id : ObjId) : Bool :=
  (s.zone .combatChain).contains id && s.combat.any fun chain =>
    chain.links.any (fun link => link.defending.contains id)

/-- Check the cost property of the attack action defended by this card (CR 2.2). -/
def defendsAttackActionCost (s : GameState) (id : ObjId) (resources : Nat) : Bool :=
  s.combat.any fun chain => chain.links.any fun link =>
    link.defending.contains id && link.attackSource.isNone &&
      (link.attack.bind s.objectFace?).any fun face =>
        face.types.contains .action && face.subtypes.contains .attack &&
          face.cost.any (fun cost => cost.resources + face.xCostFactor * link.declaredX == resources)

/-- Whether one opposing hero has received enough banished entries during the current turn. -/
def opposingBanishEntriesAtLeast (s : GameState) (player : PlayerId) (minimum : Nat) : Bool :=
  s.turnOrder.any (fun opponent => opponent != player && s.lifeOf opponent > 0 &&
    minimum ≤ s.cardsEnteredBanishedThisTurn.count opponent)

/-- Objects available to effects that specify cards in the public graveyard (CR 3.0.4e). -/
def faceUpGraveyardContents (s : GameState) (player : PlayerId) : List ObjId :=
  (s.zone (.player player .graveyard)).filter fun id => (s.obj? id).any (!·.faceDown)

/-- Count face-up cards of the specified supertype in a hero's banished zone. -/
def publicBanishedSupertypeCount (s : GameState) (player : PlayerId) (supertype : Supertype) : Nat :=
  (s.faceUpBanishedContents player).countP fun id =>
    match s.obj? id, s.objectFace? id with
    | some object, some face =>
      object.kind.isCard &&
        (evalCharacteristics s.activeEffects object face id).supertypes.contains supertype
    | _, _ => false

/-- The history persists while the qualifying weapon remains under this player's control. -/
def anotherWeaponGainedGoAgain (s : GameState) (player : PlayerId) (source : ObjId) : Bool :=
  let arena := (activationArenaZones s).flatMap s.zone
  s.weaponsGainedGoAgainThisTurn.any fun id =>
    id != source && arena.contains id &&
      match s.obj? id, s.objectFace? id with
      | some object, some face =>
        let live := evalCharacteristics s.activeEffects object face id
        !object.faceDown && live.controller == player && live.types.contains .weapon
      | _, _ => false

/-- Check the supported self-scoped static conditions on the live object. -/
def conditionalSelfStaticApplies (s : GameState) (id : ObjId) (obj : Object)
    (base : DerivedChars) (condition : Condition) : Bool :=
  match condition with
  | .lessLifeThanOpponent =>
    ((activationArenaZones s).flatMap s.zone).contains id && s.lessLifeThanOpponent base.controller
  | .lessGoldThanOpponent =>
    ((s.zone .stack).contains id || (s.zone .combatChain).contains id) &&
      s.lessGoldThanOpponent base.controller
  | .publicBanishedSupertypeCountGe supertype minimum =>
    ((activationArenaZones s).flatMap s.zone).contains id &&
      decide (minimum ≤ s.publicBanishedSupertypeCount base.controller supertype)
  | .anotherWeaponGainedGoAgain =>
    ((activationArenaZones s).flatMap s.zone).contains id && s.anotherWeaponGainedGoAgain base.controller id
  | .additionalCostPaid => s.additionalCostPaidForCard id
  | .defendingHeroControlsPermanent filter =>
    (s.combat.bind (·.links.find? (fun link => link.attack == some id))).any fun link =>
      link.targetsHero &&
        (if filter == CardFilter.gold then s.controlledGoldCount link.defender
         else s.visibleControlledPermanentCount link.defender filter) > 0
  | .xValueAtLeast minimum =>
    (s.zone .stack).contains id &&
      ((s.layerMeta.get? id.n).bind (·.variableResources)).any (fun amount => minimum ≤ amount)
  | .equippedCountGe filter minimum =>
    !base.types.contains .weapon &&
    ((s.zone .stack).contains id || (s.zone .combatChain).contains id) &&
      decide (minimum ≤ s.countMatchingEquippedCards base.controller filter)
  | .banishedForPlayMatches filter minimum =>
    decide (minimum ≤ (s.effectCostBanishedForCard id).countP (cardFaceMatches filter))
  | .receivedArcaneDamageThisTurn =>
    (((activationArenaZones s).flatMap s.zone).contains id || (s.zone .combatChain).contains id) &&
      s.arcaneDamageThisTurn.any fun damage =>
        damage.target == base.controller && damage.permanentTarget.isNone && damage.amount > 0
  | .playedInstantCardOnLink defending => s.playedInstantCardOnLink id base.controller defending
  | .defendingWeaponAttack =>
    s.combat.any fun chain =>
      chain.links.any (fun link => link.defending.contains id && link.attackLki.types.contains .weapon)
  | .defendingAttackActionCost resources => s.defendsAttackActionCost id resources
  | .playedFromArsenal =>
    s.stackPlayFromArsenal id || s.combat.any fun chain =>
      chain.links.any (fun link => link.attack == some id && link.playedFromArsenal)
  | .not_ (.sourceCounterLt .aim minimum) => decide (minimum ≤ obj.counterCount .aim)
  | .drewCardThisTurn => !base.types.contains .weapon && s.drewCardThisTurn.contains base.controller
  | .controlledTokenThisTurn token => s.tokensControlledThisTurn.contains (base.controller, token)
  | .auraActivityThisTurn =>
    s.auraActivityThisTurn.contains base.controller && !base.types.contains .weapon &&
      ((s.zone .stack).contains id || (s.zone .combatChain).contains id)
  | .auraActivityAtLeast minimum =>
    decide (minimum ≤ s.auraActivityCount base.controller) &&
      ((s.zone .stack).contains id || (s.zone .combatChain).contains id)
  | .playedFromBanished => s.playedCardFromBanished id
  | .playedFromOwnBanished => s.playedCardFromBanished id && obj.owner == base.controller
  | .attackEnteredOutsideHandOrArsenal => s.attackEnteredOutsideHandOrArsenal id
  | .cardEnteredBanishedThisTurn => s.cardsEnteredBanishedThisTurn.contains base.controller
  | .allyEnteredGraveyardThisTurn => s.alliesEnteredGraveyardThisTurn.contains base.controller
  | .and_ .sourceDefending .createdCardThisTurn =>
    s.isSourceDefending id && s.createdCardThisTurn base.controller
  | .createdCardThisTurn =>
    ((s.zone .stack).contains id || s.isSourceAttacking id) && s.createdCardThisTurn base.controller
  | .and_ .sourceDefending (.createdObjectThisTurn card) =>
    s.isSourceDefending id && s.objectsCreatedThisTurn.contains (base.controller, card)
  | .and_ .sourceDefending (.opposingBanishEntriesAtLeast minimum) =>
    s.isSourceDefending id && s.opposingBanishEntriesAtLeast base.controller minimum
  | .precedingAttackHasSupertype supertype => s.precedingAttackHasSupertype id supertype
  | .controlledChainLinksGe supertype minimum =>
    ((s.zone .stack).contains id || (s.zone .combatChain).contains id) &&
      decide (minimum ≤ s.controlledChainLinkCount base.controller supertype)
  | .precedingAttackHit =>
    (s.combat.bind (·.prevLinkOf? id)).any (·.hit)
  | .controlledNamedCardsGe name minimum =>
    ((s.zone .stack).contains id || (s.zone .combatChain).contains id) &&
      decide (minimum ≤ s.controlledNamedCardCount base.controller name)
  | .handCountEq count =>
    ((activationArenaZones s).flatMap s.zone).contains id && (s.zone (.player base.controller .hand)).length == count
  | .not_ (.zoneEmpty .controller .arsenal) =>
    ((s.zone .stack).contains id || s.isSourceAttacking id) &&
      decide (0 < (s.zone (.player base.controller .arsenal)).length)
  | .zoneEmpty .controller .deck =>
    s.isSourceAttacking id && (s.zone (.player base.controller .deck)).length == 0
  | .defendedByCardCountGe minimum =>
    s.combat.any fun chain => chain.links.any fun link =>
      link.attack == some id && minimum ≤ link.defending.countP (s.zone .combatChain).contains
  | .controlledGoldGe count =>
    (((activationArenaZones s).flatMap s.zone).contains id || (s.zone .combatChain).contains id) &&
      decide (count ≤ s.controlledGoldCount base.controller)
  | .controlledPermanentCountGe filter count =>
    decide (count ≤ s.visibleControlledPermanentCount base.controller filter) &&
      ((s.zone .stack).contains id || ((activationArenaZones s).flatMap s.zone).contains id)
  | .and_ (.controlledPermanentCountGe left a) (.controlledPermanentCountGe right b) =>
    ((activationArenaZones s).flatMap s.zone).contains id &&
      decide (a ≤ s.visibleControlledPermanentCount base.controller left) &&
      decide (b ≤ s.visibleControlledPermanentCount base.controller right)
  | .and_ .sourceAttacking (.controlledPermanentCountGe filter count) =>
    s.isSourceAttacking id && decide (count ≤ s.visibleControlledPermanentCount base.controller filter)
  | .and_ .sourceDefending (.controlledPermanentCountGe filter count) =>
    s.isSourceDefending id && decide (count ≤ s.visibleControlledPermanentCount base.controller filter)
  | .zoneCountGe .controller .pitch filter count =>
    let matching := (s.zone (.player base.controller .pitch)).countP fun id =>
      (s.objectFace? id).any (cardFaceMatches filter)
    decide (count ≤ matching) && !base.types.contains .weapon &&
      ((s.zone .stack).contains id || (s.zone .combatChain).contains id ||
        (base.types.contains .equipment && ((activationArenaZones s).flatMap s.zone).contains id))
  | .not_ (.zoneCountGe .controller .graveyard filter count) =>
    ((s.zone .stack).contains id || s.isSourceAttacking id) &&
      decide ((s.faceUpGraveyardContents base.controller).countP
        (fun card => (s.objectFace? card).any (cardFaceMatches filter)) < count)
  | .hitWithWeaponThisChain subtype =>
    s.combat.any (fun chain => chain.hitWithWeapon base.controller subtype) &&
      ((s.zone .stack).contains id || (s.combat.any fun chain =>
        chain.links.any (·.attack == some id)))
  | .playedOtherColorThisTurn color =>
    ((s.zone .stack).contains id || (s.zone .combatChain).contains id) &&
      s.playedOtherColorThisTurn base.controller color id
  | .playedSupertypeThisTurn supertype =>
    s.isSourceAttacking id && s.supertypesPlayedThisTurn.contains (base.controller, supertype)
  | .attackReactionUsedOnLink =>
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      (link.attack == some id || link.defending.contains id) && link.attackReactionUsed)
  | .attackReactionsAtLeast minimum =>
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      link.attack == some id && decide (minimum ≤ link.attackReactionCount))
  | .attackingMarkedHero =>
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      link.attack == some id && link.targetsHero && isPlayerMarked s link.defender)
  | .controllerInfected =>
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      link.attack == some id && s.isInfected base.controller)
  | .activeDefenderInfected =>
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      link.attack == some id && link.targetsHero && s.isInfected link.defender)
  | .transcendedThisTurn =>
    s.transcendedThisTurn.contains base.controller &&
      ((s.zone .stack).contains id || (s.zone .combatChain).contains id)
  | .chargedColorForPlay color => s.chargedColorForCard id == some color
  | .chargedThisTurn =>
    s.chargedThisTurn.contains base.controller &&
      ((s.zone .stack).contains id ||
        s.combat.any (fun chain => chain.links.any (·.attack == some id)))
  | .banishedSixPowerThisTurn =>
    s.banishedSixPowerThisTurn.contains base.controller &&
      ((s.zone .stack).contains id || (s.zone .combatChain).contains id)
  | .chainLinkAtLeast minimum =>
    s.combat.any fun chain =>
      chain.links.any (fun link => link.attack == some id && decide (minimum ≤ link.linkId.n))
  | .crowdResponseThisTurn response =>
    s.crowdResponsesThisTurn.contains (base.controller, response) &&
      ((s.zone .stack).contains id || (s.zone .combatChain).contains id)
  | .and_ .sourceDefending (.crowdResponseThisTurn response) =>
    s.isSourceDefending id && s.crowdResponsesThisTurn.contains (base.controller, response)
  | .and_ .sourceAttacking (.crowdResponseThisTurn response) =>
    s.isSourceAttacking id && s.crowdResponsesThisTurn.contains (base.controller, response)
  | .boostedThisTurn count =>
    decide (count ≤ s.boostsThisTurn.count base.controller) &&
      ((s.zone .stack).contains id || s.combat.any (fun chain => chain.links.any (·.attack == some id)))
  | .createdObjectThisTurn card =>
    s.objectsCreatedThisTurn.contains (base.controller, card) &&
      ((s.zone .stack).contains id || ((activationArenaZones s).flatMap s.zone).contains id)
  | .intimidatedOpponentThisTurn =>
    s.intimidatedOpponentsThisTurn.contains base.controller &&
      ((s.zone .stack).contains id || (s.zone .combatChain).contains id)
  | .attacksReceivedThisTurn minimum =>
    ((activationArenaZones s).flatMap s.zone).contains id &&
      decide (minimum ≤ s.attackRecipientsThisTurn.count base.controller)
  | .itemDestroyedThisTurn =>
    s.itemsDestroyedThisTurn.contains base.controller &&
      ((s.zone .stack).contains id || (s.zone .combatChain).contains id)
  | .discardedSixPowerThisTurn =>
    base.types.contains .action && s.discardedSixPowerThisTurn.contains base.controller &&
      ((s.zone .stack).contains id || s.combat.any (fun chain => chain.links.any (·.attack == some id)))
  | .pitchedMatchingThisTurn filter =>
    ((activationArenaZones s).flatMap s.zone).contains id && s.pitchedMatchingThisTurn base.controller filter
  | .not_ (.pitchedMatchingThisTurn filter) =>
    ((activationArenaZones s).flatMap s.zone).contains id && !s.pitchedMatchingThisTurn base.controller filter
  | .lastDiscardedMatches filter =>
    (s.discardedCardForPlay id).any (cardFaceMatches filter)
  | .nonAttackActionPlayedThisTurn =>
    s.nonAttackActionsThisTurn.contains base.controller &&
      s.combat.any fun chain => chain.links.any (·.attack == some id)
  | .dealtDamageToDefendingHeroThisTurn => s.attackControllerDamagedDefendingHero id
  | .dealtArcaneDamageThisTurn opposingHeroOnly =>
    ((s.zone .stack).contains id || ((activationArenaZones s).flatMap s.zone).contains id) &&
      s.hasDealtArcaneDamage base.controller opposingHeroOnly
  | _ => false

/-- Materialize a face's self-scoped static modifiers using the supplied condition evaluator (CR 6.2.3). -/
def materializeConditionalSelfStatics (id : ObjId) (obj : Object) (face : CardFace)
    (effects : List ContinuousEffect) (isAttacking : Unit → Bool)
    (applies : DerivedChars → Condition → Bool) (banishedForPlay : List CardFace) : List ContinuousEffect :=
  let materialize : Ability → Option (Condition × EffectOp) := fun
    | .static_ (some condition@(.equippedCountGe _ _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.equippedCountGe _ _)) .self_ (.addDefense (.const amount)) =>
      some (condition, EffectOp.addDefense amount)
    | .static_ (some condition@(.equippedCountGe _ _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some .lessLifeThanOpponent) .self_ (.addDefense (.const amount)) =>
      some (Condition.lessLifeThanOpponent, EffectOp.addDefense amount)
    | .static_ (some .receivedArcaneDamageThisTurn) .self_ (.addDefense (.const amount)) =>
      some (.receivedArcaneDamageThisTurn, .addDefense amount)
    | .static_ (some condition@(.publicBanishedSupertypeCountGe _ _)) .self_ (.addDefense (.const amount)) =>
      some (condition, EffectOp.addDefense amount)
    | .static_ (some .additionalCostPaid) .self_ (.grantKeyword keyword) =>
      some (Condition.additionalCostPaid, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.defendingHeroControlsPermanent _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.xValueAtLeast _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some .additionalCostPaid) .self_ (.addPower (.const amount)) =>
      some (Condition.additionalCostPaid, EffectOp.addPower amount)
    | .static_ (some .defendingWeaponAttack) .self_ (.addDefense (.const amount)) =>
      some (Condition.defendingWeaponAttack, EffectOp.addDefense amount)
    | .static_ (some condition@(.defendingAttackActionCost _)) .self_ (.addDefense (.const amount)) =>
      some (condition, EffectOp.addDefense amount)
    | .static_ (some condition@(.playedInstantCardOnLink _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.playedInstantCardOnLink _)) .self_ (.addDefense (.const amount)) =>
      some (condition, EffectOp.addDefense amount)
    | .static_ (some condition@(.playedInstantCardOnLink _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some .lessLifeThanOpponent) .self_ (.grantKeyword keyword) =>
      some (Condition.lessLifeThanOpponent, EffectOp.grantKeyword keyword)
    | .static_ (some .playedFromArsenal) .self_ (.grantKeyword keyword) =>
      some (Condition.playedFromArsenal, EffectOp.grantKeyword keyword)
    | .static_ (some (condition@(.defendedByCardCountGe _))) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some (condition@(.zoneEmpty .controller .deck))) .self_ (.addPower (.const amount))
    | .static_ (some (condition@(.not_ (.zoneEmpty .controller .arsenal)))) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some .playedFromArsenal) .self_ (.addPower (.const amount)) =>
      some (Condition.playedFromArsenal, EffectOp.addPower amount)
    | .static_ (some condition@(.not_ (.sourceCounterLt .aim _))) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.not_ (.sourceCounterLt .aim _))) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some .auraActivityThisTurn) .self_ (.addPower (.const amount)) =>
      some (Condition.auraActivityThisTurn, EffectOp.addPower amount)
    | .static_ (some .auraActivityThisTurn) .self_ (.grantKeyword keyword) =>
      some (Condition.auraActivityThisTurn, EffectOp.grantKeyword keyword)
    | .static_ (some (condition@(.auraActivityAtLeast _))) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some (condition@(.auraActivityAtLeast _))) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some .playedFromBanished) .self_ (.addPower (.const amount)) =>
      some (Condition.playedFromBanished, EffectOp.addPower amount)
    | .static_ (some .playedFromOwnBanished) .self_ (.addPower (.const amount)) =>
      some (Condition.playedFromOwnBanished, EffectOp.addPower amount)
    | .static_ (some .attackEnteredOutsideHandOrArsenal) .self_ (.addPower (.const amount)) =>
      some (Condition.attackEnteredOutsideHandOrArsenal, EffectOp.addPower amount)
    | .static_ (some .playedFromBanished) .self_ (.grantKeyword keyword) =>
      some (Condition.playedFromBanished, EffectOp.grantKeyword keyword)
    | .static_ (some .playedFromOwnBanished) .self_ (.grantKeyword keyword) =>
      some (Condition.playedFromOwnBanished, EffectOp.grantKeyword keyword)
    | .static_ (some .cardEnteredBanishedThisTurn) .self_ (.grantKeyword keyword) =>
      some (Condition.cardEnteredBanishedThisTurn, EffectOp.grantKeyword keyword)
    | .static_ (some .cardEnteredBanishedThisTurn) .self_ (.addPower (.const amount)) =>
      if isAttacking () then
        some (Condition.cardEnteredBanishedThisTurn, EffectOp.addPower amount)
      else none
    | .static_ (some condition@(.precedingAttackHasSupertype _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.precedingAttackHasSupertype _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.controlledChainLinksGe _ _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.controlledChainLinksGe _ _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some .precedingAttackHit) .self_ (.addPower (.const amount)) =>
      some (Condition.precedingAttackHit, EffectOp.addPower amount)
    | .static_ (some (condition@(.controlledPermanentCountGe _ _))) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.controlledPermanentCountGe _ _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.controlledGoldGe _)) .self_ (.addDefense (.const amount))
    | .static_ (some condition@(.handCountEq _)) .self_ (.addDefense (.const amount))
    | .static_ (some condition@(.controlledPermanentCountGe _ _)) .self_ (.addDefense (.const amount)) =>
      some (condition, EffectOp.addDefense amount)
    | .static_ (some condition@(.controlledTokenThisTurn _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.controlledTokenThisTurn _)) .self_ (.addDefense (.const amount)) =>
      some (condition, EffectOp.addDefense amount)
    | .static_ (some condition@(.controlledTokenThisTurn _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some .allyEnteredGraveyardThisTurn) .self_ (.addDefense (.const amount)) =>
      some (.allyEnteredGraveyardThisTurn, .addDefense amount)
    | .static_ (some condition@(.and_ (.controlledPermanentCountGe _ _) (.controlledPermanentCountGe _ _)))
        .self_ (.addDefense (.const amount)) =>
      some (condition, EffectOp.addDefense amount)
    | .static_ (some condition@(.and_ .sourceAttacking (.controlledPermanentCountGe _ _)))
        .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.and_ .sourceDefending (.controlledPermanentCountGe _ _)))
        .self_ (.addDefense (.const amount)) =>
      some (condition, EffectOp.addDefense amount)
    | .static_ (some condition@(.zoneCountGe .controller .pitch _ _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.not_ (.zoneCountGe .controller .graveyard _ _)))
        .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.hitWithWeaponThisChain _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.hitWithWeaponThisChain _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.zoneCountGe .controller .pitch _ _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.zoneCountGe .controller .pitch _ _)) .self_ (.addDefense (.const amount)) =>
      some (condition, EffectOp.addDefense amount)
    | .static_ (some condition@(.playedOtherColorThisTurn _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.playedOtherColorThisTurn _)) .self_ (.addDefense (.const amount)) =>
      some (condition, .addDefense amount)
    | .static_ (some .createdCardThisTurn) .self_ (.grantKeyword keyword) =>
      some (.createdCardThisTurn, .grantKeyword keyword)
    | .static_ (some .createdCardThisTurn) .self_ (.addPower (.const amount)) =>
      some (.createdCardThisTurn, .addPower amount)
    | .static_ (some condition@(.and_ .sourceDefending .createdCardThisTurn))
        .self_ (.addDefense (.const amount)) => some (condition, .addDefense amount)
    | .static_ (some condition@(.and_ .sourceDefending (.createdObjectThisTurn _)))
        .self_ (.addDefense (.const amount)) => some (condition, .addDefense amount)
    | .static_ (some condition@(.and_ .sourceDefending (.opposingBanishEntriesAtLeast _)))
        .self_ (.addDefense (.const amount)) => some (condition, .addDefense amount)
    | .static_ (some condition@(.playedOtherColorThisTurn _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.playedSupertypeThisTurn _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some .drewCardThisTurn) .self_ (.addPower (.const amount)) =>
      some (Condition.drewCardThisTurn, EffectOp.addPower amount)
    | .static_ (some .drewCardThisTurn) .self_ (.grantKeyword keyword) =>
      some (Condition.drewCardThisTurn, EffectOp.grantKeyword keyword)
    | .static_ (some .attackReactionUsedOnLink) .self_ (.addDefense (.const amount)) =>
      some (Condition.attackReactionUsedOnLink, EffectOp.addDefense amount)
    | .static_ (some .attackReactionUsedOnLink) .self_ (.addPower (.const amount)) =>
      some (Condition.attackReactionUsedOnLink, EffectOp.addPower amount)
    | .static_ (some condition@(.attackReactionsAtLeast _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some .attackingMarkedHero) .self_ (.addPower (.const amount)) =>
      some (Condition.attackingMarkedHero, EffectOp.addPower amount)
    | .static_ (some condition@(.controllerInfected)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.activeDefenderInfected)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.controllerInfected)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.activeDefenderInfected)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some .transcendedThisTurn) .self_ (.grantKeyword keyword) =>
      some (Condition.transcendedThisTurn, EffectOp.grantKeyword keyword)
    | .static_ (some .transcendedThisTurn) .self_ (.addPower (.const amount)) =>
      some (Condition.transcendedThisTurn, EffectOp.addPower amount)
    | .static_ (some condition@(.chargedColorForPlay _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.chargedColorForPlay _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some .chargedThisTurn) .self_ (.addPower (.const amount)) =>
      some (Condition.chargedThisTurn, EffectOp.addPower amount)
    | .static_ (some .chargedThisTurn) .self_ (.grantKeyword keyword) =>
      some (Condition.chargedThisTurn, EffectOp.grantKeyword keyword)
    | .static_ (some .banishedSixPowerThisTurn) .self_ (.grantKeyword keyword) =>
      some (Condition.banishedSixPowerThisTurn, EffectOp.grantKeyword keyword)
    | .static_ (some .banishedSixPowerThisTurn) .self_ (.addPower (.const amount)) =>
      some (Condition.banishedSixPowerThisTurn, EffectOp.addPower amount)
    | .static_ (some condition@(.controlledNamedCardsGe _ _)) .self_ (.grantKeyword keyword)
    | .static_ (some condition@(.chainLinkAtLeast _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.controlledNamedCardsGe _ _)) .self_ (.addPower (.const amount))
    | .static_ (some condition@(.chainLinkAtLeast _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some .lessGoldThanOpponent) .self_ (.addPower (.const amount)) =>
      some (Condition.lessGoldThanOpponent, .addPower amount)
    | .static_ (some .lessGoldThanOpponent) .self_ (.grantKeyword keyword) =>
      some (Condition.lessGoldThanOpponent, .grantKeyword keyword)
    | .static_ (some condition@(.crowdResponseThisTurn _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.crowdResponseThisTurn _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.and_ .sourceDefending (.crowdResponseThisTurn _)))
        .self_ (.addDefense (.const amount)) => some (condition, .addDefense amount)
    | .static_ (some condition@(.and_ .sourceAttacking (.crowdResponseThisTurn _)))
        .self_ (.multiplyBasePower factor) => some (condition, .scaleBasePower factor 1)
    | .static_ (some .anotherWeaponGainedGoAgain) .self_ (.grantKeyword keyword) =>
      some (.anotherWeaponGainedGoAgain, .grantKeyword keyword)
    | .static_ (some .intimidatedOpponentThisTurn) .self_ (.grantKeyword keyword) =>
      some (.intimidatedOpponentThisTurn, .grantKeyword keyword)
    | .static_ (some .intimidatedOpponentThisTurn) .self_ (.addPower (.const amount)) =>
      some (.intimidatedOpponentThisTurn, .addPower amount)
    | .static_ (some condition@(.boostedThisTurn _)) .self_ (.addPower (.const amount)) =>
      some (condition, .addPower amount)
    | .static_ (some condition@(.createdObjectThisTurn _)) .self_ (.grantKeyword keyword) =>
      some (condition, .grantKeyword keyword)
    | .static_ (some condition@(.attacksReceivedThisTurn _)) .self_ (.addDefense (.const amount)) =>
      some (condition, EffectOp.addDefense amount)
    | .static_ (some .itemDestroyedThisTurn) .self_ (.grantKeyword keyword) =>
      some (Condition.itemDestroyedThisTurn, EffectOp.grantKeyword keyword)
    | .static_ (some .itemDestroyedThisTurn) .self_ (.addPower (.const amount)) =>
      some (Condition.itemDestroyedThisTurn, EffectOp.addPower amount)
    | .static_ (some .discardedSixPowerThisTurn) .self_ (.grantKeyword keyword) =>
      some (Condition.discardedSixPowerThisTurn, EffectOp.grantKeyword keyword)
    | .static_ (some .discardedSixPowerThisTurn) .self_ (.addPower (.const amount)) =>
      some (Condition.discardedSixPowerThisTurn, EffectOp.addPower amount)
    | .static_ (some condition@(.pitchedMatchingThisTurn _)) .self_ (.grantKeyword keyword)
    | .static_ (some condition@(.not_ (.pitchedMatchingThisTurn _))) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.lastDiscardedMatches _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.banishedForPlayMatches _ _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | .static_ (some condition@(.banishedForPlayMatches _ _)) .self_ (.addPower (.banishedForPlayCount filter base)) =>
      some (condition, EffectOp.addPower (base + Int.ofNat (banishedForPlay.countP (cardFaceMatches filter))))
    | .static_ (some condition@(.banishedForPlayMatches _ _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some .nonAttackActionPlayedThisTurn) .self_ (.grantKeyword keyword) =>
      some (Condition.nonAttackActionPlayedThisTurn, EffectOp.grantKeyword keyword)
    | .static_ (some .dealtDamageToDefendingHeroThisTurn) .self_ (.grantKeyword keyword) =>
      some (Condition.dealtDamageToDefendingHeroThisTurn, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.dealtArcaneDamageThisTurn _)) .self_ (.grantKeyword keyword) =>
      some (condition, EffectOp.grantKeyword keyword)
    | .static_ (some condition@(.dealtArcaneDamageThisTurn _)) .self_ (.addDefense (.const amount)) =>
      some (condition, .addDefense amount)
    | .static_ (some condition@(.dealtArcaneDamageThisTurn _)) .self_ (.addPower (.const amount)) =>
      some (condition, EffectOp.addPower amount)
    | _ => none
  let modifiers := face.abilities.zipIdx.filterMap fun (ability, index) =>
    (materialize ability).map (·, index)
  if modifiers.isEmpty then []
  else
    let base := evalCharacteristics effects obj face id
    if base.abilitiesLost then []
    else
      let enabled := modifiers.filterMap fun ((condition, op), index) =>
        let functionsFaceDown := match condition with
          | .controlledTokenThisTurn _ => true
          | _ => false
        if (!obj.faceDown || functionsFaceDown) && applies base condition then some (op, index) else none
      let firstId := effects.foldl (fun next effect => max next (effect.id + 1)) 0
      enabled.zipIdx.map fun ((op, ability), index) =>
        { id := firstId + index
          source := id
          controller := base.controller
          printedAbilityIndex := some ability
          target := .obj id
          op := op
          duration := .whileSourceInArena
          timestamp := obj.timestamp }

/-- Materialize supported self-scoped conditional static modifiers (CR 1.7.4, 6.2.3). -/
def conditionalSelfStaticEffects (s : GameState) (id : ObjId) (obj : Object)
    (face : CardFace) (effects : List ContinuousEffect) : List ContinuousEffect :=
  let isAttacking (_ : Unit) : Bool :=
    (s.zone .combatChain).contains id && (s.combat.any fun chain => chain.links.any (·.attack == some id))
  materializeConditionalSelfStatics id obj face effects isAttacking (s.conditionalSelfStaticApplies id obj)
    (s.effectCostBanishedForCard id)

/-- Apply keywords granted by tokens underneath this object (CR 3.0.14, 8.4.5). -/
def materialKeywords (s : GameState) (object : Object) : List KeywordInst :=
  if object.faceDown then [] else
    object.tokenMaterials.flatMap fun id =>
      (((s.cards.find? id).map (·.front.abilities)).getD []).filterMap fun
        | .static_ none .self_ (.materialKeyword keyword) => some keyword
        | _ => none

/-- Material abilities on physical sub-cards give their current top-card continuous effects. -/
def physicalMaterialEffects (s : GameState) (host : ObjId) (object : Object) (name : Unit → String) :
    List ContinuousEffect :=
  if object.faceDown then [] else
    (allPlayers s.playerCount).flatMap fun owner =>
      (s.zone (.player owner .subcards)).flatMap fun material =>
        match s.obj? material with
        | some card =>
          if card.subCardOf != some host || card.faceDown then [] else
          let abilities := ((card.kind.cardId?.bind s.cards.find?).map (·.front.abilities)).getD []
          abilities.filterMap fun ability =>
            let op : Option EffectOp := match ability with
              | .static_ none .self_ (.materialKeyword keyword) => some (.grantKeyword keyword)
              | .static_ none .self_ (.materialKeywordUnlessNamed keyword excluded) =>
                if name () == excluded then none else some (.grantKeyword keyword)
              | .static_ none .self_ (.materialPower amount) => some (.addPower amount)
              | _ => none
            op.map fun op => {
              id := material.n, source := material, controller := object.controller, op
              target := .obj host, duration := .whileSourceInArena, timestamp := card.timestamp }
        | none => []

/-- Read keyword losses granted to owned cards by a functional hero during the end phase. -/
def ownedEndPhaseKeywordLosses (s : GameState) (owner : PlayerId) : List KeywordInst :=
  if s.phase != .endPhase || !s.banishedSixPowerThisTurn.contains owner then [] else
    (s.zone (.player owner .hero)).flatMap fun id =>
      match s.obj? id, s.copiableObjectFace? id with
      | some hero, some face =>
        let live := evalCharacteristics s.activeEffects hero face id
        if hero.faceDown || live.abilitiesLost || live.controller != owner ||
            !live.types.contains .hero then []
        else face.abilities.filterMap fun
          | .static_ (some .banishedSixPowerThisTurn) .self_ (.loseOwnedKeywordAtEndPhase keyword) =>
            some keyword
          | _ => none
      | _, _ => []

/-- A public static ability can grant a keyword to equipment based on its derived defense. -/
def installedEquipmentDefenseKeywords (s : GameState) (controller : PlayerId)
    (defense : Int) : List KeywordInst :=
  ((activationArenaZones s).flatMap s.zone).flatMap fun source =>
    (s.installedStaticModifiers source).filterMap fun
      | (player, _, .self_, .giveEquipmentKeywordAtDefense keyword minimum) =>
        if player == controller && minimum ≤ defense then some keyword else none
      | _ => none

/-- Whether an active player restriction removes and prohibits this keyword on their attacks. -/
def attackKeywordDenied (s : GameState) (p : PlayerId) (keyword : KeywordInst) : Bool :=
  s.activeEffects.any fun effect =>
    effect.target == .player p && effect.op == .denyAttackKeyword keyword && !effect.waitsForNextTurn

/-- Derive the live defense restriction for a card on the same link as an active source of it. -/
def defendingDefenseRestrictions (s : GameState) (defender : ObjId) : List ContinuousEffect :=
  (s.combat.map (·.links)).getD [] |>.filterMap fun link => do
    if !link.defending.contains defender then none else
    let attack ← link.attack
    if !(s.zone .combatChain).contains attack then none else
    let object ← s.obj? attack
    let face ← s.objectFace? attack
    if object.faceDown || (evalCharacteristics s.activeEffects object face attack).abilitiesLost ||
        !(face.abilities ++ link.grantedAbilities).contains (.static_ none .self_ .forbidDefendersDefenseGain)
    then none
    else some {
      id := 0, source := attack, target := .obj defender, controller := link.attacker
      op := .cantGainDefense, timestamp := object.timestamp }

/-- Find the attack that precedes this card's attack, or the current attack for a card outside the chain. -/
def precedingPowerGainLink? (s : GameState) (id : ObjId) : Option ChainLink := do
  let chain ← s.combat
  if chain.links.any (·.attack == some id) then chain.prevLinkOf? id else chain.activeLink?

/-- Read a preceding attack's live name, with captured names if the attack has left the chain. -/
def precedingPowerGainAttackNamed (s : GameState) (id : ObjId) (name : String) : Bool :=
  (s.precedingPowerGainLink? id).any fun link =>
    let source := link.attackSource.or link.attack
    if source.any (s.zone .combatChain).contains then source.any (fun attack => s.liveAttackNameMatches attack name)
    else (if link.attackLki.names.isEmpty then [link.attackLki.name] else link.attackLki.names).contains name

/-- Printed effects of a face-up card that replace its individual power gains. -/
def printedPowerGainBonus (s : GameState) (id : ObjId) (face : CardFace) : Nat :=
  face.abilities.foldl (fun total ability => match ability with
    | .static_ (some (.prevChainLinkNamed name)) .self_ mod =>
      match mod.powerGainReplacementAmount? with
      | some amount => if s.precedingPowerGainAttackNamed id name then total + amount else total
      | none => total
    | _ => total) face.printedPowerGainBonus.toNat

/-- Derive an object's characteristics before applying restrictions on its current attack. -/
def characteristicsBeforeAttackKeywordDenial (s : GameState) (id : ObjId)
    (proxyEffects : List ContinuousEffect := []) (attackProxy : Option ObjId := none) : Option DerivedChars :=
  match s.obj? id, s.declaredCardDefOf? id with
  | some o, some c =>
    let face := match o.faceState with
      | .front => c.front
      | .back => c.back.getD c.front
    let copied := s.copiedObjectFace? id
    let face := (o.animatedAllyFace? s.turn).getD (copied.getD face)
    let face := s.withPublicFaceUpTalents id
      (s.withModularSubtype id (s.withOwnedBasePropertyLoss o (s.propertyStaticFace o face id)))
    let face := s.gainedChainAbilities id face
    let face := { face with keywords := face.keywords ++ s.materialKeywords o }
    let classes := (s.ownedCardHeroClassGrants o).map fun (effect, supertypes) =>
      { effect with target := .obj id, op := .addSupertypes supertypes }
    let ownedEffects := if o.kind.isCard then s.installedOwnedCardEffects o.owner id else []
    let attack := attackProxy.getD id
    let attackOnStack := (s.zone .stack).contains attack
    let effects := (s.activeEffects.filterMap fun effect =>
      match effect.target, effect.op with
      | _, .grantOwnedCardHeroClass => none
      | .weaponAttacks weapon, .addPower _ =>
        if attackProxy.isSome && attackOnStack && weapon == id then some { effect with target := .obj id }
        else some effect
      | .obj target, .copyFace _ =>
        if target == id && copied.isSome then none else some effect
      | .matchingOwnedCard owner filter, _ =>
        if o.owner == owner && o.kind.isCard then
          some { effect with target := .matchingAllCards filter }
        else none
      | .matchingControlledCard _ filter, _ =>
        let eligible := o.kind.isCard || (filter.types.contains .weapon && o.kind.cardId?.isSome)
        if !o.faceDown && eligible &&
          ((s.zone .stack).contains id || ((activationArenaZones s).flatMap s.zone).contains id) then
          some effect else none
      | .matchingOpposingCards _ _, _ =>
        if !o.faceDown && o.kind.isCard &&
          ((s.zone .stack).contains id || ((activationArenaZones s).flatMap s.zone).contains id) then
          some effect else none
      | .playerAttacks player, .cantGainAttackActionPower =>
        if s.isAttackDamageSource id then
          some { effect with target := .matching (ctrl := some player) }
        else none
      | .attackingCards _ _, _ =>
        if s.isSourceAttacking id && o.kind.isCard then some effect else none
      | .attackDefenders attack filter, _ => do
        let link ← s.combat.bind CombatChain.activeLink?
        if link.attack == some attack && link.defending.contains id && o.kind.isCard then
          some { effect with target := .matchingAllCards filter } else none
      | .matchingDefenders _, _ | .controlledDefenders _ _, _ =>
        if o.kind.isCard && s.isSourceDefending id then some effect else none
      | .player player, _ =>
        if effect.op == .cantGainAttackActionPower &&
          !(effect.duration == .thisActionPhase && s.phase == .actionPhase && s.active == some player)
        then none else some effect
      | _, _ => some effect) ++ classes ++ ownedEffects ++ s.arenaCombatEffects id ++ s.boundPermanentPowerEffects id ++ s.defendingDefenseRestrictions id
    let projected := s.otherAttackBasePowerEffects id ++ proxyEffects
    let effects := if projected.isEmpty then effects else
      let nextId := effects.foldl (fun n effect => max n (effect.id + 1)) 0
      effects ++ projected.zipIdx.map fun (effect, i) => { effect with id := nextId + i }
    let name (_ : Unit) := (evalCharacteristics effects o face id).name
    let materials := s.physicalMaterialEffects id o name
    let link := s.combat.bind fun chain => chain.links.find? (fun link => link.attack == some attack)
    let reductions := (link.map (·.continuousPowerReductions)).getD []
    let bonuses := (s.continuousPowerGainBonuses.lookup attack).getD []
    let publicFace := s.hasPublicFace id
    let bonus := if publicFace then Int.ofNat (s.printedPowerGainBonus id face) else 0
    let announcedAttack := !o.faceDown && attackOnStack &&
      (attackProxy.isSome || (face.hasType .action && face.hasSubtype .attack) ||
        (s.config.smashPalace && face.hasType .event && face.playEffect.any (·.palaceAttackAllHeroes)))
    let observe := link.isSome || announcedAttack || face.hasType .weapon || !bonuses.isEmpty ||
      (publicFace && face.hasPrintedPowerGainReplacement)
    let chars := evalCharacteristics (effects ++ s.conditionalSelfStaticEffects id o face effects ++ materials)
      o face id observe reductions bonuses (some bonus)
    let chars := if o.kind.cardId?.isSome && !chars.types.contains .equipment &&
        s.suppressesOwnedNonEquipmentAbilities o.owner then { chars with abilitiesLost := true, keywords := [] }
      else chars
    let chars := if !o.faceDown && !chars.abilitiesLost && face.hasFixedCombatValues then
      { chars with
        baseCost := face.cost, cost := face.cost, basePower := face.power, power := face.power
        baseDefense := face.defense, defense := face.defense, powerLocked := true, fixedCombatValues := true
        continuousPowerGains := [], observedContinuousPowerBonuses := [] }
      else chars
    let chars := if s.isSourceAttacking id then
      let tags := s.chainAttackSupertypes chars.controller
      { chars with supertypes := tags.foldl (fun current tag => insertUnique tag current) chars.supertypes }
      else chars
    let chars := if o.kind.cardId?.isSome && s.losesOwnedNames o.owner then
      { chars with name := "", names := [] }
      else chars
    let hasOmensSpellvoid := s.config.usesOmensOfArcana && !o.faceDown && !chars.abilitiesLost &&
      chars.types.contains .token && chars.name == "Lightning Flow" &&
      ((activationArenaZones s).flatMap s.zone).contains id
    let chars := if hasOmensSpellvoid then { chars with keywords := chars.keywords ++ [.spellvoid 1] }
      else chars
    let chars := if o.kind.isCard && !o.faceDown && chars.types.contains .equipment then
      let gained := chars.defense.toList.flatMap (s.installedEquipmentDefenseKeywords chars.controller)
      { chars with keywords := gained.foldl (fun current keyword => insertUnique keyword current) chars.keywords }
      else chars
    let lost := if o.kind.isCard then s.ownedEndPhaseKeywordLosses o.owner else []
    let chars := { chars with keywords := if lost.isEmpty then chars.keywords
        else chars.keywords.filter (!lost.contains ·) }
    if s.ownedCardGoAgainDenied id || (chars.types.contains .action &&
        (s.hasActionPhaseEffect chars.controller .cantGainGoAgain ||
          (o.kind.isCard && !chars.subtypes.contains .attack && chars.keywords.contains .goAgain &&
            nonAttackActionGoAgainDenied s))) then
      some { chars with keywords := chars.keywords.filter (· != .goAgain) }
    else some chars
  | _, _ => none

/-- Keywords a continuous effect denies to this exact attack, following it from the stack. -/
def attackObjectKeywordDenials (s : GameState) (id : ObjId) : List KeywordInst :=
  let specific := s.activeEffects.filterMap fun effect =>
    if effect.waitsForNextTurn || effect.target != .playTrackedCard id then none else
    match effect.op with
    | .denyAttackKeyword keyword => some keyword
    | _ => none
  if s.ownedCardGoAgainDenied id then insertUnique .goAgain specific else specific

/-- Evaluate the 8-stage derived characteristics of object `id` in state `s` (CR 6.3.2). -/
def characteristics (s : GameState) (id : ObjId) : Option DerivedChars :=
  let denied := s.attackObjectKeywordDenials id
  let chars := (s.characteristicsBeforeAttackKeywordDenial id).map fun live =>
    if denied.isEmpty then live else { live with keywords := live.keywords.filter (!denied.contains ·) }
  if s.combat.any (fun chain => chain.links.any (·.attack == some id)) then
    chars.map fun live =>
      { live with keywords := live.keywords.filter (!s.attackKeywordDenied live.controller ·) }
  else chars

/-- Apply the affected face-up card's printed replacements to one independent power gain. -/
def printedPowerGainAdjustment (s : GameState) (target : ObjId) (delta : Int) : Int :=
  if delta ≤ 0 || (s.obj? target).any (·.faceDown) then delta
  else ((s.characteristics target).map (·.adjustPositivePowerGain delta)).getD delta

/-- Check current attacks, excluding earlier attacks whose cards have left the chain. -/
def controlsAttackWithSupertype (s : GameState) (player : PlayerId) (supertype : Supertype) : Bool :=
  s.combat.any fun chain => chain.links.any fun link =>
    let live := (link.attackSource.bind s.characteristics).or (link.attack.bind s.characteristics)
    (live.map (·.controller)).getD link.attacker == player &&
      link.attack.any (s.zone .combatChain).contains && s.linkHasSupertype link supertype

/-- Remember the current controller at the actual entry of an Aura with a holo counter. -/
def recordHoloAuraEntry (s : GameState) (destination : Zone) (card : ObjId) (entering : Bool := true) : GameState :=
  let controller : Option PlayerId := match destination with
    | .player _ .permanent =>
      let hasHolo := (s.obj? card).any (fun (obj : Object) =>
        !obj.faceDown && decide (0 < obj.counterCount (.named "holo")))
      if entering && (s.phase != Fab.Phase.setup) && hasHolo then
        (s.characteristics card).bind fun live =>
          if live.subtypes.contains .aura then some live.controller else none
      else none
    | _ => none
  { s with holoAuraEnteredThisTurn :=
      (controller.map (fun player => insertUnique player s.holoAuraEnteredThisTurn)).getD s.holoAuraEnteredThisTurn }

/-- An equipment card with live Cloaked is equipped face down (CR 8.3.36). -/
def equipmentEquipsFaceDown (s : GameState) (id : ObjId) : Bool :=
  (s.characteristics id).any fun face =>
    face.types.contains .equipment && !face.abilitiesLost && face.keywords.contains .cloaked

/-- Read a card face with its live power for effects that compare the current value. -/
def objectFaceWithLivePower? (s : GameState) (id : ObjId) : Option CardFace := do
  let face ← s.objectFace? id
  return (s.characteristics id).map (fun chars => { face with power := chars.power }) |>.getD face

/-- Read the current face during an explicit reveal, including public talents and live power. -/
def revealedObjectFace? (s : GameState) (id : ObjId) : Option CardFace :=
  (s.objectFaceWithLivePower? id).map CardFace.withFaceUpTalents

/-- Whether a public functional source in the arena has an unconditional static modifier. -/
def hasArenaStaticModifier (s : GameState) (predicate : ContinuousMod → Bool) : Bool :=
  ((activationArenaZones s).flatMap s.zone).any fun source =>
    (s.obj? source).any (fun object => !object.faceDown) &&
    ((s.objectFace? source).any fun face => face.abilities.any fun
      | .static_ none .self_ modifier => predicate modifier
      | _ => false) &&
    (s.characteristics source).any (fun chars => !chars.abilitiesLost)

/-- An arena prohibition affects card-library effects for all heroes. -/
def drawRevealSearchProhibited (s : GameState) : Bool :=
  s.hasArenaStaticModifier (· == .forbidEffectDrawRevealSearch)

/-- The player's number of arsenal zones, including live grants from arena cards (CR 3.3). -/
def arsenalCapacity (s : GameState) (p : PlayerId) : Nat :=
  let arsenal := s.zone (.player p .arsenal)
  if !arsenal.any (fun id => (s.obj? id).any (!·.faceDown)) then 1 else
    1 + ((activationArenaZones s).flatMap s.zone).countP fun id =>
      (s.obj? id).any (!·.faceDown) &&
        ((s.objectFace? id).any fun face =>
          face.abilities.contains (.static_ none .self_ .extraArsenalWithFaceUpCard)) &&
        (s.characteristics id).any (fun chars => chars.controller == p && !chars.abilitiesLost)

/-- Whether at least one of the player's arsenal zones is empty (CR 3.3.2a). -/
def hasArsenalSpace (s : GameState) (p : PlayerId) : Bool :=
  (s.zone (.player p .arsenal)).length < s.arsenalCapacity p

/-- Count equipment under a player's control, including equipment still defending on a chain. -/
def controlledEquipmentCount (s : GameState) (p : PlayerId) : Nat :=
  ((activationArenaZones s).flatMap s.zone).countP fun id =>
    (s.characteristics id).any (fun chars => chars.types.contains .equipment && chars.controller == p)

/-- Freeze is a public rules restriction on the same object, even for a face-down arsenal card. -/
def isFrozen (s : GameState) (id : ObjId) : Bool :=
  (s.obj? id).isSome && s.activeEffects.any fun effect =>
    effect.target == .obj id && effect.op == .freeze && !effect.waitsForNextTurn &&
      (effect.duration != .whileSourceInArena || ((activationArenaZones s).flatMap s.zone).contains effect.source)

/-- Opposing auras currently freezing this player's arsenal based on public arena objects. -/
def arsenalFreezeSources (s : GameState) (player : PlayerId) : List ObjId :=
  let installed := (installedArenaZones s).flatMap s.zone
  let attacking := (s.combat.toList.flatMap (·.links)).filterMap fun link =>
    link.attackSource.filter fun id => link.attackSourceOrigin.any Zone.isArena &&
      (s.zone .combatChain).contains id
  let permanents := installed ++ s.equippedCardIds player ++ attacking
  let exposed := permanents.any fun id =>
    (s.characteristics id).any fun chars =>
      chars.controller == player && (s.isFrozen id ||
        (chars.name == "Frostbite" && (s.obj? id).any (!·.faceDown)))
  if !exposed then [] else ((activationArenaZones s).flatMap s.zone).filter fun source =>
    (s.obj? source).any (!·.faceDown) &&
      (s.characteristics source).any (fun chars => chars.controller != player && !chars.abilitiesLost) &&
      (s.objectFace? source).any fun face =>
        face.abilities.contains (.static_ none .self_ .freezeOpposingArsenals)

/-- Whether any active aura imposes an arsenal freeze on this player. -/
def arsenalAuraFrozen (s : GameState) (player : PlayerId) : Bool :=
  !(s.arsenalFreezeSources player).isEmpty

/-- Applying aura sources for a particular card, excluding effects already ended by Unfreeze. -/
def arsenalCardFreezeSources (s : GameState) (player : PlayerId) (card : ObjId) : List ObjId :=
  (s.arsenalFreezeSources player).filter fun source =>
    !s.activeEffects.any (fun effect => effect.source == source && effect.target == .obj card &&
      effect.op == .unfrozenFromAura)

/-- Frozen cards in this player's arsenal, including applicable continuous aura effects. -/
def frozenArsenalCards (s : GameState) (player : PlayerId) : List ObjId :=
  (s.zone (.player player .arsenal)).filter fun id =>
    s.isFrozen id || !(s.arsenalCardFreezeSources player id).isEmpty

/-- Frozen physical cards, including face-down arsenal cards whose faces remain private. -/
def frozenCardChoices (s : GameState) : List ObjId :=
  let arena := ((activationArenaZones s).flatMap s.zone).filter s.isFrozen
  let arsenals := (allPlayers s.playerCount).flatMap s.frozenArsenalCards
  (arena ++ arsenals).eraseDups.filter fun id => (s.obj? id).any (·.kind.isCard)

/-- Whether a resolved effect restricts this exact object. -/
def hasObjectRestriction (s : GameState) (id : ObjId) (op : EffectOp) : Bool :=
  s.activeEffects.any fun effect =>
    effect.target == .obj id && effect.op == op && !effect.waitsForNextTurn

/-- Check restrictions tied to the object or to the controller's equipment. -/
def equipmentActivationsDisabled (s : GameState) (id : ObjId) (chars : DerivedChars) : Bool :=
  s.hasObjectRestriction id .disableEquipmentActivations ||
    (chars.types.contains .equipment && s.activeEffects.any fun effect =>
      effect.target == .player chars.controller && !effect.waitsForNextTurn &&
        effect.op == .disableEquipmentActivations)

/-- Check the talent of the player's live hero. -/
def heroHasTalent (s : GameState) (player : PlayerId) (talent : Talent) : Bool :=
  (s.zone (.player player .hero)).any fun hero =>
    (s.characteristics hero).any fun chars => chars.types.contains .hero && chars.supertypes.contains (.talent talent)

/-- Check live power in the controller's pitch zone against this object's base power. -/
def pitchPowerExceedsBase (s : GameState) (controller : PlayerId) (id : ObjId) : Bool :=
  ((s.characteristics id).bind (·.basePower)).any fun base =>
    (s.zone (.player controller .pitch)).any fun pitched =>
      ((s.characteristics pitched).bind (·.power)).any (fun power => decide (base < power))

/-- Read the attack's current names, or the captured names after its object leaves. -/
def linkAttackNames (s : GameState) (link : ChainLink) : List String :=
  let fallback := (if link.attackLki.names.isEmpty then [link.attackLki.name]
    else link.attackLki.names).filter (!·.isEmpty)
  (((link.attackSource.or link.attack).bind s.characteristics).map DerivedChars.allNames).getD fallback

/-- Whether one of the public cards shares a nonempty name with the given names. -/
def publicObjectsShareCardName (s : GameState) (cards : List ObjId) (names : List String) : Bool :=
  let names := (names.filter (!·.isEmpty)).map String.toLower
  cards.any fun id =>
    (s.characteristics id).any fun chars => chars.allNames.any (fun name => names.contains name.toLower)

/-- Whether any public card in a graveyard shares one of these nonempty names. -/
def graveyardSharesCardName (s : GameState) (player : PlayerId) (names : List String) : Bool :=
  s.publicObjectsShareCardName (s.faceUpGraveyardContents player) names

/-- Whether a current effect forbids using the indicated card by name (CR 2.7.5, 6.2.2a). -/
def isCardNameRestricted (s : GameState) (id : ObjId) (declaration : Option MeldMode := none)
    (forPlay : Bool := false) (fromHand : Bool := false) (forPitch : Bool := false)
    (announcing : Option PlayerId := none) : Bool :=
  let mode := declaration.or ((s.obj? id).bind (·.splitPlay))
  let names := if (s.obj? id).any (fun object => s.losesOwnedNames object.owner) then [] else
    match s.baseCardDefOf? id with
    | some card =>
      if card.splitRight.isSome then card.splitNames mode
      else ((s.characteristics id).map DerivedChars.allNames).getD []
    | none => ((s.characteristics id).map DerivedChars.allNames).getD []
  s.activeEffects.any fun effect =>
    match effect.op with
    | .restrictCardName name scope =>
      let sourceInArena := ((activationArenaZones s).flatMap s.zone).contains effect.source
      let applies := match scope with
        | .playUntilNextTurn => forPlay && !effect.waitsForNextTurn
        | .whileSourceInArena => sourceInArena
        | .playFromHand => forPlay && fromHand && sourceInArena
        | .pitchOrPlayFromHand => (forPitch || (forPlay && fromHand)) && sourceInArena
        | .playerThroughNextTurn (.seated hero) => forPlay && announcing == some hero
        | .playerThroughNextTurn _ => false
      applies && names.any (fun exposedName => exposedName.toLower == name.toLower)
    | .cantPlayGraveyardNamedDefenseReaction =>
      forPlay && !effect.waitsForNextTurn &&
        (s.characteristics id).any (·.types.contains .defenseReaction) &&
        match announcing, effect.target with
        | some player, .player affected => player == affected && s.graveyardSharesCardName player names
        | _, _ => false
    | _ => false

/-- Check the affected player’s base-cost restriction for playing and pitching. -/
def prohibitsPitchOrPlayCost (s : GameState) (p : PlayerId) (cost : AssetCost) : Bool :=
  s.activeEffects.any fun effect =>
    effect.target == .player p && !effect.waitsForNextTurn &&
      effect.op == .cantPitchOrPlayBaseCost cost.resources

/-- Expire all active continuous effects matching duration `dur` (CR 4.4.3, 7.7). -/
def expireEffects (s : GameState) (dur : Duration) : GameState :=
  { s with activeEffects := s.activeEffects.filter fun e => e.duration != dur }

/-- Test whether this is the turn marked for a delayed effect's activation or expiration. -/
def isScheduledEffectTurn (s : GameState) (e : ContinuousEffect) : Bool :=
  e.endAfterTurnOf.any fun (p, createdTurn) => s.active == some p && decide (createdTurn < s.turn)

/-- Whether a currently functional effect skips this object's end-phase untap (CR 4.4.4). -/
def skipsEndPhaseUntap (s : GameState) (id : ObjId) : Bool :=
  (s.activeEffects.any fun effect =>
    effect.target == .obj id && effect.op == .skipHeroEndPhaseUntap && s.isScheduledEffectTurn effect) ||
  ((s.obj? id).any (fun card => !card.faceDown && card.tapped) &&
    (s.installedStaticModifiers id).any (fun (_, _, scope, modifier) =>
      scope == .self_ && modifier == .skipEndPhaseUntapWhileTapped))

/-- Preserve accumulated life changes when a hero's copyable base life changes (CR 2.5.3). -/
def lifeAfterHeroCopy (s changed : GameState) (player : PlayerId) (hero : ObjId) : Int :=
  let oldBase := (s.copiableObjectFace? hero).bind (·.life)
  let newBase := (changed.copiableObjectFace? hero).bind (·.life)
  max 0 (s.lifeOf player + newBase.getD 0 - oldBase.getD 0)

/-- Whether one of this player's settled rolls in the current turn satisfies the interval. -/
def rolledDieResult (s : GameState) (p : PlayerId) (minimum maximum : Nat) : Bool :=
  s.dieResultsThisTurn.any fun (player, result) => player == p && decide (minimum ≤ result ∧ result ≤ maximum)

/-- Capture token control before any start-of-turn effects remove or move tokens. -/
def currentTokenControllers (s : GameState) : List (PlayerId × CardId) :=
  ((activationArenaZones s).flatMap s.zone).filterMap fun id => do
    let object ← s.obj? id
    let .token token := object.kind | none
    let chars ← s.characteristics id
    return (chars.controller, token)

/-- Start effects waiting for this player's next turn, before start-of-turn triggers (CR 4.2.2). -/
def startTurnEffects (s : GameState) : GameState :=
  let expires := fun (e : ContinuousEffect) =>
    e.duration == .untilStartOfNextTurn && s.active == some (e.turnStartExpiry.getD e.controller)
  let activeEffects := s.activeEffects.filterMap fun e =>
    if expires e then none else
    some (if e.waitsForNextTurn && s.isScheduledEffectTurn e then { e with waitsForNextTurn := false } else e)
  let changed := { s with activeEffects }
  let life := if s.activeEffects.any expires then
    (s.active.bind fun p => (s.heroTargetObject? p).map (fun id =>
      s.heroLife.insert p.n (s.lifeAfterHeroCopy changed p id))).getD s.heroLife
    else s.heroLife
  { changed with
    heroLife := life
    tokensControlledThisTurn := (currentTokenControllers changed).eraseDups }

/-- Expire effects that finish with this turn, after the end-phase refill (CR 4.4.4). -/
def finishTurnEffects (s : GameState) : GameState :=
  { s with activeEffects := s.activeEffects.filter fun e =>
      e.duration != .thisTurn && !s.isScheduledEffectTurn e }

/-- Start restrictions scheduled for this player's action phase (CR 4.3). -/
def startActionPhaseEffects (s : GameState) (p : PlayerId) : GameState :=
  { s with activeEffects := s.activeEffects.map fun e =>
      if e.duration == .nextActionPhase && e.target == .player p then
        { e with duration := .thisActionPhase }
      else e }

/-- Start continuous effects scheduled for this hero's end phase before processing its events. -/
def startEndPhaseEffects (s : GameState) (p : PlayerId) : GameState :=
  { s with activeEffects := s.activeEffects.map fun effect =>
      match effect.target with
      | .nextHeroEndPhase player heroes =>
        if player == p then { effect with duration := .thisTurn, target := .objects heroes }
        else effect
      | _ => effect }

/-- Restoring a snapshot taken from `s` (when `s.playRollback = none`) returns the exact state `s`. -/
theorem restore_snapshot {s : GameState} (h : s.playRollback = none) :
    s.restore s.snapshot = s := by
  cases s
  simp only [restore, snapshot] at *
  subst h
  rfl

/-- Saved rollback snapshot invariant: whenever `playRollback = some snap`, restoring `snap` yields
a `WF`, `OwnerOk` state with a permutation of the current physical card multiset. -/
def RollbackOk (s : GameState) : Prop :=
  ∀ snap, s.playRollback = some snap →
    (s.restore snap).WF ∧ (s.restore snap).OwnerOk ∧ (s.restore snap).physIds.Perm s.physIds

/-- Any state with `playRollback = none` trivially satisfies `RollbackOk`. -/
theorem RollbackOk.of_none {s : GameState} (h : s.playRollback = none) : s.RollbackOk := by
  intro snap hs
  rw [h] at hs
  cases hs

/-- `RollbackOk` is preserved whenever `config` and `playRollback` are unchanged and `physIds` is
a permutation of the old `physIds`. -/
theorem RollbackOk.preserve {s s' : GameState} (hrb : s.RollbackOk)
    (hc : s'.config = s.config) (hr : s'.playRollback = s.playRollback)
    (hp : s'.physIds.Perm s.physIds) : s'.RollbackOk := by
  intro snap hs
  rw [hr] at hs
  obtain ⟨hwf, hok, hperm⟩ := hrb snap hs
  have hwf' : (s'.restore snap).WF := GameState.WF.congr hwf hc rfl rfl rfl
  have hok' : (s'.restore snap).OwnerOk := GameState.OwnerOk.congr hok rfl rfl
  have hphys : (s'.restore snap).physIds = (s.restore snap).physIds := by
    unfold physIds zoneIds playerCount restore zone obj?
    rw [hc]
  refine ⟨hwf', hok', ?_⟩
  rw [hphys]
  exact hperm.trans hp.symm

end GameState

end Fab

end
