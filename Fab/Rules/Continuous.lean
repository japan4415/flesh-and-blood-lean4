module

public import Fab.State.Object
public import Fab.Card.CardDef
public import Fab.Card.IR.Effect
public import Fab.Core.Cost

/-!
# 8-Stage Continuous Effects, Dependency Resolution, I12c, and L5 (CR 6.2-6.3, 5.1.5)

Implements the Comprehensive Rules 8-stage continuous effect evaluation system:
- Stage 1: Copyable properties (CR 6.3.2a)
- Stage 2: Controller (CR 6.3.2b)
- Stage 3: Name, Color Strip, Text Box (CR 6.3.2c)
- Stage 4: Types, Subtypes (CR 6.3.2d)
- Stage 5: Supertypes — Class / Talent (CR 6.3.2e)
- Stage 6: Abilities & Keywords (CR 6.3.2f)
- Stage 7: Base values of numeric properties (CR 6.3.2g)
- Stage 8: Modified numeric properties & counters (CR 6.3.2h)

Within each stage, effects apply by sub-stage order (CR 6.3.3):
  `restrict` → `set` → `mulDiv` → `add` → `sub`
and within each `(stage, subStage)` bucket by **Dependency** (independent effects before dependent
effects), falling back to earliest `Timestamp` on cycles (CR 6.3.3).

Proves:
- **I12c** (inner total termination bound): every bucket loop strictly decreases remaining effect
  count, terminating in at most `effs.length` total applications even under cyclic dependencies.
- **L5 (Continuous Effects)**: independent relational specification `StageOrderSpec`, soundness
  (`evalCharacteristics_matches_spec`), and uniqueness (`StageOrderSpec.unique`).
- **L5 (Asset Cost Calculation)**: Set → Increase → Decrease (floor 0) (CR 5.1.5) independent
  relational specification `AssetCostSpec`, soundness, and uniqueness.
-/

@[expose] public section

namespace Fab

/-- The 8 continuous-effect evaluation stages in strict CR order (CR 6.3.2). -/
inductive EffectStage where
  /-- Stage 1: Copyable properties (CR 6.3.2a). -/
  | stage1Copy
  /-- Stage 2: Controller (CR 6.3.2b). -/
  | stage2Controller
  /-- Stage 3: Name, Color Strip, Text Box (CR 6.3.2c). -/
  | stage3NameColorText
  /-- Stage 4: Types and Subtypes (CR 6.3.2d). -/
  | stage4TypeSubtype
  /-- Stage 5: Supertypes — Class and Talent (CR 6.3.2e). -/
  | stage5Supertype
  /-- Stage 6: Abilities and Keywords (CR 6.3.2f). -/
  | stage6Ability
  /-- Stage 7: Base values of numeric properties (CR 6.3.2g). -/
  | stage7BaseNumeric
  /-- Stage 8: Modified values of numeric properties and counters (CR 6.3.2h). -/
  | stage8ModNumeric
deriving DecidableEq, Repr, Hashable

/-- All 8 stages in strict evaluation order (CR 6.3.2). -/
def EffectStage.all : List EffectStage :=
  [.stage1Copy, .stage2Controller, .stage3NameColorText, .stage4TypeSubtype,
   .stage5Supertype, .stage6Ability, .stage7BaseNumeric, .stage8ModNumeric]

/-- Sub-stage precedence order within a single continuous-effect stage (CR 6.3.3). -/
inductive SubStage where
  /-- Restriction / lock preventing further modification of a property. -/
  | restrict
  /-- Setting a property value directly (copy, controller, set base value). -/
  | set
  /-- Multiplication and division of numeric values. -/
  | mulDiv
  /-- Addition of numeric values, types, subtypes, supertypes, or keywords. -/
  | add
  /-- Subtraction of numeric values or removal of keywords / abilities. -/
  | sub
deriving DecidableEq, Repr, Hashable

/-- All 5 sub-stages in strict evaluation order (CR 6.3.3). -/
def SubStage.all : List SubStage :=
  [.restrict, .set, .mulDiv, .add, .sub]

/-- Derived object characteristics computed by the 8-stage continuous-effect system
(CR 2.0-2.12, 6.3.2). -/
structure DerivedChars where
  /-- Effective controller (Stage 2) (CR 1.3.1, 6.3.2b). -/
  controller : PlayerId
  /-- Effective card name (Stage 3) (CR 2.6, 6.3.2c). -/
  name : String
  /-- All current names when the card has more names than its display name. -/
  names : List String := []
  /-- Effective color strip (Stage 3) (CR 2.8, 6.3.2c). -/
  color : Option ColorStrip := none
  /-- Colors gained independently of the primary strip. -/
  extraColors : List ColorStrip := []
  /-- Effective card types (Stage 4) (CR 2.10, 6.3.2d). -/
  types : List CardType := []
  /-- Effective card subtypes (Stage 4) (CR 2.12, 6.3.2d). -/
  subtypes : List Subtype := []
  /-- Effective card supertypes (Stage 5) (CR 2.11, 6.3.2e). -/
  supertypes : List Supertype := []
  /-- Effective keywords (Stage 6) (CR 6.3.2f, 8.3). -/
  keywords : List KeywordInst := []
  /-- Effective base power `{p}` (Stage 7) (CR 2.7, 6.3.2g). -/
  basePower : Option Int := none
  /-- Effective modified power `{p}` (Stage 8) (CR 2.7, 6.3.2h). -/
  power : Option Int := none
  /-- Effective base defense `{d}` (Stage 7) (CR 2.3, 6.3.2g). -/
  baseDefense : Option Int := none
  /-- Effective modified defense `{d}` (Stage 8) (CR 2.3, 6.3.2h). -/
  defense : Option Int := none
  /-- Effective base asset cost (Stage 7) (CR 2.2, 6.3.2g). -/
  baseCost : Option AssetCost := none
  /-- Effective modified asset cost (Stage 8) (CR 2.2, 6.3.2h). -/
  cost : Option AssetCost := none
  /-- Effective intellect `{i}` (Stage 8) (CR 2.4). -/
  intellect : Option Int := none
  /-- Effective base life `{h}` (CR 2.5). -/
  life : Option Int := none
  /-- Whether power modifications are locked by a Stage 8 restriction (CR 1.0.1a, 6.3.3). -/
  powerLocked : Bool := false
  /-- This live printed ability fixes cost, power and defense across zones. -/
  fixedCombatValues : Bool := false
  /-- Restrictions prevent gains while still allowing reductions and base power changes. -/
  powerGainForbidden : Bool := false
  /-- Positive defense modifiers do not apply while defending a restricting attack. -/
  defenseGainForbidden : Bool := false
  /-- Power that this object's printed abilities add to each positive power-gain event. -/
  powerGainBonus : Int := 0
  /-- Observe positive continuous changes while reconciling a live attack. -/
  observeContinuousPowerGains : Bool := false
  /-- Positive amounts before their link-specific reductions, in effect application order. -/
  continuousPowerGains : List (ContinuousPowerGainKey × Int) := []
  /-- One-time reductions previously applied to the same live effect. -/
  continuousPowerReductions : List (ContinuousPowerGainKey × Nat) := []
  /-- The bonus permanently selected when each continuous effect first applied. -/
  continuousPowerBonuses : List (ContinuousPowerGainKey × Int) := []
  /-- Bonuses used by currently applicable continuous effects. -/
  observedContinuousPowerBonuses : List (ContinuousPowerGainKey × Int) := []
  /-- Whether the attack's own effects and Attack Reaction cards cannot increase its power. -/
  ownOrReactionPowerForbidden : Bool := false
  /-- Whether printed/granted abilities were stripped by a Stage 6 effect (CR 6.3.2f). -/
  abilitiesLost : Bool := false
deriving DecidableEq, Repr

/-- Names used to match card names independently of the display name. -/
def DerivedChars.allNames (chars : DerivedChars) : List String :=
  (if chars.names.isEmpty then [chars.name] else chars.names).filter (!·.isEmpty)

/-- Whether these characteristics include the given color. -/
def DerivedChars.hasColor (chars : DerivedChars) (color : ColorStrip) : Bool :=
  chars.color == some color || chars.extraColors.contains color

/-- Both encodings represent the same printed replacement for a positive power gain. -/
def ContinuousMod.powerGainReplacementAmount? : ContinuousMod → Option Nat
  | .addToEachPowerGain amount | .addEachPowerGain amount => some amount
  | _ => none

/-- Printed replacements require observation even while their conditions are false. -/
def CardFace.hasPrintedPowerGainReplacement (face : CardFace) : Bool :=
  face.abilities.any fun
    | .static_ _ .self_ mod => mod.powerGainReplacementAmount?.isSome
    | _ => false

/-- Unconditional printed replacements apply once to each independent power gain. -/
def CardFace.printedPowerGainBonus (face : CardFace) : Int :=
  face.abilities.foldl (fun bonus ability =>
    match ability with
    | .static_ none .self_ mod => bonus + Int.ofNat (mod.powerGainReplacementAmount?.getD 0)
    | _ => bonus) 0

/-- Apply this object's printed bonus after confirming that the positive gain is permitted. -/
def DerivedChars.adjustPositivePowerGain (chars : DerivedChars) (delta : Int) : Int :=
  if delta ≤ 0 then delta
  else if chars.powerGainForbidden then 0
  else if chars.abilitiesLost then delta else delta + chars.powerGainBonus

/-- Initialize `DerivedChars` from an object's base controller and active `CardFace` (CR 2.0). -/
def DerivedChars.ofBase (o : Object) (face : CardFace) : DerivedChars :=
  { controller := o.controller
    name := face.name
    names := face.splitNames
    color := face.color
    extraColors := face.extraColors
    types := face.types
    subtypes := face.subtypes
    supertypes := face.supertypes
    keywords := face.keywords
    basePower := face.power
    power := face.power
    baseDefense := face.defense
    defense := face.defense
    baseCost := face.cost
    cost := face.cost
    intellect := face.intellect.map Int.ofNat
    life := face.life
    powerGainBonus := if o.faceDown then 0 else face.printedPowerGainBonus }

/-- Atomic continuous-effect operation across all 8 CR stages (CR 6.3.2). -/
inductive EffectOp where
  /-- Replacement that increases each matching attack-power gain until it expires or is used. -/
  | improveAttackPowerGain (amount : Nat) (once : Bool)
  /-- One-use group consumed together on the controller’s next Runechant damage event. -/
  | nextRunechantDamageUnpreventable
  /-- Deny prevention for this player's incoming arcane damage from this effect's controller. -/
  | denyArcanePreventionFromController
  /-- Deny prevention of physical damage until this combat chain closes. -/
  | denyPhysicalPreventionThisCombatChain
  /-- Deny prevention of damage from this source when it is at least this much. -/
  | denyPreventionAtLeast (minimum : Nat)
  /-- Eligible physical damage from the weapon may be replaced with equipment destruction. -/
  | weaponDamageMayShatter
  /-- Stage 1: copy all copyable characteristics of `face` (CR 6.3.2a). -/
  | copyFace (face : CardFace)
  /-- Stage 2: change controller to `p` (CR 6.3.2b). -/
  | setController (p : PlayerId)
  /-- Stage 3: change card name (CR 6.3.2c). -/
  | setName (name : String)
  /-- Stage 3: add names to those the object already has. -/
  | addNames (names : List String)
  /-- Stage 3: change color strip (CR 6.3.2c). -/
  | setColor (c : Option ColorStrip)
  /-- Stage 3: gain a color without replacing existing colors (CR 6.3.2c). -/
  | addPlayColor (color : ColorStrip)
  /-- Remove a base property from cards owned by the player target before applying other grants. -/
  | loseOwnedBaseProperty (property : OwnedBaseProperty)
  /-- Stage 4: add card type `t` (CR 6.3.2d). -/
  | addType (t : CardType)
  /-- Stage 4: add subtype `st` (CR 6.3.2d). -/
  | addSubtype (st : Subtype)
  /-- Stage 4: replace subtypes with `sts` (CR 6.3.2d). -/
  | setSubtypes (sts : List Subtype)
  /-- Stage 5: add supertype `st` (CR 6.3.2e). -/
  | addSupertype (st : Supertype)
  /-- Stage 5: add several supertypes granted by the same effect (CR 6.3.2e). -/
  | addSupertypes (supertypes : List Supertype)
  /-- Pending supertype modification for the affected player's next card play. -/
  | nextPlayedCardSupertype (supertype : Supertype)
  /-- Add one counter when a matching played layer becomes an arena object. -/
  | playedCardEntryCounter (kind : CounterKind)
  /-- Stage 6: grant keyword `kw` (CR 6.3.2f). -/
  | grantKeyword (kw : KeywordInst)
  /-- Stage 6: grant an ability to the next matching attack (CR 6.3.2f). -/
  | grantAttackAbility (ability : Ability)
  /-- Grant a tap-to-attack activation to matching allies of the player target. -/
  | grantTappedAllyAttack (filter : CardFilter) (resources : Nat) (goAgain : Bool)
  /-- Stage 6: grant a hero the ability to add its classes to its controller's owned cards. -/
  | grantOwnedCardHeroClass
  /-- Stage 6: allow one extra activation of the affected weapon's attack ability (CR 5.2.3c). -/
  | allowWeaponAttack
  /-- Allow the designated card to be played from banished, optionally on a specific attack's link. -/
  | allowBanishedPlay (attack : Option ObjId)
  /-- Normal timing permission that consumes every permission from this same source. -/
  | allowOneBanishedPlay
  /-- One matching activated source may target a card in any player's banishment. -/
  | nextActivationMayTargetAnyBanished (source : CardId)
  /-- A privately eligible face-down banished card may be played at its usual timing. -/
  | allowFaceDownBanishedPlay (filter : CardFilter)
  /-- Permit play of the tracked card from its owner's graveyard. -/
  | allowGraveyardPlay
  /-- Let this exact graveyard card be played without its base resource cost. -/
  | allowGraveyardPlayWaivesBaseResources
  /-- One matching card may be played from the controller's graveyard. -/
  | allowOneMatchingGraveyardPlay (filter : CardFilter)
  /-- After this source leaves the arena, return the exact card denoted by the target. -/
  | returnBanishedWhenSourceLeaves
  /-- Remove one printed chain-link resolution trigger from a replayed card. -/
  | suppressPrintedResolutionTrigger (abilityIndex : Nat)
  /-- Permit normal play from banishment only during the active permission owner's action phase. -/
  | allowBanishedPlayInActionPhase
  /-- Allow a particular banished action to be played as an instant with a resource discount. -/
  | allowBanishedPlayAsInstant (resourceDiscount : Nat)
  /-- Allow the exact banished card to be played at normal timing for fewer resources. -/
  | allowDiscountedBanishedPlay (resourceDiscount : Nat)
  /-- Allow matching cards from the indicated banished zone without paying the base resource cost. -/
  | waiveBanishedZoneResources (owner : PlayerId) (filter : CardFilter)
  /-- Allow playing this exact banished card without paying its base resource cost. -/
  | waiveBanishedCardResources
  /-- Stage 6: remove keyword `kw` (CR 6.3.2f). -/
  | loseKeyword (kw : KeywordInst)
  /-- Stage 6 restriction removing Phantasm and overriding any additions. -/
  | suppressPhantasm
  /-- A pending power bonus that becomes a fixed number when its attack is played (CR 6.2.2b). -/
  | nextPlayedCardPowerFromBase
  /-- A matching attack action may declare an additional hero. -/
  | mayAttackAdditionalHero
  /-- The tracked attack gains this power while attacking a hero of the specified talent. -/
  | addPowerAgainstHeroTalent (talent : Talent) (power : Int)
  /-- Live power adjustment for attacks targeting a marked hero. -/
  | addPowerAgainstMarkedHero (power : Int)
  /-- A qualifying attack gains power as long as it has the specified keyword. -/
  | addPowerWithKeyword (keyword : KeywordInst) (power : Int)
  /-- Stage 6: lose all abilities and keywords (CR 6.3.2f). -/
  | loseAllAbilities
  /-- Player restriction checked when a draw would occur (CR 8.5.6). -/
  | cantDrawCards
  /-- Replace the next card an opposing hero would draw from a Gold token this turn. -/
  | replaceNextOpposingGoldDraw
  /-- Player restriction checked when life would be gained during an action phase. -/
  | cantGainLife
  /-- Player restriction checked when announcing a play from their banished zone. -/
  | cantPlayFromBanished
  /-- The object cannot be played or have its abilities activated (CR 8.5.34). -/
  | freeze
  /-- One freeze aura's existing effect has ended for this exact arsenal card. -/
  | unfrozenFromAura
  /-- Player restriction removes and prohibits Go Again during the affected action phase. -/
  | cantGainGoAgain
  /-- Cards owned by the specified player lose and cannot gain Go Again. -/
  | cantGainOwnedCardGoAgain
  /-- Prevent power increases on attack action cards controlled by the affected player. -/
  | cantGainAttackActionPower
  /-- Stage 8: forbid gains from the affected object's own effects or Attack Reaction cards. -/
  | cantGainOwnOrReactionPower
  /-- Prevent defense gains without suppressing reductions or base defense changes. -/
  | cantGainDefense
  /-- Stage 6: prevent the designated player's opponents from announcing weapon attacks. -/
  | forbidOpponentWeaponAttacks
  /-- The effect's controller cannot be targeted by a new attack with this weapon. -/
  | forbidAttackingEffectController
  /-- Restrict the affected player from playing attack actions up to a base power limit. -/
  | prohibitAttackActionBasePowerLE (limit : Int)
  /-- An attack needs defined base power above the specified limit. -/
  | prohibitAttacksBasePowerLE (limit : Nat)
  /-- Require action plays and activations to belong to one category. -/
  | allowActionCategory (category : ActionCategoryAllowance)
  /-- The affected player can pay for this many more actions. -/
  | limitActions (remaining : Nat)
  /-- Limits how many cards of either action kind the player may play. -/
  | limitEachActionCardKind (maximum : Nat)
  /-- A player cannot pitch cards of this color while the restriction is active. -/
  | cantPitchColor (color : ColorStrip)
  /-- The player cannot announce a card with this color. -/
  | cantPlayColor (color : ColorStrip)
  /-- Restrict the player to card plays originating in arsenal. -/
  | onlyPlayFromArsenal
  /-- Transfer permission to play the target hero's face-up arsenal cards to this effect's controller. -/
  | annexFaceUpArsenal
  /-- Require this supertype when the affected player announces a card play. -/
  | onlyPlayWithSupertype (supertype : Supertype)
  /-- Increase an eligible player's nonempty creation of this token. -/
  | addTokenCreation (token : CardId) (amount : Nat)
  /-- Increase a positive creation of tokens matching the specified properties. -/
  | addTokenCreationMatching (filter : CardFilter) (amount : Nat)
  /-- Add a die to each single-die roll and ignore the lowest result. -/
  | extraDieIgnoreLowest
  /-- Attach a damage modifier to the next qualifying card announced by this player. -/
  | addToNextArcaneCard (amount : Nat) (filter : CardFilter := .any)
      (consumeWithoutArcane : Bool := false)
  /-- One replacement to attach to the next paid play matching this filter. -/
  | addToFirstDamageOfNextCard (filter : CardFilter) (amount : Nat)
  /-- Allow one matching action card to use instant timing, optionally on the exact current link. -/
  | nextCardAsInstant (filter : CardFilter) (arcaneBonus : Nat) (link : Option LinkId := none)
      (drawOnUse : Bool := false)
  /-- Permission for one instant-speed play with an entry counter. -/
  | nextCardAsInstantWithEntryCounter (filter : CardFilter) (counter : CounterKind)
  /-- Permit every matching action card to be played at instant speed while this effect is active. -/
  | playMatchingCardsAsInstant (filter : CardFilter)
  /-- A one-card grant of Go Again for a non-attack action. -/
  | nextNonAttackActionGoAgain
  /-- Combat hits on the affected hero do not create triggered layers. -/
  | suppressAttackHitsOnHero
  /-- Suppress this hero's opponents' attack damage and hit triggers. -/
  | suppressOpponentsAttackHitTriggers
  /-- A one-use award to the affected player's next paid action. -/
  | nextActionGoAgain
  /-- Grant Go Again when the affected player pays for a card of this type. -/
  | cardTypePlayGoAgain (kind : CardType)
  /-- First-reveal power and the winner's reward for a hero's next Clash. -/
  | nextClashRevealBonus (amount : Int) (reward : CardId)
  /-- Pending delayed Clash draw triggers, attributed to the first Event. -/
  | drawOnEachClashWin (eventCard : CardId)
  /-- Attack range and lethal-damage trigger during the current turn. -/
  | extraTurnOnLethalDamage (eventCard : CardId)
  /-- A pending or paid attack may target a nonadjacent opposing hero. -/
  | attackAnyOpposingHero
  /-- Consume when this hero begins their queued additional turn. -/
  | scheduledExtraTurn
  /-- Pending power bonus reserved for an attack's wager event. -/
  | nextWagerPower (amount : Nat) (anyAttack : Bool) (keyword : Option KeywordInst)
  /-- Grant one wager trigger for each hero attacked by this effect's beneficiary. -/
  | wagerOnHeroAttacks (eventCard : CardId) (prize : WagerPrize) (createGold : Bool)
  /-- Replace the indicated hero's next loss of a wager with a discard choice. -/
  | replaceNextLostWagerForDiscard
  /-- Action-card effect token creation is reduced by one while this replacement is active. -/
  | reduceTokensFromActionEffects
  /-- Increase each token batch created as a wager prize. -/
  | wagerTokenBonus (amount : Nat)
  /-- Grant Go Again to the next action with a matching source. -/
  | nextMatchingActionGoAgain (supertypes : List Supertype)
  /-- The affected object can untap only when it has this supertype. -/
  | cantUntapUnless (supertype : Supertype)
  /-- Prohibit untapping the exact affected object while the source remains. -/
  | cantUntap
  /-- Skip this hero's next untap during their end-phase turn actions. -/
  | skipHeroEndPhaseUntap
  /-- Permit the affected player to defend with attack action cards in their arsenal. -/
  | allowAttackActionDefendFromArsenal
  /-- Cards with this name cannot be pitched, played, or defend while the source is in the arena. -/
  | restrictCardName (name : String) (scope : NameRestriction)
  /-- The affected player's cards and tokens lose and cannot gain names. -/
  | loseOwnedNames
  /-- Record a publicly chosen name for a source without changing its characteristics. -/
  | chosenCardName (name : String)
  /-- A discount for playing a matching attack that targets an infected hero. -/
  | discountPlayAttackingInfectedHero (filter : CardFilter) (amount : Nat)
  /-- A one-use discount tied to a declared hero attack recipient. -/
  | discountNextAttackTargetingHeroName (name : String) (amount : Nat)
  /-- A shared one-use discount for playing or activating a card with this supertype. -/
  | discountNextCardPlayOrActivation (supertype : Supertype) (amount : Nat)
  /-- A resource reduction consumed by the next activation. -/
  | discountNextActivation (amount : Nat)
  /-- Discount the next paid activation with a matching source subtype. -/
  | discountNextActivationSubtype (subtype : Subtype) (amount : Nat)
  /-- The selected ability source costs this many fewer resources to activate during this effect. -/
  | discountActivationFromSource (amount : Nat)
  /-- Increase arcane damage dealt by the attached source. -/
  | addArcaneDamageFromSource (amount : Nat)
  /-- Replace each arcane damage event from the attached layer with a larger one. -/
  | replaceArcaneDamageFromSource (amount : Nat)
  /-- Pending Conduit-style effect that binds to the next played arcane damage card. -/
  | nextArcaneCardDestroysFrozenArsenal
  /-- Owned Instant cards can be discarded from hand to grant this damage shield. -/
  | grantInstantDiscardShield (amount : Nat)
  /-- This exact card has a trigger to destroy the damaged hero's frozen arsenal. -/
  | destroyFrozenArsenalOnArcaneDamage
  /-- This exact card's arcane damage cannot be increased. -/
  | denyArcaneDamageIncreases
  /-- Replace each matching damage event with a larger one. -/
  | addDamageFromMatching (amount : Nat) (kind : Option DamageKind) (attacksOnly : Bool)
  /-- Stage 7: set base power `{p}` to `v` (CR 6.3.2g). -/
  | setBasePower (v : Int)
  /-- Stage 7: scale base power, rounding down before modifiers to power (CR 6.3.2, 6.3.3). -/
  | scaleBasePower (numerator denominator : Nat)
  /-- Set base power to half its prior value, rounded up. -/
  | halveBasePowerRoundedUp
  /-- Stage 7: set base defense `{d}` to `v` (CR 6.3.2g). -/
  | setBaseDefense (v : Int)
  /-- Stage 7: halve base defense, rounding up before defense modifiers. -/
  | halveBaseDefenseRoundedUp
  /-- Stage 7: set base generic resource cost `{r}` to `v` (CR 6.3.2g). -/
  | setBaseCostRes (v : Nat)
  /-- Replace the base intellect of a hero. -/
  | setBaseIntellect (v : Int)
  /-- Stage 8 (restrict): lock power so subsequent Stage 8 power modifiers have no effect (CR 6.3.3). -/
  | lockPower
  /-- Stage 8 (mulDiv): multiply power by `factor` (CR 6.3.2h). -/
  | mulPower (factor : Nat)
  /-- Stage 8 (mulDiv): halve/divide power by `divisor` (rounded down; no-op if `divisor = 0`) (CR 6.3.2h). -/
  | divPower (divisor : Nat)
  /-- Stage 8 (add): add `delta` to power `{p}` (CR 6.3.2h). -/
  | addPower (delta : Int)
  /-- Apply this modifier only to matching cards participating on a combat link. -/
  | combatParticipantPower (filter : CardFilter) (delta : Int) (opponentsOnly : Bool)
  /-- Stage 8: add power to the next attack while below the non-equipment defender limit (CR 6.3.2h). -/
  | addPowerIfFewerDefenders (limit : Nat) (delta : Int)
  /-- Stage 8 (sub): subtract `delta` from power `{p}` (CR 6.3.2h). -/
  | subPower (delta : Nat)
  /-- Stage 8 (add): add `delta` to defense `{d}` (CR 6.3.2h). -/
  | addDefense (delta : Int)
  /-- Stage 8 (sub): subtract `delta` from defense `{d}` (CR 6.3.2h). -/
  | subDefense (delta : Nat)
  /-- Stage 8 (add): increase resource cost `{r}` by `delta` (CR 5.1.5, 6.3.2h). -/
  | addCostRes (delta : Nat)
  /-- Stage 8 (sub): reduce resource cost `{r}` by `delta` (CR 5.1.5, 6.3.2h). -/
  | subCostRes (delta : Nat)
  /-- A scoped play-cost adjustment per Runechant controlled when paying. -/
  | addCostPerRunechant (amount : Int)
  /-- Stage 8 (add): modify hero intellect `{i}` by `delta` (CR 2.4, 6.3.2h). -/
  | addIntellect (delta : Int)
  /-- Stage 6 (add): permit the weapon's second attack of the turn. -/
  | allowSecondWeaponAttack
  /-- Offer to waive the base resources of the specified weapon attack ordinal this turn. -/
  | waiveWeaponAttackBaseResources (ordinal : Nat) (subtype : Subtype)
  /-- Stage 6 (restrict): prevent Disease tokens from being created for the affected player. -/
  | cantCreateDiseaseTokens
  /-- The affected player cannot create tokens of this subtype. -/
  | cantCreateTokenSubtype (subtype : Subtype)
  /-- The affected player cannot create Auras with any of these names. -/
  | cantCreateAurasWithNames (names : List String)
  /-- Prevent another player from creating tokens under the affected hero's control. -/
  | cantReceiveOpposingTokens
  /-- Prohibit a player from pitching or playing cards with this base resource cost. -/
  | cantPitchOrPlayBaseCost (cost : Nat)
  /-- The affected player's defense reactions cannot share a name with their public graveyard. -/
  | cantPlayGraveyardNamedDefenseReaction
  /-- Defense reaction cards cannot be played by any hero. -/
  | forbidDefenseReactionCardPlays
  /-- Prevent activations from equipment the affected player controls. -/
  | disableEquipmentActivations
  /-- The affected object cannot become a defending card. -/
  | preventDefending
  /-- The indicated defender must use this equipment against the effect controller's attacks when able. -/
  | requireDefenseAgainstController (defender : PlayerId)
  /-- Replace the affected card's entry to its owner's graveyard with face-up banishment. -/
  | rebanishOnGraveyard
  /-- Replace the affected card entering a graveyard with returning to deck bottom. -/
  | bottomDeckOnGraveyard
  /-- The indicated player has one additional instant-speed use per bow ability. -/
  | extraBowInstantActivation
  /-- Additional uses shared between the activated abilities of an identified bow. -/
  | extraBowActivations (count : Nat)
  /-- Suppress this keyword on attacks controlled by the affected player. -/
  | denyAttackKeyword (keyword : KeywordInst)
  /-- Increase the next ephemeral card-creation batch of the affected player by this amount. -/
  | addToNextEphemeralCreation (copies : Nat)
  /-- Replace the affected player's next matching Sharpen with one additional Sharpen. -/
  | extraNextSharpen (subtype : Subtype)
  /-- Replace the next positive life gain by any hero with the same amount of life loss. -/
  | replaceNextLifeGainWithLoss
  /-- The next Gold token ability draw for the affected hero requests two cards instead. -/
  | replaceNextGoldAbilityDraw
  /-- Cards placed on top of any deck are put on the bottom instead. -/
  | putOnDeckBottomInsteadOfTop
  /-- Duplicate the controller's Go Fish triggered layers. -/
  | doubleGoFishTriggers
  /-- Reverse the players' deck reveals in one mutual Clash. -/
  | replaceNextClashReveals
deriving DecidableEq, Repr

/-- Which of the 8 stages an `EffectOp` belongs to (CR 6.3.2). -/
def EffectOp.stage : EffectOp → EffectStage
  | .restrictCardName _ _ | .chosenCardName _ => .stage6Ability
  | .discountPlayAttackingInfectedHero _ _ | .discountNextAttackTargetingHeroName _ _
  | .discountNextCardPlayOrActivation _ _ | .discountNextActivation _ | .discountNextActivationSubtype _ _ | .discountActivationFromSource _ => .stage8ModNumeric
  | .allowAttackActionDefendFromArsenal | .extraDieIgnoreLowest | .allowSecondWeaponAttack | .waiveWeaponAttackBaseResources _ _ => .stage6Ability
  | .copyFace _ => .stage1Copy
  | .setController _ => .stage2Controller
  | .setName _ | .addNames _ | .setColor _ | .addPlayColor _ | .loseOwnedBaseProperty .color | .loseOwnedNames => .stage3NameColorText
  | .addType _ | .addSubtype _ | .setSubtypes _ => .stage4TypeSubtype
  | .addSupertype _ | .addSupertypes _ | .nextPlayedCardSupertype _
  | .loseOwnedBaseProperty .classAndTalent => .stage5Supertype
  | .loseOwnedBaseProperty .printedAbilities => .stage6Ability
  | .grantKeyword _ | .grantAttackAbility _ | .grantOwnedCardHeroClass | .allowWeaponAttack | .allowBanishedPlay _ | .allowOneBanishedPlay | .nextActivationMayTargetAnyBanished _ | .allowFaceDownBanishedPlay _ | .allowGraveyardPlay | .allowGraveyardPlayWaivesBaseResources | .allowOneMatchingGraveyardPlay _ | .allowBanishedPlayInActionPhase | .allowBanishedPlayAsInstant _ | .allowDiscountedBanishedPlay _ | .waiveBanishedZoneResources _ _ | .waiveBanishedCardResources | .loseKeyword _ | .loseAllAbilities
  | .cantDrawCards | .replaceNextOpposingGoldDraw | .cantGainLife | .cantGainGoAgain | .cantGainOwnedCardGoAgain | .cantPlayFromBanished | .freeze | .unfrozenFromAura | .prohibitAttackActionBasePowerLE _ | .prohibitAttacksBasePowerLE _ | .allowActionCategory _ | .forbidOpponentWeaponAttacks | .forbidAttackingEffectController
  | .cantPitchOrPlayBaseCost _ | .disableEquipmentActivations | .preventDefending | .requireDefenseAgainstController _ | .cantPlayGraveyardNamedDefenseReaction | .forbidDefenseReactionCardPlays
  | .rebanishOnGraveyard | .bottomDeckOnGraveyard | .returnBanishedWhenSourceLeaves
  | .nextClashRevealBonus _ _ | .drawOnEachClashWin _ | .extraTurnOnLethalDamage _ | .attackAnyOpposingHero | .scheduledExtraTurn
  | .wagerOnHeroAttacks _ _ _
  | .extraBowInstantActivation | .extraBowActivations _ | .denyAttackKeyword _ | .suppressPrintedResolutionTrigger _
  | .grantTappedAllyAttack _ _ _ | .mayAttackAdditionalHero
  | .playedCardEntryCounter _
  | .limitActions _ | .limitEachActionCardKind _ | .cantPitchColor _ | .cantPlayColor _ | .onlyPlayFromArsenal | .annexFaceUpArsenal | .onlyPlayWithSupertype _ | .cantCreateDiseaseTokens | .cantCreateTokenSubtype _ | .cantCreateAurasWithNames _ | .cantReceiveOpposingTokens
  | .addToNextEphemeralCreation _ | .extraNextSharpen _ | .replaceNextLifeGainWithLoss | .replaceNextGoldAbilityDraw | .putOnDeckBottomInsteadOfTop | .doubleGoFishTriggers | .replaceNextClashReveals
  | .addTokenCreation _ _ | .addTokenCreationMatching _ _ | .addToNextArcaneCard _ _ _ | .addToFirstDamageOfNextCard _ _ | .addArcaneDamageFromSource _
  | .replaceArcaneDamageFromSource _ | .nextArcaneCardDestroysFrozenArsenal | .grantInstantDiscardShield _ | .destroyFrozenArsenalOnArcaneDamage
  | .denyArcaneDamageIncreases | .nextRunechantDamageUnpreventable | .denyArcanePreventionFromController | .denyPhysicalPreventionThisCombatChain | .denyPreventionAtLeast _ | .weaponDamageMayShatter | .addDamageFromMatching _ _ _ | .nextCardAsInstant _ _ _ _ | .nextCardAsInstantWithEntryCounter _ _ | .playMatchingCardsAsInstant _ | .nextNonAttackActionGoAgain | .suppressAttackHitsOnHero | .suppressOpponentsAttackHitTriggers
  | .nextActionGoAgain | .cardTypePlayGoAgain _ | .nextMatchingActionGoAgain _ | .cantUntapUnless _ | .cantUntap | .skipHeroEndPhaseUntap | .suppressPhantasm => .stage6Ability
  | .replaceNextLostWagerForDiscard | .reduceTokensFromActionEffects => .stage6Ability
  | .nextWagerPower _ _ _ | .wagerTokenBonus _ | .improveAttackPowerGain _ _ => .stage8ModNumeric
  | .setBasePower _ | .scaleBasePower _ _ | .halveBasePowerRoundedUp | .halveBaseDefenseRoundedUp
  | .setBaseDefense _ | .setBaseCostRes _ | .setBaseIntellect _ => .stage7BaseNumeric
  | .lockPower | .cantGainAttackActionPower | .cantGainOwnOrReactionPower | .cantGainDefense
  | .mulPower _ | .divPower _ | .combatParticipantPower _ _ _ | .addPower _ | .subPower _ | .nextPlayedCardPowerFromBase | .addPowerAgainstHeroTalent _ _ | .addPowerAgainstMarkedHero _ | .addPowerWithKeyword _ _
  | .addDefense _ | .subDefense _ | .addCostRes _ | .subCostRes _ | .addCostPerRunechant _
  | .addIntellect _ | .addPowerIfFewerDefenders _ _ => .stage8ModNumeric

/-- Which sub-stage within its stage an `EffectOp` belongs to (CR 6.3.3). -/
def EffectOp.subStage : EffectOp → SubStage
  | .restrictCardName _ _ | .loseOwnedNames => .restrict
  | .discountPlayAttackingInfectedHero _ _ | .discountNextAttackTargetingHeroName _ _
  | .discountNextCardPlayOrActivation _ _ | .discountNextActivation _ | .discountNextActivationSubtype _ _ | .discountActivationFromSource _ => .sub
  | .allowAttackActionDefendFromArsenal | .extraDieIgnoreLowest | .allowSecondWeaponAttack | .waiveWeaponAttackBaseResources _ _ | .chosenCardName _ => .add
  | .extraBowInstantActivation | .extraBowActivations _ | .wagerOnHeroAttacks _ _ _
  | .nextClashRevealBonus _ _ | .drawOnEachClashWin _ | .extraTurnOnLethalDamage _ | .attackAnyOpposingHero | .scheduledExtraTurn => .add
  | .lockPower | .cantDrawCards | .replaceNextOpposingGoldDraw | .cantGainLife | .cantGainGoAgain | .cantGainOwnedCardGoAgain | .cantPlayFromBanished | .freeze | .unfrozenFromAura | .cantGainAttackActionPower
  | .denyAttackKeyword _ | .suppressPrintedResolutionTrigger _ | .replaceNextLifeGainWithLoss | .replaceNextGoldAbilityDraw | .putOnDeckBottomInsteadOfTop | .doubleGoFishTriggers | .replaceNextClashReveals
  | .cantGainOwnOrReactionPower | .cantGainDefense | .forbidOpponentWeaponAttacks | .forbidAttackingEffectController
  | .prohibitAttackActionBasePowerLE _ | .prohibitAttacksBasePowerLE _ | .allowActionCategory _ | .limitActions _ | .limitEachActionCardKind _ | .cantPitchColor _ | .cantPlayColor _ | .onlyPlayFromArsenal | .annexFaceUpArsenal | .onlyPlayWithSupertype _
  | .cantPitchOrPlayBaseCost _ | .disableEquipmentActivations | .preventDefending | .requireDefenseAgainstController _ | .cantPlayGraveyardNamedDefenseReaction | .forbidDefenseReactionCardPlays
  | .rebanishOnGraveyard | .bottomDeckOnGraveyard | .returnBanishedWhenSourceLeaves
  | .cantCreateDiseaseTokens | .cantCreateTokenSubtype _ | .cantCreateAurasWithNames _ | .cantReceiveOpposingTokens | .cantUntapUnless _ | .cantUntap | .skipHeroEndPhaseUntap => .restrict
  | .copyFace _ | .setController _ | .setName _ | .setColor _ | .setSubtypes _
  | .setBasePower _ | .setBaseDefense _ | .setBaseCostRes _ | .setBaseIntellect _ => .set
  | .scaleBasePower _ _ | .halveBasePowerRoundedUp | .halveBaseDefenseRoundedUp | .mulPower _ | .divPower _ => .mulDiv
  | .addNames _ | .addPlayColor _ | .addType _ | .addSubtype _ | .addSupertype _ | .addSupertypes _ | .nextPlayedCardSupertype _ | .grantKeyword _ | .grantAttackAbility _ | .grantOwnedCardHeroClass | .allowWeaponAttack | .allowBanishedPlay _ | .allowOneBanishedPlay | .nextActivationMayTargetAnyBanished _ | .allowFaceDownBanishedPlay _ | .allowGraveyardPlay | .allowGraveyardPlayWaivesBaseResources | .allowOneMatchingGraveyardPlay _ | .allowBanishedPlayInActionPhase | .allowBanishedPlayAsInstant _ | .allowDiscountedBanishedPlay _ | .waiveBanishedZoneResources _ _ | .waiveBanishedCardResources
  | .combatParticipantPower _ _ _ | .addPower _ | .nextPlayedCardPowerFromBase | .addPowerAgainstHeroTalent _ _ | .addPowerAgainstMarkedHero _ | .addPowerWithKeyword _ _
  | .addDefense _ | .addCostRes _ | .addCostPerRunechant _ | .addIntellect _
  | .addPowerIfFewerDefenders _ _ | .addToNextEphemeralCreation _ | .extraNextSharpen _ | .addTokenCreation _ _ | .addTokenCreationMatching _ _ | .addToNextArcaneCard _ _ _
  | .addToFirstDamageOfNextCard _ _ | .addArcaneDamageFromSource _ | .replaceArcaneDamageFromSource _ | .nextArcaneCardDestroysFrozenArsenal | .grantInstantDiscardShield _ | .destroyFrozenArsenalOnArcaneDamage
  | .denyArcaneDamageIncreases | .nextRunechantDamageUnpreventable | .denyArcanePreventionFromController | .denyPhysicalPreventionThisCombatChain | .denyPreventionAtLeast _ | .weaponDamageMayShatter | .addDamageFromMatching _ _ _
  | .nextCardAsInstant _ _ _ _ | .nextCardAsInstantWithEntryCounter _ _ | .playMatchingCardsAsInstant _ | .nextNonAttackActionGoAgain | .suppressAttackHitsOnHero | .suppressOpponentsAttackHitTriggers
  | .playedCardEntryCounter _ | .grantTappedAllyAttack _ _ _ | .mayAttackAdditionalHero
  | .nextActionGoAgain | .cardTypePlayGoAgain _ | .nextMatchingActionGoAgain _ | .replaceNextLostWagerForDiscard | .reduceTokensFromActionEffects | .nextWagerPower _ _ _ | .wagerTokenBonus _ | .improveAttackPowerGain _ _ => .add
  | .loseKeyword _ | .suppressPhantasm | .loseAllAbilities | .subPower _ | .subDefense _ | .subCostRes _
  | .loseOwnedBaseProperty _ => .sub

/-- Helper: append an element to a list only if not already present. -/
def insertUnique {α : Type} [BEq α] (x : α) (xs : List α) : List α :=
  if xs.contains x then xs else xs ++ [x]

/-- Rewrite one positive power modifier after checking its own gain restrictions. -/
def DerivedChars.adjustPowerGain (c : DerivedChars) (delta : Int) : Int :=
  if 0 < delta && !c.abilitiesLost then delta + c.powerGainBonus else delta

/-- Apply one `EffectOp` to a `DerivedChars` value (CR 6.3.2). -/
def applyEffectOp (c : DerivedChars) (op : EffectOp) : DerivedChars :=
  match op with
  | .restrictCardName _ _ | .loseOwnedNames | .chosenCardName _ | .discountPlayAttackingInfectedHero _ _ | .discountNextAttackTargetingHeroName _ _
  | .discountNextCardPlayOrActivation _ _ | .discountNextActivation _ | .discountNextActivationSubtype _ _ | .discountActivationFromSource _
  | .nextPlayedCardPowerFromBase | .addPowerAgainstHeroTalent _ _ | .addPowerAgainstMarkedHero _ | .addPowerWithKeyword _ _ => c
  | .allowAttackActionDefendFromArsenal | .extraDieIgnoreLowest | .loseOwnedBaseProperty _ => c
  | .copyFace face =>
    { c with
      name := face.name
      names := face.splitNames
      color := face.color
      extraColors := face.extraColors
      types := face.types
      subtypes := face.subtypes
      supertypes := face.supertypes
      keywords := face.keywords
      basePower := face.power
      power := face.power
      baseDefense := face.defense
      defense := face.defense
      baseCost := face.cost
      cost := face.cost
      intellect := face.intellect.map Int.ofNat
      life := face.life
      powerGainBonus := face.printedPowerGainBonus }
  | .setController p => { c with controller := p }
  | .setName n => { c with name := n, names := [] }
  | .addNames names => { c with names := (c.allNames ++ names).eraseDups }
  | .setColor col => { c with color := col, extraColors := [] }
  | .addPlayColor col =>
    if c.hasColor col then c else { c with extraColors := insertUnique col c.extraColors }
  | .addType t => { c with types := insertUnique t c.types }
  | .addSubtype st => { c with subtypes := insertUnique st c.subtypes }
  | .setSubtypes sts => { c with subtypes := sts }
  | .addSupertype st => { c with supertypes := insertUnique st c.supertypes }
  | .addSupertypes supertypes => { c with supertypes := supertypes.foldl (fun kinds kind => insertUnique kind kinds) c.supertypes }
  | .nextPlayedCardSupertype _ | .playedCardEntryCounter _ | .grantTappedAllyAttack _ _ _
  | .mayAttackAdditionalHero => c
  | .grantKeyword (.arcaneBarrier n) => { c with keywords := .arcaneBarrier n :: c.keywords }
  | .grantKeyword kw => { c with keywords := insertUnique kw c.keywords }
  | .wagerOnHeroAttacks _ _ _
  | .grantAttackAbility _ | .grantOwnedCardHeroClass | .allowWeaponAttack | .allowSecondWeaponAttack | .waiveWeaponAttackBaseResources _ _ | .allowBanishedPlay _ | .allowOneBanishedPlay | .nextActivationMayTargetAnyBanished _ | .allowFaceDownBanishedPlay _ | .allowGraveyardPlay | .allowGraveyardPlayWaivesBaseResources | .allowOneMatchingGraveyardPlay _ | .allowBanishedPlayInActionPhase | .allowBanishedPlayAsInstant _ | .allowDiscountedBanishedPlay _ | .waiveBanishedZoneResources _ _ | .waiveBanishedCardResources
  | .nextClashRevealBonus _ _ | .drawOnEachClashWin _ | .extraTurnOnLethalDamage _ | .attackAnyOpposingHero | .scheduledExtraTurn
  | .extraBowInstantActivation | .extraBowActivations _ | .denyAttackKeyword _ | .suppressPrintedResolutionTrigger _ | .replaceNextLifeGainWithLoss | .replaceNextGoldAbilityDraw | .putOnDeckBottomInsteadOfTop | .doubleGoFishTriggers | .replaceNextClashReveals
  | .cantDrawCards | .replaceNextOpposingGoldDraw | .cantGainLife | .cantGainGoAgain | .cantGainOwnedCardGoAgain | .cantPlayFromBanished | .freeze | .unfrozenFromAura | .prohibitAttackActionBasePowerLE _ | .prohibitAttacksBasePowerLE _ | .allowActionCategory _ | .forbidOpponentWeaponAttacks | .forbidAttackingEffectController
  | .cantPitchOrPlayBaseCost _ | .disableEquipmentActivations | .preventDefending | .requireDefenseAgainstController _ | .cantPlayGraveyardNamedDefenseReaction | .forbidDefenseReactionCardPlays
  | .rebanishOnGraveyard | .bottomDeckOnGraveyard
  | .limitActions _ | .limitEachActionCardKind _ | .cantPitchColor _ | .cantPlayColor _ | .onlyPlayFromArsenal | .annexFaceUpArsenal | .onlyPlayWithSupertype _ | .cantCreateDiseaseTokens | .cantCreateTokenSubtype _ | .cantCreateAurasWithNames _ | .cantReceiveOpposingTokens
  | .addToNextEphemeralCreation _ | .extraNextSharpen _ | .addTokenCreation _ _ | .addTokenCreationMatching _ _ | .addToNextArcaneCard _ _ _ | .addToFirstDamageOfNextCard _ _ | .addArcaneDamageFromSource _
  | .replaceArcaneDamageFromSource _ | .nextArcaneCardDestroysFrozenArsenal | .grantInstantDiscardShield _ | .destroyFrozenArsenalOnArcaneDamage
  | .denyArcaneDamageIncreases | .nextRunechantDamageUnpreventable | .denyArcanePreventionFromController | .denyPhysicalPreventionThisCombatChain | .denyPreventionAtLeast _ | .weaponDamageMayShatter | .addDamageFromMatching _ _ _ | .nextCardAsInstant _ _ _ _ | .nextCardAsInstantWithEntryCounter _ _ | .playMatchingCardsAsInstant _ | .nextNonAttackActionGoAgain | .suppressAttackHitsOnHero | .suppressOpponentsAttackHitTriggers
  | .nextActionGoAgain | .cardTypePlayGoAgain _ | .nextMatchingActionGoAgain _ | .cantUntapUnless _ | .cantUntap | .skipHeroEndPhaseUntap | .replaceNextLostWagerForDiscard | .reduceTokensFromActionEffects | .nextWagerPower _ _ _ | .wagerTokenBonus _ | .improveAttackPowerGain _ _ => c
  | .loseKeyword kw => { c with keywords := c.keywords.filter (· != kw) }
  | .suppressPhantasm => { c with keywords := c.keywords.filter (· != .phantasm) }
  | .loseAllAbilities => { c with keywords := [], abilitiesLost := true }
  | .setBasePower v => { c with basePower := some v, power := some v }
  | .scaleBasePower numerator denominator =>
    if denominator == 0 then c
    else
      let scaled := c.basePower.map fun power => power * Int.ofNat numerator / Int.ofNat denominator
      { c with basePower := scaled, power := scaled }
  | .halveBasePowerRoundedUp =>
    let power := c.basePower.map fun original => (original + 1) / 2
    { c with basePower := power, power }
  | .setBaseDefense v => { c with baseDefense := some v, defense := some v }
  | .halveBaseDefenseRoundedUp =>
    let defense := c.baseDefense.map fun original => (original + 1) / 2
    { c with baseDefense := defense, defense }
  | .setBaseIntellect v => { c with intellect := some v }
  | .setBaseCostRes v =>
    let newCost := match c.baseCost with
      | some ac => some { ac with resources := v }
      | none => some { resources := v }
    { c with baseCost := newCost, cost := newCost }
  | .lockPower => { c with powerLocked := true }
  | .cantGainAttackActionPower => { c with powerGainForbidden := true }
  | .cantGainOwnOrReactionPower => { c with ownOrReactionPowerForbidden := true }
  | .cantGainDefense => { c with defenseGainForbidden := true }
  | .mulPower factor =>
    if c.powerLocked then c
    else { c with power := c.power.map fun power =>
      let result := power * Int.ofNat factor
      power + c.adjustPositivePowerGain (result - power) }
  | .divPower divisor =>
    if c.powerLocked || divisor == 0 then c
    else { c with power := c.power.map fun power =>
      let result := power / Int.ofNat divisor
      power + c.adjustPositivePowerGain (result - power) }
  | .addPower d =>
    if c.powerLocked then c
    else { c with power := c.power.map (· + c.adjustPositivePowerGain d) }
  | .combatParticipantPower _ _ _ | .addPowerIfFewerDefenders _ _ | .returnBanishedWhenSourceLeaves => c
  | .subPower d =>
    if c.powerLocked then c
    else { c with power := c.power.map (· - Int.ofNat d) }
  | .addDefense d =>
    let permitted := if c.defenseGainForbidden then min 0 d else d
    { c with defense := c.defense.map (· + permitted) }
  | .subDefense d => { c with defense := c.defense.map (· - Int.ofNat d) }
  | .addCostRes d => { c with cost := c.cost.map fun ac => { ac with resources := ac.resources + d } }
  | .subCostRes d => { c with cost := c.cost.map fun ac => { ac with resources := ac.resources - d } }
  | .addCostPerRunechant _ => c
  | .addIntellect d => { c with intellect := c.intellect.map (· + d) }

/-- Target selector for a continuous effect, evaluated against live `DerivedChars` (CR 6.2-6.3). -/
inductive EffectTarget where
  /-- Applies specifically to object `id`. -/
  | obj (id : ObjId)
  /-- Attacks made with an identified weapon (CR 1.4.3d). -/
  | weaponAttacks (source : ObjId)
  /-- Restricts the specified player rather than altering an object's characteristics. -/
  | player (p : PlayerId)
  /-- Card plays paid by this player, including reactions and instants (CR 5.1.7). -/
  | cardPlaysBy (p : PlayerId) (filter : CardFilter := .any) (onePlay : Bool := false)
  /-- Applies to the next eligible card played by the defending hero. -/
  | nextDefendingHeroPlay (filter : CardFilter)
  /-- Applies to each object selected when the effect was generated (CR 6.2.2c). -/
  | objects (ids : List ObjId)
  /-- Applies to any object whose derived characteristics satisfy `reqType`/`reqSubtype`/
  `reqSupertype`/`reqMinPower`/`reqName` and optional controller restriction. -/
  | matching
      (ctrl : Option PlayerId := none)
      (reqType : Option CardType := none)
      (reqSubtype : Option Subtype := none)
      (reqSupertype : Option Supertype := none)
      (reqMinPower : Option Int := none)
      (reqName : Option String := none)
  /-- Applies to cards a player controls that satisfy the full filter (CR 6.2.2). -/
  | matchingCard (controller : PlayerId) (filter : CardFilter)
  /-- A matching card on the stack or in the arena, where it has a controller (CR 1.3.1b). -/
  | matchingControlledCard (controller : PlayerId) (filter : CardFilter)
  /-- A matching card, independent of who controls it. -/
  | matchingAllCards (filter : CardFilter)
  /-- Ownership is checked before matching the card's live characteristics. -/
  | matchingOwnedCard (owner : PlayerId) (filter : CardFilter)
  /-- Matching cards whose effective controller is an opponent of the given player. -/
  | matchingOpposingCards (controller : PlayerId) (filter : CardFilter)
  /-- Waits for the controller to play an attack action card matching the filter. -/
  | nextAttackCard (filter : CardFilter) (fromArsenalOnly : Bool := false)
  /-- Waits for the controller to pay for an attack matching the filter, including an attack-proxy. -/
  | nextAttack (filter : CardFilter)
  /-- Wait for a paid attack with the selected extra payment. -/
  | nextAttackWithCost (kind : AttackCostKind)
  /-- Wait for an attack to enter the chain targeting a hero with this class. -/
  | nextAttackTargetingHeroClass (class_ : ClassType)
  /-- The next paid attack of a specific affected player (Debilitate). -/
  | nextAttackBy (p : PlayerId)
  /-- Additional resources for the specified player's next played or activated action. -/
  | nextActionBy (p : PlayerId)
  /-- An effect waiting to modify the exact hero objects chosen at resolution. -/
  | nextHeroEndPhase (player : PlayerId) (heroes : List ObjId)
  /-- Waits for the controller's next defending card and applies if it matches the filter. -/
  | nextDefend (filter : CardFilter)
  /-- Waits for the affected player to defend with one or more cards matching the filter. -/
  | nextDefendGroup (player : PlayerId) (filter : CardFilter)
  /-- The first individual matching defender declared by the affected player. -/
  | nextMatchingDefender (player : PlayerId) (filter : CardFilter)
  /-- Waits for one specific permanent to become a defender. -/
  | nextDefendObject (id : ObjId)
  /-- An effect on one card that follows the card when it is played. -/
  | playTrackedCard (id : ObjId)
  /-- Applies to each paid attack matching the filter while the effect is active. -/
  | allAttacks (filter : CardFilter)
  /-- Matches an attack on a chain link whose recipient is the hero. -/
  | attacksTargetingHero (hero : PlayerId)
  /-- An exact attacking controller and attacked hero. -/
  | attacksByPlayerTargetingHero (attacker target : PlayerId)
  /-- Live attacks belonging to the current combat chain. -/
  | chainAttacks
  /-- Live attacks controlled by the indicated hero's opponents. -/
  | opposingAttacks (hero : PlayerId)
  /-- A live attacking card matching the filter by base power. -/
  | attackingCards (controller : Option PlayerId) (filter : CardFilter)
  /-- Only attacks controlled by this player, including attack proxies. -/
  | playerAttacks (player : PlayerId)
  /-- A numbered attack chosen by its subtypes at the time it attacked. -/
  | attackSubtypeOrdinal (ordinal : Nat) (subtypes : List Subtype)
  /-- Currently active attacks matching a card filter. -/
  | liveAttacks (filter : CardFilter) (controllerOnly : Bool := true)
  /-- Applies to each matching attack announced face up from arsenal while active. -/
  | allFaceUpArsenalAttacks (filter : CardFilter)
  /-- Applies to cards defending one identified attack, while its link is active. -/
  | attackDefenders (attack : ObjId) (filter : CardFilter := .any)
  /-- A matching card while it is defending a link of the open combat chain. -/
  | matchingDefenders (filter : CardFilter)
  /-- Defending cards with a matching controller and characteristics. -/
  | controlledDefenders (player : PlayerId) (filter : CardFilter)
  /-- Actions of all heroes. -/
  | allHeroes
  /-- The next paid attack with the specified weapon. -/
  | nextWeaponAttack (weapon : ObjId)
  /-- The next queued attack sourced by the specified permanent. -/
  | nextPermanentAttack (source : ObjId)
deriving DecidableEq, Repr

/-- Whether `target` currently matches object `id` with derived characteristics `c`. -/
def EffectTarget.matches (t : EffectTarget) (c : DerivedChars) (id : ObjId) : Bool :=
  let matchesCard (filter : CardFilter) (power : Option Int) := !filter.isWeaponAttack && cardFaceMatches filter {
    name := c.name, splitNames := c.names, types := c.types, subtypes := c.subtypes,
    supertypes := c.supertypes, color := c.color, extraColors := c.extraColors, keywords := c.keywords,
    cost := c.baseCost, power }
  match t with
  | .obj tid => tid == id
  | .playTrackedCard tid => tid == id
  | .objects ids => ids.contains id
  | .player _ | .cardPlaysBy _ _ _ | .nextDefendingHeroPlay _ | .weaponAttacks _ | .nextAttackCard _ _ | .nextAttack _ | .nextAttackBy _ | .nextActionBy _
  | .nextWeaponAttack _ | .nextPermanentAttack _ | .nextDefend _ | .nextDefendGroup _ _ | .nextMatchingDefender _ _ | .nextDefendObject _ | .allAttacks _ | .attacksTargetingHero _ | .attacksByPlayerTargetingHero _ _
  | .allFaceUpArsenalAttacks _ | .chainAttacks | .opposingAttacks _ | .nextHeroEndPhase _ _ | .nextAttackTargetingHeroClass _
  | .attackDefenders _ _ | .nextAttackWithCost _ | .attackSubtypeOrdinal _ _ | .liveAttacks _ _ | .playerAttacks _ => false
  | .matchingCard controller filter | .matchingControlledCard controller filter =>
    c.controller == controller && matchesCard filter c.power
  | .matchingAllCards filter | .matchingDefenders filter => matchesCard filter c.power
  | .controlledDefenders defender filter => c.controller == defender && matchesCard filter c.power
  | .allHeroes => false
  | .matchingOwnedCard _ _ => false
  | .matchingOpposingCards controller filter => c.controller != controller && matchesCard filter c.power
  | .attackingCards controller filter => controller.all (· == c.controller) && matchesCard filter c.basePower
  | .matching ctrl reqT reqSub reqSup reqMinP reqName =>
    (match ctrl with | some p => c.controller == p | none => true) &&
    (match reqT with | some ty => c.types.contains ty | none => true) &&
    (match reqSub with | some st => c.subtypes.contains st | none => true) &&
    (match reqSup with | some sp => c.supertypes.contains sp | none => true) &&
    (match reqMinP with
     | some mp => match c.power with | some pw => decide (mp ≤ pw) | none => false
     | none => true) &&
    (match reqName with | some nm => c.name == nm | none => true)

/-- An active continuous effect registered on the game state (CR 6.2-6.3). -/
structure ContinuousEffect where
  /-- Unique identifier for deterministic tiebreaking. -/
  id : Nat
  /-- Source object that generated this effect. -/
  source : ObjId
  /-- Index of a printed static ability, stable across changes in the applied effects. -/
  printedAbilityIndex : Option Nat := none
  /-- Whether the source was an Attack Reaction card when this effect was generated. -/
  attackReactionSource : Bool := false
  /-- Controller of the effect. -/
  controller : PlayerId
  /-- Which object(s) this effect applies to. -/
  target : EffectTarget
  /-- The characteristic modification to apply. -/
  op : EffectOp
  /-- How long this effect remains active. -/
  duration : Duration := .thisTurn
  /-- Override whose next turn removes an effect expiring at the start of a turn. -/
  turnStartExpiry : Option PlayerId := none
  /-- On a turn after creation, expire at the specified player's turn end. -/
  endAfterTurnOf : Option (PlayerId × Nat) := none
  /-- Wait until the beginning of the same future turn, rather than applying immediately. -/
  waitsForNextTurn : Bool := false
  /-- Number of qualifying uses before a pending next-play or next-attack effect is consumed. -/
  usesRemaining : Nat := 1
  /-- Timestamp when this continuous effect was generated (CR 6.3.3). -/
  timestamp : Timestamp
deriving DecidableEq, Repr

/-- Record a completed use of a counted effect. -/
def ContinuousEffect.afterUse? (effect : ContinuousEffect) : Option ContinuousEffect :=
  if effect.usesRemaining ≤ 1 then none
  else some { effect with usesRemaining := effect.usesRemaining - 1 }

/-- Preserve an effect on its card when played or moved onto the combat chain
(CR 3.0.9, 3.0.9b). -/
def ContinuousEffect.followPlayedCard (e : ContinuousEffect) (previous current : ObjId) : ContinuousEffect :=
  if e.target == .playTrackedCard previous then
    { e with target := .playTrackedCard current, source := if e.source == previous then current else e.source }
  else e

/-- Existing arsenal bonuses use the same tracking as other effects that follow a played card. -/
abbrev EffectTarget.arsenalCard := EffectTarget.playTrackedCard

/-- Track an existing arsenal bonus as the object is played. -/
abbrev ContinuousEffect.followArsenalCard := ContinuousEffect.followPlayedCard

/-- Suppress a positive adjustment while leaving reductions intact. -/
def permittedPowerDelta (gainForbidden : Bool) (amount : Int) : Int :=
  if gainForbidden then min 0 amount else amount

/-- Whether `e` currently applies to `(c, oid)`. -/
def ContinuousEffect.appliesTo (e : ContinuousEffect) (c : DerivedChars) (oid : ObjId) : Bool :=
  match e.op, e.target with
  | .cantGainAttackActionPower, .player player =>
    c.controller == player && c.types.contains .action && c.subtypes.contains .attack
  | _, _ => e.target.matches c oid

/-- Whether this effect comes from the object itself or from an Attack Reaction card. -/
def ContinuousEffect.isOwnOrReaction (e : ContinuousEffect) (oid : ObjId) : Bool :=
  e.source == oid || e.attackReactionSource

/-- Identify a printed ability or an independently registered effect in the power event history. -/
def ContinuousEffect.powerGainKey (effect : ContinuousEffect) : ContinuousPowerGainKey :=
  let identity := (effect.printedAbilityIndex.map (fun index => 2 * index + 1)).getD (2 * effect.id)
  (effect.source, effect.timestamp, identity)

/-- Apply the effect using its source when the object has a source-specific power restriction. -/
def ContinuousEffect.applyAt (e : ContinuousEffect) (c : DerivedChars) (oid : ObjId) : DerivedChars :=
  match e.op with
  | .addPower _ | .mulPower _ | .divPower _ =>
    let key := e.powerGainKey
    let bonus := (c.continuousPowerBonuses.lookup key).getD (if c.abilitiesLost then 0 else c.powerGainBonus)
    let restricted := c.powerGainForbidden || (c.ownOrReactionPowerForbidden && e.isOwnOrReaction oid)
    let modified := applyEffectOp {
      c with powerGainBonus := bonus, abilitiesLost := false, powerGainForbidden := restricted } e.op
    let after := { modified with
      powerGainBonus := c.powerGainBonus
      abilitiesLost := c.abilitiesLost
      powerGainForbidden := c.powerGainForbidden }
    if !c.observeContinuousPowerGains then after else
      match c.power, after.power with
      | some before, some applied =>
        let gain := applied - before
        if gain ≤ 0 then after else
          let reduction := (c.continuousPowerReductions.lookup key).getD 0
          { after with
            power := some (before + max 0 (gain - Int.ofNat reduction))
            continuousPowerGains := after.continuousPowerGains ++ [(key, gain)]
            observedContinuousPowerBonuses := after.observedContinuousPowerBonuses ++ [(key, bonus)] }
      | _, _ => after
  | _ => applyEffectOp c e.op

/-- Strictly earlier timestamp comparison (breaking ties by `id`) (CR 6.3.3). -/
def ContinuousEffect.earlierThan (a b : ContinuousEffect) : Bool :=
  a.timestamp.n < b.timestamp.n || (a.timestamp.n == b.timestamp.n && a.id < b.id)

/-- Dependency relation within the same `(stage, subStage)` bucket (CR 6.3.3):
effect `b` depends on distinct effect `a` at state `(c, oid)` if applying `a` (when `a` applies)
changes whether `b` applies to `(c, oid)` or changes the result of applying `b` (for example,
`a` sets a subtype or keyword that enables/disables `b`). -/
def dependsOn (c : DerivedChars) (oid : ObjId) (a b : ContinuousEffect) : Bool :=
  if a.id == b.id then false
  else if !a.appliesTo c oid then false
  else
    let cAfterA := a.applyAt c oid
    b.appliesTo cAfterA oid != b.appliesTo c oid

/-- Whether `e` is independent of all other effects in `rem` at `(c, oid)` (CR 6.3.3). -/
def isIndependent (c : DerivedChars) (oid : ObjId) (rem : List ContinuousEffect)
    (e : ContinuousEffect) : Bool :=
  !(rem.any fun a => dependsOn c oid a e)

/-- Pick the effect with earliest timestamp (tie-broken by `id`) from a non-empty list. -/
def pickEarliest : List ContinuousEffect → Option ContinuousEffect
  | [] => none
  | x :: xs =>
    some (xs.foldl (fun best cur => if cur.earlierThan best then cur else best) x)

/-- Every element returned by `pickEarliest` belongs to the input list. -/
theorem pickEarliest_mem {l : List ContinuousEffect} {e : ContinuousEffect}
    (h : pickEarliest l = some e) : e ∈ l := by
  cases l with
  | nil => cases h
  | cons x xs =>
    unfold pickEarliest at h
    simp only [Option.some.injEq] at h
    subst h
    have aux : ∀ (acc : ContinuousEffect) (ys : List ContinuousEffect),
        (acc ∈ x :: xs) → (∀ y ∈ ys, y ∈ x :: xs) →
        ys.foldl (fun best cur => if cur.earlierThan best then cur else best) acc ∈ x :: xs := by
      intro acc ys
      induction ys generalizing acc with
      | nil => intro hacc _; exact hacc
      | cons y ys' ih =>
        intro hacc hys
        simp only [List.foldl_cons]
        apply ih
        · split
          · exact hys y List.mem_cons_self
          · exact hacc
        · intro z hz; exact hys z (List.mem_cons_of_mem _ hz)
    exact aux x xs List.mem_cons_self (fun y hy => List.mem_cons_of_mem _ hy)

/-- Pick the next effect to apply from a single `(stage, subStage)` bucket `rem` (CR 6.3.3):
1. Prefer independent effects (earliest timestamp among them).
2. If every remaining effect participates in a dependency cycle (`indep = []`), fall back to the
   earliest timestamp in `rem` (CR 6.3.3c). -/
def pickNextInBucket (c : DerivedChars) (oid : ObjId) (rem : List ContinuousEffect) :
    Option ContinuousEffect :=
  let indep := rem.filter (isIndependent c oid rem)
  match pickEarliest indep with
  | some e => some e
  | none => pickEarliest rem

/-- `pickNextInBucket` always returns an element of `rem`. -/
theorem pickNextInBucket_mem {c : DerivedChars} {oid : ObjId} {rem : List ContinuousEffect}
    {e : ContinuousEffect} (h : pickNextInBucket c oid rem = some e) : e ∈ rem := by
  unfold pickNextInBucket at h
  dsimp only at h
  cases hp : pickEarliest (rem.filter (isIndependent c oid rem)) with
  | some e1 =>
    rw [hp] at h
    simp only [Option.some.injEq] at h
    subst h
    exact (List.mem_filter.mp (pickEarliest_mem hp)).1
  | none =>
    rw [hp] at h
    exact pickEarliest_mem h

/-- `pickNextInBucket` always succeeds on a non-empty bucket. -/
theorem pickNextInBucket_isSome {c : DerivedChars} {oid : ObjId} {x : ContinuousEffect}
    {xs : List ContinuousEffect} :
    (pickNextInBucket c oid (x :: xs)).isSome = true := by
  unfold pickNextInBucket
  dsimp only
  cases pickEarliest ((x :: xs).filter (isIndependent c oid (x :: xs))) with
  | some _ => rfl
  | none => rfl

/-- Remove the first occurrence of `e` (by `id`) from `rem`. -/
def removeEffectById (eid : Nat) : List ContinuousEffect → List ContinuousEffect
  | [] => []
  | x :: xs => if x.id == eid then xs else x :: removeEffectById eid xs

/-- Removing an effect that is present strictly decreases list length (**I12c** measure). -/
theorem removeEffectById_length_lt {l : List ContinuousEffect} {e : ContinuousEffect}
    (h : e ∈ l) : (removeEffectById e.id l).length < l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold removeEffectById
    rcases List.mem_cons.mp h with rfl | htail
    · simp
    · by_cases heq : (x.id == e.id) = true
      · simp [heq]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := ih htail
        omega

/-- Apply all effects in a single `(stage, subStage)` bucket using fuel-bounded structural
recursion (`fuel = rem.length`) (**I12c**), returning `(derivedChars, stepsExecuted)`. -/
def applyBucketLoop (oid : ObjId) :
    Nat → DerivedChars → List ContinuousEffect → DerivedChars × Nat
  | 0, c, _ => (c, 0)
  | fuel + 1, c, rem =>
    match pickNextInBucket c oid rem with
    | none => (c, 0)
    | some e =>
      let c1 := if e.appliesTo c oid then e.applyAt c oid else c
      let rem' := removeEffectById e.id rem
      let (cFinal, n) := applyBucketLoop oid fuel c1 rem'
      (cFinal, n + 1)

/-- Evaluate one `(stage, subStage)` bucket using its exact termination bound `bucket.length`
(**I12c**) (CR 6.3.3). -/
def applyBucket (oid : ObjId) (c : DerivedChars) (bucket : List ContinuousEffect) :
    DerivedChars × Nat :=
  applyBucketLoop oid bucket.length c bucket

/-- **I12c** (bucket termination bound): `applyBucketLoop oid fuel c rem` executes at most `fuel`
effect applications, and when `rem.length ≤ fuel` it consumes every effect in `rem` in exact
`rem.length` steps (even under dependency cycles). -/
theorem applyBucketLoop_steps_le (oid : ObjId) :
    ∀ (fuel : Nat) (c : DerivedChars) (rem : List ContinuousEffect),
      (applyBucketLoop oid fuel c rem).2 ≤ fuel
  | 0, _, _ => Nat.le_refl 0
  | fuel + 1, c, rem => by
    unfold applyBucketLoop
    cases pickNextInBucket c oid rem with
    | none => exact Nat.zero_le _
    | some e =>
      dsimp only
      have ih := applyBucketLoop_steps_le oid fuel
        (if e.appliesTo c oid then e.applyAt c oid else c)
        (removeEffectById e.id rem)
      omega

/-- **I12c** (bucket exactness): when `rem.length ≤ fuel`, `applyBucketLoop` processes all
`rem.length` effects without hitting fuel exhaustion. -/
theorem applyBucketLoop_exhausts (oid : ObjId) :
    ∀ (fuel : Nat) (c : DerivedChars) (rem : List ContinuousEffect),
      rem.length ≤ fuel → (applyBucketLoop oid fuel c rem).2 = rem.length
  | 0, c, rem, hle => by
    have : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | fuel + 1, c, rem, hle => by
    cases rem with
    | nil => rfl
    | cons x xs =>
      unfold applyBucketLoop
      have hsome := pickNextInBucket_isSome (c := c) (oid := oid) (x := x) (xs := xs)
      cases hp : pickNextInBucket c oid (x :: xs) with
      | none => rw [hp] at hsome; simp at hsome
      | some e =>
        dsimp only
        have hmem := pickNextInBucket_mem hp
        have hlt := removeEffectById_length_lt hmem
        have hlen : (removeEffectById e.id (x :: xs)).length = xs.length := by
          have aux : ∀ (l : List ContinuousEffect) (eid : Nat),
              (∃ y ∈ l, y.id = eid) → (removeEffectById eid l).length + 1 = l.length := by
            intro l eid
            induction l with
            | nil => rintro ⟨_, h, _⟩; cases h
            | cons a as iha =>
              rintro ⟨y, hy, hyd⟩
              unfold removeEffectById
              by_cases he : (a.id == eid) = true
              · simp [he]
              · simp only [he, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                rcases List.mem_cons.mp hy with rfl | hyt
                · exfalso; exact he (by simp [hyd])
                · have := iha ⟨y, hyt, hyd⟩; omega
          have := aux (x :: xs) e.id ⟨e, hmem, rfl⟩
          simp only [List.length_cons] at this
          omega
        have ih := applyBucketLoop_exhausts oid fuel
          (if e.appliesTo c oid then e.applyAt c oid else c)
          (removeEffectById e.id (x :: xs))
          (by simp only [List.length_cons] at hle; omega)
        rw [ih, hlen]
        rfl

/-- Evaluate a single `EffectStage` across all 5 sub-stages in strict order (CR 6.3.3). -/
def applyStage (oid : ObjId) (effs : List ContinuousEffect) (st : EffectStage)
    (c : DerivedChars) : DerivedChars × Nat :=
  SubStage.all.foldl (fun (acc, steps) ss =>
    let bucket := effs.filter fun e => e.op.stage == st && e.op.subStage == ss
    let (c', n) := applyBucket oid acc bucket
    (c', steps + n)) (c, 0)

/-- Apply object power and defense counters at the end of Stage 8 (CR 6.3.2h, 8.3). -/
def applyCounters (o : Object) (c : DerivedChars) : DerivedChars :=
  { c with
    power :=
      if c.powerLocked then c.power
      else
        let increases := if c.powerGainForbidden then 0 else o.plusPowerCounters
        let decreases := o.counterCount .minusOnePower
        c.power.map (· + Int.ofNat increases - Int.ofNat decreases)
    defense :=
      let increases := if c.defenseGainForbidden then 0 else o.counterCount .plusOneDefense
      c.defense.map (· + Int.ofNat increases - Int.ofNat o.minusDefenseCounters) }

/-- Full 8-stage continuous-effect evaluator returning `(derivedChars, totalSteps)`
(CR 6.3.2, 6.3.3). -/
def evalCharacteristicsWithSteps (effs : List ContinuousEffect) (o : Object) (face : CardFace)
    (oid : ObjId) (observePowerGains : Bool := false)
    (reductions : List (ContinuousPowerGainKey × Nat) := [])
    (bonuses : List (ContinuousPowerGainKey × Int) := []) (printedPowerGain : Option Int := none) : DerivedChars × Nat :=
  let base := { DerivedChars.ofBase o face with
    powerGainBonus := printedPowerGain.getD (DerivedChars.ofBase o face).powerGainBonus
    observeContinuousPowerGains := observePowerGains
    continuousPowerReductions := reductions
    continuousPowerBonuses := bonuses }
  let (afterStages, totalSteps) :=
    EffectStage.all.foldl (fun (acc, steps) st =>
      let (c', n) := applyStage oid effs st acc
      (c', steps + n)) (base, 0)
  (applyCounters o afterStages, totalSteps)

/-- Fast runtime equivalent of `applyStage`: skips all 5 sub-stages when `effs` has no
effects for `st`, and skips empty sub-stage buckets. -/
def applyStageFast (oid : ObjId) (effs : List ContinuousEffect) (st : EffectStage)
    (c : DerivedChars) : DerivedChars × Nat :=
  let stageEffs := effs.filter fun e => e.op.stage == st
  if stageEffs.isEmpty then (c, 0)
  else
    SubStage.all.foldl (fun (acc, steps) ss =>
      let bucket := stageEffs.filter fun e => e.op.subStage == ss
      if bucket.isEmpty then (acc, steps)
      else
        let (c', n) := applyBucket oid acc bucket
        (c', steps + n)) (c, 0)

private theorem applyBucket_nil (oid : ObjId) (c : DerivedChars) :
    applyBucket oid c [] = (c, 0) := rfl

private theorem filter_stage_substage (effs : List ContinuousEffect) (st : EffectStage)
    (ss : SubStage) :
    (effs.filter fun e => e.op.stage == st).filter (fun e => e.op.subStage == ss) =
    effs.filter (fun e => e.op.stage == st && e.op.subStage == ss) := by
  induction effs with
  | nil => rfl
  | cons e es ih =>
    cases hst : (e.op.stage == st) <;> cases hss : (e.op.subStage == ss) <;>
      simp [hst, hss, ih]

private theorem applyStage_eq_fast_aux (oid : ObjId) (effs : List ContinuousEffect)
    (st : EffectStage) (c : DerivedChars) :
    applyStage oid effs st c = applyStageFast oid effs st c := by
  unfold applyStage applyStageFast
  dsimp only
  cases h : (effs.filter fun e => e.op.stage == st) with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    have hsub : ∀ ss : SubStage,
        (effs.filter fun e => e.op.stage == st && e.op.subStage == ss) = [] := by
      intro ss
      rw [← filter_stage_substage, h]; rfl
    simp [SubStage.all, hsub, applyBucket_nil]
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hfn :
        (fun (acc : DerivedChars × Nat) (ss : SubStage) =>
          let bucket := effs.filter fun e => e.op.stage == st && e.op.subStage == ss
          let (c', n) := applyBucket oid acc.1 bucket
          (c', acc.2 + n)) =
        (fun (acc : DerivedChars × Nat) (ss : SubStage) =>
          let bucket := (x :: xs).filter fun e => e.op.subStage == ss
          if bucket.isEmpty then (acc.1, acc.2)
          else
            let (c', n) := applyBucket oid acc.1 bucket
            (c', acc.2 + n)) := by
      funext ⟨a, b⟩ ss
      dsimp only
      rw [← filter_stage_substage, h]
      cases ((x :: xs).filter fun e => e.op.subStage == ss) with
      | nil => simp [applyBucket_nil]
      | cons y ys => rfl
    exact congrFun (congrFun (congrArg List.foldl hfn) (c, 0)) SubStage.all

/-- Runtime replacement for `applyStage` (proved equal under standard axioms). -/
@[csimp] theorem applyStage_csimp : @applyStage = @applyStageFast := by
  funext oid effs st c
  exact applyStage_eq_fast_aux oid effs st c

/-- Fast runtime equivalent of `evalCharacteristicsWithSteps`: skips all 8 stages when `effs` is empty. -/
def evalCharacteristicsWithStepsFast (effs : List ContinuousEffect) (o : Object) (face : CardFace)
    (oid : ObjId) (observePowerGains : Bool := false)
    (reductions : List (ContinuousPowerGainKey × Nat) := [])
    (bonuses : List (ContinuousPowerGainKey × Int) := []) (printedPowerGain : Option Int := none) : DerivedChars × Nat :=
  let base := { DerivedChars.ofBase o face with
    powerGainBonus := printedPowerGain.getD (DerivedChars.ofBase o face).powerGainBonus
    observeContinuousPowerGains := observePowerGains
    continuousPowerReductions := reductions
    continuousPowerBonuses := bonuses }
  if effs.isEmpty then (applyCounters o base, 0)
  else
    let (afterStages, totalSteps) :=
      EffectStage.all.foldl (fun (acc, steps) st =>
        let (c', n) := applyStageFast oid effs st acc
        (c', steps + n)) (base, 0)
    (applyCounters o afterStages, totalSteps)

/-- Runtime replacement for `evalCharacteristicsWithSteps` (proved equal under standard axioms). -/
@[csimp] theorem evalCharacteristicsWithSteps_csimp :
    @evalCharacteristicsWithSteps = @evalCharacteristicsWithStepsFast := by
  funext effs o face oid obs red bon ppg
  unfold evalCharacteristicsWithSteps evalCharacteristicsWithStepsFast
  cases effs with
  | nil =>
    simp [EffectStage.all, applyStage, SubStage.all, applyBucket_nil]
  | cons e es =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, applyStage_csimp]

/-- Full 8-stage continuous-effect evaluator returning `DerivedChars` (CR 6.3.2, 6.3.3). -/
def evalCharacteristics (effs : List ContinuousEffect) (o : Object) (face : CardFace)
    (oid : ObjId) (observePowerGains : Bool := false)
    (reductions : List (ContinuousPowerGainKey × Nat) := [])
    (bonuses : List (ContinuousPowerGainKey × Int) := []) (printedPowerGain : Option Int := none) : DerivedChars :=
  (evalCharacteristicsWithSteps effs o face oid observePowerGains reductions bonuses printedPowerGain).1

/-- Helper: partition sum across disjoint predicates equals total length. -/
theorem filter_partition_sum {α : Type} (l : List α) {β : Type} [DecidableEq β]
    (keys : List β) (hnd : keys.Nodup) (f : α → β) (hcov : ∀ x ∈ l, f x ∈ keys) :
    (keys.map fun k => (l.filter fun x => decide (f x = k)).length).sum = l.length := by
  induction l with
  | nil =>
    have h0 : ∀ ks : List β, (ks.map fun _ => (0 : Nat)).sum = 0 := by
      intro ks; induction ks with | nil => rfl | cons _ t iht => simp [iht]
    simpa using h0 keys
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, f y ∈ keys := fun y hy => hcov y (List.mem_cons_of_mem _ hy)
    have hx : f x ∈ keys := hcov x List.mem_cons_self
    have ih' := ih hxs
    have step : ∀ (ks : List β), ks.Nodup → f x ∈ ks →
        (ks.map fun k => ((x :: xs).filter fun y => decide (f y = k)).length).sum =
        (ks.map fun k => (xs.filter fun y => decide (f y = k)).length).sum + 1 := by
      intro ks
      induction ks with
      | nil => intro _ hmem; cases hmem
      | cons k kt ihk =>
        intro hknd hmem
        rw [List.nodup_cons] at hknd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | htail
        · have hrest : kt.map (fun k' => ((x :: xs).filter fun y => decide (f y = k')).length) =
              kt.map (fun k' => (xs.filter fun y => decide (f y = k')).length) := by
            apply List.map_congr_left
            intro k' hk'
            have hne : f x ≠ k' := fun heq => hknd.1 (heq ▸ hk')
            simp [hne]
          rw [List.filter_cons, hrest]
          simp only [decide_true, ↓reduceIte, List.length_cons]
          omega
        · have hne : f x ≠ k := fun heq => hknd.1 (heq ▸ htail)
          have hsub := ihk hknd.2 htail
          rw [List.filter_cons]
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega
    rw [step keys hnd hx, ih']
    rfl

/-- **I12c** (global inner termination bound): across all 8 stages × 5 sub-stages,
`evalCharacteristicsWithSteps` executes **exact `effs.length` total applications** — every effect
belongs to a unique `(stage, subStage)` bucket and terminates in `effs.length` steps even under
arbitrary dependency cycles (CR 6.3.2, 6.3.3). -/
theorem evalCharacteristics_steps_eq (effs : List ContinuousEffect) (o : Object) (face : CardFace)
    (oid : ObjId) :
    (evalCharacteristicsWithSteps effs o face oid).2 = effs.length := by
  have hfold_sub : ∀ (st : EffectStage) (c0 : DerivedChars) (s0 : Nat) (subs : List SubStage),
      (subs.foldl (fun (acc, steps) ss =>
        let bucket := effs.filter fun e => e.op.stage == st && e.op.subStage == ss
        let (c', n) := applyBucket oid acc bucket
        (c', steps + n)) (c0, s0)).2 =
      s0 + (subs.map fun ss =>
        (effs.filter fun e => e.op.stage == st && e.op.subStage == ss).length).sum := by
    intro st c0 s0 subs
    induction subs generalizing c0 s0 with
    | nil => simp
    | cons ss rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      have hex : (applyBucket oid c0
          (effs.filter fun e => e.op.stage == st && e.op.subStage == ss)).2 =
          (effs.filter fun e => e.op.stage == st && e.op.subStage == ss).length :=
        applyBucketLoop_exhausts oid _ c0 _ (Nat.le_refl _)
      rw [hex]
      omega
  have hfold_stage : ∀ (c0 : DerivedChars) (s0 : Nat) (sts : List EffectStage),
      (sts.foldl (fun (acc, steps) st =>
        let (c', n) := applyStage oid effs st acc
        (c', steps + n)) (c0, s0)).2 =
      s0 + (sts.map fun st =>
        (SubStage.all.map fun ss =>
          (effs.filter fun e => e.op.stage == st && e.op.subStage == ss).length).sum).sum := by
    intro c0 s0 sts
    induction sts generalizing c0 s0 with
    | nil => simp
    | cons st rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      have hs := hfold_sub st c0 0 SubStage.all
      unfold applyStage
      rw [hs]
      omega
  unfold evalCharacteristicsWithSteps
  dsimp only
  rw [hfold_stage]
  simp only [Nat.zero_add]
  let pairs : List (EffectStage × SubStage) :=
    EffectStage.all.flatMap fun st => SubStage.all.map fun ss => (st, ss)
  have hsum_eq : (EffectStage.all.map fun st =>
      (SubStage.all.map fun ss =>
        (effs.filter fun e => e.op.stage == st && e.op.subStage == ss).length).sum).sum =
      (pairs.map fun p => (effs.filter fun e => decide ((e.op.stage, e.op.subStage) = p)).length).sum := by
    dsimp only [pairs, EffectStage.all, SubStage.all]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hpred : ∀ (st : EffectStage) (ss : SubStage),
        (effs.filter fun e => e.op.stage == st && e.op.subStage == ss) =
        (effs.filter fun e => decide ((e.op.stage, e.op.subStage) = (st, ss))) := by
      intro st ss
      apply congrArg (fun p => effs.filter p)
      funext e
      by_cases h1 : e.op.stage = st <;> by_cases h2 : e.op.subStage = ss <;> simp [h1, h2]
    simp only [hpred, Nat.add_assoc]
  rw [hsum_eq]
  have hp_nd : pairs.Nodup := by decide
  have hp_cov : ∀ e ∈ effs, (e.op.stage, e.op.subStage) ∈ pairs := by
    intro e _
    cases e.op.stage <;> cases e.op.subStage <;> decide
  exact filter_partition_sum effs pairs hp_nd (fun e => (e.op.stage, e.op.subStage)) hp_cov

/-- **L5** (independent relational specification of 8-stage continuous effect evaluation)
(CR 6.3.2, 6.3.3): explicitly chains Stage 1 → Stage 2 → Stage 3 → Stage 4 → Stage 5 → Stage 6 →
Stage 7 → Stage 8 → Counters. -/
inductive StageOrderSpec (effs : List ContinuousEffect) (o : Object) (face : CardFace)
    (oid : ObjId) : DerivedChars → Prop where
  /-- Exact 8-stage derivation from printed base characteristics followed by object counters. -/
  | eval
      (c0 c1 c2 c3 c4 c5 c6 c7 c8 cOut : DerivedChars)
      (h0 : c0 = DerivedChars.ofBase o face)
      (h1 : c1 = (applyStage oid effs .stage1Copy c0).1)
      (h2 : c2 = (applyStage oid effs .stage2Controller c1).1)
      (h3 : c3 = (applyStage oid effs .stage3NameColorText c2).1)
      (h4 : c4 = (applyStage oid effs .stage4TypeSubtype c3).1)
      (h5 : c5 = (applyStage oid effs .stage5Supertype c4).1)
      (h6 : c6 = (applyStage oid effs .stage6Ability c5).1)
      (h7 : c7 = (applyStage oid effs .stage7BaseNumeric c6).1)
      (h8 : c8 = (applyStage oid effs .stage8ModNumeric c7).1)
      (hOut : cOut = applyCounters o c8) :
      StageOrderSpec effs o face oid cOut

/-- **L5** (soundness): `evalCharacteristics` satisfies the independent `StageOrderSpec`. -/
theorem evalCharacteristics_matches_spec (effs : List ContinuousEffect) (o : Object)
    (face : CardFace) (oid : ObjId) :
    StageOrderSpec effs o face oid (evalCharacteristics effs o face oid) := by
  exact StageOrderSpec.eval
    (DerivedChars.ofBase o face)
    (applyStage oid effs .stage1Copy (DerivedChars.ofBase o face)).1
    (applyStage oid effs .stage2Controller _).1
    (applyStage oid effs .stage3NameColorText _).1
    (applyStage oid effs .stage4TypeSubtype _).1
    (applyStage oid effs .stage5Supertype _).1
    (applyStage oid effs .stage6Ability _).1
    (applyStage oid effs .stage7BaseNumeric _).1
    (applyStage oid effs .stage8ModNumeric _).1
    (evalCharacteristics effs o face oid)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **L5** (uniqueness): `StageOrderSpec` determines derived characteristics uniquely. -/
theorem StageOrderSpec.unique {effs : List ContinuousEffect} {o : Object} {face : CardFace}
    {oid : ObjId} {c1 c2 : DerivedChars}
    (h1 : StageOrderSpec effs o face oid c1) (h2 : StageOrderSpec effs o face oid c2) :
    c1 = c2 := by
  cases h1
  cases h2
  simp_all

/-! ### Asset Cost Calculation (CR 5.1.5) & L5 Relational Specification -/

/-- Calculate the final `AssetCost` following cost-calculation order (CR 5.1.5):
1. Optional cost-setting replacement (`setRes`),
2. All cost increases (`increases`),
3. All cost reductions (`reductions`), floored at 0 (CR 2.0.3, 5.1.5). -/
def calcFinalAssetCost (base : AssetCost) (setRes : Option Nat)
    (increases reductions : List Nat) : AssetCost :=
  let afterSet := match setRes with | some v => v | none => base.resources
  let afterInc := afterSet + increases.sum
  let finalRes := afterInc - reductions.sum
  { base with resources := finalRes }

/-- **L5** (independent relational specification of asset-cost calculation) (CR 5.1.5):
relates `(base, setRes, increases, reductions)` to the final resource cost via explicit
Set → Increase → Reduce (floor 0) steps. -/
inductive AssetCostSpec (base : AssetCost) (setRes : Option Nat)
    (increases reductions : List Nat) : AssetCost → Prop where
  /-- Reduction meets or exceeds `afterSet + increases`: resource cost floors at 0. -/
  | floored (afterSet : Nat)
      (hSet : afterSet = setRes.getD base.resources)
      (hLe : afterSet + increases.sum ≤ reductions.sum) :
      AssetCostSpec base setRes increases reductions { base with resources := 0 }
  /-- `afterSet + increases` exceeds reduction: exact positive difference remains. -/
  | positive (afterSet : Nat)
      (hSet : afterSet = setRes.getD base.resources)
      (hLt : reductions.sum < afterSet + increases.sum) :
      AssetCostSpec base setRes increases reductions
        { base with resources := afterSet + increases.sum - reductions.sum }

/-- **L5** (soundness): `calcFinalAssetCost` satisfies `AssetCostSpec` (CR 5.1.5). -/
theorem calcFinalAssetCost_matches_spec (base : AssetCost) (setRes : Option Nat)
    (increases reductions : List Nat) :
    AssetCostSpec base setRes increases reductions
      (calcFinalAssetCost base setRes increases reductions) := by
  unfold calcFinalAssetCost
  dsimp only
  have hset : (match setRes with | some v => v | none => base.resources) =
      setRes.getD base.resources := by cases setRes <;> rfl
  by_cases h : reductions.sum < setRes.getD base.resources + increases.sum
  · rw [hset]
    exact AssetCostSpec.positive (setRes.getD base.resources) rfl h
  · have hle : setRes.getD base.resources + increases.sum ≤ reductions.sum := by omega
    have hz : setRes.getD base.resources + increases.sum - reductions.sum = 0 := by omega
    rw [hset, hz]
    exact AssetCostSpec.floored (setRes.getD base.resources) rfl hle

/-- **L5** (uniqueness): `AssetCostSpec` determines the final `AssetCost` uniquely. -/
theorem AssetCostSpec.unique {base : AssetCost} {setRes : Option Nat}
    {inc red : List Nat} {out1 out2 : AssetCost}
    (h1 : AssetCostSpec base setRes inc red out1)
    (h2 : AssetCostSpec base setRes inc red out2) :
    out1 = out2 := by
  cases h1 with
  | floored a1 hs1 hl1 =>
    cases h2 with
    | floored _ _ _ => rfl
    | positive a2 hs2 hlt2 => subst hs1 hs2; omega
  | positive a1 hs1 hlt1 =>
    cases h2 with
    | floored a2 hs2 hl2 => subst hs1 hs2; omega
    | positive a2 hs2 _ => subst hs1 hs2; rfl

end Fab

end
