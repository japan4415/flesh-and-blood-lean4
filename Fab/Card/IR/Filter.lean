module

public import Fab.Core.Ids
public import Fab.Core.Supertype
public import Fab.Core.CardType
public import Fab.Core.Property
public import Fab.Core.Keyword

/-!
# Effect IR filters, references, expressions, and conditions

Pure syntactic building blocks for the Flesh and Blood effect IR (CR 1.7, 6.0-6.6).
This module belongs to the `Card` layer and does not import `GameState`.
-/

@[expose] public section

namespace Fab

/-- A printed card property that a temporary effect can remove from all cards a hero owns. -/
inductive OwnedBaseProperty where
  /-- The color strip, independently of the card's pitch. -/
  | color
  /-- Class and talent supertypes, independently of grants from other effects. -/
  | classAndTalent
  /-- Abilities supplied by the card's printed text. -/
  | printedAbilities
deriving DecidableEq, Repr, Hashable

/-- Lexical variable identifier bound by IR combinators such as die rolls or reveals. -/
structure VarId where
  /-- Zero-based binder identifier. -/
  n : Nat
deriving DecidableEq, Repr, Hashable, Ord

/-- Escape-hatch identifier for rare custom card effects (design.md §7.1). -/
structure CustomId where
  /-- Unique custom handler name. -/
  val : String
deriving DecidableEq, Repr, Hashable, Ord

/-- Zone reference in the IR, independent of `GameState` (CR 3.0-3.16). -/
inductive ZoneRef where
  /-- Player's hand (CR 3.10). -/
  | hand
  /-- Player's main deck (CR 3.7). -/
  | deck
  /-- Player's arsenal (CR 3.2). -/
  | arsenal
  /-- Player's pitch zone (CR 3.14). -/
  | pitch
  /-- Player's graveyard (CR 3.0). -/
  | graveyard
  /-- Player's banished zone (CR 3.3). -/
  | banished
  /-- Player's permanent / arena zone (CR 3.0.5, 3.13). -/
  | arena
  /-- Player's equipment zones (Head / Chest / Arms / Legs). -/
  | equipment
  /-- Player's weapon zones (CR 3.16). -/
  | weapon
  /-- Shared combat chain zone (CR 3.5). -/
  | combatChain
  /-- Player's soul zone (CR 3.9). -/
  | soul
  /-- Player's inventory zone (CR 4.1.4). -/
  | inventory
  /-- Any zone (used in replacement watchers such as "from anywhere"). -/
  | any
deriving DecidableEq, Repr

/-- Player reference in the IR. -/
inductive PlayerRef where
  /-- Controller of the source card or ability. -/
  | controller
  /-- An opposing hero (in 1v1, the opponent). -/
  | opposingHero
  /-- The attacking hero on the current combat chain. -/
  | attackingHero
  /-- The defending hero on the current combat chain. -/
  | defendingHero
  /-- The current turn player. -/
  | turnPlayer
  /-- Owner or controller of target slot `i`. -/
  | ownerOfSlot (i : Nat)
  /-- A player bound to a target slot during declaration. -/
  | seated (p : PlayerId)
deriving DecidableEq, Repr

/-- Counter kinds tracked on arena objects (CR 2.0, 8.3). -/
inductive CounterKind where
  /-- `-1{d}` defense counter (Battleworn, Temper, Guardwell, Buckling Blow). -/
  | minusOneDefense
  /-- A counter adding one defense to its object. -/
  | plusOneDefense
  /-- `+1{p}` power counter (Dawnblade). -/
  | plusOnePower
  /-- `-1{p}` power counter (Miller's Grindstone). -/
  | minusOnePower
  /-- Energy counter (Fyendal's Spring Tunic). -/
  | energy
  /-- Steam counter (Mechanologist items). -/
  | steam
  /-- Aim counter (Ranger arrows). -/
  | aim
  /-- Named generic counter for future sets. -/
  | named (label : String)
deriving DecidableEq, Repr

/-- What happens to a Dagger after its independently dealt damage is settled. -/
inductive DaggerFlickOutcome where
  /-- Destroy the dagger whether or not its damage was prevented. -/
  | destroy
  /-- Retain the dagger after its damage is settled. -/
  | keep
  /-- Draw on a hit, then destroy the dagger. -/
  | drawAndDestroy
deriving DecidableEq, Repr

/-- Placement position when putting a card into a deck (CR 3.7). -/
inductive DeckPos where
  /-- Top of the deck. -/
  | top
  /-- Bottom of the deck. -/
  | bottom
  /-- Place below this many cards, or at the bottom of a shorter deck. -/
  | index (preceding : Nat)
  /-- Controller chooses top or bottom of the deck (Stroke of Foresight). -/
  | topOrBottom
  /-- Shuffled into the deck (Remembrance, Hope Merchant's Hood). -/
  | shuffle
deriving DecidableEq, Repr

/-- Duration of a continuous effect, play permission, or damage prevention shield (CR 6.2). -/
inductive Duration where
  /-- Lasts until the current chain link ends (CR 7.0). -/
  | thisChainLink
  /-- Lasts until the current combat chain closes (CR 7.7). -/
  | thisCombatChain
  /-- Lasts until the end of the current turn (CR 4.4.3). -/
  | thisTurn
  /-- Lasts during the affected player's next action phase (Spinal Crush, Cranial Crush). -/
  | nextActionPhase
  /-- The action phase in which a previously scheduled restriction is active (CR 4.3, 4.4). -/
  | thisActionPhase
  /-- Lasts during the affected player's next end phase (CR 4.4). -/
  | nextEndPhase
  /-- Lasts until the start of the effect controller's next turn. -/
  | untilStartOfNextTurn
  /-- Lasts until the end of the affected player's next turn (Crush Confidence). -/
  | untilEndOfNextTurn
  /-- Lasts as long as the source object remains in the arena (CR 6.2.2). -/
  | whileSourceInArena
  /-- Permanent continuous effect (no automatic expiration). -/
  | permanent
deriving DecidableEq, Repr

/-- Pure syntactic filter matching card or object characteristics (CR 2.0-2.16). -/
structure CardFilter where
  /-- Required supertypes (all listed must be present, e.g., Brute, Guardian, Ninja). -/
  supertypes : List Supertype := []
  /-- Any of these supertypes must be present when non-empty. -/
  anySupertypes : List Supertype := []
  /-- Required functional card types (all listed must be present). -/
  types : List CardType := []
  /-- Any of these functional card types must be present when non-empty. -/
  anyTypes : List CardType := []
  /-- Any of these subtypes must be present when non-empty (e.g., club or hammer). -/
  anySubtypes : List Subtype := []
  /-- Required subtypes (all listed must be present). -/
  subtypes : List Subtype := []
  /-- Excluded subtypes (none listed may be present). -/
  excludeSubtypes : List Subtype := []
  /-- Excluded card types (e.g., non-equipment defending cards). -/
  excludeTypes : List CardType := []
  /-- Exclude objects participating on the active link when selecting permanents for destruction. -/
  notOnActiveCombatLink : Bool := false
  /-- Accept a Hero or an Ally, without allowing other kinds of living objects. -/
  heroOrAlly : Bool := false
  /-- Required printed or granted keywords (e.g., Combo). -/
  keywords : List KeywordInst := []
  /-- Require a specialization keyword, regardless of its hero name. -/
  requiresSpecialization : Bool := false
  /-- Limit to cards with a Contract ability. -/
  requiresContract : Bool := false
  /-- Require a functional Ward keyword, regardless of its current value. -/
  requiresWard : Bool := false
  /-- When non-empty, card name must appear in this list (e.g., Lord of Wind, Nimblism). -/
  nameIn : List String := []
  /-- Match a Gold object, including an object with a functional counts-as-Gold ability. -/
  goldObject : Bool := false
  /-- Match a Runechant, including a functional counts-as-Runechant ability. -/
  runechantObject : Bool := false
  /-- Match a case-insensitive phrase of whole words in a printed or alternate card name (CR 2.7.5). -/
  nameContains : Option String := none
  /-- When provided, at least one of these whole-word name phrases must match. -/
  anyNameContains : List String := []
  /-- Minimum printed or effective resource cost (inclusive). -/
  minCost : Option Nat := none
  /-- Maximum printed or effective resource cost (inclusive). -/
  maxCost : Option Nat := none
  /-- Let tokens match independently of the maximum resource cost. -/
  tokensIgnoreMaxCost : Bool := false
  /-- Minimum printed or effective power `{p}` (inclusive). -/
  minPower : Option Int := none
  /-- Maximum printed or effective power `{p}` (inclusive). -/
  maxPower : Option Int := none
  /-- Match a card with exactly this base power before power bonuses. -/
  exactBasePower : Option Int := none
  /-- Match a card whose base power is at most this value, before power bonuses. -/
  maxBasePower : Option Int := none
  /-- Match a card with no base defense, which is distinct from base defense zero. -/
  missingBaseDefense : Bool := false
  /-- Match an exact defense value, including zero, when one is specified. -/
  exactDefense : Option Int := none
  /-- Maximum printed or effective defense (inclusive). -/
  maxDefense : Option Int := none
  /-- Optional color strip filter. -/
  color : Option ColorStrip := none
  /-- Excluded color strips. An object without a color still matches. -/
  excludeColors : List ColorStrip := []
  /-- Optional flag requiring a weapon attack (attack-proxy or weapon). -/
  isWeaponAttack : Bool := false
  /-- When targeting an attack, require that its Fragment effect resolved. -/
  requiresResolvedFragment : Bool := false
  /-- Require an attack installed on a combat chain link. -/
  requiresOnCombatChain : Bool := false
deriving DecidableEq, Repr

/-- Empty card filter matching any card or object. -/
def CardFilter.any : CardFilter := {}

/-- Filter matching any attack action card. -/
def CardFilter.attackAction : CardFilter :=
  { types := [.action], subtypes := [.attack] }

/-- Filter matching any weapon attack. -/
def CardFilter.weaponAttack : CardFilter :=
  { isWeaponAttack := true }

/-- Filter matching a Gold object even when it is not a Gold token. -/
def CardFilter.gold : CardFilter := { goldObject := true }

/-- Filter matching items with cost 0 or 1, including item tokens without a cost property. -/
def CardFilter.lowCostItem : CardFilter :=
  { subtypes := [.item], maxCost := some 1, tokensIgnoreMaxCost := true }

/-- Filter matching any non-equipment card. -/
def CardFilter.nonEquipment : CardFilter :=
  { excludeTypes := [.equipment] }

/-- Target category for a play-time target slot (CR 5.1.2c). -/
inductive TargetKind where
  /-- A public card or object on the stack or in the arena that could deal damage. -/
  | publicDamageSource
  /-- A hero. -/
  | hero
  /-- An opposing hero. -/
  | opposingHero
  /-- A hero with the indicated name, including their comma-separated title. -/
  | heroWithName (name : String)
  /-- A hero who paid for at least two plays with the same card name this turn. -/
  | heroWithRepeatedCardPlay
  /-- Hero defending the activating player’s current attack, with an optional hero-attack requirement. -/
  | defendingHero (attackedByHero : Bool := false)
  /-- An attack action card on the combat chain or stack. -/
  | attackAction
  /-- A public action card in the arena or a card-layer on the stack. -/
  | actionCard
  /-- A weapon attack on the combat chain. -/
  | weaponAttack
  /-- The current attack regardless of whether it is made by a card, a weapon, or an ally. -/
  | anyAttack
  /-- The active attack on which a wager has been established. -/
  | wageringAttack
  /-- The active attack if it is attacking the hero with the indicated name. -/
  | attackTargetingHeroName (name : String)
  /-- An attack on any open combat-chain link or on the stack. -/
  | attackOnChainOrQueue
  /-- An attack on the combat chain or stack controlled by the announcing hero. -/
  | controlledAttackOnChainOrQueue
  /-- An attack on the chain or stack matching an attack filter, or made by a source matching a source filter. -/
  | attackMatching (filters sourceFilters : List CardFilter)
  /-- An attack on the combat chain or stack whose current power exceeds its base power. -/
  | attackAboveBasePower
  /-- The attacking card on the active link, including a weapon used as an attack-source (CR 7.2.2b). -/
  | activeAttackingCard
  /-- A current attacking card whose attack is directed at the activating hero. -/
  | attackTargetingYou
  /-- An attack action card the announcing player controls on the active link. -/
  | activeControlledAttackAction
  /-- A weapon permanent controlled by a player. -/
  | weapon (p : PlayerRef)
  /-- A public Dagger controlled by the specified player, optionally off the active link. -/
  | dagger (p : PlayerRef) (offLink : Bool)
  /-- A public Dagger card or token in the arena or on the stack, with no controller restriction. -/
  | anyDagger
  /-- A weapon permanent without a controller requirement. -/
  | anyWeapon
  /-- An equipment permanent controlled by a player. -/
  | equipment (p : PlayerRef)
  /-- Face-down equipment equipped by the activating player. -/
  | ownEquippedFaceDown
  /-- A public equipment permanent without a controller restriction. -/
  | anyEquipment
  /-- A public equipment, item, or weapon in the arena or on the stack. -/
  | equipmentItemOrWeapon
  /-- A public permanent without a controller requirement. -/
  | anyPermanent
  /-- A public card or face-down arsenal card with a freeze effect. -/
  | frozenCard
  /-- A public non-hero permanent controlled by an opponent. -/
  | opposingPermanent
  /-- A face-up aura permanent controlled by a player. -/
  | aura (p : PlayerRef)
  /-- A public aura in the arena or waiting to resolve on the stack. -/
  | anyAura
  /-- A public non-hero permanent controlled by the specified player. -/
  | permanent (p : PlayerRef)
  /-- A controlled equipment permanent with at least one counter of the specified kind. -/
  | equipmentWithCounter (p : PlayerRef) (counter : CounterKind)
  /-- A defending card on the current chain link. -/
  | defendingCard
  /-- A card defending an attack from this ability's source, even on an earlier link (CR 7.0.5). -/
  | cardDefendingSource (source : Option ObjId := none)
  /-- A card on the combat chain or stack, including a defending card (CR 1.8.5a). -/
  | combatCard
  /-- A card that is attacking or defending on an open combat-chain link. -/
  | attackingOrDefendingCard
  /-- A physical or created card on the stack (CR 1.8.5a, 8.5.25). -/
  | stackCard
  /-- A card on the stack whose cost is lower than the count of matching controlled permanents. -/
  | stackCardCostBelowControlled (permanents : CardFilter)
  /-- A card defending an attack that matches the filter on any open link (CR 7.0.5). -/
  | cardDefendingAttack (attack : CardFilter)
  /-- A card defending an attack the announcer controls with at least the specified base power. -/
  | cardDefendingControlledAttack (minBasePower : Int)
  /-- Another attack on a combat-chain link or in the queue. -/
  | otherAttackOnChainOrQueue (source : Option ObjId := none)
  /-- A card in a specific player's zone (e.g., graveyard for Lord of Wind / Remembrance). -/
  | cardInZone (p : PlayerRef) (z : ZoneRef)
  /-- A public living card in the arena, with an optional opposing-controller restriction (CR 1.8.5). -/
  | livingCard (opposingOnly : Bool := false)
  /-- A face-up living Ally that is currently frozen. -/
  | frozenAlly
  /-- A face-up non-hero permanent that is currently frozen. -/
  | frozenPermanent
deriving DecidableEq, Repr

/-- Specification of a single target slot declared when playing or activating (CR 5.1.2c). -/
structure TargetSpec where
  /-- Category of legal targets. -/
  kind : TargetKind
  /-- Additional characteristic filter on legal targets. -/
  filter : CardFilter := {}
  /-- Minimum number of targets required (`0` for "up to N"). -/
  minCount : Nat := 1
  /-- Maximum number of targets allowed (`none` means X or unbounded). -/
  maxCount : Option Nat := some 1
  /-- Independent instructions of a living-card trigger survive an invalid target (CR 5.3.4b). -/
  resolveUntargetedEffects : Bool := false
  /-- This required slot must name a different object from earlier targets. -/
  distinctFromEarlier : Bool := false
  /-- Require control by the hero declaring the target. -/
  controlledByDeclarer : Bool := false
  /-- The source object itself cannot satisfy this declaration. -/
  excludeSource : Bool := false
deriving DecidableEq, Repr

/-- Object reference inside an effect body. -/
inductive ObjRef where
  /-- The source card or ability object itself ("this"). -/
  | self_
  /-- The object(s) chosen for target slot `i` (0-indexed into `EffectDef.targets`). -/
  | slot (i : Nat)
  /-- The object bound to a target slot when a layer was put on the stack. -/
  | declared (id : ObjId)
  /-- A lexically bound object variable. -/
  | var (v : VarId)
  /-- The active attack on the current chain link. -/
  | currentAttack
  /-- The physical source of the attack that caused a delayed hit trigger. -/
  | triggerAttackSource
  /-- The card discarded as an additional cost or triggering event. -/
  | lastDiscarded
deriving DecidableEq, Repr

/-- Base combat statistic that a chain effect can set or scale. -/
inductive ChainBaseStat where
  /-- The attacking card's base power. -/
  | power
  /-- The defending card's base defense. -/
  | defense
deriving DecidableEq, Repr

/-- A value that substitutes for a printed property in every zone (CR 5.4.5). -/
inductive PropertyValue where
  /-- A printed constant plus Boost costs paid by the card's controller on this combat chain. -/
  | boostCountPlus (base : Nat)
  /-- Distinct printed resource costs in the controller's pitch zone, times a factor. -/
  | distinctPitchCostsTimes (factor : Nat)
  /-- The number of public permanents of this name controlled by this card's controller. -/
  | controlledPermanentNames (name : String)
  /-- The number of controlled equipment whose live name contains these words. -/
  | controlledEquipmentWithName (words : String)
  /-- The greatest base power among the controller's weapons, or zero if none has power. -/
  | highestControlledWeaponBasePower
  /-- Highest base power or defense among the other matching cards on the combat chain. -/
  | maximumMatchingChainBaseStat (filter : CardFilter) (property : ChainBaseStat)
  /-- Choose the base property according to a six-power card entering the controller's banished zone. -/
  | ifBanishedSixPowerThisTurn (present absent : Int)
  /-- Choose the base property according to control of a matching arena object (CR 5.4.5). -/
  | ifControlsNamedArenaObject (names : List String) (present absent : Int)
  /-- The number of opposing living heroes with more life than this card's controller. -/
  | opposingHigherLife
  /-- Choose the base property by whether every other living hero has more life. -/
  | ifLessLifeThanEachOpponent (lowest otherwise : Int)
  /-- Select a base value by how many matching cards were pitched to play this exact card. -/
  | playPitchTiers (filter : CardFilter) (tiers : List Int)
  /-- Number of public action cards defending on the active combat link. -/
  | defendingActionsOnActiveLink
deriving DecidableEq, Repr

/-- Integer-valued expression inside an effect body. -/
inductive NumExpr where
  /-- Cards this hero has banished from their own soul on the open chain. -/
  | ownSoulBanishmentsThisChain
  /-- Constant integer value. -/
  | const (n : Int)
  /-- The number of heroes at the start of this game, including any later eliminated. -/
  | startingHeroCount
  /-- The chosen value of `X` from play/cost declaration (CR 5.1.2). -/
  | xValue
  /-- The chosen value of X increased by a printed constant. -/
  | xValuePlus (offset : Nat)
  /-- The chosen value of X multiplied by a printed constant. -/
  | xValueTimes (factor : Nat)
  /-- Number of counters of kind `k` on the effect source, using its last known state if it left. -/
  | sourceCounterCount (k : CounterKind)
  /-- Integer value bound to lexical variable `v` (e.g., die roll or reveal count). -/
  | varVal (v : VarId)
  /-- Number of cards currently in player `p`'s hand (Tome of Fyendal). -/
  | handCount (p : PlayerRef)
  /-- Number of matching cards actually equipped to the player's slots. -/
  | equippedCount (p : PlayerRef) (filter : CardFilter)
  /-- Number of attacks that have hit on the current combat chain (Fluster Fist). -/
  | chainHits
  /-- Count attack links that hit on the open combat chain. -/
  | attackHitsOnChain
  /-- Count wagers already registered for the active attack. -/
  | activeAttackWagers
  /-- Count hits by weapons of this subtype on the current chain, including flicked daggers. -/
  | weaponHitsOnChain (subtype : Subtype)
  /-- Count the controller's weapon attacks that actually hit this turn. -/
  | weaponAttackHitsThisTurn
  /-- Paid Boost costs by the controller on this combat chain. -/
  | chainBoostCount
  /-- The number of Boost costs paid by the controller during this turn. -/
  | turnBoostCount
  /-- Count matching cards pitched by the controller this turn. -/
  | pitchedMatchingCountThisTurn (filter : CardFilter)
  /-- Arena departures during the current turn of tokens with this public name. -/
  | departedTokenCountThisTurn (name : String)
  /-- Clashes won by the controller this turn, multiplied by this factor. -/
  | clashWinsThisTurn (factor : Nat)
  /-- Count distinct defending cards still on the combat chain, optionally only those opponents control. -/
  | defendingCardsOnChain (opposingOnly : Bool := false) (filter : CardFilter := .any)
  /-- Count current defending cards on the declared attack target, scaled and offset. -/
  | defendingCardsOnTargetAttack (factor : Nat) (base : Int)
  /-- Count the controller's attacks this turn with the weapon behind the declared attack target. -/
  | attacksWithTargetWeapon (factor : Nat)
  /-- Count cards in every pitch zone, multiplied by this factor. -/
  | allPitchCardsTimes (factor : Nat)
  /-- Actual card draws after the specified size of this turn's draw history. -/
  | drawsSince (historySize : Nat)
  /-- Count other heroes still in the game. -/
  | opposingHeroCount
  /-- Count Gold objects the controller currently controls. -/
  | controlledGold
  /-- Number of the controller's open chain links with the indicated supertype (CR 7.0.3c). -/
  | chainLinksWithSupertype (supertype : Supertype)
  /-- Other live cards controlled on the combat chain, matching by base power and cost. -/
  | otherMatchingChainCards (filter : CardFilter)
  /-- Face-up cards of the named kind controlled on the stack or in the arena. -/
  | controlledCardsNamed (name : String) (factor : Nat := 1)
  /-- Number of equipment cards controlled by the indicated hero, including chain defenders. -/
  | controlledEquipment (player : PlayerRef)
  /-- Count matching cards in a zone and add a printed constant to that count. -/
  | zoneCountPlus (player : PlayerRef) (zone : ZoneRef) (filter : CardFilter) (base : Int)
  /-- Count distinct controlled cards matching any filter or, when included, frozen. -/
  | controlledCardCountPlus (player : PlayerRef) (filters : List CardFilter)
      (includeFrozen : Bool) (base : Int)
  /-- Count matching permanents (including tokens) controlled by the effect controller. -/
  | controlledPermanentCountPlus (filter : CardFilter) (base : Nat)
  /-- Count different current names among tokens with this subtype in the arena. -/
  | distinctArenaTokenNames (subtype : Subtype)
  /-- Subtract the number of face-up banished cards with this keyword from the base value. -/
  | subtractBanishedWithKeyword (base : Int) (keyword : KeywordInst)
  /-- Count matching cards across all graveyards and add a printed constant. -/
  | allGraveyardsCountPlus (filter : CardFilter) (base : Int)
  /-- Half of bound variable `v`, rounded down (Scabskin Leathers, Barkbone Strapping). -/
  | halfRoundDown (v : VarId)
  /-- Constant minus a lexically bound value. -/
  | subtractBound (base : Int) (v : VarId)
  /-- Number of cards currently in player `p`'s Soul sub-zone (MON: Boltyn / Light). -/
  | soulCount (p : PlayerRef)
  /-- Number of cards currently in player `p`'s Banished zone (MON: Shadow / Chane / Levia). -/
  | banishedCount (p : PlayerRef)
  /-- Count matching cards banished to pay for this play, plus a printed constant. -/
  | banishedForPlayCount (filter : CardFilter) (base : Int := 0)
  /-- Scale the number of Scrap payments for this card. -/
  | scrapCountTimes (factor : Nat)
  /-- The number of permanents actually destroyed to pay for this play. -/
  | permanentsDestroyedForPlay
  /-- Add one for each completed group of matching permanents destroyed during play payment. -/
  | destroyedPermanentGroupsForPlay (groups : List (CardFilter × Nat)) (base : Nat)
  /-- Cards matching the filter that were charged to pay for this play. -/
  | chargedForPlayCount (filter : CardFilter)
  /-- Number of non-attack action cards the indicated player paid to play this turn. -/
  | nonAttackCardsPlayedThisTurn (p : PlayerRef)
  /-- Count the controller's card plays with this supertype at the time of play. -/
  | cardsPlayedWithSupertypeThisTurn (supertype : Supertype)
  /-- Arcane damage dealt by the controller to a hero this turn. -/
  | arcaneDamageDealtTo (p : PlayerRef)
  /-- Total arcane damage the controller dealt to opposing heroes this turn. -/
  | arcaneDamageToOpposingHeroes
  /-- Total arcane damage the controller dealt to heroes and allies this turn. -/
  | arcaneDamageTotalThisTurn
  /-- Resolved arcane damage dealt by the current effect source this turn. -/
  | sourceArcaneDamage
  /-- Actual arcane damage dealt by this source since the bound total. -/
  | sourceArcaneDamageSince (previous : VarId) (maximum : Option Nat := none)
  /-- Positive arcane damage events this source dealt to heroes, optionally since a bound count. -/
  | sourceArcaneHeroHits (previous : Option VarId := none)
  /-- Amount of life the indicated player has gained during the current turn. -/
  | lifeGainedThisTurn (p : PlayerRef)
  /-- Number of living heroes who lost life during the current turn. -/
  | heroesWithLifeLossThisTurn
deriving DecidableEq, Repr

/-- Which card plays a discount can affect on this combat link. -/
inductive LinkCardPlayScope where
  /-- A single matching card played by the effect's controller. -/
  | controllersNext
  /-- Every matching play by any player until the link ends. -/
  | everyPlayer
deriving DecidableEq, Repr

/-- Distinct crowd responses that a player may receive in the same turn (CR 8.5.57). -/
inductive CrowdResponse where
  /-- The crowd cheers the hero. -/
  | cheer
  /-- The crowd boos the hero. -/
  | boo
deriving DecidableEq, Repr

/-- Which heroes receive a response from the crowd. -/
inductive CrowdAudience where
  /-- The specific hero named by the resolving instruction. -/
  | player (player : PlayerRef)
  /-- Every living hero with the specified supertype. -/
  | heroesWith (supertype : Supertype)
deriving DecidableEq, Repr

/-- Boolean condition checked by static abilities, triggers, or `ifThen` combinators. -/
inductive Condition where
  /-- Always true. -/
  | always
  /-- The attack matches the filter when a prepared modifier is applied to it. -/
  | attackMatchesAtStart (filter : CardFilter)
  /-- `Combo`: previous chain link attack had name `name` (CR 8.3.6). -/
  | prevChainLinkNamed (name : String)
  /-- The prior attack has a name containing this sequence of whole words. -/
  | prevChainLinkNameContains (phrase : String)
  /-- The attack immediately before the source on this combat chain hit (CR 3.5.4, 7.5.3). -/
  | precedingAttackHit
  /-- This attack did not hit its defending hero, who is still in the game (CR 7.5.5, 7.7.3). -/
  | missedDefendingHeroOnChain
  /-- This source is an attacking or defending card on the open combat chain (CR 7.0.4, 7.0.5). -/
  | sourceAttackingOrDefending
  /-- The source is an attacking object on the open combat chain (CR 7.0.4). -/
  | sourceAttacking
  /-- This resolving layer was the indicated paid activation of its source this turn. -/
  | activationUseOrdinal (number : Nat)
  /-- A publicly targeted, unresolved effect or the active attack threatens the controller's current life. -/
  | controllerThreatenedWithLethalDamage
  /-- Activation requires a controlled weapon attack with power greater than twice its base. -/
  | weaponAttackAboveDoubleBase
  /-- At resolution, the source's active attack exceeds twice its own live base power. -/
  | sourceAttackAboveDoubleBase
  /-- The resolving player controls an attack on the chain with at least this much live power. -/
  | controlsAttackAtPower (minimum : Nat)
  /-- The source is a defending object on the open combat chain (CR 7.0.5). -/
  | sourceDefending
  /-- The public effect source is currently tapped. -/
  | sourceTapped
  /-- The controller dealt or received positive physical damage this turn. -/
  | involvedInPhysicalDamageThisTurn
  /-- A card in the controller's pitch zone has more power than the source's base power. -/
  | pitchPowerExceedsSourceBase
  /-- The source is still attacking with at least this many live defending cards (CR 7.0.5). -/
  | sourceDefendedByAtLeast (minimum : Nat)
  /-- The declared attack is still active and has a live matching defending card. -/
  | targetAttackDefendedBy (filter : CardFilter)
  /-- The declared arena object has a defense value no greater than this threshold. -/
  | declaredDefenseAtMost (target : ObjId) (limit : Int)
  /-- A matching card on the active link is defending with at least this much defense. -/
  | defendedByDefenseAtLeast (filter : CardFilter) (minimum : Nat)
  /-- The active link's defending hero is marked. -/
  | activeDefenderMarked
  /-- The active attack's attacking hero is marked. -/
  | activeAttackerMarked
  /-- A marked opposing hero exists when this effect resolves. -/
  | opponentMarked
  /-- A marked hero is attacking, excluding attacks made with an ally. -/
  | markedHeroAttacking
  /-- The controller has attacked the specified hero this turn, even on a closed chain link. -/
  | attackedHeroThisTurn (hero : PlayerRef)
  /-- The defending hero on the active link has the given current hero name. -/
  | defendingHeroNamed (name : String)
  /-- At least one card from hand is still defending this source's link (CR 7.0.5). -/
  | sourceDefendedByHandCard
  /-- The combat chain still has a link on which an effect can apply. -/
  | hasActiveCombatLink
  /-- The previous attack came from an attack action card with the specified color. -/
  | precedingAttackActionColor (color : ColorStrip)
  /-- The attack immediately before this card on the open chain has this supertype (CR 7.0.3c). -/
  | precedingAttackHasSupertype (supertype : Supertype)
  /-- The controller has recorded this many hits on the open combat chain. -/
  | chainHitsAtLeast (minimum : Nat)
  /-- The controller has at least this many open chain links of this supertype (CR 7.0.3c). -/
  | controlledChainLinksGe (supertype : Supertype) (minimum : Nat)
  /-- The controller has made at least this many attacks this turn. -/
  | controlledAttacksGe (minimum : Nat)
  /-- The controller already played a card or activated an ability in this link's Reaction Step. -/
  | announcedInCurrentReactionStep
  /-- The controller played a card with this supertype during this chain link. -/
  | playedSupertypeOnLink (supertype : Supertype)
  /-- Another weapon currently controlled by the ability's controller gained Go Again this turn. -/
  | anotherWeaponGainedGoAgain
  /-- The controller has hit with a weapon of this subtype on the open combat chain. -/
  | hitWithWeaponThisChain (subtype : Subtype)
  /-- At least one of the controller's Contracts was completed on this turn. -/
  | completedContractThisTurn
  /-- The controller has completed more Contracts than they had before the current instruction. -/
  | completedContractsAbove (previousCount : Nat)
  /-- A card entered the controller's banished zone at any point on this turn. -/
  | cardEnteredBanishedThisTurn
  /-- At least one opposing hero received this many cards in banished this turn. -/
  | opposingBanishEntriesAtLeast (minimum : Nat)
  /-- A card has been put into the controller's hero's Soul during the current turn. -/
  | cardEnteredSoulThisTurn
  /-- A card of this color entered the controller's soul this turn. -/
  | colorEnteredSoulThisTurn (color : ColorStrip)
  /-- An Ally card entered the controller's graveyard this turn. -/
  | allyEnteredGraveyardThisTurn
  /-- This player has played or created an Aura in the current turn. -/
  | auraActivityThisTurn
  /-- Count auras the controller played and auras their effects created this turn. -/
  | auraActivityAtLeast (minimum : Nat)
  /-- An aura the controller controlled was destroyed during this turn. -/
  | controlledAuraDestroyedThisTurn
  /-- The effect controller has destroyed a matching arena card this turn. -/
  | destroyedMatchingPermanentThisTurn (filter : CardFilter)
  /-- The controller created an object with this card identity in the current turn. -/
  | createdObjectThisTurn (card : CardId)
  /-- The controller has created another object of this kind since the specified count. -/
  | objectCreationsAbove (card : CardId) (previousCount : Nat)
  /-- The controller has controlled a token of this kind at some point during the current turn. -/
  | controlledTokenThisTurn (card : CardId)
  /-- The controller has stolen an actual Gold token during the current turn. -/
  | stoleGoldThisTurn
  /-- The controller has created a non-token card during this turn. -/
  | createdCardThisTurn
  /-- The controller successfully played a card of this supertype in the current turn. -/
  | playedSupertypeThisTurn (supertype : Supertype)
  /-- The controller played a different non-attack action card of this supertype this turn. -/
  | playedOtherNonAttackActionThisTurn (supertype : Supertype)
  /-- An instant card was put into the controller's graveyard this turn. -/
  | instantEnteredGraveyardThisTurn
  /-- A card moved to any graveyard during the current turn. -/
  | cardEnteredGraveyardThisTurn
  /-- The controller has drawn a card this turn. -/
  | drewCardThisTurn
  /-- The attacker on the active combat link has drawn at least this many cards this turn. -/
  | attackingHeroDrewCards (minimum : Nat)
  /-- A living opposing hero has drawn at least this many cards this turn. -/
  | opponentDrewCards (minimum : Nat)
  /-- True for the source attack when its current link is at least this number. -/
  | chainLinkAtLeast (minimum : Nat)
  /-- The source card was played when at least this many links had been declared. -/
  | playedAtChainLinkAtLeast (minimum : Nat)
  /-- `Reprise`: defending hero defended with a card from hand this chain link (CR 8.3.8). -/
  | defendedFromHandThisLink
  /-- Current attack is defended by fewer than `n` non-equipment cards (Barraging Beatdown/Brawnhide). -/
  | defendedByFewerNonEquip (n : Nat)
  /-- The source attack is defended by at least this many cards, including equipment. -/
  | defendedByCardCountGe (minimum : Nat)
  /-- The source is an attack that is currently defended by at least one card. -/
  | defendedByAnyCard
  /-- The source attack is currently defended by at least one action card. -/
  | defendedByActionCard
  /-- A live defender on this attack's link matches the specified characteristics. -/
  | defendedByMatching (filter : CardFilter)
  /-- The defended attack action shares a name with another card played this turn. -/
  | defendedRepeatedAttackName
  /-- Source card was played from arsenal (Tome of Fyendal, Unmovable, Scour the Battlescape). -/
  | playedFromArsenal
  /-- Optional additional cost was paid (Staunch Response, Regurgitating Slog, Lord of Wind). -/
  | additionalCostPaid
  /-- The card used a configured alternative to paying its base resource cost. -/
  | resourceAlternativePaid
  /-- This play actually paid at least one Scrap cost. -/
  | scrappedForPlay
  /-- This layer revealed a card of the specified talent for Fusion (CR 8.3.17d). -/
  | fusedWith (talent : Talent)
  /-- A Fusion cost was paid for this card (CR 8.3.17d). -/
  | fusedForPlay
  /-- The controller completed a Fusion this turn, optionally of a particular talent. -/
  | fusedThisTurn (talent : Option Talent := none)
  /-- The effect's controller has the given talent on their hero. -/
  | controllerHasTalent (talent : Talent)
  /-- This attack is targeting a hero with the indicated talent. -/
  | defendingHeroHasTalent (talent : Talent)
  /-- Last card discarded to pay for the source matches `f` (Bloodrush Bellow, Savage Feast). -/
  | lastDiscardedMatches (f : CardFilter)
  /-- Check the card successfully banished by the enclosing choice (CR 8.5.1). -/
  | chosenBanishMatches (filter : CardFilter)
  /-- Check the card that was turned face up when paying for this activated ability. -/
  | turnedArsenalCardMatches (filter : CardFilter)
  /-- A condition whose effect can only apply to a hero still present in the game. -/
  | heroInGame (player : PlayerRef)
  /-- Player `p` has at least `n` cards matching `f` in zone `z` (Anothos, Kodachi, Blessing). -/
  | zoneCountGe (p : PlayerRef) (z : ZoneRef) (f : CardFilter) (n : Nat)
  /-- The controller has at least this many public cards of the specified supertype banished. -/
  | publicBanishedSupertypeCountGe (supertype : Supertype) (minimum : Nat)
  /-- Player `p`'s zone `z` is empty (Last Ditch Effort, Nature's Path Pilgrimage). -/
  | zoneEmpty (p : PlayerRef) (z : ZoneRef)
  /-- The first hero has fewer cards in hand than the second hero. -/
  | handCountLess (first second : PlayerRef)
  /-- The controller has exactly this many cards in hand. -/
  | handCountEq (count : Nat)
  /-- The controller has at least this many cards in hand. -/
  | handCountAtLeast (count : Nat)
  /-- The controller has intimidated another hero this turn (CR 8.5.10a). -/
  | intimidatedOpponentThisTurn
  /-- The controller has intimidated at least this many times this turn. -/
  | intimidationsThisTurn (minimum : Nat)
  /-- Controller has strictly less life than an opposing hero (Heart of Fyendal, Scar for a Scar). -/
  | lessLifeThanOpponent
  /-- The controller hit a hero this turn, rather than dealing direct damage or hitting an ally. -/
  | controllerHitHeroThisTurn
  /-- Every other living hero has strictly more life than the controller. -/
  | lessLifeThanEachOpponent
  /-- The controller controls fewer Gold objects than a living opponent. -/
  | lessGoldThanOpponent
  /-- An opposing hero of this talent has strictly less life than the controller. -/
  | moreLifeThanOpponentWithTalent (talent : Talent)
  /-- An opposing, surviving hero with this talent has more life than the controller. -/
  | lessLifeThanOpponentWithTalent (talent : Talent)
  /-- The source is in its controller's banished zone. -/
  | sourceInBanished
  /-- The source is in its controller's graveyard. -/
  | sourceInGraveyard
  /-- A face-up card matching the filter is in the controller's arsenal. -/
  | faceUpArsenalCardMatches (filter : CardFilter)
  /-- This exact object entered banishment from hand during this turn. -/
  | sourceBanishedFromHandThisTurn
  /-- This exact object entered banishment when the controller paid Boost this turn. -/
  | sourceBoostBanishedThisTurn
  /-- The source has made an attack on the open combat chain. -/
  | sourceAttackedOnThisChain
  /-- The source has at least the given effective defense. -/
  | sourceDefenseAtLeast (minimum : Nat)
  /-- The controller currently has at most this much life. -/
  | controllerLifeAtMost (maximum : Nat)
  /-- The controller's life compares to the current link's defending hero's life. -/
  | compareLifeToDefendingHero (ordering : Ordering)
  /-- Compare the controller's life to a particular hero at resolution. -/
  | compareLifeToHero (hero : PlayerRef) (ordering : Ordering)
  /-- Compare the two heroes' currently controlled equipment counts. -/
  | compareEquipmentToDefendingHero (ordering : Ordering)
  /-- Compare the two heroes' currently controlled token counts. -/
  | compareTokensToDefendingHero (ordering : Ordering)
  /-- The controller's life compares to the current attacking hero's life. -/
  | compareLifeToAttackingHero (ordering : Ordering)
  /-- The controller's life compares the same way to every other hero's life. -/
  | compareLifeToOtherHeroes (ordering : Ordering)
  /-- The controller's number of equipment compares this way to each other living hero's count. -/
  | compareEquipmentToOtherHeroes (ordering : Ordering)
  /-- The crowd has given this player the indicated response this turn (CR 8.5.57). -/
  | crowdResponseThisTurn (response : CrowdResponse)
  /-- An opposing hero is the current turn player. -/
  | opposingTurn
  /-- It is the controller's own action phase. -/
  | controllerActionPhase
  /-- A weapon controlled by controller has hit this turn (Braveforge Bracers). -/
  | weaponHitThisTurn
  /-- A weapon of this subtype has hit at any point during this turn. -/
  | weaponSubtypeHitThisTurn (subtype : Subtype)
  /-- The source's controller was actually dealt damage this turn (CR 8.5.3). -/
  | tookDamageThisTurn
  /-- The controller has dealt positive damage of any kind this turn (CR 8.5.3). -/
  | dealtDamageThisTurn
  /-- The source attack's controller dealt damage to its defending hero this turn (CR 7.2.3b). -/
  | dealtDamageToDefendingHeroThisTurn
  /-- The controller has attacked with a weapon this turn. -/
  | attackedWithWeaponThisTurn
  /-- The controller's live weapon attack is attacking a hero on the active link. -/
  | attackingHeroWithWeapon
  /-- Count at least this many weapon attacks made by the controller, optionally by subtype. -/
  | weaponAttacksThisTurn (minimum : Nat) (subtype : Option Subtype := none)
  /-- The source has declared exactly this many weapon attacks this turn. -/
  | sourceWeaponAttackCount (count : Nat)
  /-- The controller rolled a final result in this inclusive interval during this turn. -/
  | rolledDieResult (minimum maximum : Nat)
  /-- The attack immediately before the current one this turn had this name. -/
  | previousAttackNamedThisTurn (name : String)
  /-- The controller has attacked with an attack action card this turn. -/
  | attackedWithActionCardThisTurn
  /-- The controller attacked with a card of this name during this turn. -/
  | attackedWithNameThisTurn (name : String)
  /-- The player attacked or defended with an attack action card this turn. -/
  | attackedOrDefendedWithAttackActionThisTurn
  /-- The controller has dealt less total arcane damage than the source's counter count. -/
  | dealtLessArcaneThanSourceCounters (counter : CounterKind)
  /-- No hero gained resources or life from an effect, and no controlled card gained power or defense. -/
  | noCardEffectGainsThisTurn
  /-- At least one weapon attacked this turn, regardless of controller. -/
  | anyWeaponAttackedThisTurn
  /-- At least one attack's Fragment effect has resolved this turn. -/
  | anyAttackFragmentedThisTurn
  /-- An Aura with a holo counter entered the arena under this player's control this turn. -/
  | holoAuraEnteredThisTurn
  /-- The controller has an attack with this supertype still on an open chain link. -/
  | controlsAttackWithSupertype (supertype : Supertype)
  /-- The controller has already paid for a non-attack action card this turn. -/
  | nonAttackActionPlayedThisTurn
  /-- At least one living opponent currently has a card in their soul. -/
  | opposingSoulNonempty
  /-- At least one hero lost life during the current turn. -/
  | heroLostLifeThisTurn
  /-- The controller has paid for both an attack action card and a non-attack action card this turn. -/
  | attackAndNonAttackActionPlayedThisTurn
  /-- The controller has played an attack action and a different non-attack action this turn. -/
  | attackAndOtherNonAttackActionPlayedThisTurn
  /-- A living opponent has more cards in arsenal than the controller. -/
  | fewerCardsInArsenalThanAnOpponent
  /-- The controller previously played a card with this name during the current turn. -/
  | cardNamedPlayedThisTurn (name : String)
  /-- The controller has already played another object with this color strip this turn. -/
  | playedOtherColorThisTurn (color : ColorStrip)
  /-- The controller successfully played a card of this color during the current turn. -/
  | playedColorThisTurn (color : ColorStrip)
  /-- The controller defended with a card of this color this turn. -/
  | defendedColorThisTurn (color : ColorStrip)
  /-- A paid card play had this functional type during the turn. -/
  | playedCardTypeThisTurn (kind : CardType)
  /-- The controller has neither played a card nor activated an ability this turn. -/
  | noCardPlayOrActivationThisTurn
  /-- The last action card played other than this object had this supertype. -/
  | previousActionCardSupertype (supertype : Supertype)
  /-- The current effect's source has this effective supertype. -/
  | sourceHasSupertype (supertype : Supertype)
  /-- A Transcend effect controlled by this player has resolved this turn (CR 8.5.48a). -/
  | transcendedThisTurn
  /-- The source is attacking a marked hero (CR 9.3). -/
  | attackingMarkedHero
  /-- This attack's target is a hero with a nonempty soul (CR 8.6.9). -/
  | attackingHeroWithSoul
  /-- The controller has an active Disease permanent. -/
  | controllerInfected
  /-- The defending hero on the active combat link has an active Disease permanent. -/
  | activeDefenderInfected
  /-- The current source has dealt positive arcane damage this turn. -/
  | sourceDealtArcaneDamage
  /-- Source dealt at least this much actual arcane damage. -/
  | sourceDealtArcaneAtLeast (amount : Nat)
  /-- The X declared for the resolving card or layer meets the given minimum. -/
  | xValueAtLeast (minimum : Nat)
  /-- Source is defending a weapon attack (Steelblade Shunt). -/
  | defendingWeaponAttack
  /-- The source defends an attack action card with the specified cost property. -/
  | defendingAttackActionCost (resources : Nat)
  /-- The source is defending against an attack with this subtype (CR 7.0.5c). -/
  | defendingAttackSubtype (subtype : Subtype)
  /-- The hero defending the current attack has this supertype (CR 7.2.3b). -/
  | activeDefenderSupertype (supertype : Supertype)
  /-- Source weapon has not hit this turn (Dawnblade). -/
  | sourceNotHitThisTurn
  /-- The source or an explicitly bound object is still in the arena (CR 3.0.5, 3.0.9). -/
  | sourceInArena (bound : Option ObjId := none)
  /-- The controller can tap the source as part of an optional payment. -/
  | sourceCanTap
  /-- The source is an installed permanent, including a permanent that moved onto a combat link. -/
  | sourceInstalledPermanent
  /-- The controller controls a different face-up permanent matching the filter. -/
  | controlsOtherPermanent (filter : CardFilter)
  /-- This instance is in the controller's arsenal, including when face down. -/
  | sourceInArsenal
  /-- This instance is still face up in its owner's arsenal. -/
  | sourceInFaceUpArsenal
  /-- This source is face-down in its controller's arsenal. -/
  | sourceInFaceDownArsenal
  /-- This equipment is equipped face down under the activating player's control. -/
  | sourceEquippedFaceDown
  /-- The controlling hero's current life is exactly the printed amount. -/
  | controllerLifeEq (amount : Int)
  /-- Source has fewer than `n` counters of kind `k` (Fyendal's Spring Tunic). -/
  | sourceCounterLt (k : CounterKind) (n : Nat)
  /-- Source has at least `n` counters of kind `k`. -/
  | sourceCounterAtLeast (k : CounterKind) (n : Nat)
  /-- The controller has exactly this many cards in their weapon zones. -/
  | weaponZoneCountEq (n : Nat)
  /-- The attacking hero controls an equipment with at least this many counters of the kind. -/
  | attackingHeroEquipmentCounterGe (kind : CounterKind) (minimum : Nat)
  /-- The current link's attack card has this phrase in its name. -/
  | activeAttackNameContains (phrase : String)
  /-- Controller has charged their hero's soul this turn (MON: Light Warrior). -/
  | chargedThisTurn
  /-- A card of this color was charged to play this card (CR 5.1.9, 8.5.29). -/
  | chargedColorForPlay (color : ColorStrip)
  /-- Controller has paid the optional boost cost at least n times this turn (CR 8.3.9). -/
  | boostedThisTurn (n : Nat)
  /-- The controller paid a Boost cost during this combat chain. -/
  | boostedOnChain
  /-- Controller has banished a card with `≥ 6{p}` this turn (MON: Levia / Shadow Brute). -/
  | banishedSixPowerThisTurn
  /-- The controller successfully destroyed a Runechant as an Usurp cost this turn. -/
  | usurpedThisTurn
  /-- The controller banished a card of the given supertype earlier in the current turn. -/
  | banishedSupertypeThisTurn (supertype : Supertype)
  /-- The player banished a Blood Debt card during this turn. -/
  | banishedBloodDebtThisTurn
  /-- The source's declared stack target has base resource cost strictly below this value. -/
  | stackTargetResourceBelow (limit : NumExpr)
  /-- The controller discarded a card with at least six power this turn (CR 3.10). -/
  | discardedSixPowerThisTurn
  /-- The controller controlled an item when a rule actually destroyed it this turn. -/
  | itemDestroyedThisTurn
  /-- The controller's hero has been the target of at least this many actual attacks this turn. -/
  | attacksReceivedThisTurn (minimum : Nat)
  /-- The controller pitched a card matching the filter during this turn (CR 1.14.3). -/
  | pitchedMatchingThisTurn (filter : CardFilter)
  /-- A matching card was actually pitched to pay the source layer (CR 5.1.7). -/
  | pitchedForCurrentPlay (filter : CardFilter)
  /-- This hero successfully paid a Beat Chest cost this turn (CR 8.3.33). -/
  | beatenChestThisTurn
  /-- Source card was played from the banished zone (MON: Shadow / Chane). -/
  | playedFromBanished
  /-- This attack was played from its controller's own banished zone. -/
  | playedFromOwnBanished
  /-- The controller successfully played a card from a banished zone this turn. -/
  | playedFromBanishmentThisTurn
  /-- The source card occupied a defending position on this combat chain (CR 7.0.5). -/
  | defendedOnThisChain
  /-- This object became a defending card at some point this turn. -/
  | sourceDefendedThisTurn
  /-- The attack was played outside hand and arsenal or put directly on the chain (CR 7.1.1). -/
  | attackEnteredOutsideHandOrArsenal
  /-- Conjunction of two conditions. -/
  | and_ (a b : Condition)
  /-- Disjunction of two conditions. -/
  | or_ (a b : Condition)
  /-- Negation of a condition. -/
  | not_ (c : Condition)
  /-- The controller has dealt positive arcane damage this turn. -/
  | dealtArcaneDamageThisTurn (opposingHeroOnly : Bool := false)
  /-- This player has actually been dealt positive arcane damage this turn. -/
  | receivedArcaneDamageThisTurn
  /-- The controller played or activated an attack reaction on the active link. -/
  | attackReactionUsedOnLink
  /-- The defending hero has paid to play a defense reaction card on this link. -/
  | defenseReactionPlayedOnLink
  /-- The current attacker has paid for at least this many attack reactions on the link. -/
  | attackReactionsAtLeast (count : Nat)
  /-- The controller has played an instant card on this object's attack or defense link (CR 7.2.2). -/
  | playedInstantCardOnLink (defending : Bool := false)
  /-- The weapon declared in the single target slot has at least this many counters. -/
  | targetWeaponCounterGe (kind : CounterKind) (minimum : Nat)
  /-- The object in the declared target ref has at least this many counters. -/
  | targetCounterGe (target : ObjRef) (kind : CounterKind) (minimum : Nat)
  /-- The controller sharpened a sword during this turn (CR 8.5.58a). -/
  | controllerSharpenedSword
  /-- The weapon sourcing the active attack was sharpened this turn. -/
  | attackSourceSharpened
  /-- The targeted attack was this ordinal attack by the effect's controller this turn. -/
  | targetAttackOrdinal (attack : ObjRef) (ordinal : Nat)
  /-- The targeted attack currently has Go Again. -/
  | targetAttackHasGoAgain (attack : ObjRef)
  /-- The declared attack currently has the specified keyword. -/
  | targetAttackHasKeyword (attack : ObjRef) (keyword : KeywordInst)
  /-- The source card currently has the specified keyword, printed or granted. -/
  | sourceHasKeyword (keyword : KeywordInst)
  /-- At least this many matching auras left the arena this turn. -/
  | aurasLeftArenaThisTurn (keyword : KeywordInst) (minimum : Nat)
  /-- The active attack has at least one wager established. -/
  | attackWagered
  /-- The declared attack is attacking a hero who is currently marked. -/
  | targetAttackAttacksMarkedHero (attack : ObjRef)
  /-- The source card was played using Rune Gate (CR 8.3.27a). -/
  | runeGated
  /-- The controlling hero's current name matches a moniker. -/
  | heroNamed (moniker : String)
  /-- The specified hero's current name matches a moniker. -/
  | heroRefNamed (hero : PlayerRef) (moniker : String)
  /-- This card or weapon is attacking a hero who controls a Disease. -/
  | attackingInfectedHero
  /-- The card banished to Boost this source matched at least one printed filter. -/
  | boostBanishedMatches (filters : List CardFilter)
  /-- A matching card was actually banished to pay any Boost this turn (CR 8.3.9a). -/
  | boostBanishedMatchingThisTurn (filter : CardFilter)
  /-- This play banished at least the specified number of matching cards to pay its effect-cost. -/
  | banishedForPlayMatches (filter : CardFilter) (minimum : Nat := 1)
  /-- The controller has an eligible face-up permanent they can select for destruction. -/
  | hasDestructionChoice (filter : CardFilter)
  /-- The controller has at least this many face-up permanents matching the filter. -/
  | controlledPermanentCountGe (filter : CardFilter) (minimum : Nat)
  /-- The controller has at least this many matching public arena objects, including attacking permanents. -/
  | controlledArenaObjectCountGe (filter : CardFilter) (minimum : Nat)
  /-- The defending hero of this attack controls a matching permanent. -/
  | defendingHeroControlsPermanent (filter : CardFilter)
  /-- The effect's controller controls at least this many matching public cards in the arena or on the stack. -/
  | controlledCardsGe (filter : CardFilter) (minimum : Nat)
  /-- The controller has at least this many Gold objects. -/
  | controlledGoldGe (minimum : Nat)
  /-- The controller has this many public cards with the name on the stack or in the arena. -/
  | controlledNamedCardsGe (name : String) (minimum : Nat)
  /-- The controller has at least this many equipped cards matching the filter. -/
  | equippedCountGe (filter : CardFilter) (minimum : Nat)
  /-- The controller has paid a Crank entry cost this turn. -/
  | crankedThisTurn
  /-- A player has completed payment for a Cannon activation in the current turn. -/
  | activatedCannonThisTurn
  /-- The controller has paid for an activated ability from a weapon this turn. -/
  | activatedWeaponThisTurn
  /-- The hero who controls the active attack has the indicated supertype. -/
  | activeAttackerSupertype (supertype : Supertype)
deriving DecidableEq, Repr

end Fab

end
