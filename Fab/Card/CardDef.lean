module

public import Fab.Core.Ids
public import Fab.Core.Supertype
public import Fab.Core.CardType
public import Fab.Core.Property
public import Fab.Core.Cost
public import Fab.Core.Keyword
public import Fab.Card.IR.Effect

/-!
# Card definitions

Static logical card definitions (`CardFace` and `CardDef`). Each unique `(name, pitch)`
combination is a distinct logical card (CR 2.6, 2.8). Double-faced cards (Transcend / Transform /
Demi-Hero) use `back`, and split cards with Meld (CR 8.3.38) use `splitRight`.

This module belongs to the `Card` layer and must not import `GameState` (design.md §4).
-/

@[expose] public section

namespace Fab

/-- Implementation status of a card definition (roadmap.md). -/
inductive ImplStatus where
  /-- Generated metadata block only; effects not yet transcribed. -/
  | todo
  /-- Effects transcribed into IR syntax only; not yet verified by scenario tests. -/
  | drafted
  /-- Partially implemented (for example, awaiting multiplayer or advanced mechanics). -/
  | «partial»
  /-- Fully implemented and covered by scenario tests. -/
  | full
deriving DecidableEq, Repr, Hashable

/-- Asset shown by the card's printed pitch symbols (CR 2.8.2). -/
inductive PitchAsset where
  /-- Generic resource points. -/
  | resource
  /-- Chi points. -/
  | chi
deriving DecidableEq, Repr

/-- A card's additional requirement for declaring a play (CR 5.1.1b). -/
inductive PlayRequirement where
  /-- The player has already paid at least this many boost costs this turn. -/
  | boostedAtLeast (count : Nat)
  /-- Require the player to control at least this many chain links of the given supertype. -/
  | needsChainLinks (supertype : Supertype) (count : Nat)
  /-- Require the player to control an arena object with one of these names. -/
  | controlsNamedArenaObject (names : List String)
  /-- The announcing player controls this many face-up permanents matching the filter. -/
  | controlledPermanentCountGe (filter : CardFilter) (minimum : Nat)
  /-- The announcing player controls exactly this many Runechants. -/
  | controlsExactlyRunechants (count : Nat)
  /-- A card with at least six power entered the player's banished zone this turn. -/
  | banishedSixPowerThisTurn
  /-- A card of this color entered the announcing player's soul this turn. -/
  | colorEnteredSoulThisTurn (color : ColorStrip)
  /-- Require this many face-up Blood Debt cards currently in the player's banished zone. -/
  | banishedBloodDebtAtLeast (count : Nat)
  /-- Require this many cards with Blood Debt to have been played this turn. -/
  | playedBloodDebtAtLeast (count : Nat)
  /-- The player discarded a card with at least six power this turn (CR 3.10). -/
  | discardedSixPowerThisTurn
  /-- The controller has attacked with a weapon this turn. -/
  | attackedWithWeaponThisTurn
  /-- Phantasm has destroyed an Illusionist attack action card this player controlled this turn. -/
  | illusionistAttackDestroyedByPhantasmThisTurn
  /-- This must be the announcing player's first action of their turn. -/
  | firstActionOfTurn
  /-- The controller has made at least this many weapon attacks this turn. -/
  | weaponAttacksAtLeast (count : Nat)
  /-- The card cannot be announced from the hand, even with an enabling effect (CR 1.0.2). -/
  | outsideHand
  /-- The card can only be announced from arsenal. -/
  | arsenalOnly
  /-- The announcing hero has been dealt positive damage this turn. -/
  | damagedThisTurn
  /-- The announcing player has dealt damage in a combat damage step this turn. -/
  | dealtPhysicalDamageThisTurn
  /-- A card matching this filter was pitched before the play is announced. -/
  | pitchedMatchingThisTurn (filter : CardFilter)
  /-- At least one currently defending card on the active link must match this filter. -/
  | activeLinkDefender (filter : CardFilter)
  /-- The active attack is performed by the hero, including their weapon attacks. -/
  | activeHeroAttack
  /-- The player has already made a wager on the active chain link. -/
  | wageredOnActiveLink
  /-- The announcing player must be unmarked. -/
  | unmarked
deriving DecidableEq, Repr

/-- Printed conditions that grant an action card instant timing (CR 8.1.1d). -/
inductive InstantTiming where
  /-- The announcing player is not the turn player. -/
  | offTurn
  /-- The announcing player already played another matching non-attack action card this turn. -/
  | afterOtherNonAttackAction (supertype : Supertype)
  /-- The announcing player has dealt positive arcane damage to any living card this turn. -/
  | afterArcaneDamage
  /-- The announcing player has dealt positive arcane damage to an opposing hero this turn. -/
  | afterArcaneDamageToOpponent
  /-- The announcing player received this crowd response earlier this turn. -/
  | afterCrowdResponse (response : CrowdResponse)
  /-- The announcing player has completed a Fusion this turn. -/
  | afterFusion
  /-- A card has entered the announcing player's soul this turn. -/
  | afterCardEnteredSoul
  /-- At least one hero lost life during the current turn. -/
  | afterHeroLifeLoss
  /-- The announcing hero has more life than every other hero in the game. -/
  | higherLifeThanEachOpponent
  /-- The announcing hero has strictly less life than every other remaining hero. -/
  | lowerLifeThanEachOpponent
  /-- The announcing player controls an arena object with one of these names. -/
  | controlsNamedArenaObject (names : List String)
deriving DecidableEq, Repr

/-- One face of a card (front face, back face of a double-faced card, or right half of a split
card) (CR 2.0-2.16). -/
structure CardFace where
  /-- Printed name, or the combined display name of a split card (CR 2.6, 9.2.2). -/
  name : String
  /-- Both names exposed by a combined split face (CR 9.2.2b). -/
  splitNames : List String := []
  /-- Printed supertypes: classes, talents, and/or Generic (CR 2.11). -/
  supertypes : List Supertype := []
  /-- Intrinsic talents granted while the face is public, including during a reveal. -/
  faceUpTalents : List Talent := []
  /-- Alternative printed supertype groups for deck construction (CR 1.1.3b, 2.14.1b). -/
  hybridSupertypes : Option (List Supertype × List Supertype) := none
  /-- Printed functional card types (CR 2.15). -/
  types : List CardType := []
  /-- Printed subtypes (CR 2.16). -/
  subtypes : List Subtype := []
  /-- Printed color strip (CR 2.0). -/
  color : Option ColorStrip := none
  /-- Additional colors independently gained by the card (CR 2.0). -/
  extraColors : List ColorStrip := []
  /-- Printed pitch value `{p}` (CR 2.8). `none` means the card cannot be pitched. -/
  pitch : Option Nat := none
  /-- Which asset is gained when this face is pitched (CR 2.8.2). -/
  pitchAsset : PitchAsset := .resource
  /-- Printed asset-cost (CR 2.2, 1.14.2). -/
  cost : Option AssetCost := none
  /-- Multiplier for the X chosen for this card's printed resource cost (CR 5.1.3a). -/
  xCostFactor : Nat := 0
  /-- Printed power `{p}` (CR 2.7). -/
  power : Option Int := none
  /-- Printed defense `{d}` (CR 2.3). -/
  defense : Option Int := none
  /-- Printed intellect `{i}` on hero cards (CR 2.4). -/
  intellect : Option Nat := none
  /-- Printed life total `{h}` on hero and ally cards (CR 2.5). -/
  life : Option Int := none
  /-- Printed ability and meta-static keywords (CR 8.3). -/
  keywords : List KeywordInst := []
  /-- Printed activated, triggered, static, and replacement abilities (CR 1.7, 6.0). -/
  abilities : List Ability := []
  /-- Per-turn activation limits keyed by the ability's index on this printed face. -/
  activationLimits : List (Nat × Nat) := []
  /-- Counters a card receives as it enters the arena (CR 3.0.5, 6.4). -/
  entryCounters : List (CounterKind × Nat) := []
  /-- Optional resolution effect executed when this card is played and resolves (CR 5.3). -/
  playEffect : Option EffectDef := none
  /-- A requirement checked when announcing this card, independently of pitch or defense. -/
  playRequirement : Option PlayRequirement := none
  /-- Printed permission to play this action card at instant timing (CR 8.1.1d). -/
  instantTiming : Option InstantTiming := none
  /-- Cards with a Clash instruction may be included regardless of class or talent (Brutus). -/
  deckAllowsAnyClassClash : Bool := false
  /-- When all heroes would fail a Clash, this hero's controller chooses its winner (Brutus). -/
  choosesClashWinner : Bool := false
  /-- Equipment this hero controls is banished instead of put into a graveyard (Frankie). -/
  replacesEquipmentGraveyardWithBanishment : Bool := false
deriving DecidableEq, Repr

/-- Treat this face's printed ability text as empty. -/
def CardFace.withoutPrintedAbilities (face : CardFace) : CardFace :=
  { face with
    faceUpTalents := []
    keywords := []
    abilities := []
    activationLimits := []
    entryCounters := []
    playEffect := none
    playRequirement := none
    instantTiming := none }

/-- Apply the intrinsic talents of a face that has been made public. -/
def CardFace.withFaceUpTalents (face : CardFace) : CardFace :=
  { face with supertypes := if face.faceUpTalents.isEmpty then face.supertypes else
      let added := (face.faceUpTalents.map Supertype.talent).eraseDups.filter (!face.supertypes.contains ·)
      face.supertypes ++ added }

/-- Names available to rules that name a card (CR 2.6, 9.2.2b). -/
def CardFace.names (face : CardFace) : List String :=
  (if face.splitNames.isEmpty then [face.name] else face.splitNames).filter (!·.isEmpty)

/-- Normalize word separators while preserving apostrophes inside names (CR 2.7.5). -/
def CardFace.nameWords (name : String) : List String :=
  let separated := String.ofList (name.toLower.toList.map fun char =>
    if char.isWhitespace || ",.?!:;-—()[]/".contains char then ' ' else char)
  (separated.splitOn " ").filter (!·.isEmpty)

/-- Match a case-insensitive sequence of whole words in one of the card's names (CR 2.7.5). -/
def CardFace.containsNameWords (face : CardFace) (part : String) : Bool :=
  let words := CardFace.nameWords part
  let phrase := " " ++ String.intercalate " " words ++ " "
  !words.isEmpty && face.names.any fun name =>
    let complete := " " ++ String.intercalate " " (CardFace.nameWords name) ++ " "
    (complete.splitOn phrase).length > 1

/-- Whether the face keeps its printed resource cost, power, and defense. -/
def CardFace.hasFixedCombatValues (face : CardFace) : Bool :=
  face.abilities.contains (.static_ none .self_ .fixedCombatValues)

/-- Whether this face has an ability that rewards completing a Contract. -/
def CardFace.hasContract (face : CardFace) : Bool :=
  face.abilities.any fun
    | .triggered (.onCompleteBanishContract _) _ _ _ _
    | .triggered (.onCompleteHitContract _) _ _ _ _
    | .triggered .onCompleteDiseaseCreationContract _ _ _ _ => true
    | _ => false

/-- Check Gold identity from the effective name and functional text presented to the rule. -/
def CardFace.isGold (face : CardFace) : Bool :=
  face.name == "Gold" || face.abilities.contains (.static_ none .self_ .countsAsGold)

/-- Runechant by name or by a functional counts-as-Runechant ability. -/
def CardFace.isRunechant (face : CardFace) : Bool :=
  face.name == "Runechant" || face.abilities.contains (.static_ none .self_ .countsAsRunechant)

/-- The colors this face has, including colors that were added to the printed strip. -/
def CardFace.colors (face : CardFace) : List ColorStrip :=
  (face.color.toList ++ face.extraColors).eraseDups

/-- Whether this face has a given color. -/
def CardFace.hasColor (face : CardFace) (color : ColorStrip) : Bool :=
  face.color == some color || face.extraColors.contains color

/-- Test whether a `CardFace` matches a syntactic `CardFilter`. -/
def cardFaceMatches (f : CardFilter) (face : CardFace) : Bool :=
  f.supertypes.all (face.supertypes.contains ·) &&
  (f.anySupertypes.isEmpty || f.anySupertypes.any (face.supertypes.contains ·)) &&
  f.types.all (face.types.contains ·) &&
  (f.anyTypes.isEmpty || f.anyTypes.any (face.types.contains ·)) &&
  f.subtypes.all (face.subtypes.contains ·) &&
  f.excludeSubtypes.all (fun t => !face.subtypes.contains t) &&
  (f.anySubtypes.isEmpty || f.anySubtypes.any (face.subtypes.contains ·)) &&
  f.excludeTypes.all (fun t => !face.types.contains t) &&
  (!f.heroOrAlly || face.types.contains .hero || face.subtypes.contains .ally) &&
  f.keywords.all (face.keywords.contains ·) &&
  (!f.requiresSpecialization || face.keywords.any (fun
    | .specialization _ => true
    | _ => false)) &&
  (!f.requiresContract || face.hasContract) &&
  (!f.requiresWard || face.keywords.any (fun
    | .ward _ | .wardVariable => true
    | _ => false)) &&
  (f.nameIn.isEmpty || face.names.any f.nameIn.contains) &&
  (!f.goldObject || face.isGold) &&
  (!f.runechantObject || face.isRunechant) &&
  f.nameContains.all face.containsNameWords &&
  (f.anyNameContains.isEmpty || f.anyNameContains.any face.containsNameWords) &&
  (!f.missingBaseDefense || face.defense.isNone) &&
  f.exactDefense.all (fun value => face.defense == some value) &&
  f.maxDefense.all (fun maximum => face.defense.any (· ≤ maximum)) &&
  f.exactBasePower.all (fun value => face.power == some value) &&
  f.maxBasePower.all (fun maximum => face.power.any (· ≤ maximum)) &&
  (match f.minCost with
    | none => true
    | some lo =>
      match face.cost with
      | some c => lo ≤ c.resources
      | none => false) &&
  ((f.tokensIgnoreMaxCost && face.types.contains .token) || match f.maxCost with
    | none => true
    | some hi =>
      match face.cost with
      | some c => c.resources ≤ hi
      | none => false) &&
  (match f.minPower with
    | none => true
    | some lo =>
      match face.power with
      | some p => lo ≤ p
      | none => false) &&
  (match f.maxPower with
    | none => true
    | some hi =>
      match face.power with
      | some p => p ≤ hi
      | none => false) &&
  (!f.excludeColors.any face.hasColor) &&
  f.color.all face.hasColor

/-- Logical card definition uniquely identified by `CardId` (representing a `(name, pitch)` card)
(CR 2.6, 2.8). -/
structure CardDef where
  /-- Stable logical card identifier. -/
  id : CardId
  /-- Primary (front) face of the card. -/
  front : CardFace
  /-- Optional back face for double-faced cards (Transcend / Transform / Demi-Hero). -/
  back : Option CardFace := none
  /-- Optional right half for split cards with Meld (CR 8.3.38). -/
  splitRight : Option CardFace := none
  /-- Expansion sets in which this logical card was printed. -/
  sets : List SetCode := []
  /-- Current implementation status. -/
  status : ImplStatus := .todo
  /-- A hero may set aside one matching card from their starting deck for their graveyard. -/
  startingGraveyardCard : Option CardFilter := none
deriving DecidableEq, Repr

/-- Whether this printed effect definition includes a Clash instruction. -/
def EffectDef.hasClashInstruction (effect : EffectDef) : Bool :=
  Effect.hasClashInstruction effect.body ||
    effect.modes.any fun mode => Effect.hasClashInstruction mode.body

/-- Whether this printed effect definition deals arcane damage exactly equal to `amount`. -/
def EffectDef.hasArcaneDamageEqualTo (amount : Int) (effect : EffectDef) : Bool :=
  effect.body.hasArcaneDamageEqualTo amount ||
    effect.modes.any fun mode => mode.body.hasArcaneDamageEqualTo amount

/-- Whether this card's printed abilities deal arcane damage exactly equal to `amount`. -/
def CardDef.dealsArcaneDamageEqualTo (card : CardDef) (amount : Int) : Bool :=
  let face (front : CardFace) : Bool :=
    (front.playEffect.any (·.hasArcaneDamageEqualTo amount)) ||
      front.abilities.any fun ability =>
        match ability with
        | .activated _ _ _ _ _ _ effect | .triggered _ _ _ _ effect
        | .replacement _ _ effect => effect.hasArcaneDamageEqualTo amount
        | _ => false
  face card.front || card.back.any face || card.splitRight.any face

/-- Whether any printed ability of this card includes a Clash instruction. -/
def CardDef.usesClash (card : CardDef) : Bool :=
  (card.front.playEffect.any (·.hasClashInstruction)) ||
    card.front.abilities.any fun ability =>
      match ability with
      | .activated _ _ _ _ _ _ effect | .triggered _ _ _ _ effect
      | .replacement _ _ effect => effect.hasClashInstruction
      | _ => false

/-- Unique card identity key `(name, pitch)` used for deck copy limits (CR 2.6, 2.8). -/
def CardDef.uniqueKey (c : CardDef) : String × Option Nat :=
  (c.front.name, c.front.pitch)

/-- Whether a face has card type `t`. -/
def CardFace.hasType (f : CardFace) (t : CardType) : Bool :=
  f.types.contains t

/-- Whether a face has subtype `st`. -/
def CardFace.hasSubtype (f : CardFace) (st : Subtype) : Bool :=
  f.subtypes.contains st

/-- Whether a card is a Hero card (CR 2.15.6g). -/
def CardDef.isHero (c : CardDef) : Bool :=
  c.front.hasType .hero

/-- Whether a card is a Young hero (CR 2.16). -/
def CardDef.isYoungHero (c : CardDef) : Bool :=
  c.isHero && c.front.hasSubtype .young

/-- Whether a card is an Adult hero eligible for Classic Constructed (not Young and not
Pit-Fighter) (TRP 1). -/
def CardDef.isAdultHero (c : CardDef) : Bool :=
  c.isHero && !c.front.hasSubtype .young && !c.front.hasSubtype .pitFighter

/-- Whether a card is a Weapon card (CR 2.15.6m). -/
def CardDef.isWeapon (c : CardDef) : Bool :=
  c.front.hasType .weapon

/-- Whether a card is an Equipment card (CR 2.15.6f). -/
def CardDef.isEquipment (c : CardDef) : Bool :=
  c.front.hasType .equipment

/-- Whether a card is a one-handed weapon (CR 2.16). -/
def CardDef.isOneHanded (c : CardDef) : Bool :=
  c.isWeapon && c.front.hasSubtype .oneHanded

/-- Whether a card is a two-handed weapon (CR 2.16). -/
def CardDef.isTwoHanded (c : CardDef) : Bool :=
  c.isWeapon && c.front.hasSubtype .twoHanded

/-- Whether a card is an Off-Hand equipment (occupies a weapon zone) (CR 2.16). -/
def CardDef.isOffHand (c : CardDef) : Bool :=
  c.isEquipment && c.front.hasSubtype .offHand

/-- Whether a Perched Off-Hand companion can occupy a weapon zone (CR 8.3). -/
def CardDef.isPerchedOffHand (c : CardDef) : Bool :=
  c.front.hasType .companion && c.front.hasSubtype .offHand && c.front.keywords.contains .perched

/-- Whether a card is a quiver that can occupy a weapon zone (CR 8.2.15). -/
def CardDef.isQuiver (c : CardDef) : Bool :=
  c.isEquipment && c.front.hasSubtype .quiver

/-- Read the printed weapon-zone capacity of a hero (CR 3.16). -/
def CardFace.weaponZoneCapacity (face : CardFace) : Nat :=
  (face.abilities.findSome? fun
    | .static_ none .self_ (.weaponZoneCapacity count) => some count
    | _ => none).getD 2

/-- Whether the face carries a restriction against putting a weapon in its equipped zones. -/
def CardFace.forbidsWeaponEquip (face : CardFace) : Bool :=
  face.abilities.contains (.static_ none .self_ .forbidWeaponEquip)

/-- Whether the face allows two-handed swords to be equipped as one-handed weapons. -/
def CardFace.allowsTwoHandedSwordAsOneHanded (face : CardFace) : Bool :=
  face.abilities.contains (.static_ none .self_ .twoHandedSwordsAsOneHanded)

/-- Check the hand requirements of cards sharing the hero's weapon zones (CR 8.2.1, 8.2.2, 8.2.15). -/
def weaponZoneCardsFit (cards : List CardDef) (capacity : Nat := 2)
    (twoHandedSwordAsOneHanded : Bool := false) : Bool :=
  let hands (c : CardDef) : Nat :=
    if twoHandedSwordAsOneHanded && c.isTwoHanded && c.front.hasSubtype .sword then 1
    else if c.isTwoHanded then 2 else 1
  cards.length ≤ capacity &&
    cards.all (fun c => c.isOneHanded || c.isTwoHanded || c.isOffHand || c.isQuiver || c.isPerchedOffHand) &&
    cards.countP CardDef.isQuiver ≤ 1 &&
    (cards.find? CardDef.isTwoHanded).all (fun weapon =>
      (twoHandedSwordAsOneHanded && weapon.front.hasSubtype .sword &&
        cards.foldl (fun total c => total + hands c) 0 ≤ capacity) ||
      (2 ≤ capacity && (cards.length == 1 ||
        (weapon.front.hasSubtype .bow && cards.countP CardDef.isQuiver == 1) ||
        (cards.length == 2 && cards.any CardDef.isPerchedOffHand))))

/-- Equipment armor slot for this card (`head`, `chest`, `arms`, or `legs`), if any. -/
def CardDef.equipSlot? (c : CardDef) : Option EquipSlot :=
  if c.isEquipment then
    c.front.subtypes.findSome? Subtype.toEquipSlot?
  else
    none

/-- Action and Instant Evo Equipment start in a deck and can be played as cards (CR 1.3.2c). -/
def CardDef.isEvoDeckEquipment (c : CardDef) : Bool :=
  c.isEquipment && c.front.hasSubtype .evo && (c.front.hasType .action || c.front.hasType .instant)

/-- Whether a card is an arena-card (Hero, Weapon, Equipment, Demi-Hero, Companion, Token, or
Macro) rather than a deck-card (CR 1.3.2, 4.1.4). -/
def CardDef.isArenaCard (c : CardDef) : Bool :=
  c.front.hasType .hero ||
  c.front.hasType .weapon ||
  (c.front.hasType .equipment && !c.isEvoDeckEquipment) ||
  c.front.hasType .demiHero ||
  c.front.hasType .companion ||
  c.front.hasType .token ||
  c.front.hasType .macro

/-- Whether this card has the type of a main-deck card, including cards produced by effects (CR 1.3.2). -/
def CardDef.isDeckCardType (c : CardDef) : Bool :=
  !c.isArenaCard && !c.front.hasType .placeholder && !c.front.hasType .event

/-- Whether a deck-card type can be part of a starting deck (CR 8.3.21, 8.3.46). -/
def CardDef.isDeckCard (c : CardDef) : Bool :=
  c.isDeckCardType && !c.front.keywords.contains .incarnate && !c.front.keywords.contains .ephemeral

/-- Whether a card has the `Legendary` meta-static keyword (CR 8.3.15). -/
def CardDef.isLegendary (c : CardDef) : Bool :=
  c.front.keywords.contains .legendary

/-- Whether a card has the `Unlimited` meta-static keyword. -/
def CardDef.isUnlimited (c : CardDef) : Bool :=
  c.front.keywords.contains .unlimited

/-- Whether a card has the `Universal` meta-static keyword. -/
def CardDef.isUniversal (c : CardDef) : Bool :=
  c.front.keywords.contains .universal

/-- Extract all hero specialization names required by this card (CR 8.3.16). -/
def CardDef.specializations (c : CardDef) : List String :=
  c.front.keywords.filterMap fun
    | .specialization h => some h
    | _ => none

/-- Whether a hero face name matches a specialization hero name (handles exact match,
`"Hero, Subtitle"`, and `"Hero Surname"` such as `"Dorinthea Ironsong"`) (CR 8.3.16). -/
def CardFace.matchesHeroName (heroFace : CardFace) (specName : String) : Bool :=
  heroFace.name == specName ||
  heroFace.name.startsWith (specName ++ ",") ||
  heroFace.name.startsWith (specName ++ " ")

/-- An adult hero is always a hero. -/
theorem CardDef.isHero_of_isAdultHero {c : CardDef} (h : c.isAdultHero = true) :
    c.isHero = true := by
  unfold CardDef.isAdultHero at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

/-- A hero card is never a deck-card. -/
theorem CardDef.not_isDeckCard_of_isHero {c : CardDef} (h : c.isHero = true) :
    c.isDeckCard = false := by
  unfold CardDef.isDeckCard CardDef.isDeckCardType CardDef.isArenaCard CardDef.isHero at *
  simp [h]

end Fab

end
