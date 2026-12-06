module

public import Fab.Invariant.Step

/-!
# Hidden Information Non-Interference (I10)

Formalizes player observation `view p s` and proves **I10** (Hidden Information Non-Interference):
- Every player's Deck including Pitch deck-bottom return order (CR 4.4.3c) is normally
  count-only. Searching and permitted views of the top card reveal only their authorized cards.
- Every opponent `q ≠ p`'s Hand, Inventory, and face-down Arsenal / Banished / Cloaked Equipment
  cards are hidden from player `p`.
- `legalActionsFor p s` (the set of legal actions available to player `p`) depends **strictly** on
  `p`-observable information and is completely invariant under:
  1. Reordering or replacement of a player's hidden deck cards with its visible top and deck count fixed,
  2. Arbitrary modification of any opponent `q ≠ p`'s hidden zones (`hand`, `arsenal`, `banished`,
     `inventory`, `deck`).
-/

@[expose] public section

namespace Fab

/-- Observable representation of a single object from observer `p`'s perspective (CR 3.0). -/
inductive VisibleObj where
  /-- Publicly visible or owner-visible object with full attributes. -/
  | faceUp (o : Object)
  /-- Hidden face-down object (opponent Arsenal, Banished, or Cloaked equipment). -/
  | faceDown
deriving DecidableEq, Repr

/-- Observable representation of a single zone from observer `p`'s perspective (CR 3.0). -/
inductive VisibleZone where
  /-- Fully hidden zone whose card order/identities are secret; only its cardinality is known
  (all Decks, opponent Hand, opponent Inventory). -/
  | countOnly (len : Nat)
  /-- Zone whose entries are visible individually when face-up and masked when face-down. -/
  | entries (objs : List (Option VisibleObj))
deriving DecidableEq, Repr

/-- Whether zone `z` is completely hidden (count-only) to observer `p` (CR 3.0, 4.4.3c). -/
def Zone.isCountOnlyFor (p : PlayerId) : Zone → Bool
  | .player _ .deck => true
  | .player _ .outside | .eventDeck => true
  | .player q .hand => q != p
  | .player q .inventory => q != p
  | _ => false

/-- The search decision gives only its player temporary access to the deck (CR 8.5.19). -/
def deckSearchVisible (p : PlayerId) (s : GameState) (z : Zone) : Bool :=
  match s.pending with
  | .chooseShuffleCards q _ _ _ _ (some choice) :: _ =>
    choice.searchesDeck && p == q && z == .player (choice.shuffleDeckOwner.getD q) .deck
  | _ => false

/-- Project one zone `z` into observer `p`'s `VisibleZone` (CR 3.0). -/
def viewZone (p : PlayerId) (s : GameState) (z : Zone) : VisibleZone :=
  let ids := s.zone z
  let beforeReveal := s.phase == .setup && s.pending.contains .revealLoadouts
  let hiddenLoadoutCount := match z with
    | .player q .permanent => if beforeReveal && q != p then some 0 else none
    | .player q .deck =>
      if beforeReveal && q != p then some (ids.length + (s.zone (.player q .permanent)).length) else none
    | _ => none
  let hiddenStartingCount := match z with
    | .player q .deck =>
      if s.phase == .setup && q != p then
        some (ids.length + s.startingGraveyardCards.countP (·.1 == q))
      else none
    | .player q .inventory =>
      if s.phase == .setup && q != p then
        some (ids.length - s.startingGraveyardCards.countP (·.1 == q))
      else none
    | _ => none
  if let some count := hiddenLoadoutCount.or hiddenStartingCount then
    .countOnly count
  else if z.isCountOnlyFor p && !deckSearchVisible p s z then
    .countOnly ids.length
  else
    .entries (ids.map fun id =>
      (s.obj? id).map fun o =>
        if o.faceDown && o.owner != p then .faceDown else .faceUp o)

/-- Complete observable view of `GameState` for player `p` (**I10**). -/
structure PlayerView where
  /-- Fixed game configuration. -/
  config : GameConfig
  /-- Observable projection of every valid zone in `allZones`. -/
  zones : List (Zone × VisibleZone)
  /-- The identifying information visible only to a player allowed to see their deck top. -/
  deckTop : Option (ObjId × CardId)
  /-- Asset pools. -/
  pools : Std.ExtTreeMap Nat AssetPool
  /-- Hero life totals. -/
  heroLife : Std.ExtTreeMap Nat Int
  /-- Turn counter, active player, turn order, phase, result. -/
  turn : Nat
  /-- Active turn-player. -/
  active : Option PlayerId
  /-- Clockwise turn order. -/
  turnOrder : List PlayerId
  /-- Current phase. -/
  phase : Phase
  /-- Game outcome. -/
  result : Option GameResult
  /-- Combat chain state. -/
  combat : Option CombatChain
  /-- Current effective attack power displayed to both players. -/
  attackPower : Option Nat
  /-- Weapons that have hit during the current turn, including closed chains. -/
  weaponHitsThisTurn : List ObjId
  /-- Public arcane damage events from the current turn. -/
  arcaneDamageThisTurn : List ArcaneDamage
  /-- Non-arcane damage credited to each player this turn. -/
  nonArcaneDamageThisTurn : List (PlayerId × Nat)
  /-- Players who dealt damage with an attack this turn. -/
  combatDamageDealersThisTurn : List PlayerId
  /-- Public damage sources and hero recipients this turn. -/
  heroDamageThisTurn : List (Option PlayerId × PlayerId)
  /-- Public records of heroes and allies that dealt positive damage to heroes. -/
  livingSourcesDamagingHeroesThisTurn : List (ObjId × PlayerId)
  /-- Heroes whose public life total decreased during the current turn. -/
  lifeLostThisTurn : List PlayerId
  /-- Tournament clock & ID offer state. -/
  tournament : TournamentState
  /-- Pending continuation frames, with other players' private selections masked. -/
  pending : List Frame
  /-- Pending triggers. -/
  pendingTriggers : List PendingTrigger
  /-- Card identities for the current player's visible selections. -/
  selectionChoices : List (ObjId × CardId)
  /-- Public Sharpen events during the current turn. -/
  sharpenedThisTurn : List Sharpening
  /-- Heroes that have intimidated an opponent this turn. -/
  intimidatedOpponentsThisTurn : List PlayerId
  /-- Players who activated an ability this turn, one entry per activation. -/
  abilityActivationsThisTurn : List PlayerId
  /-- Players who have charged during this turn. -/
  chargedThisTurn : List PlayerId
  /-- Public Fusion talents for each player on this turn. -/
  fusedTalentsThisTurn : List (PlayerId × Talent)
  /-- Cheers and boos the audience observed this turn (CR 8.5.57). -/
  crowdResponsesThisTurn : List (PlayerId × CrowdResponse)
  /-- Final die results are public. -/
  dieResultsThisTurn : List (PlayerId × Nat)
  /-- Public token creation by each player on the current turn. -/
  objectsCreatedThisTurn : List (PlayerId × CardId)
  /-- Public token control history for the current turn. -/
  tokensControlledThisTurn : List (PlayerId × CardId)
  /-- Gold counters on the shared Treasure Island macro, if present. -/
  treasureIslandGold : Option Nat
  /-- Successful plays from banishment on the current turn. -/
  playedFromBanishmentThisTurn : List PlayerId
deriving DecidableEq, Repr

/-- Compute observer `p`'s observable view `view p s` of `GameState` `s` (**I10**). -/
def view (p : PlayerId) (s : GameState) : PlayerView :=
  let identify (q : PlayerId) (ids : List ObjId) :=
    if p == q then ids.filterMap (fun id => (s.cardDefOf? id).map (fun card => (id, card.id)))
    else []
  let selectionChoices := match s.pending with
    | .chooseShuffleCards q _ candidates _ _ search :: _ =>
      let viewed := match search.bind (·.bottomSelection) with
        | some (.lookedAt cards) => cards
        | _ => (search.bind (·.viewedCards)).getD candidates
      identify q viewed
    | .chooseDiscard q _ candidates _ _ :: _ => identify q candidates
    | .chooseOpt q first others _ _ :: _ => identify q (first :: others)
    | _ => []
  { config := s.config
    zones := (allZones s.playerCount).map fun z => (z, viewZone p s z)
    deckTop := (visibleDeckTopId? s p).bind fun id => (s.cardDefOf? id).map (fun card => (id, card.id))
    pools := s.pools
    heroLife := s.heroLife
    turn := s.turn
    active := s.active
    turnOrder := s.turnOrder
    phase := s.phase
    result := s.result
    combat := s.combat
    attackPower := activeAttackPower? s
    weaponHitsThisTurn := s.weaponHitsThisTurn
    arcaneDamageThisTurn := s.arcaneDamageThisTurn
    nonArcaneDamageThisTurn := s.nonArcaneDamageThisTurn
    combatDamageDealersThisTurn := s.combatDamageDealersThisTurn
    heroDamageThisTurn := s.heroDamageThisTurn
    livingSourcesDamagingHeroesThisTurn := s.livingSourcesDamagingHeroesThisTurn
    lifeLostThisTurn := s.lifeLostThisTurn
    sharpenedThisTurn := s.sharpenedThisTurn
    intimidatedOpponentsThisTurn := s.intimidatedOpponentsThisTurn
    abilityActivationsThisTurn := s.abilityActivationsThisTurn
    chargedThisTurn := s.chargedThisTurn
    fusedTalentsThisTurn := s.fusedTalentsThisTurn
    crowdResponsesThisTurn := s.crowdResponsesThisTurn
    dieResultsThisTurn := s.dieResultsThisTurn
    objectsCreatedThisTurn := s.objectsCreatedThisTurn
    tokensControlledThisTurn := s.tokensControlledThisTurn
    treasureIslandGold := s.treasureIsland.map (·.gold)
    playedFromBanishmentThisTurn := s.playedFromBanishmentThisTurn
    tournament := s.tournament
    pending := s.pending.filterMap fun frame => do
      if let .chooseMay owner _ _ _ (.prim (.equipmentOperation (.face (.announceOptionalEquippedTrigger _)))) _ := frame then
        if owner != p then none else some frame
      else
      some (match frame with
      | .chooseShuffleCards q _ _ _ drawSame search =>
        if p == q then frame else
          .chooseShuffleCards q 0 [] [] drawSame (search.map (fun choice => { choice with
            bottomSelection := none, viewedCards := none, fusion := none, powerReveal := none, sameNameDeck := none }))
      | .chooseDiscard q _ _ _ _ =>
        if p == q then frame else .chooseDiscard q 0 [] []
      | .chooseOpt q _ _ _ _ =>
        if p == q then frame else .chooseOpt q ⟨0⟩
      | .chooseReplacement q stage _ canDecline =>
        if p == q then frame else .chooseReplacement q stage [] canDecline
      | .chooseVariableResources q layer arsenal mode cost _ false _ =>
        if p == q then frame else .chooseVariableResources q layer arsenal mode cost 0 false
      | _ => frame)
    pendingTriggers := s.pendingTriggers
    selectionChoices := selectionChoices }

/-- All legal actions belonging to player `p` in state `s`. -/
def legalActionsFor (p : PlayerId) (s : GameState) : List Action :=
  (legalActions s).filter fun a => a.actor == .player p

/-- Whether zone `z` is a hidden zone for observer `p` whose contents/ordering do not affect `p`'s
own legal moves: any player's Deck (only length matters for `p`'s own loadout) and any opponent's
Hand, Arsenal, Banished, or Inventory (CR 3.0, 4.4.3c). -/
def Zone.isSecretTo (p : PlayerId) : Zone → Bool
  | .player _ .deck => true
  | .player _ .outside | .eventDeck => true
  | .player q .hand => q != p
  | .player q .arsenal => q != p
  | .player q .banished => q != p
  | .player q .inventory => q != p
  | _ => false

/-- The public cards in an arsenal, independently of any face-down cards there. -/
abbrev faceUpArsenalContents := GameState.faceUpArsenalContents

/-- Equivalence relation capturing hidden-information indistinguishability for observer `p`
(**I10**): `s1` and `s2` agree on all public metadata, object table, all zones not secret to `p`,
and the length of `p`'s own deck, while allowing changes to hidden zone contents and order
that preserve the public state, including displayed attack power. -/
structure HiddenEquiv (p : PlayerId) (s1 s2 : GameState) : Prop where
  /-- Same configuration. -/
  config : s1.config = s2.config
  /-- The same live power thresholds grant attack keywords on public chain links. -/
  keywordPowerThresholds : linkGrantsKeywordAtPower s1 = linkGrantsKeywordAtPower s2
  /-- The card visible to this observer at the top of their own deck. -/
  visibleDeckTop : visibleDeckTopId? s1 p = visibleDeckTopId? s2 p
  /-- Same card database. -/
  cards : s1.cards = s2.cards
  /-- Starting weapon-zone capacities are public and unchanged by later transformations. -/
  startingWeaponZones : s1.startingWeaponZones = s2.startingWeaponZones
  /-- Same object definitions (for all visible objects). -/
  objects : s1.objects = s2.objects
  /-- Same pools. -/
  pools : s1.pools = s2.pools
  /-- Same hero life totals. -/
  heroLife : s1.heroLife = s2.heroLife
  /-- Same turn counter. -/
  turn : s1.turn = s2.turn
  /-- Same active player. -/
  active : s1.active = s2.active
  /-- Same continuation stack. -/
  pending : s1.pending = s2.pending
  /-- Same turn order. -/
  turnOrder : s1.turnOrder = s2.turnOrder
  /-- Same phase. -/
  phase : s1.phase = s2.phase
  /-- Same result. -/
  result : s1.result = s2.result
  /-- Same combat chain. -/
  combat : s1.combat = s2.combat
  /-- Same displayed attack power, including live power from outside the chain record. -/
  attackPower : activeAttackPower? s1 = activeAttackPower? s2
  /-- Same damage threats observable from declared targets, public layers and the active link. -/
  lethalDamagePreview : heroThreatenedWithLethalDamage s1 = heroThreatenedWithLethalDamage s2
  /-- Same public response restrictions from all live combat links for this observer. -/
  combatResponseRestricted : combatResponseRestricted s1 p = combatResponseRestricted s2 p
  /-- Same public attack targets whose power exceeds base power. -/
  attacksAboveBasePower : attacksAboveBasePower s1 = attacksAboveBasePower s2
  /-- Same public participants in the turn's ordered attack history. -/
  attacksThisTurn : s1.attacksThisTurn = s2.attacksThisTurn
  /-- Attacks already made with each supertype are public history. -/
  attackSupertypesThisTurn : s1.attackSupertypesThisTurn = s2.attackSupertypesThisTurn
  /-- Keywords observed on declared public attacks are public history. -/
  attackKeywordsThisTurn : s1.attackKeywordsThisTurn = s2.attackKeywordsThisTurn
  /-- Same public names in the turn's ordered attack history. -/
  attackNamesThisTurn : s1.attackNamesThisTurn = s2.attackNamesThisTurn
  /-- The same players have attacked with weapons this turn. -/
  weaponAttackersThisTurn : s1.weaponAttackersThisTurn = s2.weaponAttackersThisTurn
  /-- The number and subtypes of weapon attacks are public. -/
  weaponAttacksThisTurn : s1.weaponAttacksThisTurn = s2.weaponAttacksThisTurn
  /-- Paid Cannon activations are public. -/
  cannonActivatedThisTurn : s1.cannonActivatedThisTurn = s2.cannonActivatedThisTurn
  /-- Public history of paid weapon activations agrees. -/
  weaponActivatedThisTurn : s1.weaponActivatedThisTurn = s2.weaponActivatedThisTurn
  /-- Actual Gold thefts are public turn history. -/
  stoleGoldThisTurn : s1.stoleGoldThisTurn = s2.stoleGoldThisTurn
  /-- Same history of actual attacks by each weapon object. -/
  weaponSourcesAttackedThisTurn : s1.weaponSourcesAttackedThisTurn = s2.weaponSourcesAttackedThisTurn
  /-- Public history of weapons gaining Go Again agrees. -/
  weaponsGainedGoAgainThisTurn : s1.weaponsGainedGoAgainThisTurn = s2.weaponsGainedGoAgainThisTurn
  /-- Same attack action card participation during combat this turn. -/
  attackCardAttackersThisTurn : s1.attackCardAttackersThisTurn = s2.attackCardAttackersThisTurn
  /-- Same players defended with an attack action card this turn. -/
  attackCardDefendersThisTurn : s1.attackCardDefendersThisTurn = s2.attackCardDefendersThisTurn
  /-- The same public objects defended this turn. -/
  defendedThisTurn : s1.defendedThisTurn = s2.defendedThisTurn
  /-- The public defense colors seen so far. -/
  defendedCardColorsThisTurn : s1.defendedCardColorsThisTurn = s2.defendedCardColorsThisTurn
  /-- Same public attacks that actually Fragmented during the turn. -/
  attacksFragmentedThisTurn : s1.attacksFragmentedThisTurn = s2.attacksFragmentedThisTurn
  /-- Same optional reveal requirement for each declared layer. -/
  optionalRevealForPlay : s1.optionalRevealForPlay = s2.optionalRevealForPlay
  /-- The public cards pitched to pay for each stack layer agree. -/
  paidPlayPitches : ∀ id : Nat,
    (s1.layerMeta.get? id).map (·.pitchedForPlay) = (s2.layerMeta.get? id).map (·.pitchedForPlay)
  /-- Public values of X declared for stack layers agree. -/
  declaredPlayX : ∀ id : Nat,
    (s1.layerMeta.get? id).bind (·.variableResources) = (s2.layerMeta.get? id).bind (·.variableResources)
  /-- The public base faces observed when Replication copied their abilities. -/
  replicatedChainFaces : ∀ id : Nat,
    (s1.layerMeta.get? id).map (·.replicatedChainFaces) = (s2.layerMeta.get? id).map (·.replicatedChainFaces)
  /-- The public ordered modes of each announced card agree. -/
  declaredPlayModes : ∀ id : Nat,
    (s1.layerMeta.get? id).map (·.orderedPlayModes) = (s2.layerMeta.get? id).map (·.orderedPlayModes)
  /-- Repeated modes have the same announced count and selections on each layer. -/
  declaredCountedPlayModes : ∀ id : Nat,
    (s1.layerMeta.get? id).map (fun info => (info.countedModeCount, info.countedModeIndices)) =
      (s2.layerMeta.get? id).map (fun info => (info.countedModeCount, info.countedModeIndices))
  /-- Same combined-power requirement for each declared layer. -/
  optionalPowerRevealForPlay : s1.optionalPowerRevealForPlay = s2.optionalPowerRevealForPlay
  /-- The choice to reserve a hand card on top of the deck agrees. -/
  topDeckAdditionalCostForPlay : s1.topDeckAdditionalCostForPlay = s2.topDeckAdditionalCostForPlay
  /-- The choice to banish cards from hand as alternative payment agrees. -/
  handBanishAlternativeForPlay : s1.handBanishAlternativeForPlay = s2.handBanishAlternativeForPlay
  /-- The observer's own reserved activation selections remain their private information. -/
  ownReservedActivationCard : selectedActivationBottomCard s1 p = selectedActivationBottomCard s2 p
  /-- The observer's own cards reserved for an activation cost agree. -/
  ownReservedActivationCostCards : selectedActivationCostCards s1 p = selectedActivationCostCards s2 p
  /-- The observer knows which of their own cards are reserved for a mixed play cost. -/
  ownReservedPlayCostObjects : reservedPlayCostObjects s1 p = reservedPlayCostObjects s2 p
  /-- Same declared number of mixed-cost materials, which determines the available modes. -/
  declaredPlayCostObjectCount : ∀ player layer, (reservedPlayCostObjects s1 player layer).length =
    (reservedPlayCostObjects s2 player layer).length
  /-- Same publicly declared filters for optional discard costs. -/
  optionalDiscardForPlay : s1.optionalDiscardForPlay = s2.optionalDiscardForPlay
  /-- Accepted banishment cost of the current play is the same. -/
  optionalBanishForPlay : s1.optionalBanishForPlay = s2.optionalBanishForPlay
  /-- Same multi-talent reveal declaration for all announced layers. -/
  fusionRequirementForPlay : s1.fusionRequirementForPlay = s2.fusionRequirementForPlay
  /-- Same history of paid additional costs for publicly visible cards. -/
  additionalCostPaidForCard : s1.additionalCostPaidForCard = s2.additionalCostPaidForCard
  /-- Same public faces of cards banished as a payment. -/
  effectCostBanishedForCard : s1.effectCostBanishedForCard = s2.effectCostBanishedForCard
  /-- Same public declaration of which stack cards were played from arsenal. -/
  stackPlayFromArsenal : s1.stackPlayFromArsenal = s2.stackPlayFromArsenal
  /-- Same publicly declared values of X for layers being played. -/
  declaredCardX : s1.declaredCardX = s2.declaredCardX
  /-- Same public history of stack cards or attacks played from banished. -/
  playedCardFromBanished : s1.playedCardFromBanished = s2.playedCardFromBanished
  /-- Same color for each publicly charged additional cost. -/
  chargedColorForCard : s1.chargedColorForCard = s2.chargedColorForCard
  /-- Same publicly revealed payment card for each discard cost. -/
  discardedCardForPlay : s1.discardedCardForPlay = s2.discardedCardForPlay
  /-- Same entry history for cards in each player's banished zone this turn. -/
  cardsEnteredBanishedThisTurn : s1.cardsEnteredBanishedThisTurn = s2.cardsEnteredBanishedThisTurn
  /-- Public supertypes banished by each hero during this turn. -/
  banishedCardSupertypesThisTurn : s1.banishedCardSupertypesThisTurn = s2.banishedCardSupertypesThisTurn
  /-- The same one-use permissions to play from banishment have been spent. -/
  usedBanishedPlaySources : s1.usedBanishedPlaySources = s2.usedBanishedPlaySources
  /-- Public Soul entries this turn agree. -/
  cardsEnteredSoulThisTurn : s1.cardsEnteredSoulThisTurn = s2.cardsEnteredSoulThisTurn
  /-- Public colors known to have entered each hero's soul agree. -/
  colorsEnteredSoulThisTurn : s1.colorsEnteredSoulThisTurn = s2.colorsEnteredSoulThisTurn
  /-- Public Soul entry names agree. -/
  soulEntryNamesThisTurn : s1.soulEntryNamesThisTurn = s2.soulEntryNamesThisTurn
  /-- Colors of face-up cards entering a graveyard are public. -/
  colorsEnteredGraveyardThisTurn : s1.colorsEnteredGraveyardThisTurn = s2.colorsEnteredGraveyardThisTurn
  /-- The first paid Watery Grave play from a player's graveyard is public history. -/
  playedWateryGraveFromGraveyardThisTurn :
    s1.playedWateryGraveFromGraveyardThisTurn = s2.playedWateryGraveFromGraveyardThisTurn
  /-- Public Ally entries into graveyards agree. -/
  alliesEnteredGraveyardThisTurn : s1.alliesEnteredGraveyardThisTurn = s2.alliesEnteredGraveyardThisTurn
  /-- Both states agree on which players have played cards from banishment this turn. -/
  playedFromBanishmentThisTurn : s1.playedFromBanishmentThisTurn = s2.playedFromBanishmentThisTurn
  /-- The turn's public draw history agrees. -/
  drewCardThisTurn : s1.drewCardThisTurn = s2.drewCardThisTurn
  /-- Same public record of instant cards moving to each hero's graveyard. -/
  instantsEnteredGraveyardThisTurn :
    s1.instantsEnteredGraveyardThisTurn = s2.instantsEnteredGraveyardThisTurn
  /-- Same public history of a card entering a graveyard this turn. -/
  cardEnteredGraveyardThisTurn : s1.cardEnteredGraveyardThisTurn = s2.cardEnteredGraveyardThisTurn
  /-- Same public history of Aura plays and creation this turn. -/
  auraActivityThisTurn : s1.auraActivityThisTurn = s2.auraActivityThisTurn
  /-- Players who had an Aura with a holo counter enter the arena under their control. -/
  holoAuraEnteredThisTurn : s1.holoAuraEnteredThisTurn = s2.holoAuraEnteredThisTurn
  /-- The public record of players who destroyed arena cards and their prior characteristics. -/
  destroyedCardsByPlayerThisTurn : s1.destroyedCardsByPlayerThisTurn = s2.destroyedCardsByPlayerThisTurn
  /-- Public aura creation history. -/
  auraCreationsThisTurn : s1.auraCreationsThisTurn = s2.auraCreationsThisTurn
  /-- Same cheers and boos during the current turn. -/
  crowdResponsesThisTurn : s1.crowdResponsesThisTurn = s2.crowdResponsesThisTurn
  /-- Visible roll results agree, including after rerolls. -/
  dieResultsThisTurn : s1.dieResultsThisTurn = s2.dieResultsThisTurn
  /-- Both states agree on public token creation this turn. -/
  objectsCreatedThisTurn : s1.objectsCreatedThisTurn = s2.objectsCreatedThisTurn
  /-- Both states agree on which tokens each hero has controlled this turn. -/
  tokensControlledThisTurn : s1.tokensControlledThisTurn = s2.tokensControlledThisTurn
  /-- Both states agree on public token departures this turn. -/
  tokensLeftArenaThisTurn : s1.tokensLeftArenaThisTurn = s2.tokensLeftArenaThisTurn
  /-- Both states agree on public clash outcomes this turn. -/
  clashesWonThisTurn : s1.clashesWonThisTurn = s2.clashesWonThisTurn
  /-- Both states agree on heroes whose clash-loss replacement has already been available. -/
  failedClashThisTurn : s1.failedClashThisTurn = s2.failedClashThisTurn
  /-- Both states agree on Gold creation from a hero's own effects. -/
  ownEffectGoldThisTurn : s1.ownEffectGoldThisTurn = s2.ownEffectGoldThisTurn
  /-- Both states agree on the shared macro and its visible counters. -/
  treasureIsland : s1.treasureIsland = s2.treasureIsland
  /-- Same public history of non-attack action plays this turn. -/
  nonAttackActionsThisTurn : s1.nonAttackActionsThisTurn = s2.nonAttackActionsThisTurn
  /-- Publicly played card names from this turn are the same. -/
  cardNamesPlayedThisTurn : s1.cardNamesPlayedThisTurn = s2.cardNamesPlayedThisTurn
  /-- Same public history of paid non-attack action cards by supertype. -/
  nonAttackActionSupertypesThisTurn :
    s1.nonAttackActionSupertypesThisTurn = s2.nonAttackActionSupertypesThisTurn
  /-- Same public history of paid attack action cards. -/
  attackActionCardsPlayedThisTurn : s1.attackActionCardsPlayedThisTurn = s2.attackActionCardsPlayedThisTurn
  /-- Paid Blood Debt plays agree. -/
  bloodDebtCardsPlayedThisTurn : s1.bloodDebtCardsPlayedThisTurn = s2.bloodDebtCardsPlayedThisTurn
  /-- Same public weapon hit history. -/
  weaponHitsThisTurn : s1.weaponHitsThisTurn = s2.weaponHitsThisTurn
  /-- Public history of weapon subtypes at successful hits agrees. -/
  weaponHitSubtypesThisTurn : s1.weaponHitSubtypesThisTurn = s2.weaponHitSubtypesThisTurn
  /-- Same public arcane damage history. -/
  arcaneDamageThisTurn : s1.arcaneDamageThisTurn = s2.arcaneDamageThisTurn
  /-- Same public history of heroes losing life this turn. -/
  lifeLostThisTurn : s1.lifeLostThisTurn = s2.lifeLostThisTurn
  /-- Same players and amounts of non-arcane damage dealt this turn. -/
  nonArcaneDamageThisTurn : s1.nonArcaneDamageThisTurn = s2.nonArcaneDamageThisTurn
  /-- Same players dealt damage with an attack in the damage step this turn. -/
  combatDamageDealersThisTurn : s1.combatDamageDealersThisTurn = s2.combatDamageDealersThisTurn
  /-- The same heroes have been dealt damage by the same controllers so far this turn. -/
  heroDamageThisTurn : s1.heroDamageThisTurn = s2.heroDamageThisTurn
  /-- Public records of heroes and allies that dealt positive damage to heroes. -/
  livingSourcesDamagingHeroesThisTurn : s1.livingSourcesDamagingHeroesThisTurn = s2.livingSourcesDamagingHeroesThisTurn
  /-- Players who dealt or received physical damage this turn agree. -/
  physicalDamageParticipantsThisTurn : s1.physicalDamageParticipantsThisTurn = s2.physicalDamageParticipantsThisTurn
  /-- Same public history of Sharpen effects. -/
  sharpenedThisTurn : s1.sharpenedThisTurn = s2.sharpenedThisTurn
  /-- The history of opponent intimidation is public. -/
  intimidatedOpponentsThisTurn : s1.intimidatedOpponentsThisTurn = s2.intimidatedOpponentsThisTurn
  /-- Ability activations so far this turn are identical. -/
  abilityActivationsThisTurn : s1.abilityActivationsThisTurn = s2.abilityActivationsThisTurn
  /-- Same public history of charging Soul this turn. -/
  chargedThisTurn : s1.chargedThisTurn = s2.chargedThisTurn
  /-- Same public history of paid Fusion costs this turn. -/
  fusedTalentsThisTurn : s1.fusedTalentsThisTurn = s2.fusedTalentsThisTurn
  /-- Same public history of paid boost costs this turn. -/
  boostsThisTurn : s1.boostsThisTurn = s2.boostsThisTurn
  /-- Cards played with Boost are counted independently of whether their costs were paid. -/
  boostCardsPlayedThisTurn : s1.boostCardsPlayedThisTurn = s2.boostCardsPlayedThisTurn
  /-- Same public history of players paying a Crank entry cost. -/
  crankedThisTurn : s1.crankedThisTurn = s2.crankedThisTurn
  /-- The count of public Crank events per player agrees. -/
  crankEventsThisTurn : s1.crankEventsThisTurn = s2.crankEventsThisTurn
  /-- Same public history of paid Boost costs on the open combat chain. -/
  boostsOnChain : s1.boostsOnChain = s2.boostsOnChain
  /-- Same public cards banished for paid Boost costs during the turn. -/
  boostBanishedThisTurn : s1.boostBanishedThisTurn = s2.boostBanishedThisTurn
  /-- Same history of which players banished a card with at least six power this turn. -/
  banishedSixPowerThisTurn : s1.banishedSixPowerThisTurn = s2.banishedSixPowerThisTurn
  /-- Successful Usurp payments are public turn history. -/
  usurpersThisTurn : s1.usurpersThisTurn = s2.usurpersThisTurn
  /-- Six-power discards have been revealed as public discard events. -/
  discardedSixPowerThisTurn : s1.discardedSixPowerThisTurn = s2.discardedSixPowerThisTurn
  /-- Actual item destructions are public information. -/
  itemsDestroyedThisTurn : s1.itemsDestroyedThisTurn = s2.itemsDestroyedThisTurn
  /-- Attack action cards destroyed by Phantasm have a public source and class. -/
  illusionistAttackDestroyedByPhantasmThisTurn :
    s1.illusionistAttackDestroyedByPhantasmThisTurn = s2.illusionistAttackDestroyedByPhantasmThisTurn
  /-- Players who have taken an action this turn agree. -/
  tookActionThisTurn : s1.tookActionThisTurn = s2.tookActionThisTurn
  /-- The number of attacks aimed at each hero depends only on public declarations. -/
  attackRecipientsThisTurn : s1.attackRecipientsThisTurn = s2.attackRecipientsThisTurn
  /-- The public identity of the first attack targeting each hero. -/
  firstAttacksTargetingThisTurn : s1.firstAttacksTargetingThisTurn = s2.firstAttacksTargetingThisTurn
  /-- Public attacker and target history survives closure of the combat chain. -/
  heroAttacksThisTurn : s1.heroAttacksThisTurn = s2.heroAttacksThisTurn
  /-- Pitched card faces have already been made public. -/
  pitchedCardFacesThisTurn : s1.pitchedCardFacesThisTurn = s2.pitchedCardFacesThisTurn
  /-- Same heroes have the public Marked condition. -/
  markedPlayers : s1.markedPlayers = s2.markedPlayers
  /-- Same players have transcended this turn. -/
  transcendedThisTurn : s1.transcendedThisTurn = s2.transcendedThisTurn
  /-- Same colors of cards played this turn. -/
  cardColorsPlayedThisTurn : s1.cardColorsPlayedThisTurn = s2.cardColorsPlayedThisTurn
  /-- Public paid card types and supertypes agree. -/
  cardPlaysThisTurn : s1.cardPlaysThisTurn = s2.cardPlaysThisTurn
  /-- Same publicly played supertypes this turn. -/
  supertypesPlayedThisTurn : s1.supertypesPlayedThisTurn = s2.supertypesPlayedThisTurn
  /-- Same tournament state. -/
  tournament : s1.tournament = s2.tournament
  /-- Same public history of this turn's limited activations. -/
  activatedThisTurn : s1.activatedThisTurn = s2.activatedThisTurn
  /-- The public history of paid ability activations agrees. -/
  paidAbilityActivationsThisTurn : s1.paidAbilityActivationsThisTurn = s2.paidAbilityActivationsThisTurn
  /-- Public hero activation history agrees. -/
  heroAbilityActivatedThisTurn : s1.heroAbilityActivatedThisTurn = s2.heroAbilityActivatedThisTurn
  /-- Extra bow activations are public along with their grants. -/
  extraBowActivationsUsed : s1.extraBowActivationsUsed = s2.extraBowActivationsUsed
  /-- Same active continuous effects. -/
  activeEffects : s1.activeEffects = s2.activeEffects
  /-- Current and previously applied continuous power gain replacements agree. -/
  continuousPowerGainBonuses : s1.continuousPowerGainBonuses = s2.continuousPowerGainBonuses
  /-- Same pending triggers. -/
  pendingTriggers : s1.pendingTriggers = s2.pendingTriggers
  /-- Hand sizes are public even when the cards in a hand are private. -/
  handSizes : ∀ owner, (s1.zone (.player owner .hand)).length = (s2.zone (.player owner .hand)).length
  /-- Same contents on every zone that is NOT secret to `p`. -/
  visibleZones : ∀ z : Zone, z.isSecretTo p = false → s1.zone z = s2.zone z
  /-- Opaque references to arsenal positions, kept when a card's face is concealed. -/
  arsenalSlots : ∀ owner, s1.zone (.player owner .arsenal) = s2.zone (.player owner .arsenal)
  /-- The number of cards in each arsenal is public, even when their faces are hidden. -/
  arsenalSizes : ∀ owner, (s1.zone (.player owner .arsenal)).length = (s2.zone (.player owner .arsenal)).length
  /-- Same public cards in each arsenal, even though the zone may contain private cards. -/
  faceUpArsenal : ∀ owner, faceUpArsenalContents s1 owner = faceUpArsenalContents s2 owner
  /-- Same public face-up cards in each hero's banished zone. -/
  faceUpBanished : ∀ owner, s1.faceUpBanishedContents owner = s2.faceUpBanishedContents owner
  /-- The number of cards in each deck is public even when their identities and order are hidden. -/
  deckSizes : ∀ owner, (s1.zone (.player owner .deck)).length = (s2.zone (.player owner .deck)).length

/-- The observing player's deck size agrees under public equivalence. -/
theorem HiddenEquiv.ownDeckLen {p : PlayerId} {s1 s2 : GameState} (h : HiddenEquiv p s1 s2) :
    (s1.zone (.player p .deck)).length = (s2.zone (.player p .deck)).length :=
  h.deckSizes p

/-- Helper: `HiddenEquiv p s1 s2` preserves `playerCount`. -/
theorem HiddenEquiv.playerCount {p : PlayerId} {s1 s2 : GameState} (h : HiddenEquiv p s1 s2) :
    s1.playerCount = s2.playerCount := by
  simp [GameState.playerCount, h.config]

private theorem HiddenEquiv.baseCardDef_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) :
    s1.baseCardDefOf? id = s2.baseCardDefOf? id := by
  simp only [GameState.baseCardDefOf?, GameState.obj?, h.objects, h.cards]

private theorem HiddenEquiv.declaredCardDef_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) :
    s1.declaredCardDefOf? id = s2.declaredCardDefOf? id := by
  have ho : s1.obj? id = s2.obj? id := by simp only [GameState.obj?, h.objects]
  unfold GameState.declaredCardDefOf?
  rw [ho, h.baseCardDef_eq id]

private theorem HiddenEquiv.printedObjectFace_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) :
    s1.printedObjectFace? id = s2.printedObjectFace? id := by
  have ho : s1.obj? id = s2.obj? id := by simp only [GameState.obj?, h.objects]
  unfold GameState.printedObjectFace?
  rw [ho, h.declaredCardDef_eq id]

private theorem HiddenEquiv.copiableObjectFace_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.copiableObjectFace? = s2.copiableObjectFace? := by
  funext id
  simp only [GameState.copiableObjectFace?, GameState.copiedObjectFace?, h.activeEffects,
    h.printedObjectFace_eq]

private theorem HiddenEquiv.losesOwnedNames_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.losesOwnedNames = s2.losesOwnedNames := by
  funext owner
  simp only [GameState.losesOwnedNames, h.activeEffects]

private theorem HiddenEquiv.withOwnedBasePropertyLoss_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.withOwnedBasePropertyLoss = s2.withOwnedBasePropertyLoss := by
  funext obj face
  simp only [GameState.withOwnedBasePropertyLoss, GameState.losesOwnedBaseProperty, h.losesOwnedNames_eq,
    h.activeEffects] <;> rfl

private theorem HiddenEquiv.ownedCardHeroClassGrants_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.ownedCardHeroClassGrants = s2.ownedCardHeroClassGrants := by
  funext object
  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp only [GameState.obj?, h.objects])
  have hhero (player : PlayerId) := h.visibleZones (.player player .hero) rfl
  simp only [GameState.ownedCardHeroClassGrants, h.activeEffects, hobj, h.copiableObjectFace_eq,
    h.withOwnedBasePropertyLoss_eq, hhero]

private theorem HiddenEquiv.withOwnedHeroClasses_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.withOwnedHeroClasses = s2.withOwnedHeroClasses := by
  funext id face
  simp only [GameState.withOwnedHeroClasses, GameState.obj?, h.objects, h.ownedCardHeroClassGrants_eq]

private theorem HiddenEquiv.heroTargetObject_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.heroTargetObject? = s2.heroTargetObject? := by
  funext player
  have hhero := h.visibleZones (.player player .hero) rfl
  have hheroZone : s1.heroZoneObjects player = s2.heroZoneObjects player := by
    simp only [GameState.heroZoneObjects, hhero, h.combat, h.visibleZones .combatChain rfl]
  have heligible : s1.isHeroTarget player = s2.isHeroTarget player := by
    funext id
    simp only [GameState.isHeroTarget, GameState.lifeOf, GameState.obj?, hheroZone, h.turnOrder,
      h.heroLife, h.objects, h.copiableObjectFace_eq] <;> rfl
  simp only [GameState.heroTargetObject?, hheroZone, heligible]

private theorem activationArenaZone_visible {s : GameState} {p : PlayerId} {z : Zone}
    (hz : z ∈ activationArenaZones s) : z.isSecretTo p = false := by
  rcases List.mem_cons.mp hz with rfl | hinstalled
  · rfl
  · have ha := (List.mem_filter.mp hinstalled).2
    cases z with
    | player q kind => cases kind <;> simp_all [Zone.isSecretTo, ZoneKind.isArena]
    | combatChain | stack => rfl
    | eventDeck => cases ha

private theorem HiddenEquiv.arenaZones_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : activationArenaZones s1 = activationArenaZones s2 := by
  unfold activationArenaZones installedArenaZones
  rw [h.playerCount]

private theorem HiddenEquiv.arenaContents_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) :
    (activationArenaZones s1).flatMap s1.zone = (activationArenaZones s2).flatMap s2.zone := by
  rw [h.arenaZones_eq]
  have hvisible (z : Zone) (hm : z ∈ activationArenaZones s2) : s1.zone z = s2.zone z :=
    h.visibleZones z (activationArenaZone_visible hm)
  generalize heq : activationArenaZones s2 = zones at *
  clear heq
  induction zones with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.flatMap_cons, hvisible z (by simp), ih (fun a ha => hvisible a (by simp [ha]))]

private theorem HiddenEquiv.withPublicFaceUpTalents_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.withPublicFaceUpTalents = s2.withPublicFaceUpTalents := by
  have hzone (kind : ZoneKind) (visible : ∀ owner, (Zone.player owner kind).isSecretTo p = false)
      (owner : PlayerId) : s1.zone (.player owner kind) = s2.zone (.player owner kind) :=
    h.visibleZones _ (visible owner)
  have harsenal : s1.faceUpArsenalContents = s2.faceUpArsenalContents := funext h.faceUpArsenal
  have hbanished : s1.faceUpBanishedContents = s2.faceUpBanishedContents := funext h.faceUpBanished
  funext id face
  simp only [GameState.withPublicFaceUpTalents, GameState.hasPublicFace, GameState.obj?, h.objects,
    h.arenaContents_eq, h.visibleZones .stack rfl, h.playerCount, hzone .soul (fun _ => rfl),
    hzone .pitch (fun _ => rfl), hzone .graveyard (fun _ => rfl), hzone .subcards (fun _ => rfl),
    harsenal, hbanished] <;> rfl

private theorem HiddenEquiv.withModularSubtype_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.withModularSubtype = s2.withModularSubtype := by
  have installed (id : ObjId) (player : PlayerId) :
      (GameState.armorZoneKinds.find? fun kind => (s1.zone (.player player kind)).contains id) =
        (GameState.armorZoneKinds.find? fun kind => (s2.zone (.player player kind)).contains id) := by
    simp only [GameState.armorZoneKinds, List.find?_cons, List.find?_nil,
      h.visibleZones (.player player .head) rfl, h.visibleZones (.player player .chest) rfl,
      h.visibleZones (.player player .arms) rfl, h.visibleZones (.player player .legs) rfl]
  funext id face
  simp only [GameState.withModularSubtype, GameState.equippedArmorZone?, h.playerCount,
    installed, h.visibleZones .combatChain rfl, h.combat]

private theorem HiddenEquiv.withDeclaredPlayColors_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.withDeclaredPlayColors = s2.withDeclaredPlayColors := by
  funext id face
  simp only [GameState.withDeclaredPlayColors, h.activeEffects]

private theorem HiddenEquiv.suppressesOwnedNonEquipmentAbilities_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) :
    s1.suppressesOwnedNonEquipmentAbilities = s2.suppressesOwnedNonEquipmentAbilities := by
  funext owner
  simp only [GameState.suppressesOwnedNonEquipmentAbilities, h.combat, h.visibleZones .combatChain rfl,
    GameState.obj?, h.objects, h.copiableObjectFace_eq, h.activeEffects]

private theorem HiddenEquiv.withOwnedAbilitySuppression_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) :
    s1.withOwnedAbilitySuppression = s2.withOwnedAbilitySuppression := by
  funext id face
  simp only [GameState.withOwnedAbilitySuppression, GameState.obj?, h.objects,
    h.suppressesOwnedNonEquipmentAbilities_eq] <;> rfl

private theorem HiddenEquiv.ruleCardDef_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) :
    s1.cardDefOf? id = s2.cardDefOf? id := by
  simp only [GameState.cardDefOf?, GameState.obj?, h.objects, h.declaredCardDef_eq id,
    h.withOwnedHeroClasses_eq, h.withPublicFaceUpTalents_eq, h.withOwnedBasePropertyLoss_eq,
    h.withModularSubtype_eq, h.withDeclaredPlayColors_eq, h.withOwnedAbilitySuppression_eq]

private theorem HiddenEquiv.controlsNamedArenaObject_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) :
    s1.controlsNamedArenaObject = s2.controlsNamedArenaObject := by
  funext player names
  have hobj : s1.obj? = s2.obj? := funext (fun id => by simp only [GameState.obj?, h.objects])
  have hface : s1.printedObjectFace? = s2.printedObjectFace? := funext h.printedObjectFace_eq
  simp only [GameState.controlsNamedArenaObject, h.arenaContents_eq, hobj, hface, h.activeEffects]

private theorem HiddenEquiv.lifeLessThan_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.lifeLessThan = s2.lifeLessThan := by
  have hobjects : s1.obj? = s2.obj? := funext fun id => by simp only [GameState.obj?, h.objects]
  funext lower higher
  simp only [GameState.lifeLessThan, GameState.lifeOf, GameState.equalLifeCountsAsHigher,
    h.heroLife, h.arenaContents_eq, hobjects, h.copiableObjectFace_eq, h.activeEffects] <;> rfl

private theorem HiddenEquiv.heroHasStaticModifier_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) (modifier : ContinuousMod) :
    s1.heroHasStaticModifier player modifier = s2.heroHasStaticModifier player modifier := by
  have hero := h.visibleZones (.player player .hero) rfl
  have chain := h.visibleZones .combatChain rfl
  have obj : s1.obj? = s2.obj? := funext fun id => by simp only [GameState.obj?, h.objects]
  simp only [GameState.heroHasStaticModifier, GameState.losesOwnedBaseProperty,
    GameState.hasActionPhaseEffect, GameState.heroZoneObjects, h.activeEffects, h.active, h.phase,
    hero, chain, h.combat, obj, h.copiableObjectFace_eq]

private theorem HiddenEquiv.propertyStaticFace_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.propertyStaticFace = s2.propertyStaticFace := by
  have ordinary : s1.ordinaryPropertyStaticValue = s2.ordinaryPropertyStaticValue := by
    funext controller source value
    have hpitch := h.visibleZones (.player controller .pitch) rfl
    have hpermanents (player : PlayerId) :
        s1.zone (.player player .permanent) = s2.zone (.player player .permanent) :=
      h.visibleZones _ rfl
    have hobj : s1.obj? = s2.obj? :=
      funext (fun _ => by simp only [GameState.obj?, h.objects])
    have hface : s1.printedObjectFace? = s2.printedObjectFace? :=
      funext h.printedObjectFace_eq
    have hcopiable : s1.copiableObjectFace? = s2.copiableObjectFace? := h.copiableObjectFace_eq
    cases value <;> simp only [GameState.ordinaryPropertyStaticValue, GameState.lessLifeThanEachOpponent, GameState.lifeOf, h.lifeLessThan_eq,
      GameState.controlledEquipmentWithName, GameState.controlledArenaFaces, h.arenaContents_eq, hcopiable,
      h.boostsOnChain, h.playerCount, hpitch, hpermanents, hobj, hface, h.activeEffects, h.heroLife,
      h.controlsNamedArenaObject_eq, h.paidPlayPitches, h.combat, h.banishedSixPowerThisTurn, h.visibleZones .combatChain rfl] <;> rfl
  have hvalues : s1.propertyStaticValue = s2.propertyStaticValue := by
    funext controller source value
    have hobjects : s1.obj? = s2.obj? := funext (fun id => by simp only [GameState.obj?, h.objects])
    cases value <;> simp only [GameState.propertyStaticValue, ordinary, GameState.matchingChainBaseFaces,
      hobjects, h.copiableObjectFace_eq, h.visibleZones .combatChain rfl, h.activeEffects]
  funext obj face id
  have hphase : s1.hasActionPhaseEffect obj.owner .loseAllAbilities =
      s2.hasActionPhaseEffect obj.owner .loseAllAbilities := by
    simp only [GameState.hasActionPhaseEffect, h.phase, h.active, h.activeEffects]
  have hheroes := h.visibleZones (.player obj.owner .hero) rfl
  unfold GameState.propertyStaticFace
  simp only [GameState.losesOwnedBaseProperty, hphase, hheroes, h.activeEffects, hvalues,
    h.heroHasStaticModifier_eq, h.withOwnedAbilitySuppression_eq] <;> rfl

private theorem HiddenEquiv.gainedChainAbilities_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.gainedChainAbilities = s2.gainedChainAbilities := by
  funext id face
  simp only [GameState.gainedChainAbilities, h.replicatedChainFaces]

/-- Helper: `HiddenEquiv p s1 s2` preserves `cardDefOf?` and `objectFace?`. -/
theorem HiddenEquiv.cardDef_face {p : PlayerId} {s1 s2 : GameState} (h : HiddenEquiv p s1 s2)
    (id : ObjId) :
    s1.cardDefOf? id = s2.cardDefOf? id ∧ s1.objectFace? id = s2.objectFace? id := by
  have ho : s1.obj? id = s2.obj? id := by simp [GameState.obj?, h.objects]
  constructor
  · exact h.ruleCardDef_eq id
  · unfold GameState.objectFace?
    rw [ho, h.turn, h.copiableObjectFace_eq, h.propertyStaticFace_eq, h.gainedChainAbilities_eq, h.withOwnedHeroClasses_eq,
      h.withPublicFaceUpTalents_eq, h.withOwnedBasePropertyLoss_eq, h.withModularSubtype_eq,
      h.withDeclaredPlayColors_eq]

private theorem HiddenEquiv.controlledGoldCount_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.controlledGoldCount = s2.controlledGoldCount := by
  funext owner
  have hfaces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp only [GameState.obj?, h.objects])
  unfold GameState.controlledGoldCount
  rw [h.arenaContents_eq, hobj, hfaces, h.activeEffects]

private theorem HiddenEquiv.lessGoldThanOpponent_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.lessGoldThanOpponent = s2.lessGoldThanOpponent := by
  funext player
  simp only [GameState.lessGoldThanOpponent, h.playerCount, h.controlledGoldCount_eq,
    GameState.lifeOf, h.heroLife] <;> rfl

/-- Helper: `HiddenEquiv p s1 s2` preserves `loadoutEquipDest? s p id`. -/
theorem HiddenEquiv.loadoutEquipDest {p : PlayerId} {s1 s2 : GameState} (h : HiddenEquiv p s1 s2)
    (id : ObjId) :
    loadoutEquipDest? s1 p id = loadoutEquipDest? s2 p id := by
  have hinv : s1.zone (.player p .inventory) = s2.zone (.player p .inventory) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have hhe : s1.zone (.player p .head) = s2.zone (.player p .head) := h.visibleZones _ rfl
  have hch : s1.zone (.player p .chest) = s2.zone (.player p .chest) := h.visibleZones _ rfl
  have har : s1.zone (.player p .arms) = s2.zone (.player p .arms) := h.visibleZones _ rfl
  have hle : s1.zone (.player p .legs) = s2.zone (.player p .legs) := h.visibleZones _ rfl
  have hwe : s1.zone (.player p .weapon) = s2.zone (.player p .weapon) := h.visibleZones _ rfl
  have hp : s1.zone (.player p .permanent) = s2.zone (.player p .permanent) := h.visibleZones _ rfl
  have hstart (card : CardDef) : setupPermanentAllowed s1 p card = setupPermanentAllowed s2 p card := by
    unfold setupPermanentAllowed
    rw [h.visibleZones (.player p .hero) rfl]
    cases (s2.zone (.player p .hero)).head? with
    | none => rfl
    | some hero => simp [(h.cardDef_face hero).2]
  have hweapon (card : CardDef) : s1.canEquipInWeaponZone p card = s2.canEquipInWeaponZone p card := by
    have hcard : s1.cardDefOf? = s2.cardDefOf? := funext (fun id => (h.cardDef_face id).1)
    have hcapacity : s1.weaponZoneCapacity p = s2.weaponZoneCapacity p := by
      simp only [GameState.weaponZoneCapacity, h.startingWeaponZones, h.visibleZones (.player p .hero) rfl,
        GameState.baseCardDefOf?, GameState.obj?, h.objects, h.cards]
    have hforbid : s1.forbidsWeaponEquip p = s2.forbidsWeaponEquip p := by
      have hobjects : s1.obj? = s2.obj? := funext (fun id => by simp only [GameState.obj?, h.objects])
      have hfaces : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
      simp only [GameState.forbidsWeaponEquip, h.visibleZones (.player p .hero) rfl,
        hobjects, hfaces, h.activeEffects]
    have htwo : s1.allowsTwoHandedSwordAsOneHanded p = s2.allowsTwoHandedSwordAsOneHanded p := by
      have hobjects : s1.obj? = s2.obj? := funext (fun id => by simp only [GameState.obj?, h.objects])
      have hfaces : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
      simp only [GameState.allowsTwoHandedSwordAsOneHanded, h.visibleZones (.player p .hero) rfl,
        hobjects, hfaces, h.activeEffects]
    simp only [GameState.canEquipInWeaponZone, GameState.allowsWeaponEquip, hwe, hcard, hcapacity, hforbid, htwo]
  unfold loadoutEquipDest? loadoutDeckHasRoom
  rw [hinv, (h.cardDef_face id).1, hhe, hch, har, hle, hp, h.config, h.ownDeckLen]
  simp only [hstart, hweapon]

private theorem HiddenEquiv.installedArenaContents_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) :
    (installedArenaZones s1).flatMap s1.zone = (installedArenaZones s2).flatMap s2.zone := by
  have hz : installedArenaZones s1 = installedArenaZones s2 := by
    simp only [installedArenaZones, h.playerCount]
  rw [hz]
  have hvisible (z : Zone) (hm : z ∈ installedArenaZones s2) : s1.zone z = s2.zone z :=
    h.visibleZones z (activationArenaZone_visible (s := s2)
      (show z ∈ activationArenaZones s2 from List.mem_cons_of_mem Zone.combatChain hm))
  generalize heq : installedArenaZones s2 = zones at *
  clear heq hz
  induction zones with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.flatMap_cons, hvisible z (by simp), ih (fun a ha => hvisible a (by simp [ha]))]

private theorem HiddenEquiv.publicBanishedSupertypeCount_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.publicBanishedSupertypeCount = s2.publicBanishedSupertypeCount := by
  funext player supertype
  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
  have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
  simp only [GameState.publicBanishedSupertypeCount, h.faceUpBanished,
    hobj, hface, h.activeEffects]

private theorem HiddenEquiv.controlledChainLinkCount_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.controlledChainLinkCount = s2.controlledChainLinkCount := by
  funext player supertype
  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
  have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
  simp only [GameState.controlledChainLinkCount, GameState.liveChainLinkChars,
    GameState.attackScopedSupertypes, GameState.chainAttackSupertypes, h.combat, hobj, hface, h.activeEffects]

private theorem faceUpArsenalEffects (s : GameState) (defending participating : Bool) (ids : List ObjId) :
    ((ids.filter fun id => (s.obj? id).any (!·.faceDown)).flatMap
      (s.arenaCombatSourceEffects defending participating · true)) =
    ids.flatMap (s.arenaCombatSourceEffects defending participating · true) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    cases hobj : s.obj? id with
    | none =>
      have invisible : (s.obj? id).any (!·.faceDown) = false := by simp [hobj]
      have empty : s.arenaCombatSourceEffects defending participating id true = [] := by
        simp [GameState.arenaCombatSourceEffects, hobj]
      simp [invisible, empty, ih]
    | some obj =>
      cases hdown : obj.faceDown with
      | false =>
        have visible : (s.obj? id).any (!·.faceDown) = true := by simp [hobj, hdown]
        simp [visible, ih]
      | true =>
        have invisible : (s.obj? id).any (!·.faceDown) = false := by simp [hobj, hdown]
        have empty : s.arenaCombatSourceEffects defending participating id true = [] := by
          unfold GameState.arenaCombatSourceEffects
          rw [hobj]
          cases s.cardDefOf? id with
          | none => rfl
          | some _ => simp [hdown]
        simp [invisible, empty, ih]

private theorem HiddenEquiv.arenaCombatSourceEffects_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : @GameState.arenaCombatSourceEffects s1 = @GameState.arenaCombatSourceEffects s2 := by
  funext defending participating source inArsenal
  have hobj : s1.obj? source = s2.obj? source := by simp [GameState.obj?, h.objects]
  unfold GameState.arenaCombatSourceEffects
  have hcount : s1.pitchedMatchingCountThisTurn = s2.pitchedMatchingCountThisTurn := by
    funext player filter
    simp only [GameState.pitchedMatchingCountThisTurn, h.pitchedCardFacesThisTurn]
  rw [hobj, (h.cardDef_face source).1, h.activeEffects, h.combat, h.visibleZones .combatChain rfl, hcount,
    h.active, h.tokensLeftArenaThisTurn, h.clashesWonThisTurn]
  have hops : s1.opposingHeroCount = s2.opposingHeroCount := by
    funext player
    simp only [GameState.opposingHeroCount, GameState.lifeOf, h.turnOrder, h.heroLife] <;> rfl
  rw [hops]
  have hcontrolled : s1.controlledArenaFaces = s2.controlledArenaFaces := by
    funext player type
    have hobjects : s1.obj? = s2.obj? := funext (fun id => by simp only [GameState.obj?, h.objects])
    simp only [GameState.controlledArenaFaces, h.arenaContents_eq, hobjects,
      h.copiableObjectFace_eq, h.activeEffects]
  rw [hcontrolled]

private theorem HiddenEquiv.auraWardValue_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.auraWardValue? = s2.auraWardValue? := by
  funext object face id
  simp only [GameState.auraWardValue?, h.arenaContents_eq, h.arenaCombatSourceEffects_eq, h.activeEffects]

private theorem HiddenEquiv.auraWeaponGrant_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.auraWeaponGrant? = s2.auraWeaponGrant? := by
  funext id
  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
  have hweapons (owner : PlayerId) : s1.zone (.player owner .weapon) = s2.zone (.player owner .weapon) :=
    h.visibleZones _ rfl
  simp only [GameState.auraWeaponGrant?, hobj, h.copiableObjectFace_eq, h.propertyStaticFace_eq,
    h.withOwnedHeroClasses_eq, h.phase, h.active, h.playerCount, h.activeEffects, h.arenaContents_eq,
    h.auraWardValue_eq, hweapons]

private theorem HiddenEquiv.equippedCardIds_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) :
    s1.equippedCardIds player = s2.equippedCardIds player := by
  simp only [GameState.equippedCardIds, h.combat, h.visibleZones .combatChain rfl,
    ZoneKind.equipmentSlots, List.flatMap_cons, List.flatMap_nil,
    h.visibleZones (.player player .head) rfl, h.visibleZones (.player player .chest) rfl,
    h.visibleZones (.player player .arms) rfl, h.visibleZones (.player player .legs) rfl,
    h.visibleZones (.player player .weapon) rfl]

private theorem HiddenEquiv.countMatchingEquippedCards_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) (filter : CardFilter) :
    s1.countMatchingEquippedCards player filter = s2.countMatchingEquippedCards player filter := by
  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
  simp only [GameState.countMatchingEquippedCards, h.equippedCardIds_eq, hobj, h.copiableObjectFace_eq,
    h.withOwnedHeroClasses_eq, h.withModularSubtype_eq, h.withOwnedBasePropertyLoss_eq,
    h.propertyStaticFace_eq, h.activeEffects, h.heroTargetObject_eq]

private theorem HiddenEquiv.installedStaticModifierEntries_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.installedStaticModifierEntries = s2.installedStaticModifierEntries := by
  funext source
  have hobj : s1.obj? source = s2.obj? source := by simp only [GameState.obj?, h.objects]
  simp only [GameState.installedStaticModifierEntries, hobj, (h.cardDef_face source).2, h.activeEffects]

private theorem HiddenEquiv.installedStaticModifiers_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.installedStaticModifiers = s2.installedStaticModifiers := by
  funext source
  simp only [GameState.installedStaticModifiers, h.installedStaticModifierEntries_eq]

private theorem HiddenEquiv.ownedCardGoAgainDenied_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) : s1.ownedCardGoAgainDenied id = s2.ownedCardGoAgainDenied id := by
  simp only [GameState.ownedCardGoAgainDenied, GameState.obj?, h.objects,
    GameState.hasActionPhaseEffect, h.phase, h.active, h.activeEffects]

private theorem HiddenEquiv.attackObjectKeywordDenials_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) : s1.attackObjectKeywordDenials id = s2.attackObjectKeywordDenials id := by
  simp only [GameState.attackObjectKeywordDenials, h.ownedCardGoAgainDenied_eq, h.activeEffects]

private theorem HiddenEquiv.otherAttackBasePowerEffects_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) :
    s1.otherAttackBasePowerEffects id = s2.otherAttackBasePowerEffects id := by
  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
  have hface : s1.objectFace? = s2.objectFace? := funext (fun source => (h.cardDef_face source).2)
  simp only [GameState.otherAttackBasePowerEffects, GameState.isAttackDamageSource, hobj,
    hface, h.combat, h.visibleZones .stack rfl, h.visibleZones .combatChain rfl,
    h.activeEffects, h.installedStaticModifiers_eq] <;> rfl

set_option maxHeartbeats 600000 in
private theorem HiddenEquiv.characteristicsBeforeAttackKeywordDenial_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) (proxyEffects : List ContinuousEffect) (attack : Option ObjId) :
    s1.characteristicsBeforeAttackKeywordDenial id proxyEffects attack =
      s2.characteristicsBeforeAttackKeywordDenial id proxyEffects attack := by
  have ho : s1.obj? id = s2.obj? id := by simp [GameState.obj?, h.objects]
  have hsource := h.arenaCombatSourceEffects_eq
  have hpower : s1.defendingAgainstPowerEffects id = s2.defendingAgainstPowerEffects id := by
    have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun source => (h.cardDef_face source).2)
    simp only [GameState.defendingAgainstPowerEffects, h.combat, h.visibleZones .combatChain rfl,
      hobj, hface, h.activeEffects]
  have harsenal (defending participating enabled : Bool) :
      (if enabled then (allPlayers s1.playerCount).flatMap (fun owner => s1.zone (.player owner .arsenal))
        else []).flatMap (s1.arenaCombatSourceEffects defending participating · true) =
      (if enabled then (allPlayers s2.playerCount).flatMap (fun owner => s2.zone (.player owner .arsenal))
        else []).flatMap (s2.arenaCombatSourceEffects defending participating · true) := by
    cases enabled with
    | false => rfl
    | true =>
      simp only [h.playerCount, ↓reduceIte]
      induction allPlayers s2.playerCount with
      | nil => rfl
      | cons owner owners ih =>
        simp only [List.flatMap_cons, List.flatMap_append, ih]
        rw [← faceUpArsenalEffects s1 defending participating (s1.zone (.player owner .arsenal)),
          ← faceUpArsenalEffects s2 defending participating (s2.zone (.player owner .arsenal))]
        change (faceUpArsenalContents s1 owner).flatMap _ ++ _ = (faceUpArsenalContents s2 owner).flatMap _ ++ _
        rw [h.faceUpArsenal, hsource]
  have hstatic : s1.arenaCombatEffects id = s2.arenaCombatEffects id := by
    have hgroup (arena : List ObjId) :
        s1.controlledAttackDefenderEffects arena id = s2.controlledAttackDefenderEffects arena id := by
      have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
      simp only [GameState.controlledAttackDefenderEffects, hobj, h.copiableObjectFace_eq,
        h.propertyStaticFace_eq, h.withOwnedHeroClasses_eq, h.combat, h.activeEffects,
        h.visibleZones .combatChain rfl]
    have haura : s1.auraWeaponEffects id = s2.auraWeaponEffects id := by
      have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
      simp only [GameState.auraWeaponEffects, h.auraWeaponGrant_eq, hobj]
    have hfirst : s1.firstPlayedAttackPowerEffects id = s2.firstPlayedAttackPowerEffects id := by
      simp only [GameState.firstPlayedAttackPowerEffects, GameState.ordinalAttackActionBonuses, h.cardPlaysThisTurn,
        h.installedArenaContents_eq, h.installedStaticModifiers_eq]
    have hincoming : s1.firstTargetedAttackPowerEffects id = s2.firstTargetedAttackPowerEffects id := by
      simp only [GameState.firstTargetedAttackPowerEffects, h.firstAttacksTargetingThisTurn,
        h.installedArenaContents_eq, h.installedStaticModifiers_eq]
    have hfirstGoAgain : s1.firstAttackGoAgainEffects id = s2.firstAttackGoAgainEffects id := by
      have hpitch (player : PlayerId) :
          s1.zone (.player player .pitch) = s2.zone (.player player .pitch) :=
        h.visibleZones _ rfl
      have hobj : s1.obj? = s2.obj? := funext (fun current => by simp [GameState.obj?, h.objects])
      have hface : s1.objectFace? = s2.objectFace? := funext (fun current => (h.cardDef_face current).2)
      simp only [GameState.firstAttackGoAgainEffects, GameState.liveAttackNameMatches,
        GameState.losesOwnedNames, h.cardPlaysThisTurn, h.combat, h.installedArenaContents_eq,
        h.installedStaticModifiers_eq, hpitch, hobj, hface, h.activeEffects] <;> rfl
    unfold GameState.arenaCombatEffects
    simp only [hgroup, h.arenaContents_eq, h.combat, h.visibleZones .combatChain rfl,
      h.visibleZones .stack rfl, h.copiableObjectFace_eq, harsenal, hpower, h.activeEffects, haura, hfirst, hincoming, hfirstGoAgain]
    simp only [hsource]
  have hphase : s1.hasActionPhaseEffect = s2.hasActionPhaseEffect := by
    funext player op
    simp only [GameState.hasActionPhaseEffect, h.phase, h.active, h.activeEffects]
  have hlife : s1.lessLifeThanOpponent = s2.lessLifeThanOpponent := by
    funext player
    simp only [GameState.lessLifeThanOpponent, h.playerCount, h.lifeLessThan_eq]
  have hconditional : s1.conditionalSelfStaticEffects id = s2.conditionalSelfStaticEffects id := by
    funext obj face effects
    have hface : s1.objectFace? = s2.objectFace? := funext (fun source => (h.cardDef_face source).2)
    have hpitch (controller : PlayerId) :
        s1.zone (.player controller .pitch) = s2.zone (.player controller .pitch) :=
      h.visibleZones _ rfl
    have hinfected : s1.isInfected = s2.isInfected := by
      funext controller
      have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
      unfold GameState.isInfected
      rw [h.visibleZones (.player controller .permanent) rfl, hobj, hface]
    have hcontrolled (controller : PlayerId) (filter : CardFilter) :
        s1.visibleControlledPermanentCount controller filter =
          s2.visibleControlledPermanentCount controller filter := by
      have hzone (owner : PlayerId) :
          s1.zone (.player owner .permanent) = s2.zone (.player owner .permanent) :=
        h.visibleZones _ rfl
      have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
      simp only [GameState.visibleControlledPermanentCount, h.playerCount, hzone, hobj, hface]
    have hnamed (controller : PlayerId) (name : String) :
        s1.controlledNamedCardCount controller name = s2.controlledNamedCardCount controller name := by
      have hobj : s1.obj? = s2.obj? := funext fun _ => by simp [GameState.obj?, h.objects]
      simp only [GameState.controlledNamedCardCount, h.arenaContents_eq, h.visibleZones .stack rfl,
        hobj, hface, h.activeEffects]
    have hpreceding : s1.precedingAttackHasSupertype = s2.precedingAttackHasSupertype := by
      funext source supertype
      have habj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
      simp only [GameState.precedingAttackHasSupertype, GameState.linkHasSupertype, GameState.liveChainLinkChars,
        GameState.attackScopedSupertypes, GameState.chainAttackSupertypes, h.combat,
        h.visibleZones .stack rfl, habj, hface, h.activeEffects]
    have hinstant (player : PlayerId) (defending : Bool) :
        s1.playedInstantCardOnLink id player defending = s2.playedInstantCardOnLink id player defending := by
      simp only [GameState.playedInstantCardOnLink, h.combat]
    have houtside : s1.attackEnteredOutsideHandOrArsenal id = s2.attackEnteredOutsideHandOrArsenal id := by
      simp only [GameState.attackEnteredOutsideHandOrArsenal, h.playedCardFromBanished, h.combat]
    have hpitchHistory (player : PlayerId) (filter : CardFilter) :
        s1.pitchedMatchingThisTurn player filter = s2.pitchedMatchingThisTurn player filter := by
      simp only [GameState.pitchedMatchingThisTurn, h.pitchedCardFacesThisTurn]
    have hotherColor (player : PlayerId) (color : ColorStrip) :
        s1.playedOtherColorThisTurn player color id = s2.playedOtherColorThisTurn player color id := by
      simp only [GameState.playedOtherColorThisTurn, h.cardColorsPlayedThisTurn]
    have hmarked (player : PlayerId) : isPlayerMarked s1 player = isPlayerMarked s2 player := by
      simp only [isPlayerMarked, h.markedPlayers]
    have harcane (player : PlayerId) (opposingOnly : Bool) :
        s1.hasDealtArcaneDamage player opposingOnly = s2.hasDealtArcaneDamage player opposingOnly := by
      simp only [GameState.hasDealtArcaneDamage, h.arcaneDamageThisTurn]
    have hdamaged : s1.attackControllerDamagedDefendingHero id =
        s2.attackControllerDamagedDefendingHero id := by
      simp only [GameState.attackControllerDamagedDefendingHero, h.combat, h.heroDamageThisTurn]
    have hgrave (owner : PlayerId) :
        s1.zone (.player owner .graveyard) = s2.zone (.player owner .graveyard) :=
      h.visibleZones _ rfl
    have hbanishEntries : s1.opposingBanishEntriesAtLeast = s2.opposingBanishEntriesAtLeast := by
      funext player minimum
      simp [GameState.opposingBanishEntriesAtLeast, GameState.lifeOf, h.heroLife,
        h.turnOrder, h.cardsEnteredBanishedThisTurn]
    have happlies (base : DerivedChars) :
        s1.conditionalSelfStaticApplies id obj base = s2.conditionalSelfStaticApplies id obj base := by
      funext condition
      simp only [GameState.conditionalSelfStaticApplies, GameState.defendsAttackActionCost,
        GameState.createdCardThisTurn, h.cards,
        h.lessGoldThanOpponent_eq, h.controlledGoldCount_eq,
        hcontrolled, hnamed, h.controlledChainLinkCount_eq, h.publicBanishedSupertypeCount_eq,
        h.additionalCostPaidForCard, h.declaredPlayX, hinfected, h.arenaContents_eq, hlife, h.stackPlayFromArsenal, h.combat,
        h.nonAttackActionsThisTurn, h.banishedSixPowerThisTurn, h.discardedSixPowerThisTurn, h.itemsDestroyedThisTurn,
        h.attackRecipientsThisTurn, h.discardedCardForPlay, h.chargedThisTurn, h.transcendedThisTurn,
        h.supertypesPlayedThisTurn,
        h.boostsThisTurn, h.objectsCreatedThisTurn, h.tokensControlledThisTurn, h.playedCardFromBanished, h.chargedColorForCard,
        h.cardsEnteredBanishedThisTurn, h.drewCardThisTurn, h.auraActivityThisTurn, h.crowdResponsesThisTurn,
        GameState.auraActivityCount, h.cardPlaysThisTurn, h.auraCreationsThisTurn,
        h.alliesEnteredGraveyardThisTurn,
        hpreceding, h.visibleZones .stack rfl, h.visibleZones .combatChain rfl, hpitch, hgrave, hface, hinstant, houtside,
        h.handSizes, h.deckSizes,
        GameState.faceUpGraveyardContents, GameState.obj?, h.objects,
        h.effectCostBanishedForCard, hpitchHistory, hotherColor, hmarked, h.intimidatedOpponentsThisTurn, harcane, h.arcaneDamageThisTurn, hdamaged,
        GameState.isSourceAttacking, GameState.isSourceDefending, hbanishEntries, h.countMatchingEquippedCards_eq,
        GameState.anotherWeaponGainedGoAgain, h.weaponsGainedGoAgainThisTurn,
        h.activeEffects, h.arsenalSizes] <;> rfl
    unfold GameState.conditionalSelfStaticEffects
    rw [h.visibleZones .combatChain rfl, h.combat, h.effectCostBanishedForCard,
      show s1.conditionalSelfStaticApplies id obj = s2.conditionalSelfStaticApplies id obj from funext happlies]
  have hmaterial : s1.materialKeywords = s2.materialKeywords := by
    funext object
    simp only [GameState.materialKeywords, h.cards]
  have hphysicalMaterials : s1.physicalMaterialEffects = s2.physicalMaterialEffects := by
    funext host object name
    have hobj : s1.obj? = s2.obj? := funext fun item => by simp only [GameState.obj?, h.objects]
    have hsubcards (owner : PlayerId) : s1.zone (.player owner .subcards) = s2.zone (.player owner .subcards) :=
      h.visibleZones _ rfl
    simp only [GameState.physicalMaterialEffects, h.playerCount, hsubcards, hobj, h.cards]
  have hcopied : s1.copiedObjectFace? id = s2.copiedObjectFace? id := by
    simp only [GameState.copiedObjectFace?, h.activeEffects]
  have hattacking : s1.isSourceAttacking id = s2.isSourceAttacking id := by
    simp only [GameState.isSourceAttacking, h.visibleZones .combatChain rfl, h.combat]
  have hdamageSource : s1.isAttackDamageSource id = s2.isAttackDamageSource id := by
    simp only [GameState.isAttackDamageSource, ho, (h.cardDef_face id).2, h.combat,
      h.visibleZones .stack rfl, h.visibleZones .combatChain rfl]
  have hdefending : s1.isSourceDefending id = s2.isSourceDefending id := by
    simp only [GameState.isSourceDefending, h.visibleZones .combatChain rfl, h.combat]
  have hlost : s1.ownedEndPhaseKeywordLosses = s2.ownedEndPhaseKeywordLosses := by
    funext owner
    have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp only [GameState.obj?, h.objects])
    simp only [GameState.ownedEndPhaseKeywordLosses, h.phase, h.banishedSixPowerThisTurn,
      h.visibleZones (.player owner .hero) rfl, hobj, h.copiableObjectFace_eq, h.activeEffects]
  have hgoAgain : s1.nonAttackActionGoAgainDenied = s2.nonAttackActionGoAgainDenied := by
    simp only [GameState.nonAttackActionGoAgainDenied, h.installedArenaContents_eq, h.installedStaticModifiers_eq]
  have hchainSupertypes : s1.chainAttackSupertypes = s2.chainAttackSupertypes := by
    funext controller
    simp only [GameState.chainAttackSupertypes, h.combat, h.activeEffects]
  have hownedEffects : s1.installedOwnedCardEffects = s2.installedOwnedCardEffects := by
    funext owner id
    simp only [GameState.installedOwnedCardEffects, h.arenaContents_eq, h.installedStaticModifiers_eq,
      h.visibleZones .combatChain rfl]
  have hpowerGain : s1.printedPowerGainBonus id = s2.printedPowerGainBonus id := by
    funext face
    have hnamed : s1.precedingPowerGainAttackNamed id = s2.precedingPowerGainAttackNamed id := by
      funext name
      have hobj : s1.obj? = s2.obj? := funext fun source => by simp only [GameState.obj?, h.objects]
      have hface : s1.objectFace? = s2.objectFace? := funext fun source => (h.cardDef_face source).2
      simp only [GameState.precedingPowerGainAttackNamed, GameState.precedingPowerGainLink?,
        GameState.liveAttackNameMatches, GameState.losesOwnedNames, h.combat,
        h.visibleZones .combatChain rfl, hobj, hface, h.activeEffects]
    simp only [GameState.printedPowerGainBonus, hnamed]
  have hpublic : s1.hasPublicFace id = s2.hasPublicFace id := by
    have hpitch (player : PlayerId) := h.visibleZones (.player player .pitch) rfl
    have hsoul (player : PlayerId) := h.visibleZones (.player player .soul) rfl
    have hgrave (player : PlayerId) := h.visibleZones (.player player .graveyard) rfl
    have hsubcards (player : PlayerId) := h.visibleZones (.player player .subcards) rfl
    simp only [GameState.hasPublicFace, ho, h.arenaContents_eq, h.visibleZones .stack rfl,
      hpitch, hsoul, hgrave, hsubcards, h.playerCount, h.faceUpArsenal, h.faceUpBanished]
  have hdefenseGain : s1.defendingDefenseRestrictions id = s2.defendingDefenseRestrictions id := by
    have hfaces : s1.objectFace? = s2.objectFace? := funext fun source => (h.cardDef_face source).2
    simp only [GameState.defendingDefenseRestrictions, h.combat, h.visibleZones .combatChain rfl,
      GameState.obj?, h.objects, hfaces, h.activeEffects]
  have hequipKeywords : s1.installedEquipmentDefenseKeywords = s2.installedEquipmentDefenseKeywords := by
    funext controller defense
    simp only [GameState.installedEquipmentDefenseKeywords, h.arenaContents_eq, h.installedStaticModifiers_eq]
  have hboundPower : s1.boundPermanentPowerEffects id = s2.boundPermanentPowerEffects id := by
    have hobj : s1.obj? = s2.obj? := funext fun _ => by simp only [GameState.obj?, h.objects]
    simp only [GameState.boundPermanentPowerEffects, GameState.boundPermanentModifiers,
      h.installedArenaContents_eq, h.installedStaticModifiers_eq, hobj]
  unfold GameState.characteristicsBeforeAttackKeywordDenial
  rw [hpowerGain, hpublic, hboundPower, hdefenseGain, hequipKeywords, hmaterial, hphysicalMaterials, ho, h.turn, h.declaredCardDef_eq id, hcopied, h.ownedCardHeroClassGrants_eq, h.activeEffects,
    hstatic, hconditional, hphase, h.propertyStaticFace_eq, h.gainedChainAbilities_eq, h.withPublicFaceUpTalents_eq,
    h.suppressesOwnedNonEquipmentAbilities_eq,
    h.withOwnedBasePropertyLoss_eq, h.withModularSubtype_eq, h.visibleZones .stack rfl, hownedEffects,
    h.arenaContents_eq, h.combat, h.phase, h.active, hattacking, hdefending, hdamageSource, hlost, hchainSupertypes,
    h.otherAttackBasePowerEffects_eq id, h.ownedCardGoAgainDenied_eq id, hgoAgain, h.config, h.losesOwnedNames_eq,
    h.continuousPowerGainBonuses]

private theorem HiddenEquiv.characteristics_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) :
    s1.characteristics id = s2.characteristics id := by
  have hdenied : s1.attackKeywordDenied = s2.attackKeywordDenied := by
    funext player keyword
    simp only [GameState.attackKeywordDenied, h.activeEffects]
  simp only [GameState.characteristics, h.characteristicsBeforeAttackKeywordDenial_eq,
    h.attackObjectKeywordDenials_eq, h.combat, hdenied]

private theorem HiddenEquiv.attackProxySourceCharacteristics_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (attack source : ObjId) :
    attackProxySourceCharacteristics s1 attack source = attackProxySourceCharacteristics s2 attack source := by
  simp only [attackProxySourceCharacteristics, h.otherAttackBasePowerEffects_eq,
    h.characteristicsBeforeAttackKeywordDenial_eq]

/-- The cards and active combat link determine whether an attack target can be declared. -/
private theorem HiddenEquiv.matchingActiveAttack_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (link : ChainLink) (spec : TargetSpec) :
    matchingActiveAttack s1 link spec = matchingActiveAttack s2 link spec := by
  unfold matchingActiveAttack
  simp only [attackAbilitiesLost, h.activeEffects, h.visibleZones .combatChain rfl]
  cases link.attack with
  | none => rfl
  | some attack =>
    cases link.attackSource with
    | none => cases spec.kind <;> simp [(h.cardDef_face attack).2, h.characteristics_eq attack,
        h.attackObjectKeywordDenials_eq]
    | some source => cases spec.kind <;> simp [(h.cardDef_face source).2, h.characteristics_eq source,
        h.attackObjectKeywordDenials_eq]

/-- The public combat chain and stack determine which objects are attacks. -/
private theorem HiddenEquiv.matchesAttackOnChainOrQueue_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) (filter : CardFilter) :
    matchesAttackOnChainOrQueue s1 id filter = matchesAttackOnChainOrQueue s2 id filter := by
  have hobjects : s1.obj? = s2.obj? := funext fun id => by simp only [GameState.obj?, h.objects]
  have hfaces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  have hisAttack : isAttackLayer s1 id = isAttackLayer s2 id := by
    simp only [isAttackLayer, isPalaceAttackEvent, h.config, hobjects, (h.cardDef_face id).1]
  simp only [matchesAttackOnChainOrQueue, h.visibleZones .stack rfl, h.visibleZones .combatChain rfl,
    GameState.attackScopedSupertypes, GameState.chainAttackSupertypes, h.activeEffects,
    h.combat, hisAttack, hobjects, hfaces, h.characteristics_eq,
    h.attackObjectKeywordDenials_eq, h.attacksFragmentedThisTurn]

/-- Legal reaction targets are independent of hidden zones. -/
theorem HiddenEquiv.hasRequiredAttackTarget_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) (card : CardDef) (modeIdx : Option Nat) :
    hasRequiredAttackTarget s1 player card modeIdx = hasRequiredAttackTarget s2 player card modeIdx := by
  simp only [hasRequiredAttackTarget, attackTargetEnabled, h.chargedThisTurn, h.combat, h.matchingActiveAttack_eq, GameState.obj?, h.objects]

private theorem HiddenEquiv.nameRestricted_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) (mode : Option MeldMode := none)
    (forPlay : Bool := false) (fromHand : Bool := false) (forPitch : Bool := false)
    (announcing : Option PlayerId := none) :
    s1.isCardNameRestricted id mode forPlay fromHand forPitch announcing =
      s2.isCardNameRestricted id mode forPlay fromHand forPitch announcing := by
  have ho : s1.obj? id = s2.obj? id := by simp [GameState.obj?, h.objects]
  have hgrave : s1.graveyardSharesCardName = s2.graveyardSharesCardName := by
    funext player names
    simp only [GameState.graveyardSharesCardName, GameState.publicObjectsShareCardName, GameState.faceUpGraveyardContents,
      h.visibleZones (.player player .graveyard) rfl, GameState.obj?, h.objects, h.characteristics_eq]
  delta GameState.isCardNameRestricted
  rw [h.activeEffects, h.arenaContents_eq, h.characteristics_eq id, ho, h.baseCardDef_eq id, hgrave, h.losesOwnedNames_eq]

private theorem HiddenEquiv.prohibitsAttacksAtPower_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) : s1.prohibitsAttacksAtPower player = s2.prohibitsAttacksAtPower player := by
  funext power
  simp only [GameState.prohibitsAttacksAtPower, h.active, h.activeEffects]

private theorem HiddenEquiv.prohibitsActionCategory_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) :
    s1.prohibitsActionCategory player = s2.prohibitsActionCategory player := by
  funext attackOrWeapon
  simp only [GameState.prohibitsActionCategory, h.active, h.activeEffects]

private theorem HiddenEquiv.canTakeAction_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.canTakeAction p = s2.canTakeAction p := by
  simp only [GameState.canTakeAction, GameState.hasActionPhaseEffect, h.phase, h.active, h.activeEffects]

private theorem HiddenEquiv.livingArenaZones_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) {zone : Zone} (eligible : zone ∈ permanentGspZones s2.playerCount) :
    s1.zone zone = s2.zone zone := by
  have arena := permanentGspZone_isArena eligible
  apply h.visibleZones
  cases zone with
  | stack | eventDeck => cases arena
  | combatChain => rfl
  | player owner kind => cases kind <;> first | rfl | cases arena

private theorem HiddenEquiv.livingArenaContents_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) :
    (permanentGspZones s1.playerCount).flatMap s1.zone =
      (permanentGspZones s2.playerCount).flatMap s2.zone := by
  rw [h.playerCount]
  exact gsp_flatMap_congr (fun _ member => h.livingArenaZones_eq member)

private theorem HiddenEquiv.livingPermanent_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : livingPermanent? s1 = livingPermanent? s2 := by
  have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
  funext target
  simp only [livingPermanent?, h.livingArenaContents_eq, hobj, h.characteristics_eq, h.turn]

private theorem HiddenEquiv.attackTargetArenaContents_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (players : List PlayerId) :
    (attackTargetArenaZones players).flatMap s1.zone = (attackTargetArenaZones players).flatMap s2.zone := by
  apply gsp_flatMap_congr
  intro zone member
  apply h.visibleZones
  simp only [attackTargetArenaZones, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap] at member
  rcases member with previous | ⟨player, _, kind, equipment, zoneEq⟩
  · rcases previous with ⟨player, _, zoneEq⟩ | zoneEq
    · subst zone
      rfl
    · subst zone
      rfl
  · subst zone
    cases kind <;> simp_all [ZoneKind.equipmentSlots, Zone.isSecretTo]

private theorem HiddenEquiv.livingCardChoices_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (controller : PlayerId) (opposingOnly : Bool) :
    livingCardChoices s1 controller opposingOnly = livingCardChoices s2 controller opposingOnly := by
  have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
  have hhero (player : PlayerId) :
      s1.zone (.player player .hero) = s2.zone (.player player .hero) :=
    h.visibleZones _ rfl
  have hlife : s1.lifeOf = s2.lifeOf := funext (fun _ => by simp [GameState.lifeOf, h.heroLife])
  unfold livingCardChoices
  simp only [h.playerCount, h.attackTargetArenaContents_eq, hhero, hobj, hlife, h.livingPermanent_eq]

private theorem HiddenEquiv.livingTargetChoices_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (controller : PlayerId) (spec : TargetSpec) :
    livingTargetChoices s1 controller spec = livingTargetChoices s2 controller spec := by
  have hface : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  unfold livingTargetChoices
  split <;> simp only [h.livingCardChoices_eq, hface, h.characteristics_eq]

private theorem HiddenEquiv.controlsDagger_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : controlsDagger s1 = controlsDagger s2 := by
  funext player id offLink
  have ho : s1.obj? id = s2.obj? id := by simp [GameState.obj?, h.objects]
  simp only [controlsDagger, h.arenaContents_eq, ho, h.characteristics_eq, h.combat]

private theorem HiddenEquiv.triggerTargetChoices_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (t : PendingTrigger) :
    t.targetChoices s1 = t.targetChoices s2 := by
  have htarget : equipmentControlledBy s1 = equipmentControlledBy s2 := by
    funext player id counter
    have ho : s1.obj? id = s2.obj? id := by simp [GameState.obj?, h.objects]
    simp only [equipmentControlledBy, ho, h.characteristics_eq]
  have haura : triggerAuraChoices s1 = triggerAuraChoices s2 := by
    funext player filter
    have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
    simp only [triggerAuraChoices, destructionCandidates, h.installedArenaContents_eq,
      h.visibleZones .combatChain rfl, h.combat, hobj, hface, h.characteristics_eq]
  have htemporary : temporaryBanishAuraChoices s1 = temporaryBanishAuraChoices s2 := by
    funext player limit
    have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
    simp only [temporaryBanishAuraChoices, destructionCandidates, h.installedArenaContents_eq,
      h.visibleZones .combatChain rfl, h.combat, hobj, hface, h.characteristics_eq]
  have hdefender : defendingTargetChoices s1 = defendingTargetChoices s2 := by
    funext filter
    have hpublic (id : ObjId) :
        matchesPublicCombatCard s1 filter id (includeTokens := true) =
          matchesPublicCombatCard s2 filter id (includeTokens := true) := by
      simp only [matchesPublicCombatCard, GameState.obj?, h.objects, (h.cardDef_face id).2,
        h.characteristics_eq] <;> rfl
    simp only [defendingTargetChoices, combatDefenderChoices, h.combat,
      h.visibleZones .combatChain rfl, h.matchesAttackOnChainOrQueue_eq, hpublic]
  have hfreeze : freezablePermanents s1 = freezablePermanents s2 := by
    have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
    have hequip : s1.equippedCardIds = s2.equippedCardIds := funext h.equippedCardIds_eq
    simp only [freezablePermanents, destructionCandidates, h.installedArenaContents_eq, h.playerCount,
      hequip, h.visibleZones .combatChain rfl, h.combat, hobj, hface, h.characteristics_eq]
  have hpermanent : triggerPermanentChoices s1 = triggerPermanentChoices s2 := by
    funext filter
    have hobj : s1.obj? = s2.obj? := funext (fun id => by simp only [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
    simp only [triggerPermanentChoices, destructionCandidates, h.installedArenaContents_eq,
      matchesPublicCombatCard, h.visibleZones .combatChain rfl, h.combat, hobj, hface, h.characteristics_eq,
      Bool.false_eq_true, ite_false]
  have hitem : controlledLowCostItems s1 = controlledLowCostItems s2 := by
    funext player
    have hpublic (id : ObjId) :
        matchesPublicCombatCard s1 .lowCostItem id (includeTokens := true) =
          matchesPublicCombatCard s2 .lowCostItem id (includeTokens := true) := by
      simp only [matchesPublicCombatCard, GameState.obj?, h.objects, (h.cardDef_face id).2,
        h.characteristics_eq] <;> rfl
    simp only [controlledLowCostItems, h.installedArenaContents_eq, h.visibleZones .stack rfl, h.characteristics_eq, hpublic]
  unfold PendingTrigger.targetChoices
  split
  · simp only [h.visibleZones .stack rfl, h.visibleZones .combatChain rfl, h.matchesAttackOnChainOrQueue_eq] <;> rfl
  · split
    · rw [hdefender]
    · split
      · simp only [h.arenaContents_eq, h.controlsDagger_eq, h.turnOrder, h.heroTargetObject_eq]
      · split
        · rw [hfreeze]
        · split
          · rw [hitem]
          · split
            · rw [hpermanent]
            · simp only [haura, htemporary, h.arenaContents_eq, htarget, h.livingTargetChoices_eq,
                h.turnOrder, h.heroTargetObject_eq]

private theorem HiddenEquiv.triggerTargetDeclarations_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (t : PendingTrigger) :
    t.targetDeclarations s1 = t.targetDeclarations s2 := by
  simp only [PendingTrigger.targetDeclarations, h.triggerTargetChoices_eq, h.livingTargetChoices_eq]

private theorem HiddenEquiv.attackAbilitiesLost_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : attackAbilitiesLost s1 = attackAbilitiesLost s2 := by
  funext id
  simp only [attackAbilitiesLost, h.activeEffects]

private theorem HiddenEquiv.linkActiveGrantedAbilities_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : linkActiveGrantedAbilities s1 = linkActiveGrantedAbilities s2 := by
  funext link
  simp only [linkActiveGrantedAbilities, h.attackAbilitiesLost_eq]

private theorem HiddenEquiv.activeAttackPrintedAbilities_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : activeAttackPrintedAbilities s1 = activeAttackPrintedAbilities s2 := by
  funext source
  have ho : s1.obj? source = s2.obj? source := by simp [GameState.obj?, h.objects]
  unfold activeAttackPrintedAbilities attackAbilitiesLost
  rw [h.activeEffects, h.visibleZones .combatChain rfl, ho, h.characteristics_eq source, (h.cardDef_face source).2]

/-- The attack keywords used to check defense legality agree under `HiddenEquiv`. -/
theorem HiddenEquiv.linkHasKeyword_eq_of_ne_goAgain {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (link : ChainLink) (kw : KeywordInst) (hgo : kw ≠ .goAgain) :
    linkHasKeyword s1 link kw = linkHasKeyword s2 link kw := by
  unfold linkHasKeyword linkHasKeywordBeforePowerComparison
  simp only [h.attackAbilitiesLost_eq, h.activeEffects]
  have hne : (kw == .goAgain) = false := by simp [hgo]
  simp only [hne, Bool.false_eq_true, ite_false]
  simp only [hgo, false_and, ↓reduceIte]
  have hmods : linkWeaponAttackModifiers s1 link = linkWeaponAttackModifiers s2 link := by
    simp only [linkWeaponAttackModifiers, h.attackAbilitiesLost_eq, h.activeEffects] <;> rfl
  have hboost : linkBoostConditionalKeyword s1 link kw = linkBoostConditionalKeyword s2 link kw := by
    simp only [linkBoostConditionalKeyword, h.boostsOnChain, h.activeAttackPrintedAbilities_eq]
  have hpitch : linkPitchConditionalKeyword s1 link kw = linkPitchConditionalKeyword s2 link kw := by
    have hpower : s1.pitchPowerExceedsBase link.attacker = s2.pitchPowerExceedsBase link.attacker := by
      funext source
      simp only [GameState.pitchPowerExceedsBase, h.characteristics_eq,
        h.visibleZones (.player link.attacker .pitch) rfl]
    simp only [linkPitchConditionalKeyword, h.activeAttackPrintedAbilities_eq, h.linkActiveGrantedAbilities_eq, hpower]
  have hchars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
  have hlive : liveAttackGrantedKeywords s1 link = liveAttackGrantedKeywords s2 link := by
    simp only [liveAttackGrantedKeywords, liveAttackKeywordEntries, liveAttackEffectApplies, attackSubtypeOrdinalApplies,
      liveAttackController, liveAttackMatchesFilter, h.activeEffects, hchars,
      h.visibleZones .combatChain rfl] <;> rfl
  have hfirst : firstAttackPhantasmSuppressed s1 link = firstAttackPhantasmSuppressed s2 link := by
    have hfaces : s1.objectFace? = s2.objectFace? := funext fun source => (h.cardDef_face source).2
    simp only [firstAttackPhantasmSuppressed, h.arenaContents_eq, GameState.obj?, h.objects, hchars, hfaces]
  rw [hmods, hboost, hpitch, hlive, hchars, hfirst]
  simp only [linkGrantsKeywordAboveBase, linkAttackKeywordDenied, GameState.attackKeywordDenied,
    h.linkActiveGrantedAbilities_eq, h.attackAbilitiesLost_eq, h.attackObjectKeywordDenials_eq,
    h.activeEffects, hchars, hfirst, h.activeAttackPrintedAbilities_eq, h.attacksAboveBasePower,
    h.keywordPowerThresholds] <;> rfl

private theorem HiddenEquiv.linkCanAddNonBlockDefense_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (link : ChainLink) :
    linkCanAddNonBlockDefense s1 link = linkCanAddNonBlockDefense s2 link := by
  simp only [linkCanAddNonBlockDefense, h.linkActiveGrantedAbilities_eq,
    h.activeAttackPrintedAbilities_eq, h.characteristics_eq]

private theorem HiddenEquiv.destructionCandidates_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (filter : CardFilter) :
    destructionCandidates s1 filter = destructionCandidates s2 filter := by
  have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
  have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
  simp only [destructionCandidates, h.installedArenaContents_eq,
    h.visibleZones .combatChain rfl, h.combat, hobj, hface, h.characteristics_eq]

private theorem HiddenEquiv.equipmentItemOrWeaponChoices_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) :
    equipmentItemOrWeaponChoices s1 = equipmentItemOrWeaponChoices s2 := by
  have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
  have hequip : s1.equippedCardIds = s2.equippedCardIds := funext h.equippedCardIds_eq
  simp only [equipmentItemOrWeaponChoices, arenaEquipment, h.arenaContents_eq, hobj, h.destructionCandidates_eq, hequip,
    h.visibleZones .stack rfl, h.playerCount, h.characteristics_eq]

private theorem HiddenEquiv.linkAllowsDefender_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (link : ChainLink) (id : ObjId) :
    linkAllowsDefender s1 link id = linkAllowsDefender s2 link id := by
  have hchars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
  have hnames : s1.linkAttackNames = s2.linkAttackNames := by
    funext previous
    simp only [GameState.linkAttackNames, hchars]
  have hobject : s1.obj? id = s2.obj? id := by simp only [GameState.obj?, h.objects]
  simp only [linkAllowsDefender, linkBasePower, h.attackProxySourceCharacteristics_eq, matchesPublicCombatCard, hobject, (h.cardDef_face id).2,
    GameState.publicObjectsShareCardName, h.faceUpBanished, h.activeAttackPrintedAbilities_eq,
    h.combat, hchars, hnames, h.linkActiveGrantedAbilities_eq, h.attackAbilitiesLost_eq,
    h.countMatchingEquippedCards_eq, h.destroyedCardsByPlayerThisTurn] <;> rfl

private theorem HiddenEquiv.activeAttackForbidsHandDefense_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) :
    activeAttackForbidsHandDefense s1 = activeAttackForbidsHandDefense s2 := by
  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
  have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
  have hchars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
  have hhero (player : PlayerId) := h.visibleZones (.player player .hero) rfl
  have hlimit (link : ChainLink) : handDefensePowerLimit? s1 link = handDefensePowerLimit? s2 link := by
    simp only [handDefensePowerLimit?, h.visibleZones .combatChain rfl, hobj, hface, hchars, hhero]
  simp only [activeAttackForbidsHandDefense, h.combat, hlimit, h.attackPower]

private theorem HiddenEquiv.controlledRunechants_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (controller : PlayerId) :
    controlledRunechants s1 controller = controlledRunechants s2 controller := by
  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
  have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
  have hmatches : isControlledRunechant s1 controller = isControlledRunechant s2 controller := by
    funext id
    simp only [isControlledRunechant, hobj, hface, h.characteristics_eq]
  simp only [controlledRunechants, h.arenaContents_eq, hmatches]

/-- The public members of a graveyard are determined by the shared board. -/
private theorem HiddenEquiv.faceUpGraveyardContents_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (owner : PlayerId) :
    s1.faceUpGraveyardContents owner = s2.faceUpGraveyardContents owner := by
  simp only [GameState.faceUpGraveyardContents, h.visibleZones (.player owner .graveyard) rfl,
    GameState.obj?, h.objects]

/-- Mandatory random payment availability depends on eligible cards in visible zones. -/
private theorem HiddenEquiv.hasRequiredHandBanishPlayCost_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (excluded : ObjId) (card : CardDef) :
    hasRequiredHandBanishPlayCost s1 p excluded card = hasRequiredHandBanishPlayCost s2 p excluded card := by
  have hface : s1.objectFace? = s2.objectFace? := funext fun candidate => (h.cardDef_face candidate).2
  simp only [hasRequiredHandBanishPlayCost, hasMatchingCardInHand,
    h.visibleZones (.player p .hand) (by simp [Zone.isSecretTo]), hface]

private theorem HiddenEquiv.canReserveRandomBanishCost_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) (card : CardDef) :
    canReserveRandomBanishCost s1 p id card = canReserveRandomBanishCost s2 p id card := by
  have hz (fromHand : Bool) :
      randomBanishCostCards s1 p fromHand = randomBanishCostCards s2 p fromHand := by
    cases fromHand <;> simp [randomBanishCostCards, h.faceUpGraveyardContents_eq,
      h.visibleZones (.player p .hand) (by simp [Zone.isSecretTo])]
  simp only [canReserveRandomBanishCost, hz]

private theorem HiddenEquiv.isFrozen_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) : s1.isFrozen id = s2.isFrozen id := by
  simp only [GameState.isFrozen, GameState.obj?, h.objects, h.activeEffects, h.arenaContents_eq]

private theorem HiddenEquiv.arsenalFreezeSources_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) :
    s1.arsenalFreezeSources player = s2.arsenalFreezeSources player := by
  have hface : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  have hchars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
  have hfrozen : s1.isFrozen = s2.isFrozen := funext h.isFrozen_eq
  have hobj : s1.obj? = s2.obj? := funext fun id => by simp only [GameState.obj?, h.objects]
  unfold GameState.arsenalFreezeSources
  rw [h.arenaContents_eq, h.installedArenaContents_eq, h.equippedCardIds_eq player,
    h.combat, h.visibleZones .combatChain rfl, hobj, hchars, hfrozen, hface]

private theorem HiddenEquiv.arsenalCardFreezeSources_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) (id : ObjId) :
    s1.arsenalCardFreezeSources player id = s2.arsenalCardFreezeSources player id := by
  simp only [GameState.arsenalCardFreezeSources, h.arsenalFreezeSources_eq, h.activeEffects]

private theorem HiddenEquiv.frozenCardChoices_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.frozenCardChoices = s2.frozenCardChoices := by
  have harsenal : s1.frozenArsenalCards = s2.frozenArsenalCards := by
    funext player
    simp only [GameState.frozenArsenalCards, h.arsenalSlots, h.isFrozen_eq, h.arsenalCardFreezeSources_eq]
  have hfrozen : s1.isFrozen = s2.isFrozen := funext h.isFrozen_eq
  simp only [GameState.frozenCardChoices, h.playerCount, h.arenaContents_eq, hfrozen,
    GameState.obj?, h.objects, harsenal]

private theorem HiddenEquiv.drawRevealSearchProhibited_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.drawRevealSearchProhibited = s2.drawRevealSearchProhibited := by
  have hface : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  simp only [GameState.drawRevealSearchProhibited, GameState.hasArenaStaticModifier,
    h.arenaContents_eq, GameState.obj?, h.objects, h.characteristics_eq, hface]

/-- Arena responses to the active player are independent of hidden zone order. -/
private theorem HiddenEquiv.opposingAnnouncementsProhibited_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) :
    opposingAnnouncementsProhibited s1 p = opposingAnnouncementsProhibited s2 p := by
  have hfaces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  simp only [opposingAnnouncementsProhibited, h.active, h.arenaContents_eq, GameState.obj?,
    h.objects, h.characteristics_eq, hfaces]

/-- Instant timing granted by face-up arena objects is public. -/
private theorem HiddenEquiv.arenaAllowsInstantPlay_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (card : CardFace) :
    arenaAllowsInstantPlay s1 p card = arenaAllowsInstantPlay s2 p card := by
  have faces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  simp only [arenaAllowsInstantPlay, h.arenaContents_eq, GameState.obj?, h.objects, h.characteristics_eq, faces]

/-- Helper: `HiddenEquiv p s1 s2` preserves `canPlayCard s p id`. -/
private theorem HiddenEquiv.wateryGravePlayCandidates_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) :
    wateryGravePlayCandidates s1 player = wateryGravePlayCandidates s2 player := by
  have hobject : s1.obj? = s2.obj? := funext fun id => by simp only [GameState.obj?, h.objects]
  have hface : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  simp only [wateryGravePlayCandidates, h.visibleZones (.player player .hero) rfl, hobject,
    hface, h.characteristics_eq, h.colorsEnteredGraveyardThisTurn,
    h.faceUpGraveyardContents_eq, faceUpObjectHasKeyword]

private theorem HiddenEquiv.publicCardTargetChoices_eq {viewer : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv viewer s1 s2) (p : PlayerId) (spec : TargetSpec) :
    publicCardTargetChoices s1 p spec = publicCardTargetChoices s2 p spec := by
  have hs : s1.zone .stack = s2.zone .stack := h.visibleZones _ rfl
  have hmatching (filter : CardFilter) (identifier : ObjId) (announced includeTokens : Bool) :
      matchesPublicCombatCard s1 filter identifier announced includeTokens =
        matchesPublicCombatCard s2 filter identifier announced includeTokens := by
    simp only [matchesPublicCombatCard, GameState.obj?, h.objects, (h.cardDef_face identifier).2,
      h.characteristics_eq identifier, announcedFace, h.declaredCardX]
  have hchoices : combatCardTargetCandidates s1 = combatCardTargetCandidates s2 := by
    funext kind
    cases kind <;> simp only [combatCardTargetCandidates, combatDefenderChoices, h.combat, hs,
      h.visibleZones .combatChain rfl, hmatching, h.arenaContents_eq, h.characteristics_eq,
      h.matchesAttackOnChainOrQueue_eq]
  have hpermanentChoices (who : PlayerRef) (filter : CardFilter) :
      permanentDestructionChoices s1 (evalPlayerRef s1 p who) filter =
        permanentDestructionChoices s2 (evalPlayerRef s2 p who) filter := by
    have href : evalPlayerRef s1 p who = evalPlayerRef s2 p who := by
      cases who <;> simp only [evalPlayerRef, h.playerCount, h.active]
    have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
    simp only [permanentDestructionChoices, href, h.arenaContents_eq, hobj, hface, h.characteristics_eq, h.combat]
  have hgraveyard (owner : PlayerId) : s1.zone (.player owner .graveyard) = s2.zone (.player owner .graveyard) :=
    h.visibleZones _ rfl
  have hopposingGraves :
      ((s1.turnOrder.filter fun owner => owner != p && s1.lifeOf owner > 0).flatMap
        fun owner => s1.zone (.player owner .graveyard)) =
      ((s2.turnOrder.filter fun owner => owner != p && s2.lifeOf owner > 0).flatMap
        fun owner => s2.zone (.player owner .graveyard)) := by
    have hlife : s1.lifeOf = s2.lifeOf := funext (fun _ => by simp only [GameState.lifeOf, h.heroLife])
    have hzones : (fun owner => s1.zone (.player owner .graveyard)) =
        (fun owner => s2.zone (.player owner .graveyard)) := funext hgraveyard
    rw [h.turnOrder, hlife, hzones]
  have hactiveCard (filter : CardFilter) :
      matchingActiveAttackingCard? s1 filter = matchingActiveAttackingCard? s2 filter := by
    simp only [matchingActiveAttackingCard?, h.combat, h.visibleZones .combatChain rfl, GameState.obj?,
      h.objects, h.characteristics_eq, (show s1.objectFace? = s2.objectFace? from funext (fun id => (h.cardDef_face id).2))] <;> rfl
  have hcontrolled (filter : CardFilter) :
      permanentDestructionChoices s1 p filter = permanentDestructionChoices s2 p filter := by
    simpa only [evalPlayerRef] using hpermanentChoices .controller filter
  simp only [publicCardTargetChoices, hactiveCard, hchoices, hmatching, hs, hpermanentChoices, hcontrolled,
    h.arenaContents_eq, GameState.obj?, h.objects,
    h.destructionCandidates_eq, h.equipmentItemOrWeaponChoices_eq, h.characteristics_eq,
    h.visibleZones .combatChain rfl, h.matchesAttackOnChainOrQueue_eq, h.frozenCardChoices_eq, h.isFrozen_eq,
    hgraveyard p, hopposingGraves, h.faceUpArsenal p, h.attacksAboveBasePower] <;> rfl

private theorem HiddenEquiv.cardPlayObjectChoices_eq {viewer : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv viewer s1 s2) (p : PlayerId) (card : CardDef) (mode : Option Nat) :
    cardPlayObjectChoices s1 p card mode = cardPlayObjectChoices s2 p card mode := by
  have hliving : cardPlayLivingChoices s1 p card mode = cardPlayLivingChoices s2 p card mode := by
    simp only [cardPlayLivingChoices, h.livingTargetChoices_eq]
  have hpublic : publicCardTargetChoices s1 p = publicCardTargetChoices s2 p :=
    funext (h.publicCardTargetChoices_eq p)
  simp only [cardPlayObjectChoices, hpublic, hliving, h.livingTargetChoices_eq,
    objectTargetResourceCost, h.characteristics_eq]

private theorem HiddenEquiv.constructMaterialGroups_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) (requirements : List (CardFilter × Nat)) :
    constructMaterialGroups s1 player requirements = constructMaterialGroups s2 player requirements := by
  have hobj : s1.obj? = s2.obj? := funext fun id => by simp only [GameState.obj?, h.objects]
  have hface : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  simp only [constructMaterialGroups, transformationChoices, permanentDestructionChoices,
    h.arenaContents_eq, hobj, hface, h.characteristics_eq, h.combat]

private theorem HiddenEquiv.cardPlayCanTargetObjects_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (card : CardDef) :
    cardPlayCanTargetObjects s1 p card = cardPlayCanTargetObjects s2 p card := by
  have hmodes : cardModeHasObjectTargets s1 p card = cardModeHasObjectTargets s2 p card := by
    funext index
    simp only [cardModeHasObjectTargets, modeChainLinkCountAllowed, h.controlledChainLinkCount_eq, h.cardPlayObjectChoices_eq]
  simp only [cardPlayCanTargetObjects, hmodes, h.constructMaterialGroups_eq, h.cardPlayObjectChoices_eq,
    h.countMatchingEquippedCards_eq]

private theorem HiddenEquiv.canPlayColor_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : canPlayColor s1 = canPlayColor s2 := by
  funext player color
  simp only [canPlayColor, h.activeEffects]

/-- Helper: `HiddenEquiv p s1 s2` preserves `canPickCardMode`. -/
theorem HiddenEquiv.canPickCardMode_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) (layerId : ObjId) (idx : Nat) :
    canPickCardMode s1 player layerId idx = canPickCardMode s2 player layerId idx := by
  have hcounted (spec : CountedModePlay) :
      canPickCountedMode s1 layerId spec idx = canPickCountedMode s2 layerId spec idx := by
    have shape (s : GameState) :
        canPickCountedMode s layerId spec idx =
          ((s.layerMeta.get? layerId.n).map (fun info => (info.countedModeCount, info.countedModeIndices))).any
            (fun (count, picks) => count.any (fun n => picks.length < n) && picks.count idx < spec.repeatLimit) := by
      unfold canPickCountedMode
      cases s.layerMeta.get? layerId.n <;> rfl
    rw [shape s1, shape s2, h.declaredCountedPlayModes]
  simp only [canPickCardMode, h.declaredPlayModes, hcounted, (h.cardDef_face layerId).1, h.hasRequiredAttackTarget_eq,
    cardModeColorAllowed, h.canPlayColor_eq, GameState.playedOtherColorThisTurn, h.cardColorsPlayedThisTurn,
    cardModeHasObjectTargets, modeChainLinkCountAllowed, h.controlledChainLinkCount_eq, h.cardPlayObjectChoices_eq, h.declaredPlayCostObjectCount]

/-- Private deck-top plays agree when the observer can see the same card. -/
theorem HiddenEquiv.deckTopInstantPlay_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : deckTopInstantPlay? s1 p = deckTopInstantPlay? s2 p := by
  have faces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  simp only [deckTopInstantPlay?, h.visibleDeckTop, deckTopPlayGrant?, playPermissionHero?,
    h.heroTargetObject_eq, GameState.obj?, h.objects, h.characteristics_eq, faces, h.activatedThisTurn]

private theorem HiddenEquiv.availableAttackRecipients_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) (source : Option ObjId) :
    availableAttackRecipients s1 player source = availableAttackRecipients s2 player source := by
  have hobj : s1.obj? = s2.obj? := funext fun id => by simp only [GameState.obj?, h.objects]
  have hfaces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  have hchars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
  have hperm (owner : PlayerId) : s1.zone (.player owner .permanent) = s2.zone (.player owner .permanent) :=
    h.visibleZones _ rfl
  have hchain : s1.zone .combatChain = s2.zone .combatChain := h.visibleZones _ rfl
  have harena : (installedArenaZones s1).flatMap s1.zone = (installedArenaZones s2).flatMap s2.zone := by
    simpa only [activationArenaZones, List.flatMap_cons, hchain, List.append_cancel_left_eq] using h.arenaContents_eq
  have hspectra : attackableWithSpectra s1 = attackableWithSpectra s2 := by
    funext id
    simp only [attackableWithSpectra, hchain, h.playerCount, hperm, hobj, hchars]
  have hgrant (id : ObjId) (ally : Bool) :
      attackMayTargetAnyOpposingHero s1 player id ally = attackMayTargetAnyOpposingHero s2 player id ally := by
    simp only [attackMayTargetAnyOpposingHero, harena, h.equippedCardIds_eq, hobj, hfaces, hchars,
      matchesPublicCombatCard] <;> rfl
  have hvalid (target : AttackTarget) (usedSource : Option ObjId) :
      validAttackRecipient s1 player target usedSource = validAttackRecipient s2 player target usedSource := by
    cases target <;> simp only [validAttackRecipient, isEquippedPerched, h.equippedCardIds_eq,
      canAttackTargetUpf, h.config, h.turnOrder, h.activeEffects,
      GameState.lifeOf, h.heroLife, hgrant, AttackTarget.defendingHero, hchars,
      h.livingPermanent_eq, hspectra, matchesPublicCombatCard, hobj, hfaces] <;> rfl
  have hrestriction (id : ObjId) : attackSourceTargetRestrictions s1 id = attackSourceTargetRestrictions s2 id := by
    simp only [attackSourceTargetRestrictions, h.activeEffects]
  cases source <;> simp only [availableAttackRecipients, Option.map_none, Option.map_some,
    Option.getD_none, Option.getD_some, hrestriction, h.turnOrder,
    h.attackTargetArenaContents_eq, hspectra, hvalid]

/-- Mandatory attack recipients depend on the same public recipients and their public abilities. -/
private theorem HiddenEquiv.attackRecipientChoices_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) (source : Option ObjId := none) :
    attackRecipientChoices s1 player source = attackRecipientChoices s2 player source := by
  have hfaces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  have hchars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
  simp only [attackRecipientChoices, h.availableAttackRecipients_eq, hfaces, hchars, h.activeEffects]

private theorem HiddenEquiv.hasPermittedAttackRecipient_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) (source : ObjId) :
    hasPermittedAttackRecipient s1 player source = hasPermittedAttackRecipient s2 player source := by
  simp only [hasPermittedAttackRecipient, h.availableAttackRecipients_eq, attackHeroLimitFilter?,
    (h.cardDef_face source).1]
  simp only [attackSourceTargetRestrictions, h.activeEffects]

private theorem HiddenEquiv.ownedCardAnnouncementDenied_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (player : PlayerId) (card : ObjId) :
    ownedCardAnnouncementDenied s1 player card = ownedCardAnnouncementDenied s2 player card := by
  have hobjects : s1.obj? = s2.obj? := funext fun _ => by simp only [GameState.obj?, h.objects]
  have hfaces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  simp only [ownedCardAnnouncementDenied, hobjects, hfaces, h.arenaContents_eq, h.characteristics_eq]

/-- Instant restrictions can only come from the public stack or combat chain. -/
private theorem HiddenEquiv.opposingInstantsProhibited_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : opposingInstantsProhibited s1 p = opposingInstantsProhibited s2 p := by
  have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
  have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
  simp only [opposingInstantsProhibited, GameState.isSourceAttacking, hobj, hface,
    h.visibleZones .combatChain rfl, h.visibleZones .stack rfl, h.characteristics_eq, h.combat]

/-- Graveyard play permissions depend on public cards and continuous effects. -/
private theorem HiddenEquiv.graveyardPlayCandidates_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : graveyardPlayCandidates s1 p = graveyardPlayCandidates s2 p := by
  have hz := h.visibleZones (.player p .graveyard) rfl
  have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
  have hfaces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  simp only [graveyardPlayCandidates, GameState.faceUpGraveyardContents, hz, hobj, hfaces,
    h.wateryGravePlayCandidates_eq, h.activeEffects]

private theorem HiddenEquiv.arsenalPlayOrigins_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : arsenalPlayOrigins s1 p = arsenalPlayOrigins s2 p := by
  have ownArsenal := h.visibleZones (.player p .arsenal) (by simp [Zone.isSecretTo])
  have publicArsenal : s1.faceUpArsenalContents = s2.faceUpArsenalContents :=
    funext h.faceUpArsenal
  simp only [arsenalPlayOrigins, h.activeEffects, ownArsenal, publicArsenal]

/-- Play legality for the viewing player depends only on observable information. -/
theorem HiddenEquiv.canPlayCard_eq {p : PlayerId} {s1 s2 : GameState} (h : HiddenEquiv p s1 s2)
    (id : ObjId) (asInstant : Bool := false) (mode : MeldMode := .left) :
    canPlayCard s1 p id asInstant mode = canPlayCard s2 p id asInstant mode := by
  have hh : s1.zone (.player p .hand) = s2.zone (.player p .hand) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have ha : s1.zone (.player p .arsenal) = s2.zone (.player p .arsenal) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have hb : s1.zone (.player p .banished) = s2.zone (.player p .banished) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have hbanished (asInstant : Bool) :
      canPlayFromBanished s1 p id asInstant = canPlayFromBanished s2 p id asInstant := by
    have hpublic : s1.faceUpBanishedContents = s2.faceUpBanishedContents := funext h.faceUpBanished
    have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun item => (h.cardDef_face item).2)
    have hsoul : ∀ other, s1.zone (.player other .soul) = s2.zone (.player other .soul) :=
      fun other => h.visibleZones _ (by simp [Zone.isSecretTo])
    have hmatching (filter : CardFilter) :
        matchesPublicCombatCard s1 filter id = matchesPublicCombatCard s2 filter id := by
      simp only [matchesPublicCombatCard, hobj, hface, h.characteristics_eq] <;> rfl
    simp only [canPlayFromBanished, hasBanishedPlayPermission, heroAllowsBanishedPlay, canRuneGate,
      banishedPlayCandidates, banishedPlayGroups, banishedPlayWaivesResources, hmatching, h.heroTargetObject_eq,
      h.installedArenaContents_eq, h.installedStaticModifiers_eq, h.usedBanishedPlaySources,
      hb, hobj, hface, h.printedObjectFace_eq, h.playerCount, hpublic,
      isFaceUpBloodDebt, faceUpObjectHasKeyword, h.heroHasStaticModifier_eq,
      h.characteristics_eq, h.combat, h.activeEffects, h.controlledRunechants_eq, h.nonAttackActionsThisTurn,
      h.banishedSixPowerThisTurn, h.usurpersThisTurn, h.boostBanishedThisTurn, GameState.opposingSoulNonempty, h.turnOrder, GameState.lifeOf, h.turn,
      h.heroLife, hsoul, h.phase, h.active] <;> rfl
  have hs : s1.zone .stack = s2.zone .stack := h.visibleZones _ rfl
  have hp : s1.poolOf p = s2.poolOf p := by simp [GameState.poolOf, h.pools]
  have hdom (link : ChainLink) : linkHasKeyword s1 link .dominate = linkHasKeyword s2 link .dominate :=
    h.linkHasKeyword_eq_of_ne_goAgain link .dominate (by decide)
  have hdefense (link : ChainLink) (origin : ZoneKind) :
      linkForbidsDefenseReactions s1 link origin = linkForbidsDefenseReactions s2 link origin := by
    have hobj : s1.obj? = s2.obj? := funext (fun id => by simp only [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
    simp only [linkForbidsDefenseReactions, h.activeAttackPrintedAbilities_eq, h.linkActiveGrantedAbilities_eq,
      arenaForbidsDefenseReactions, hobj, hface, h.characteristics_eq, h.arenaContents_eq]
  have hlinkDefenders (link : ChainLink) (filter : CardFilter) :
      linkDefendedByMatching s1 link filter = linkDefendedByMatching s2 link filter := by
    have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
    simp only [linkDefendedByMatching, h.visibleZones .combatChain rfl,
      GameState.obj?, h.objects, hface, h.characteristics_eq] <;> rfl
  have hweapon (card : CardDef) : cardWeaponTargetChoices s1 p card = cardWeaponTargetChoices s2 p card := by
    have hobj (id : ObjId) : s1.obj? id = s2.obj? id := by simp [GameState.obj?, h.objects]
    have hface (id : ObjId) : s1.objectFace? id = s2.objectFace? id := (h.cardDef_face id).2
    have href (who : PlayerRef) : evalPlayerRef s1 p who = evalPlayerRef s2 p who := by
      cases who <;> simp only [evalPlayerRef, h.playerCount, h.active]
    unfold cardWeaponTargetChoices
    simp only [href, hs, h.arenaContents_eq, hobj, hface, h.characteristics_eq, h.controlsDagger_eq,
      h.sharpenedThisTurn, GameState.attacksWithWeaponThisTurn, h.weaponSourcesAttackedThisTurn,
      h.weaponAttacksThisTurn, h.availableAttackRecipients_eq] <;> rfl
  have hdiscard (card : CardDef) :
      hasSingleDiscardPlayCost s1 p id card = hasSingleDiscardPlayCost s2 p id card := by
    have hface : s1.objectFace? = s2.objectFace? := funext fun candidate => (h.cardDef_face candidate).2
    simp only [hasSingleDiscardPlayCost, hh, hface]
  have harsenal (card : CardDef) :
      hasArsenalBottomPlayCost s1 p id card = hasArsenalBottomPlayCost s2 p id card := by
    simp only [hasArsenalBottomPlayCost, ha]
  have hpermanent (card : CardDef) :
      hasPermanentPlayCost s1 p card = hasPermanentPlayCost s2 p card := by
    have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
    unfold hasPermanentPlayCost permanentDestructionChoices
    simp only [h.arenaContents_eq, hobj, hface, h.characteristics_eq, h.combat]
  have hmixed (card : CardDef) : hasMixedPlayCost s1 p id card = hasMixedPlayCost s2 p id card := by
    have hface : s1.objectFace? = s2.objectFace? := funext fun item => (h.cardDef_face item).2
    simp only [hasMixedPlayCost, permanentDestructionChoices, hasMatchingCardInHand,
      h.arenaContents_eq, hh, hface, GameState.obj?, h.objects, h.characteristics_eq, h.combat]
  have hpower : s1.prohibitsAttackActionPower p = s2.prohibitsAttackActionPower p := by
    funext base
    simp only [GameState.prohibitsAttackActionPower, h.phase, h.active, h.activeEffects]
  have hdebt : bloodDebtCount s1 p = bloodDebtCount s2 p := by
    have hmatches : isFaceUpBloodDebt s1 = isFaceUpBloodDebt s2 := by
      funext card
      simp only [isFaceUpBloodDebt, faceUpObjectHasKeyword, GameState.obj?, h.objects, h.characteristics_eq]
    simp only [bloodDebtCount, hb, hmatches]
  have hcost : s1.prohibitsPitchOrPlayCost p = s2.prohibitsPitchOrPlayCost p := by
    funext cost
    simp only [GameState.prohibitsPitchOrPlayCost, h.activeEffects]
  have hkindLimit : s1.actionCardKindLimitReached p = s2.actionCardKindLimitReached p := by
    funext attacks
    simp only [GameState.actionCardKindLimitReached, h.attackActionCardsPlayedThisTurn,
      h.nonAttackActionsThisTurn, h.phase, h.active, h.activeEffects]
  have hnonAttackLimit : nonAttackActionLimitReached s1 p = nonAttackActionLimitReached s2 p := by
    have hface : s1.objectFace? = s2.objectFace? := funext fun source => (h.cardDef_face source).2
    simp only [nonAttackActionLimitReached, h.nonAttackActionsThisTurn, h.arenaContents_eq,
      GameState.obj?, h.objects, h.characteristics_eq, hface]
  have harsenalTiming : heroAllowsArsenalInstant s1 p = heroAllowsArsenalInstant s2 p := by
    funext card
    have hfaces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
    simp only [heroAllowsArsenalInstant, h.active, h.visibleZones (.player p .hero) rfl,
      GameState.obj?, h.objects, h.characteristics_eq, hfaces]
  have hname (fromHand : Bool) := h.nameRestricted_eq id (some mode) true fromHand false (some p)
  have hpermanentCount (filter : CardFilter) :
      s1.visibleControlledPermanentCount p filter = s2.visibleControlledPermanentCount p filter := by
    have hzone (owner : PlayerId) :
        s1.zone (.player owner .permanent) = s2.zone (.player owner .permanent) := h.visibleZones _ rfl
    have hfaces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
    simp only [GameState.visibleControlledPermanentCount, h.playerCount, hzone, GameState.obj?, h.objects, hfaces]
  unfold canPlayCard
  simp only [hbanished, h.arsenalPlayOrigins_eq, h.graveyardPlayCandidates_eq, h.deckTopInstantPlay_eq,
    h.visibleZones (.player p .graveyard) rfl,
    h.isFrozen_eq id, h.arsenalCardFreezeSources_eq, h.opposingAnnouncementsProhibited_eq,
    h.ownedCardAnnouncementDenied_eq, h.opposingInstantsProhibited_eq, hname]
  rw [hh, h.baseCardDef_eq id, h.withOwnedHeroClasses_eq, h.withOwnedAbilitySuppression_eq,
    hs, hp, h.phase, h.active, h.combat,
    h.boostsThisTurn, h.banishedSixPowerThisTurn, h.discardedSixPowerThisTurn, h.weaponAttackersThisTurn,
    h.weaponAttacksThisTurn, h.illusionistAttackDestroyedByPhantasmThisTurn, h.tookActionThisTurn,
    h.controlledChainLinkCount_eq, h.controlsNamedArenaObject_eq, h.canTakeAction_eq, h.activeEffects]
  simp only [cardPlayRevealCostBlocked, h.drawRevealSearchProhibited_eq,
    hasPlayedOtherNonAttackAction, h.nonAttackActionSupertypesThisTurn, hpower, h.prohibitsAttacksAtPower_eq p,
    h.prohibitsActionCategory_eq p, hkindLimit,
    hpermanentCount, harsenalTiming, h.arenaAllowsInstantPlay_eq, h.combatResponseRestricted,
    h.crowdResponsesThisTurn,
    GameState.hasDealtArcaneDamage, h.arcaneDamageThisTurn, GameState.hasFusedThisTurn, h.fusedTalentsThisTurn,
    h.cardsEnteredSoulThisTurn, h.colorsEnteredSoulThisTurn, h.lifeLostThisTurn, h.controlledRunechants_eq,
    GameState.tookDamage, h.heroDamageThisTurn, h.combatDamageDealersThisTurn,
    canLinkTakeDefenseReaction, h.activeAttackForbidsHandDefense_eq, h.linkCanAddNonBlockDefense_eq,
    h.linkAllowsDefender_eq, hdom, hdefense, attackReactionCanTarget, h.hasRequiredAttackTarget_eq,
    hweapon, h.cardPlayCanTargetObjects_eq, hdiscard,
    hasHandDeckPlayCost, hh, hpermanent, harsenal, hmixed,
    h.canReserveRandomBanishCost_eq, h.hasRequiredHandBanishPlayCost_eq, hcost,
    hlinkDefenders, h.canPlayColor_eq, h.withOwnedBasePropertyLoss_eq,
    hnonAttackLimit, isPlayerMarked, h.markedPlayers, hasSelectedBanishPlayCost, h.faceUpGraveyardContents_eq, h.visibleZones (.player p .soul) rfl,
    h.characteristics_eq,
    h.arenaContents_eq,
    GameState.lifeOf, h.heroLife, h.turnOrder, h.lifeLessThan_eq,
    GameState.pitchedMatchingThisTurn, h.pitchedCardFacesThisTurn, hdebt, h.bloodDebtCardsPlayedThisTurn,
    GameState.obj?, h.objects] <;> rfl

/-- The current weapon attack candidates depend on the visible weapon zone and combat chain. -/
theorem HiddenEquiv.weaponAttackCandidateIds_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : weaponAttackCandidateIds s1 p = weaponAttackCandidateIds s2 p := by
  unfold weaponAttackCandidateIds
  rw [h.combat, h.visibleZones (.player p .weapon) rfl, h.visibleZones .combatChain rfl,
    h.active, h.arenaContents_eq, h.auraWeaponGrant_eq, funext h.characteristics_eq]

private theorem HiddenEquiv.controlsAttackWithSupertype_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : s1.controlsAttackWithSupertype = s2.controlsAttackWithSupertype := by
  funext player supertype
  have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
  have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
  simp only [GameState.controlsAttackWithSupertype, GameState.linkHasSupertype, GameState.liveChainLinkChars,
    GameState.attackScopedSupertypes, GameState.chainAttackSupertypes, h.combat, hobj, hface,
    h.activeEffects, h.visibleZones .combatChain rfl, funext h.characteristics_eq]

/-- Helper: `HiddenEquiv p s1 s2` preserves `canAttackWithWeapon s p wid`. -/
theorem HiddenEquiv.canAttackWithWeapon_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (wid : ObjId) :
    canAttackWithWeapon s1 p wid = canAttackWithWeapon s2 p wid := by
  have hs : s1.zone .stack = s2.zone .stack := h.visibleZones _ rfl
  have hp : s1.poolOf p = s2.poolOf p := by simp [GameState.poolOf, h.pools]
  have hwid : s1.obj? wid = s2.obj? wid := by simp [GameState.obj?, h.objects]
  have hdef : weaponAttackCardDef? s1 wid = weaponAttackCardDef? s2 wid := by
    simp only [weaponAttackCardDef?, h.ruleCardDef_eq, h.auraWeaponGrant_eq]
  have hlimit : weaponAttackLimit s1 s1.activeEffects p wid = weaponAttackLimit s2 s2.activeEffects p wid := by
    simp only [weaponAttackLimit, h.activeEffects, h.characteristics_eq]
  have hdisabled : s1.equipmentActivationsDisabled = s2.equipmentActivationsDisabled := by
    funext id chars
    simp only [GameState.equipmentActivationsDisabled, GameState.hasObjectRestriction, h.activeEffects]
  unfold canAttackWithWeapon
  rw [h.combat, h.phase, h.active, hs, hp, h.weaponAttackCandidateIds_eq, hlimit,
      hdef, h.activatedThisTurn, h.activeEffects, hwid, h.canTakeAction_eq,
      h.playedFromBanishmentThisTurn, h.prohibitsAttacksAtPower_eq p, h.prohibitsActionCategory_eq p]
  rw [h.characteristics_eq, hdisabled, h.isFrozen_eq wid]
  simp only [GameState.rolledDieResult, GameState.lifeOf, h.heroLife, h.dieResultsThisTurn,
    h.countMatchingEquippedCards_eq, h.crankedThisTurn, h.controlsAttackWithSupertype_eq,
    h.visibleZones (.player p .hand) (by simp [Zone.isSecretTo])] <;> rfl

private theorem HiddenEquiv.canDeclareWeaponAttack_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (wid : ObjId) :
    canDeclareWeaponAttack s1 p wid = canDeclareWeaponAttack s2 p wid := by
  simp only [canDeclareWeaponAttack, h.ownedCardAnnouncementDenied_eq, h.canAttackWithWeapon_eq,
    h.hasPermittedAttackRecipient_eq]

/-- Helper: `HiddenEquiv p s1 s2` preserves `canPitchCard s p id`. -/
theorem HiddenEquiv.canPitchCard_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (id : ObjId) :
    canPitchCard s1 p id = canPitchCard s2 p id := by
  have hh : s1.zone (.player p .hand) = s2.zone (.player p .hand) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have ho : s1.obj? id = s2.obj? id := by simp [GameState.obj?, h.objects]
  have haf : ∀ o, s1.activeFace? o = s2.activeFace? o := by
    intro o; unfold GameState.activeFace?; rw [h.cards]
  have hcost : s1.prohibitsPitchOrPlayCost p = s2.prohibitsPitchOrPlayCost p := by
    funext cost
    simp only [GameState.prohibitsPitchOrPlayCost, h.activeEffects]
  unfold canPitchCard
  rw [hh, ho, h.nameRestricted_eq id (fromHand := (ZoneKind.hand == .hand)) (forPitch := true),
    hcost, h.characteristics_eq id, h.activeEffects]
  cases s2.obj? id with
  | none => rfl
  | some o => simp [haf]

private theorem HiddenEquiv.controlledPermanentCount_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (card : CardId) :
    controlledPermanentCount s1 p card = controlledPermanentCount s2 p card := by
  have hzone (owner : PlayerId) :
      s1.zone (.player owner .permanent) = s2.zone (.player owner .permanent) :=
    h.visibleZones _ rfl
  have hobj (id : ObjId) : s1.obj? id = s2.obj? id := by simp [GameState.obj?, h.objects]
  simp only [controlledPermanentCount, h.playerCount, hzone, hobj, h.characteristics_eq]

set_option maxHeartbeats 4800000 in
private theorem HiddenEquiv.availableActivations_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : availableActivations s1 p = availableActivations s2 p := by
  have hz := h.arenaZones_eq
  have hvisible (z : Zone) (hm : z ∈ activationArenaZones s2) : s1.zone z = s2.zone z :=
    h.visibleZones z (activationArenaZone_visible hm)
  have hh : s1.zone (.player p .hand) = s2.zone (.player p .hand) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have hfind (id : ObjId) :
      (activationArenaZones s2).find? (fun z => (s1.zone z).contains id) =
        (activationArenaZones s2).find? (fun z => (s2.zone z).contains id) := by
    generalize heq : activationArenaZones s2 = zones at *
    clear heq hz
    induction zones with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.find?_cons, hvisible z (by simp), ih (fun a ha => hvisible a (by simp [ha]))]
  have hsources : (activationArenaZones s2).flatMap s1.zone = (activationArenaZones s2).flatMap s2.zone := by
    simpa only [hz] using h.arenaContents_eq
  have htargets : (activationTargetZones s1).flatMap s1.zone = (activationTargetZones s2).flatMap s2.zone := by
    simp only [activationTargetZones, List.flatMap_cons, hz, hsources, h.visibleZones .stack rfl]
  have hheroZones (hero : PlayerId) :
      s1.zone (.player hero .hero) = s2.zone (.player hero .hero) := h.visibleZones _ rfl
  have hheroTargets : activationHeroTargetIds s1 = activationHeroTargetIds s2 := by
    simp only [activationHeroTargetIds, h.turnOrder, hheroZones]
  have hheroTarget (id : ObjId) : activationHeroTarget? s1 id = activationHeroTarget? s2 id := by
    simp only [activationHeroTarget?, h.turnOrder, hheroZones]
  have hbanished : s1.zone (.player p .banished) = s2.zone (.player p .banished) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have hbanishedTarget (owner : PlayerId) (filter : CardFilter) (id : ObjId) :
      matchesBanishedAction s1 owner filter id = matchesBanishedAction s2 owner filter id := by
    have visibleMembership (s : GameState) (visible : (s.obj? id).any (!·.faceDown) = true) :
        (s.faceUpBanishedContents owner).contains id = (s.zone (.player owner .banished)).contains id :=
      Bool.eq_iff_iff.mpr (by
        simp only [List.contains_iff_mem, GameState.faceUpBanishedContents, List.mem_filter, visible, and_true])
    simp only [matchesBanishedAction, GameState.obj?, h.objects,
      (h.cardDef_face id).2, h.characteristics_eq id]
    cases object : s2.objects[id.n]? with
    | none => simp
    | some card =>
      by_cases concealed : card.faceDown = true
      · simp [concealed]
      · have exposed1 : (s1.obj? id).any (!·.faceDown) = true := by
          simp [GameState.obj?, h.objects, object, concealed]
        have exposed2 : (s2.obj? id).any (!·.faceDown) = true := by
          simp [GameState.obj?, object, concealed]
        rw [← visibleMembership s1 exposed1, h.faceUpBanished owner, visibleMembership s2 exposed2]
  have hbanishmentView : s1.faceUpBanishedContents = s2.faceUpBanishedContents := funext h.faceUpBanished
  have hbanishGrant (source : ObjId) : activationBanishTargetGrant s1 p source = activationBanishTargetGrant s2 p source := by
    funext effect
    simp only [activationBanishTargetGrant, GameState.obj?, h.objects]
  have hbanishedCandidates (source : ObjId) :
      activationBanishedCandidates s1 p source = activationBanishedCandidates s2 p source := by
    simp only [activationBanishedCandidates, h.activeEffects, h.playerCount, hbanishGrant, hbanishmentView, hbanished]
  have hexpanded (source : ObjId) (target : Option ObjId) (spec : TargetSpec) :
      expandedActivationTarget s1 p source target spec = expandedActivationTarget s2 p source target spec := by
    simp only [expandedActivationTarget, h.activeEffects, h.playerCount, hbanishGrant, hbanishmentView]
  have hdestruction (player : PlayerId) (filter : CardFilter) :
      permanentDestructionChoices s1 player filter = permanentDestructionChoices s2 player filter := by
    have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
    simp only [permanentDestructionChoices, h.arenaContents_eq, hobj, hface, h.characteristics_eq, h.combat]
  have hbanishPermanents (source : ObjId) (filter : CardFilter) (counter : CounterKind) :
      activationBanishPermanentChoices s1 p source filter counter =
        activationBanishPermanentChoices s2 p source filter counter := by
    simp only [activationBanishPermanentChoices, hdestruction, h.visibleZones .combatChain rfl,
      GameState.obj?, h.objects]
  have htaps (tapped : Bool) :
      canPayActivationTapCost s1 p tapped = canPayActivationTapCost s2 p tapped := by
    funext object
    simp only [canPayActivationTapCost, canPayTapCost, h.arenaContents_eq, GameState.obj?, h.objects,
      GameState.untapForbidden, h.activeEffects, h.characteristics_eq]
  have htappedChoices (filter : CardFilter) (tapped : Bool) :
      activationPermanentTapChoices s1 p filter tapped = activationPermanentTapChoices s2 p filter tapped := by
    simp only [activationPermanentTapChoices, hdestruction, htaps]
  have hmixed (filter : CardFilter) : mixedActivationMaterials s1 p filter = mixedActivationMaterials s2 p filter := by
    have hface : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
    simp only [mixedActivationMaterials, hh, hface, hdestruction]
  have hchain := h.visibleZones .combatChain rfl
  have hstack := h.visibleZones .stack rfl
  have hobjects : s1.obj? = s2.obj? := funext fun id => by simp [GameState.obj?, h.objects]
  have hfaces : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  have htargetDefender (source target : ObjId) (filter : CardFilter) :
      matchingDefenderOnAttack s1 source target filter =
        matchingDefenderOnAttack s2 source target filter := by
    simp only [matchingDefenderOnAttack, hchain, h.combat, hobjects, hfaces, h.characteristics_eq]
  have hisAttack (id : ObjId) : isAttackLayer s1 id = isAttackLayer s2 id := by
    simp only [isAttackLayer, isPalaceAttackEvent, h.config, hobjects, (h.cardDef_face id).1]
  have hattackOwner : declaredAttackController? s1 = declaredAttackController? s2 := by
    funext id
    simp only [declaredAttackController?, h.combat, hstack, hisAttack, hobjects]
  have hcures : cureCandidates s1 p .opposing = cureCandidates s2 p .opposing := by
    have hvisible (q : PlayerId) := h.visibleZones (.player q .permanent) rfl
    simp only [cureCandidates, h.turnOrder, hvisible, hobjects, h.characteristics_eq]
  have hcardTarget (filter : CardFilter) : matchingActiveAttackingCard? s1 filter =
      matchingActiveAttackingCard? s2 filter := by
    simp only [matchingActiveAttackingCard?, h.combat, hchain, hobjects, hfaces, h.characteristics_eq]
  have hcardTargetingHero (filter : CardFilter) :
      attackCardsTargetingHero s1 p filter = attackCardsTargetingHero s2 p filter := by
    simp only [attackCardsTargetingHero, h.combat, hchain, hobjects, hfaces, h.characteristics_eq]
  have hcounterChoices (filter : CardFilter) (kind : CounterKind) (amount : Nat) (attacking : Bool) :
      activationCounterChoices s1 p filter kind amount attacking =
        activationCounterChoices s2 p filter kind amount attacking := by
    simp only [activationCounterChoices, hcardTarget, hdestruction, h.characteristics_eq, hobjects]
  have hgrave : s1.zone (.player p .graveyard) = s2.zone (.player p .graveyard) :=
    h.visibleZones _ rfl
  have hgraveTarget (spec : TargetSpec) (id : ObjId) :
      matchesActivationGraveyardTarget s1 p spec id = matchesActivationGraveyardTarget s2 p spec id := by
    simp only [matchesActivationGraveyardTarget, hgrave, hobjects, hfaces]
  have hpublicMatch (filter : CardFilter) (id : ObjId) :
      matchesPublicCombatCard s1 filter id (includeTokens := true) =
        matchesPublicCombatCard s2 filter id (includeTokens := true) := by
    simp only [matchesPublicCombatCard, hobjects, hfaces, h.characteristics_eq] <;> rfl
  have hattackDefenders (filter : CardFilter) :
      combatDefenderChoices s1 filter = combatDefenderChoices s2 filter := by
    simp only [combatDefenderChoices, h.combat, hchain, h.matchesAttackOnChainOrQueue_eq]
  have hcontrolledAttackDefender (minimum : Int) (id : ObjId) :
      matchesControlledAttackDefender s1 p minimum id =
        matchesControlledAttackDefender s2 p minimum id := by
    have hchars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
    simp only [matchesControlledAttackDefender, liveAttackController, linkAttackExists, linkBasePower,
      h.combat, hchain, hchars, h.attackProxySourceCharacteristics_eq] <;> rfl
  have hheroName : heroNamed s1 = heroNamed s2 := by
    funext hero name
    simp only [heroNamed, hheroZones, h.characteristics_eq]
  have hmatching (spec : TargetSpec) (id : ObjId) :
      matchesActivationTarget s1 p spec id = matchesActivationTarget s2 p spec id := by
    have ho : s1.obj? id = s2.obj? id := by simp [GameState.obj?, h.objects]
    have href (who : PlayerRef) : evalPlayerRef s1 p who = evalPlayerRef s2 p who := by
      cases who <;> simp only [evalPlayerRef, h.playerCount, h.active]
    have hrepeated : heroRepeatedCardName s1 = heroRepeatedCardName s2 := by
      funext hero
      simp only [heroRepeatedCardName, h.cardNamesPlayedThisTurn]
    have hfrozenAlly : isFrozenAlly s1 id = isFrozenAlly s2 id := by
      simp only [isFrozenAlly, h.isFrozen_eq, h.livingPermanent_eq, h.characteristics_eq]
    have hattackMatches : matchesAttackOnChainOrQueue s1 id = matchesAttackOnChainOrQueue s2 id :=
      funext (h.matchesAttackOnChainOrQueue_eq id)
    have hdamageSources : publicDamageSources s1 = publicDamageSources s2 := by
      simp only [publicDamageSources, h.arenaContents_eq, hstack, hchain, hobjects]
    simp only [matchesActivationTarget, GameState.isEquippedFaceDownEquipment,
      h.equippedCardIds_eq, hheroName, hrepeated, hfrozenAlly, hattackMatches,
      unresolvedActiveLink?, hchain, h.combat, h.matchingActiveAttack_eq, hcardTarget, hcardTargetingHero,
      htargets, h.arenaContents_eq, href, ho, (h.cardDef_face id).2, h.characteristics_eq id,
      h.controlsDagger_eq, hdestruction, h.destructionCandidates_eq, h.livingTargetChoices_eq,
      hheroTarget, hbanishedTarget, hgraveTarget, htargetDefender,
      h.attacksAboveBasePower, hattackDefenders, hcontrolledAttackDefender, hpublicMatch, hdamageSources]
  have hcanFlick (id : ObjId) : canFlickDagger s1 p id = canFlickDagger s2 p id := by
    simp only [canFlickDagger, h.controlsDagger_eq]
  have hflick (specs : TargetSpec × TargetSpec) (first second : Option ObjId) :
      activationFlickResolution? s1 p specs first second =
        activationFlickResolution? s2 p specs first second := by
    simp only [activationFlickResolution?, hcanFlick, hmatching, hheroTarget]
  have hresolution (effect : EffectDef) (target : Option ObjId) :
      activationResolution? s1 p effect target = activationResolution? s2 p effect target := by
    unfold activationResolution?
    split
    · rfl
    · simp only [hmatching, hheroTarget]
    · rfl
  have hcanPitch (cost : AssetCost) (reserved : Option ObjId) :
      canPitchForCost s1 p cost reserved = canPitchForCost s2 p cost reserved := by
    unfold canPitchForCost pitchableCards
    rw [h.visibleZones _ (by simp [Zone.isSecretTo]), funext h.canPitchCard_eq]
    simp [GameState.poolOf, h.pools] <;> rfl
  have hcondition : activationConditionMet s1 p = activationConditionMet s2 p := by
    funext source condition
    cases condition with
    | none => simp only [activationConditionMet]
    | some condition =>
      have hhand : s1.zone (.player p .hand) = s2.zone (.player p .hand) :=
        h.visibleZones _ (by simp [Zone.isSecretTo])
      induction condition with
      | and_ left right ihLeft ihRight =>
        simp only [activationConditionMet, ihLeft, ihRight]
      | heroNamed moniker =>
        simp only [activationConditionMet, heroNamed, h.visibleZones (.player p .hero) rfl,
          h.characteristics_eq]
      | controlledPermanentCountGe filter minimum =>
        have hzone (owner : PlayerId) :
            s1.zone (.player owner .permanent) = s2.zone (.player owner .permanent) :=
          h.visibleZones _ rfl
        have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
        have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
        simp only [activationConditionMet, GameState.visibleControlledPermanentCount,
          h.playerCount, hzone, hobj, hface] <;> rfl
      | controlledCardsGe _ _ =>
        simp only [activationConditionMet, evalCondition, evalNumExpr, evalPlayerRef, List.flatMap_cons,
          hstack, h.arenaContents_eq, hobjects, hfaces, h.characteristics_eq, Bool.false_and]
      | activeDefenderInfected =>
        have infected (player : PlayerId) : s1.isInfected player = s2.isInfected player := by
          have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
          have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
          simp only [GameState.isInfected, h.visibleZones (.player player .permanent) rfl, hobj, hface]
        simp only [activationConditionMet, h.combat, infected]
      | tookDamageThisTurn =>
        simp only [activationConditionMet, GameState.tookDamage, h.heroDamageThisTurn]
      | involvedInPhysicalDamageThisTurn =>
        simp only [activationConditionMet, h.physicalDamageParticipantsThisTurn]
      | attackedWithNameThisTurn _ =>
        simp only [activationConditionMet, evalCondition, h.attacksThisTurn, h.attackNamesThisTurn]
      | attackedOrDefendedWithAttackActionThisTurn =>
        simp only [activationConditionMet, evalCondition, h.attackCardAttackersThisTurn,
          h.attackCardDefendersThisTurn]
      | sourceAttacking =>
        simp only [activationConditionMet, GameState.isSourceAttacking, h.visibleZones .combatChain rfl, h.combat]
      | controllerThreatenedWithLethalDamage =>
        simp only [activationConditionMet, h.lethalDamagePreview]
      | weaponAttackAboveDoubleBase =>
        have hchars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
        simp only [activationConditionMet, controlsWeaponAttackAboveDoubleBase, h.combat,
          h.visibleZones .combatChain rfl, hchars, h.attackPower]
      | sourceDefending =>
        simp only [activationConditionMet, GameState.isSourceDefending, h.visibleZones .combatChain rfl, h.combat]
      | sourceInBanished => simp only [activationConditionMet, hbanished]
      | sourceInGraveyard => simp only [activationConditionMet, hgrave]
      | sourceInFaceUpArsenal => simp only [activationConditionMet, h.faceUpArsenal]
      | sourceInFaceDownArsenal =>
        simp only [activationConditionMet, evalCondition, h.visibleZones (.player p .arsenal) (by simp [Zone.isSecretTo]),
          GameState.obj?, h.objects]
      | sourceEquippedFaceDown =>
        simp only [activationConditionMet, h.equippedCardIds_eq, GameState.obj?, h.objects]
      | playedColorThisTurn color => simp only [activationConditionMet, evalCondition, h.cardColorsPlayedThisTurn]
      | noCardPlayOrActivationThisTurn =>
        simp only [activationConditionMet, evalCondition, h.cardPlaysThisTurn, h.paidAbilityActivationsThisTurn]
      | playedCardTypeThisTurn kind => simp only [activationConditionMet, evalCondition, h.cardPlaysThisTurn]
      | chainHitsAtLeast _ => simp only [activationConditionMet, evalCondition, h.combat]
      | announcedInCurrentReactionStep => simp only [activationConditionMet, evalCondition, h.combat]
      | playedSupertypeThisTurn supertype => simp only [activationConditionMet, h.supertypesPlayedThisTurn]
      | publicBanishedSupertypeCountGe supertype minimum =>
        simp only [activationConditionMet, h.publicBanishedSupertypeCount_eq]
      | opposingTurn => simp only [activationConditionMet, evalCondition, h.active]
      | controllerActionPhase => simp only [activationConditionMet, evalCondition, h.active, h.phase]
      | opponentDrewCards _ =>
        simp only [activationConditionMet, evalCondition, GameState.lifeOf, h.turnOrder,
          h.drewCardThisTurn, h.heroLife] <;> rfl
      | lessLifeThanEachOpponent =>
        simp only [activationConditionMet, evalCondition, GameState.lessLifeThanEachOpponent,
          h.playerCount, GameState.lifeOf, h.heroLife, h.lifeLessThan_eq] <;> rfl
      | compareLifeToOtherHeroes ordering =>
        cases ordering <;> simp only [activationConditionMet, evalCondition, GameState.matchesLifeOrdering,
          GameState.lifeLessThan, GameState.lifeOf, GameState.equalLifeCountsAsHigher, h.playerCount,
          h.heroLife, h.arenaContents_eq, hobjects, h.copiableObjectFace_eq, h.activeEffects] <;> rfl
      | crowdResponseThisTurn _ =>
        simp only [activationConditionMet, evalCondition, h.crowdResponsesThisTurn] <;> rfl
      | allyEnteredGraveyardThisTurn =>
        simp only [activationConditionMet, h.alliesEnteredGraveyardThisTurn] <;> rfl
      | zoneEmpty player zone =>
        cases player <;> cases zone <;> simp [activationConditionMet, hhand]
      | handCountEq count | handCountAtLeast count => simp only [activationConditionMet, hhand]
      | fusedThisTurn talent => simp only [activationConditionMet, GameState.hasFusedThisTurn, h.fusedTalentsThisTurn]
      | equippedCountGe filter minimum =>
        simp only [activationConditionMet, h.countMatchingEquippedCards_eq]
      | crankedThisTurn => simp only [activationConditionMet, h.crankedThisTurn]
      | anyAttackFragmentedThisTurn => simp only [activationConditionMet, h.attacksFragmentedThisTurn]
      | holoAuraEnteredThisTurn => simp only [activationConditionMet, h.holoAuraEnteredThisTurn]
      | controlsAttackWithSupertype => simp only [activationConditionMet, h.controlsAttackWithSupertype_eq]
      | zoneCountGe player zone filter count =>
        cases player <;> cases zone <;> simp only [activationConditionMet, countMatchingInZone,
          zoneOfRef, h.visibleZones (.player p .pitch) rfl, hfaces] <;> rfl
      | _ =>
        first
        | rfl
        | simp only [activationConditionMet, GameState.rolledDieResult, h.dieResultsThisTurn,
            hasWeaponHitThisTurn, h.weaponAttackersThisTurn,
            h.weaponHitsThisTurn, h.characteristics_eq, h.boostsThisTurn,
            h.attackActionCardsPlayedThisTurn, h.nonAttackActionsThisTurn, h.cardNamesPlayedThisTurn,
            h.drewCardThisTurn,
            h.instantsEnteredGraveyardThisTurn, h.cardEnteredGraveyardThisTurn,
            GameState.hasSharpenedSword, h.sharpenedThisTurn, GameState.defenseReactionPlayedOnLink, h.combat]
  have ha : s1.zone (.player p .arsenal) = s2.zone (.player p .arsenal) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have hheld : activationHeldCardChoices s1 p = activationHeldCardChoices s2 p := by
    simp only [activationHeldCardChoices, hh, ha, hobjects]
  have hturn : canTurnArsenalCardFaceUp s1 p = canTurnArsenalCardFaceUp s2 p := by
    funext id
    simp only [canTurnArsenalCardFaceUp, ha, GameState.obj?, h.objects, (h.cardDef_face id).1]
  have hbottomArsenal : canBottomArsenalActivation s1 p = canBottomArsenalActivation s2 p := by
    funext id faceDownOnly
    simp only [canBottomArsenalActivation, hturn, ha, (h.cardDef_face id).1]
  have hsurcharge : activationPermanentSurcharge s1 p = activationPermanentSurcharge s2 p := by
    funext extra
    unfold activationPermanentSurcharge
    rw [show controlledPermanentCount s1 p = controlledPermanentCount s2 p from
      funext h.controlledPermanentCount_eq, h.controlledRunechants_eq p]
  have habilities (id : ObjId) : printedAndGrantedActivations s1 id = printedAndGrantedActivations s2 id := by
    have hobj : s1.obj? = s2.obj? := funext (fun id => by simp [GameState.obj?, h.objects])
    have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
    simp only [printedAndGrantedActivations, h.arenaContents_eq, hobj, hface,
      h.printedObjectFace_eq, h.characteristics_eq, h.activeEffects]
  have hoptions (id : ObjId) : activationOptions s1 id = activationOptions s2 id := by
    simp only [activationOptions, habilities, h.characteristics_eq, h.activeEffects]
  have hsubcards (source : ObjId) :
      activationSubcardChoices s1 source = activationSubcardChoices s2 source := by
    have hz (owner : PlayerId) :
        s1.zone (.player owner .subcards) = s2.zone (.player owner .subcards) :=
      h.visibleZones _ rfl
    simp only [activationSubcardChoices, physicalSubcards, h.playerCount, hz, hobjects]
  have hinventory : s1.zone (.player p .inventory) = s2.zone (.player p .inventory) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have hdebt : bloodDebtCount s1 p = bloodDebtCount s2 p := by
    have needsBloodDebt : isFaceUpBloodDebt s1 = isFaceUpBloodDebt s2 := by
      funext card
      simp only [isFaceUpBloodDebt, faceUpObjectHasKeyword, GameState.obj?, h.objects, h.characteristics_eq]
    simp only [bloodDebtCount, hbanished, needsBloodDebt]
  have hbanishedNameGroups : activationBanishedActionGroups s1 p = activationBanishedActionGroups s2 p := by
    have equivChars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
    simp only [activationBanishedActionGroups, h.faceUpBanished, equivChars]
  have hplan (id : ObjId) (index : Nat) (target secondTarget : Option ObjId) :
      activationPlan? s1 p id index target secondTarget =
        activationPlan? s2 p id index target secondTarget := by
    have ho : s1.obj? id = s2.obj? id := by simp [GameState.obj?, h.objects]
    have hp : s1.poolOf p = s2.poolOf p := by simp [GameState.poolOf, h.pools]
    unfold activationPlan?
    rw [h.opposingAnnouncementsProhibited_eq, h.ownedCardAnnouncementDenied_eq, hz]
    simp only [List.find?_cons, hh, hbanished, hgrave, ha, hinventory, hfind]
    rw [ho, h.isFrozen_eq id, h.characteristics_eq, hoptions id, (h.cardDef_face id).2,
      h.baseCardDef_eq id, hp, h.playerCount,
      h.phase, h.active, h.combat, h.visibleZones .stack rfl, h.activatedThisTurn,
      h.extraBowActivationsUsed, h.canTakeAction_eq]
    have hcost : nextActionSurcharge s1 p = nextActionSurcharge s2 p := by
      simp only [nextActionSurcharge, h.activeEffects]
    have hprepared (base : Int) :
        preparedAttackActivationResources s1 p id (attackActivationFace? s1 id) base =
          preparedAttackActivationResources s2 p id (attackActivationFace? s2 id) base := by
      simp only [preparedAttackActivationResources, attackActivationFace?, h.activeEffects, hfaces,
        h.characteristics_eq] <;> rfl
    have hpayment : paymentResourceSurcharge s1 p = paymentResourceSurcharge s2 p := by
      have hobj : s1.obj? = s2.obj? :=
        funext (fun _ => by simp [GameState.obj?, h.objects])
      have hface : s1.objectFace? = s2.objectFace? :=
        funext (fun item => (h.cardDef_face item).2)
      simp only [paymentResourceSurcharge, installedPaymentSurcharge, h.installedArenaContents_eq,
        hobj, hface, h.characteristics_eq, h.activeEffects, h.arenaContents_eq]
    have hhero : s1.zone (.player p .hero) = s2.zone (.player p .hero) := h.visibleZones _ rfl
    have htokens (token : CardId) :
        tokenCreationCount s1 p token 1 (some p) = tokenCreationCount s2 p token 1 (some p) := by
      simp only [tokenCreationCount, tokenCreationProposal, tokenCreationProposalEntries,
        GameState.hasArenaStaticModifier, h.arenaContents_eq, h.installedStaticModifierEntries_eq, h.installedArenaContents_eq,
        h.activeEffects, h.cards, hheroZones, hobjects, hfaces,
        h.characteristics_eq, h.publicBanishedSupertypeCount_eq] <;> rfl
    have hcrank (token : CardId) : tokenCanCrank s1 p token = tokenCanCrank s2 p token := by
      have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
      have hface : s1.objectFace? = s2.objectFace? := funext (fun item => (h.cardDef_face item).2)
      simp only [tokenCanCrank, arenaEntryKeywordGranted, h.cards, h.installedArenaContents_eq,
        hobj, hface, h.characteristics_eq]
    have hdiscount : firstHeroActivationDiscount s1 p id = firstHeroActivationDiscount s2 p id := by
      simp only [firstHeroActivationDiscount, h.active, h.heroAbilityActivatedThisTurn, h.soulEntryNamesThisTurn,
        h.characteristics_eq, h.arenaContents_eq, hobjects, hfaces]
    have hcolorGroups : activationGraveyardColorGroups s1 p = activationGraveyardColorGroups s2 p := by
      funext colors
      simp only [activationGraveyardColorGroups, h.faceUpGraveyardContents_eq, h.characteristics_eq]
    have hmatched : matchesActivationHandFilter s1 = matchesActivationHandFilter s2 := by
      funext filter selected
      simp only [matchesActivationHandFilter, hfaces]
    have hreserved (cost : AssetCost) (filter : CardFilter) :
        canPitchForActivationHandCost s1 p cost filter = canPitchForActivationHandCost s2 p cost filter := by
      simp only [canPitchForActivationHandCost, hh, hmatched, hcanPitch]
    simp only [hmixed, hresolution, hflick, hexpanded, hcanPitch, hcondition, hcost, hpayment, hdiscount, hturn, hbottomArsenal, hsurcharge,
      h.controlledChainLinkCount_eq, controlledPermanentsMatching, h.destructionCandidates_eq, h.characteristics_eq,
      hdestruction, hgraveTarget, hreserved, hmatched, h.prohibitsAttacksAtPower_eq p,
      h.prohibitsActionCategory_eq p, h.hasPermittedAttackRecipient_eq, h.attackRecipientChoices_eq,
      h.combatResponseRestricted, h.opposingInstantsProhibited_eq, canActivateDefenseReaction, h.combat,
      h.visibleZones (.player p .soul) rfl,
      hhero, htaps, htappedChoices, hcounterChoices, hattackOwner, hcures, htokens, hcrank, h.cards, hsubcards, hprepared,
      hheld, hcolorGroups, hbanishPermanents, hfaces, hdebt, hbanishedNameGroups,
      cardPlayOrActivationDiscount, nextActivationDiscount, activationSourceDiscount,
      GameState.equipmentActivationsDisabled, GameState.hasObjectRestriction, h.activeEffects] <;> rfl
  have hgraveFilter : matchesActivationGraveyardTarget s1 p = matchesActivationGraveyardTarget s2 p :=
    funext fun spec => funext (hgraveTarget spec)
  unfold availableActivations
  simp only [hz, hsources, hoptions, hplan, htargets, ha, hgrave, hinventory, hgraveFilter, hh, hheroZones p, hheroTargets,
    hbanished, hbanishedCandidates, hchain, h.combat, h.attacksAboveBasePower, funext hcanFlick, hsubcards, htappedChoices,
    hcounterChoices, hbanishPermanents, hcardTargetingHero, hmixed]

/-- Candidate defenders depend only on the defender’s visible zones and permissions. -/
private theorem HiddenEquiv.defendCandidateIds_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : defendCandidateIds s1 p = defendCandidateIds s2 p := by
  have hface : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  have hchars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
  have hobjects : s1.obj? = s2.obj? := funext fun id => by simp [GameState.obj?, h.objects]
  unfold defendCandidateIds equipZoneIds weaponSlotDefenders heroEquipmentDefenders canDefendFromArsenal
    hasAmbushFromArsenal hasAmbush hasSelfArsenalDefense
  rw [h.visibleZones (.player p .hand) (by simp [Zone.isSecretTo]),
    h.visibleZones _ rfl, h.visibleZones _ rfl, h.visibleZones _ rfl, h.visibleZones _ rfl,
    h.visibleZones (.player p .weapon) rfl, h.visibleZones (.player p .hero) rfl,
    hface, h.activeEffects, hchars, hobjects, h.tokensControlledThisTurn,
    h.visibleZones (.player p .arsenal) (by simp [Zone.isSecretTo])]

/-- Helper: `HiddenEquiv p s1 s2` preserves `canDefendWith s link p id`. -/
theorem HiddenEquiv.canDefendWith_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) (link : ChainLink) (id : ObjId) :
    canDefendWith s1 link p id = canDefendWith s2 link p id := by
  have hh : s1.zone (.player p .hand) = s2.zone (.player p .hand) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have ha : s1.zone (.player p .arsenal) = s2.zone (.player p .arsenal) :=
    h.visibleZones _ (by simp [Zone.isSecretTo])
  have hforbidden : linkForbidsEquipment s1 link = linkForbidsEquipment s2 link := by
    unfold linkForbidsEquipment
    rw [h.activeAttackPrintedAbilities_eq, h.boostsThisTurn]
  have hambush : hasAmbushFromArsenal s1 p id = hasAmbushFromArsenal s2 p id := by
    simp only [hasAmbushFromArsenal, hasAmbush, h.characteristics_eq id, h.tokensControlledThisTurn,
      (h.cardDef_face id).2, ha]
  unfold canDefendWith canProtectWith
  simp only [GameState.hasObjectRestriction, h.activeEffects]
  rw [h.linkCanAddNonBlockDefense_eq link, h.linkAllowsDefender_eq link id]
  rw [hambush, hforbidden, h.characteristics_eq id, h.defendCandidateIds_eq, hh, ha,
    (h.cardDef_face id).2, h.nameRestricted_eq id, h.drewCardThisTurn]
  rw [h.linkHasKeyword_eq_of_ne_goAgain link .dominate (by decide),
      h.linkHasKeyword_eq_of_ne_goAgain link .overpower (by decide)]

private theorem HiddenEquiv.defendingOptions_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) : defendingOptions s1 p = defendingOptions s2 p := by
  have hface : s1.objectFace? = s2.objectFace? := funext fun id => (h.cardDef_face id).2
  have hequip : isControlledEquipment s1 p = isControlledEquipment s2 p := by
    funext id
    simp only [isControlledEquipment, GameState.obj?, h.objects, h.characteristics_eq id]
  have hchars : s1.characteristics = s2.characteristics := funext h.characteristics_eq
  have hobjects : s1.obj? = s2.obj? := funext fun id => by simp [GameState.obj?, h.objects]
  have hslots : equipZoneIds s1 p ++ weaponSlotDefenders s1 p ++ heroEquipmentDefenders s1 p =
      equipZoneIds s2 p ++ weaponSlotDefenders s2 p ++ heroEquipmentDefenders s2 p := by
    unfold equipZoneIds weaponSlotDefenders heroEquipmentDefenders
    rw [h.visibleZones (.player p .head) rfl, h.visibleZones (.player p .chest) rfl,
      h.visibleZones (.player p .arms) rfl, h.visibleZones (.player p .legs) rfl,
      h.visibleZones (.player p .weapon) rfl, h.visibleZones (.player p .hero) rfl, hchars, hobjects]
  have hpreview (link : ChainLink) (id : ObjId) :
      previewDefender s1 link p id = previewDefender s2 link p id := by
    simp only [previewDefender, h.visibleZones (.player p .hand) (by simp [Zone.isSecretTo]), hface]
  have hcounter : hasDefenseCounter s1 = hasDefenseCounter s2 := by
    funext id
    simp only [hasDefenseCounter, hobjects]
  have hcapacity (ids : List ObjId) (link : ChainLink) (need : EquipmentDefenseNeed) :
      equipmentDefenseCapacity s1 p ids link need = equipmentDefenseCapacity s2 p ids link need := by
    induction ids generalizing link need with
    | nil => simp [equipmentDefenseCapacity]
    | cons id rest ih =>
      simp only [equipmentDefenseCapacity, h.canDefendWith_eq, hpreview, hcounter, ih]
  unfold defendingOptions
  rw [h.combat]
  cases s2.combat.bind CombatChain.activeLink? with
  | none => rfl
  | some link =>
    have hneeded : outstandingEquipmentDefense s1 link p = outstandingEquipmentDefense s2 link p := by
      simp only [outstandingEquipmentDefense, h.activeAttackPrintedAbilities_eq, h.linkActiveGrantedAbilities_eq, h.boostsOnChain,
        h.visibleZones .combatChain rfl, h.combat, h.characteristics_eq, hequip]
    have hcounterNeeded : outstandingCounterEquipmentDefense s1 link p =
        outstandingCounterEquipmentDefense s2 link p := by
      simp only [outstandingCounterEquipmentDefense, h.activeAttackPrintedAbilities_eq, h.linkActiveGrantedAbilities_eq,
        h.countMatchingEquippedCards_eq, h.visibleZones .combatChain rfl, hequip, hcounter]
    have hexact : outstandingExactEquipmentDefense s1 link p = outstandingExactEquipmentDefense s2 link p := by
      simp only [outstandingExactEquipmentDefense, h.activeEffects, h.visibleZones .combatChain rfl]
    simp only [defendingOptionsForLink, hneeded, hcounterNeeded, hexact, h.defendCandidateIds_eq,
      funext (h.canDefendWith_eq link), hslots, hequip, hcounter, hpreview, hcapacity]

/-- **I10 (Hidden Information Non-Interference — Core Theorem)**:
If two game states `s1` and `s2` satisfy `HiddenEquiv p s1 s2`, including agreement on public
attack power, then player `p` has the **exact same list of legal actions** in `s1` and `s2`
(CR 3.0, 4.4.3c). -/
theorem hiddenEquiv_legalActionsFor_eq {p : PlayerId} {s1 s2 : GameState}
    (h : HiddenEquiv p s1 s2) :
    legalActionsFor p s1 = legalActionsFor p s2 := by
  unfold legalActionsFor legalActions
  rw [h.result]
  split
  · simp only [List.filter_append]
    congr 1
    · congr 1
      · -- legalFrameActions filtered to `.player p`
        unfold legalFrameActions
        rw [h.pending]
        cases s2.pending with
        | nil => rfl
        | cons f rest =>
          cases f with
          | chooseAttackRecipient _ _ _ _ | chooseCombatDamageOrder _ _ | chooseDefendingRecipient _ _ _ => rfl
          | chooseFirstPlayer chooser =>
            dsimp only
            rw [h.playerCount]
          | chooseLoadout q =>
            dsimp only
            by_cases hqp : q = p
            · subst hqp
              have hinv : s1.zone (.player q .inventory) = s2.zone (.player q .inventory) :=
                h.visibleZones _ (by simp [Zone.isSecretTo])
              have hadd : ∀ id, loadoutCanAddDeck s1 q id = loadoutCanAddDeck s2 q id := by
                intro id
                unfold loadoutCanAddDeck loadoutDeckHasRoom
                rw [hinv, (h.cardDef_face id).1, h.config, h.ownDeckLen,
                  h.visibleZones (.player q .permanent) rfl]
              have hfin : loadoutCanFinish s1 q = loadoutCanFinish s2 q := by
                unfold loadoutCanFinish
                rw [h.config, h.ownDeckLen, h.visibleZones (.player q .permanent) rfl]
              have hdest : ∀ id, (loadoutEquipDest? s1 q id).isSome = (loadoutEquipDest? s2 q id).isSome :=
                fun id => by rw [h.loadoutEquipDest id]
              rw [hinv, hfin]
              simp only [hdest, hadd]
            · have hne : (Actor.player q == Actor.player p) = false := by simp [hqp]
              simp only [List.filter_append]
              have hnil : ∀ (l : List ObjId) (g : ObjId → ActionKind),
                  List.filter (fun a => a.actor == Actor.player p)
                    (l.map fun id => Action.mk (.player q) (g id)) = [] := by
                intro l g
                induction l with
                | nil => rfl
                | cons x xs ih => simp [hne, ih]
              rw [hnil, hnil, hnil, hnil]
              split <;> split <;> simp [hne]
          | priority q _ =>
            dsimp only
            by_cases hqp : q = p
            · subst hqp
              have hh : s1.zone (.player q .hand) = s2.zone (.player q .hand) :=
                h.visibleZones _ (by simp [Zone.isSecretTo])
              have hcards : playCardCandidateIds s1 q = playCardCandidateIds s2 q := by
                have hpublic : s1.faceUpBanishedContents = s2.faceUpBanishedContents := funext h.faceUpBanished
                have hb : s1.zone (.player q .banished) = s2.zone (.player q .banished) :=
                  h.visibleZones _ (by simp [Zone.isSecretTo])
                simp only [playCardCandidateIds, hh, h.arsenalPlayOrigins_eq, hb, banishedPlayCandidates,
                  h.playerCount, hpublic,
                  h.activeEffects, h.graveyardPlayCandidates_eq, h.deckTopInstantPlay_eq]
              have hwep : canDeclareWeaponAttack s1 q = canDeclareWeaponAttack s2 q :=
                funext h.canDeclareWeaponAttack_eq
              have hplay :
                  (fun (play : ObjId × Bool × MeldMode) => canPlayCard s1 q play.1 play.2.1 play.2.2) =
                    (fun (play : ObjId × Bool × MeldMode) => canPlayCard s2 q play.1 play.2.1 play.2.2) := by
                funext play
                rcases play with ⟨id, instant, mode⟩
                exact h.canPlayCard_eq id instant mode
              rw [hcards, h.weaponAttackCandidateIds_eq, hwep, h.availableActivations_eq, hplay]
            · have hne : (Actor.player q == Actor.player p) = false := by simp [hqp]
              simp only [List.filter_cons, hne, List.filter_append]
              have hnil : ∀ {α : Type} (l : List α) (g : α → ActionKind),
                  List.filter (fun a => a.actor == Actor.player p)
                    (l.map fun id => Action.mk (.player q) (g id)) = [] := by
                intro α l g
                induction l with
                | nil => rfl
                | cons x xs ih => simp [hne, ih]
              rw [hnil, hnil, hnil, hnil, hnil, hnil]
          | defendPick defender =>
            dsimp only
            by_cases hdp : defender = p
            · subst hdp
              rw [h.defendingOptions_eq]
            · have hne : (Actor.player defender == Actor.player p) = false := by simp [hdp]
              have hnil : ∀ (l : List ObjId),
                  List.filter (fun a => a.actor == Actor.player p)
                    (l.map fun id => Action.mk (.player defender) (.defendCard id)) = [] := by
                intro l
                induction l with
                | nil => rfl
                | cons x xs ih => simp [hne, ih]
              cases (defendingOptions s1 defender).2 <;>
                cases (defendingOptions s2 defender).2 <;>
                simp [List.filter_append, hne, hnil]
          | chooseMode player layerId _ _ _ =>
            dsimp only
            rw [show canPickCardMode s1 player layerId = canPickCardMode s2 player layerId from
              funext (h.canPickCardMode_eq player layerId)]
          | choosePlayHero _ layerId _ _ _ =>
            dsimp only
            simp only [cardPlayHeroChoices, (h.cardDef_face layerId).1, h.turnOrder, GameState.lifeOf, h.heroLife] <;> rfl
          | choosePitch q layerId _ _ _ =>
            dsimp only
            by_cases hqp : q = p
            · subst hqp
              have hpitch : paymentPitchableCards s1 q layerId = paymentPitchableCards s2 q layerId := by
                have hsource : paymentSource? s1 q layerId = paymentSource? s2 q layerId := by
                  simp only [paymentSource?, h.ownReservedActivationCard, GameState.obj?, h.objects]
                have hcard : canPitchPaymentCard s1 q layerId = canPitchPaymentCard s2 q layerId := by
                  funext id
                  have hface : s1.objectFace? = s2.objectFace? :=
                    funext (fun candidate => (h.cardDef_face candidate).2)
                  have hreserve : canReserveRandomBanishCost s1 q id = canReserveRandomBanishCost s2 q id :=
                    funext (h.canReserveRandomBanishCost_eq id)
                  simp only [canPitchPaymentCard, hasMatchingCardInHand, h.canPitchCard_eq id, hsource,
                    h.ownReservedActivationCostCards, h.ownReservedPlayCostObjects,
                    h.optionalRevealForPlay, h.optionalDiscardForPlay, h.optionalBanishForPlay,
                    h.topDeckAdditionalCostForPlay, h.handBanishAlternativeForPlay,
                    h.fusionRequirementForPlay, fusionMaterials, h.optionalPowerRevealForPlay,
                    powerRevealMaterials, h.characteristics_eq,
                    h.visibleZones (.player q .hand) (by simp [Zone.isSecretTo]), hface,
                    (h.cardDef_face layerId).1, hreserve, h.hasRequiredHandBanishPlayCost_eq] <;> rfl
                simp only [paymentPitchableCards,
                  h.visibleZones (.player q .hand) (by simp [Zone.isSecretTo]), hcard]
              rw [hpitch]
            · have hne : (Actor.player q == Actor.player p) = false := by simp [hqp]
              simp only [List.filter_append, List.filter_cons, List.filter_nil, hne]
              have hnil : ∀ (l : List ObjId),
                  List.filter (fun a => a.actor == Actor.player p)
                    (l.map fun id => Action.mk (.player q) (.pitchCard id)) = [] := by
                intro l; induction l with | nil => rfl | cons x xs ih => simp [hne, ih]
              rw [hnil, hnil]
          | choosePlayWeapon _ _ _ _ _ _ | choosePlayObject _ _ _ _ _ _
          | chooseOptionalPlayCost _ _ _ _ _ _ => rfl
          | chooseEffectPayment payment =>
            dsimp only
            by_cases hp : payment.payer = p
            · have heq : potentialResourceEnergy s1 payment.payer payment.reservedHandCard =
                  potentialResourceEnergy s2 payment.payer payment.reservedHandCard := by
                unfold potentialResourceEnergy pitchableCards
                rw [hp, h.visibleZones _ (by simp [Zone.isSecretTo]), funext h.canPitchCard_eq]
                have henergy : pitchCardYield s1 p = pitchCardYield s2 p := by
                  funext id
                  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
                  have hface : s1.objectFace? = s2.objectFace? := funext (fun source => (h.cardDef_face source).2)
                  simp only [pitchCardYield, pitchYield, pitchResourceBonusSources, h.cardsEnteredSoulThisTurn,
                    h.arenaContents_eq, hobj, hface, h.characteristics_eq, GameState.activeFace?, h.cards] <;> rfl
                have hsources : oneResourcePitchSources s1 p = oneResourcePitchSources s2 p := by
                  have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
                  have hface : s1.objectFace? = s2.objectFace? := funext (fun source => (h.cardDef_face source).2)
                  simp only [oneResourcePitchSources, h.arenaContents_eq, hobj, hface, h.characteristics_eq]
                have hbase : baseOneResourcePitch s1 = baseOneResourcePitch s2 := by
                  have hface : s1.activeFace? = s2.activeFace? := by
                    funext object
                    simp only [GameState.activeFace?, h.cards]
                  funext id
                  simp only [baseOneResourcePitch, GameState.obj?, h.objects, hface]
                simp only [henergy, hbase, hsources, GameState.poolOf, h.pools]
              have hanswer : canAnswerEffectPayment s1 payment true = canAnswerEffectPayment s2 payment true := by
                unfold canAnswerEffectPayment
                rw [heq]
              rw [hanswer]
            · have hp' : (Actor.player payment.payer == Actor.player p) = false := by simp [hp]
              by_cases h1 : canAnswerEffectPayment s1 payment true = true <;>
                by_cases h2 : canAnswerEffectPayment s2 payment true = true <;> simp [h1, h2, hp']
          | choosePermanentCost _ _ _ _ _ _ _ _
          | chooseGraveyardCost _ _ _ _ _ _ | chooseVariableResources _ _ _ _ _ _ _ _ => rfl
          | chooseHandCardCost q _ _ _ cost =>
            dsimp only
            by_cases hqp : q = p
            · subst hqp
              have visible : (Zone.player q cost.zoneKind).isSecretTo q = false := by
                cases cost with
                | putOnDeck _ arsenalCost => cases arsenalCost <;> simp [HandCardCost.zoneKind, Zone.isSecretTo]
                | _ => simp [HandCardCost.zoneKind, Zone.isSecretTo]
              have hzone := h.visibleZones _ visible
              have hh := h.visibleZones (.player q .hand) (by simp [Zone.isSecretTo])
              have hf : canPickHandCostCard s1 q cost = canPickHandCostCard s2 q cost := by
                funext id
                unfold canPickHandCostCard
                rw [hzone]
                cases cost with
                | putOnDeck _ _ | charge => rfl
                | reserveForActivation _ _ =>
                  have hpitch : canPitchCard s1 q = canPitchCard s2 q := funext h.canPitchCard_eq
                  simp only [hh, canPitchForCost, GameState.poolOf, h.pools, pitchableCards, hpitch,
                    matchesActivationHandFilter, (h.cardDef_face id).2] <;> rfl
                | reveal filter | discard filter | banish filter =>
                  simp [revealCostCard?,
                    (h.cardDef_face id).1, (h.cardDef_face id).2]
              rw [hzone, hf]
            · have hne : (Actor.player q == Actor.player p) = false := by simp [hqp]
              simp only [List.filter_append, List.filter_cons, List.filter_nil, hne]
              have hnil : ∀ (l : List ObjId),
                  List.filter (fun a => a.actor == Actor.player p)
                    (l.map fun id => Action.mk (.player q) (.pickHandCostCard id)) = [] := by
                intro l; induction l with | nil => rfl | cons x xs ih => simp [hne, ih]
              rw [hnil, hnil]
          | chooseMay _ _ _ _ _ _ => rfl
          | chooseModal _ _ _ _ _ _ => rfl
          | chooseHandToDeck q _ =>
            dsimp only
            by_cases hqp : q = p
            · subst hqp
              rw [h.visibleZones (.player q .hand) (by simp [Zone.isSecretTo])]
            · have hne : (Actor.player q == Actor.player p) = false := by simp [hqp]
              have hnil : ∀ (l : List ObjId),
                  List.filter (fun a => a.actor == Actor.player p)
                    (l.map fun id => Action.mk (.player q) (.handToDeckPick id)) = [] := by
                intro l; induction l with | nil => rfl | cons x xs ih => simp [hne, ih]
              rw [hnil, hnil]
          | chooseDiscard _ _ _ _ _ | chooseShuffleCards _ _ _ _ _ _ | chooseOpt _ _ _ _ _ => rfl
          | chooseArsenal tp =>
            dsimp only
            by_cases htp : tp = p
            · subst htp
              have hzone := h.visibleZones (.player tp .arsenal) (by simp [Zone.isSecretTo])
              have hobj : s1.obj? = s2.obj? := funext (fun _ => by simp [GameState.obj?, h.objects])
              have hface : s1.objectFace? = s2.objectFace? := funext (fun id => (h.cardDef_face id).2)
              have hspace : s1.hasArsenalSpace tp = s2.hasArsenalSpace tp := by
                simp only [GameState.hasArsenalSpace, GameState.arsenalCapacity, hzone,
                  hobj, hface, h.arenaContents_eq, h.characteristics_eq] <;> rfl
              rw [hspace,
                  h.visibleZones (.player tp .hand) (by simp [Zone.isSecretTo])]
            · have hne : (Actor.player tp == Actor.player p) = false := by simp [htp]
              simp only [List.filter_append, List.filter_cons, List.filter_nil, hne]
              have hnil : ∀ (l : List ObjId),
                  List.filter (fun a => a.actor == Actor.player p)
                    (l.map fun id => Action.mk (.player tp) (.arsenalPut id)) = [] := by
                intro l; induction l with | nil => rfl | cons x xs ih => simp [hne, ih]
              by_cases he1 : s1.hasArsenalSpace tp = true <;>
                by_cases he2 : s2.hasArsenalSpace tp = true <;>
                simp [he1, he2, hnil]
          | choosePitchOrder q =>
            dsimp only
            rw [h.visibleZones (.player q .pitch) rfl]
          | chooseTriggerStart _ | chooseDieRerollStart _ _ _ _ =>
            dsimp only
            rw [h.turnOrder]
          | chooseTriggerOrder _ _ =>
            dsimp only
            simp only [h.pendingTriggers, h.triggerTargetDeclarations_eq]
          | choosePreventionPitch q =>
            dsimp only
            by_cases hqp : q = p
            · subst hqp
              unfold effectPitchableCards canPitchForEffect
              simp only [h.visibleZones (.player q .hand) (by simp [Zone.isSecretTo]), h.canPitchCard_eq]
            · have hne : (Actor.player q == Actor.player p) = false := by simp [hqp]
              have hnil : ∀ (l : List ObjId),
                  List.filter (fun a => a.actor == Actor.player p)
                    (l.map fun id => Action.mk (.player q) (.pitchCard id)) = [] := by
                intro l; induction l with | nil => rfl | cons x xs ih => simp [hne, ih]
              rw [hnil, hnil]
          | chooseTriggerMode _ _ trigger =>
            have modes : trigger.canChooseMode s1 = trigger.canChooseMode s2 := by
              funext index
              simp only [PendingTrigger.canChooseMode, h.publicCardTargetChoices_eq]
            have targets : trigger.chosenModeTargets s1 = trigger.chosenModeTargets s2 := by
              simp only [PendingTrigger.chosenModeTargets, funext (h.publicCardTargetChoices_eq trigger.controller)]
            simp only [modes, targets]
          | chooseReplacement _ _ _ _ | choosePitchResourceReplacement _ _ _ _
          | chooseTriggerGraveyard _ _ _ _ _ _
          | chooseDamageOrder _ _ _ _ _ | chooseAfflictionController _ _ _ | chooseDieReroll _ _ _ _ _ => rfl
          | chanceFirstPlayer | revealLoadouts | chanceShuffle _ | chanceShufflePrefix _ _ | openingDraws | draw _ _
          | beginTurn | startPhaseWork _ | actionPhaseStart _ | playPayCost _ _ _ _ _
          | payRandomDiscard _ _ _ _ _ | payRandomBanish _ _ _ _ _ _
          | resolveStack | finishResolve _ | combatStep _ _ | finishCombatClose | gameStateProcess | run _ _ _ _ _
          | chanceEffect _ _ _ _ _ | chanceDie6 _ _ _ _ | optStep _ _ | endPhaseStart _ | endPhaseArsenal _ | returnPitch _
          | arcaneDamage _ _ _ _ _ | payEffectResources _ | endTurnCleanup _ | endTurnFinish | flushTriggers => rfl
      · -- concedeActions
        unfold concedeActions
        rw [h.playerCount]
    · -- tournamentPlayerActions
      unfold tournamentPlayerActions
      rw [h.playerCount, h.config, h.tournament]
  · rfl

/-- **I10 Corollary (Pitch Deck-Bottom Order Secrecy)** (CR 4.4.3c):
Reordering a deck that the observer is not searching preserves their view and legal actions
when visible information, public combat properties, and the lethal damage preview agree. -/
theorem reorder_deck_noninterference {s : GameState} (p q : PlayerId) {l : List ObjId}
    (hperm : l.Perm (s.zone (.player q .deck))) (hhidden : deckSearchVisible p s (.player q .deck) = false)
    (hpower : activeAttackPower? (s.reorder (.player q .deck) l) = activeAttackPower? s)
    (hresponses : combatResponseRestricted (s.reorder (.player q .deck) l) p = combatResponseRestricted s p)
    (hthresholds : linkGrantsKeywordAtPower (s.reorder (.player q .deck) l) = linkGrantsKeywordAtPower s)
    (htop : visibleDeckTopId? (s.reorder (.player q .deck) l) p = visibleDeckTopId? s p)
    (hlethal : heroThreatenedWithLethalDamage (s.reorder (.player q .deck) l) = heroThreatenedWithLethalDamage s)
    (hboosted : attacksAboveBasePower (s.reorder (.player q .deck) l) = attacksAboveBasePower s) :
    view p (s.reorder (.player q .deck) l) = view p s ∧
    legalActionsFor p (s.reorder (.player q .deck) l) = legalActionsFor p s := by
  have hlen : l.length = (s.zone (.player q .deck)).length := hperm.length_eq
  have heq : HiddenEquiv p (s.reorder (.player q .deck) l) s :=
    { config := rfl, keywordPowerThresholds := hthresholds, visibleDeckTop := htop, declaredPlayX := by intro; rfl,
      declaredPlayModes := by intro; rfl, declaredCountedPlayModes := by intro; rfl,
      replicatedChainFaces := by intro; rfl, lethalDamagePreview := hlethal, continuousPowerGainBonuses := rfl,
      cards := rfl, startingWeaponZones := rfl, objects := rfl, pools := rfl, heroLife := rfl,
      turn := rfl, active := rfl, pending := rfl, turnOrder := rfl, phase := rfl,
      result := rfl, combat := rfl, attackPower := hpower, weaponAttackersThisTurn := rfl,
      attacksThisTurn := rfl, attackNamesThisTurn := rfl, attackSupertypesThisTurn := rfl, attackKeywordsThisTurn := rfl,
      weaponAttacksThisTurn := rfl,
      cannonActivatedThisTurn := rfl, weaponActivatedThisTurn := rfl, stoleGoldThisTurn := rfl,
      weaponSourcesAttackedThisTurn := rfl, weaponsGainedGoAgainThisTurn := rfl,
      attackCardAttackersThisTurn := rfl, attackCardDefendersThisTurn := rfl,
      defendedThisTurn := rfl, defendedCardColorsThisTurn := rfl, attacksFragmentedThisTurn := rfl,
      combatResponseRestricted := hresponses, attacksAboveBasePower := hboosted,
      weaponHitsThisTurn := rfl, weaponHitSubtypesThisTurn := rfl, arcaneDamageThisTurn := rfl, heroDamageThisTurn := rfl,
      livingSourcesDamagingHeroesThisTurn := rfl,
      lifeLostThisTurn := rfl, nonArcaneDamageThisTurn := rfl, combatDamageDealersThisTurn := rfl,
      physicalDamageParticipantsThisTurn := rfl,
      sharpenedThisTurn := rfl, intimidatedOpponentsThisTurn := rfl,
      abilityActivationsThisTurn := rfl,
      tournament := rfl, chargedThisTurn := rfl, fusedTalentsThisTurn := rfl,
      activatedThisTurn := rfl, paidAbilityActivationsThisTurn := rfl,
      heroAbilityActivatedThisTurn := rfl, extraBowActivationsUsed := rfl,
      activeEffects := rfl,
      boostsThisTurn := rfl, boostCardsPlayedThisTurn := rfl, crankedThisTurn := rfl, crankEventsThisTurn := rfl, boostsOnChain := rfl,
      boostBanishedThisTurn := rfl, banishedSixPowerThisTurn := rfl, usurpersThisTurn := rfl,
      illusionistAttackDestroyedByPhantasmThisTurn := rfl,
      tookActionThisTurn := rfl,
      discardedSixPowerThisTurn := rfl, itemsDestroyedThisTurn := rfl, attackRecipientsThisTurn := rfl, firstAttacksTargetingThisTurn := rfl, heroAttacksThisTurn := rfl, pitchedCardFacesThisTurn := rfl,
      markedPlayers := rfl, transcendedThisTurn := rfl, cardColorsPlayedThisTurn := rfl,
      cardPlaysThisTurn := rfl,
      supertypesPlayedThisTurn := rfl,
      optionalRevealForPlay := rfl, ownReservedActivationCard := rfl, optionalDiscardForPlay := rfl,
      ownReservedActivationCostCards := rfl, ownReservedPlayCostObjects := rfl, declaredPlayCostObjectCount := fun _ _ => rfl, paidPlayPitches := fun _ => rfl,
      optionalPowerRevealForPlay := rfl,
      optionalBanishForPlay := rfl, fusionRequirementForPlay := rfl, additionalCostPaidForCard := rfl,
      topDeckAdditionalCostForPlay := rfl,
      handBanishAlternativeForPlay := rfl,
      effectCostBanishedForCard := rfl,
      declaredCardX := rfl,
      stackPlayFromArsenal := by
        funext id
        unfold GameState.stackPlayFromArsenal GameState.reorder
        rw [GameState.zone_setZone_ne s (show Zone.stack ≠ .player q .deck from by intro he; cases he) l] <;> rfl,
      playedCardFromBanished := by
        funext id
        unfold GameState.playedCardFromBanished GameState.reorder
        rw [GameState.zone_setZone_ne s (show Zone.stack ≠ .player q .deck from by intro he; cases he) l] <;> rfl,
      chargedColorForCard := by
        funext id
        unfold GameState.chargedColorForCard GameState.reorder
        rw [GameState.zone_setZone_ne s (show Zone.stack ≠ .player q .deck from by intro he; cases he) l] <;> rfl,
      discardedCardForPlay := by
        funext id
        unfold GameState.discardedCardForPlay GameState.reorder
        rw [GameState.zone_setZone_ne s (show Zone.stack ≠ .player q .deck from by intro he; cases he) l] <;> rfl,
      cardsEnteredBanishedThisTurn := rfl, banishedCardSupertypesThisTurn := rfl, usedBanishedPlaySources := rfl,
      cardsEnteredSoulThisTurn := rfl, drewCardThisTurn := rfl,
      colorsEnteredSoulThisTurn := rfl, soulEntryNamesThisTurn := rfl, colorsEnteredGraveyardThisTurn := rfl,
      playedWateryGraveFromGraveyardThisTurn := rfl, alliesEnteredGraveyardThisTurn := rfl,
      instantsEnteredGraveyardThisTurn := rfl, cardEnteredGraveyardThisTurn := rfl, auraActivityThisTurn := rfl, holoAuraEnteredThisTurn := rfl, destroyedCardsByPlayerThisTurn := rfl, auraCreationsThisTurn := rfl, crowdResponsesThisTurn := rfl,
      dieResultsThisTurn := rfl,
      objectsCreatedThisTurn := rfl, tokensControlledThisTurn := rfl, tokensLeftArenaThisTurn := rfl,
      clashesWonThisTurn := rfl,
      failedClashThisTurn := rfl,
      ownEffectGoldThisTurn := rfl,
      treasureIsland := rfl, playedFromBanishmentThisTurn := rfl,
      pendingTriggers := rfl, nonAttackActionsThisTurn := rfl, cardNamesPlayedThisTurn := rfl,
      nonAttackActionSupertypesThisTurn := rfl,
      attackActionCardsPlayedThisTurn := rfl,
      bloodDebtCardsPlayedThisTurn := rfl,
      handSizes := fun owner => by
        unfold GameState.reorder
        rw [GameState.zone_setZone_ne s (show Zone.player owner .hand ≠ .player q .deck from by
          intro he; cases he) l],
      visibleZones := fun z hns => by
        have hne : z ≠ .player q .deck := by
          intro he; subst he; simp [Zone.isSecretTo] at hns
        exact GameState.zone_setZone_ne s hne l,
      arsenalSlots := fun owner => by
        unfold GameState.reorder
        exact GameState.zone_setZone_ne s (show Zone.player owner .arsenal ≠ .player q .deck from by
          intro he; cases he) l,
      arsenalSizes := fun owner => by
        unfold GameState.reorder
        rw [GameState.zone_setZone_ne s (show Zone.player owner .arsenal ≠ .player q .deck from by
          intro he; cases he) l],
      faceUpArsenal := fun owner => by
        unfold faceUpArsenalContents GameState.faceUpArsenalContents GameState.reorder
        rw [GameState.zone_setZone_ne s (show Zone.player owner .arsenal ≠ .player q .deck from by
          intro he; cases he) l] <;> rfl,
      faceUpBanished := fun owner => by
        unfold GameState.faceUpBanishedContents GameState.reorder
        rw [GameState.zone_setZone_ne s (show Zone.player owner .banished ≠ .player q .deck from by
          intro he; cases he) l] <;> rfl,
      deckSizes := fun owner => by
        by_cases hqp : owner = q
        · subst hqp
          unfold GameState.reorder
          rw [GameState.zone_setZone_self]
          exact hlen
        · have hne : Zone.player owner .deck ≠ Zone.player q .deck := by
            intro he; cases he; exact hqp rfl
          unfold GameState.reorder
          rw [GameState.zone_setZone_ne s hne l] }
  constructor
  · unfold view
    dsimp only
    have hdef : (s.reorder (.player q .deck) l).cardDefOf? = s.cardDefOf? :=
      funext heq.ruleCardDef_eq
    rw [hpower, hdef, heq.pending, htop]
    congr 1
    apply List.map_congr_left
    intro z _
    congr 1
    unfold viewZone
    have hpermanent (owner : PlayerId) :
        (s.setZone (.player q .deck) l).zone (.player owner .permanent) =
          s.zone (.player owner .permanent) :=
      GameState.zone_setZone_ne s (by intro he; cases he) l
    have hphase : (s.setZone (.player q .deck) l).phase = s.phase := rfl
    have hpending : (s.setZone (.player q .deck) l).pending = s.pending := rfl
    have hstarting : (s.setZone (.player q .deck) l).startingGraveyardCards = s.startingGraveyardCards := rfl
    by_cases hzd : z = .player q .deck
    · subst hzd
      have hsearch : deckSearchVisible p (s.setZone (.player q .deck) l) (.player q .deck) =
          deckSearchVisible p s (.player q .deck) := rfl
      simp [Zone.isCountOnlyFor, hsearch, hhidden, GameState.reorder, GameState.zone_setZone_self,
        hlen, hpermanent, hphase, hpending, hstarting]
    · simp only [GameState.reorder, GameState.zone_setZone_ne s hzd l, hpermanent, hphase, hpending, hstarting]
      rfl
  · exact hiddenEquiv_legalActionsFor_eq heq

/-- **I10 Corollary (Opponent Hand Secrecy)**:
Replacing the contents of an opponent's hand preserves the observer's legal actions
when public hand size, combat properties, response restrictions, and the lethal damage preview agree. -/
theorem opp_hand_noninterference {s : GameState} {p q : PlayerId} (hne : q ≠ p) (l : List ObjId)
    (hlen : l.length = (s.zone (.player q .hand)).length)
    (hpower : activeAttackPower? (s.setZone (.player q .hand) l) = activeAttackPower? s)
    (hresponses : combatResponseRestricted (s.setZone (.player q .hand) l) p = combatResponseRestricted s p)
    (hthresholds : linkGrantsKeywordAtPower (s.setZone (.player q .hand) l) = linkGrantsKeywordAtPower s)
    (htop : visibleDeckTopId? (s.setZone (.player q .hand) l) p = visibleDeckTopId? s p)
    (hlethal : heroThreatenedWithLethalDamage (s.setZone (.player q .hand) l) = heroThreatenedWithLethalDamage s)
    (hboosted : attacksAboveBasePower (s.setZone (.player q .hand) l) = attacksAboveBasePower s) :
    legalActionsFor p (s.setZone (.player q .hand) l) = legalActionsFor p s := by
  apply hiddenEquiv_legalActionsFor_eq
  exact
    { config := rfl, keywordPowerThresholds := hthresholds, visibleDeckTop := htop, declaredPlayX := by intro; rfl,
      declaredPlayModes := by intro; rfl, declaredCountedPlayModes := by intro; rfl,
      replicatedChainFaces := by intro; rfl, lethalDamagePreview := hlethal, continuousPowerGainBonuses := rfl,
      cards := rfl, startingWeaponZones := rfl, objects := rfl, pools := rfl, heroLife := rfl,
      turn := rfl, active := rfl, pending := rfl, turnOrder := rfl, phase := rfl,
      result := rfl, combat := rfl, attackPower := hpower, weaponAttackersThisTurn := rfl,
      attacksThisTurn := rfl, attackNamesThisTurn := rfl, attackSupertypesThisTurn := rfl, attackKeywordsThisTurn := rfl,
      weaponAttacksThisTurn := rfl,
      cannonActivatedThisTurn := rfl, weaponActivatedThisTurn := rfl, stoleGoldThisTurn := rfl,
      weaponSourcesAttackedThisTurn := rfl, weaponsGainedGoAgainThisTurn := rfl,
      attackCardAttackersThisTurn := rfl, attackCardDefendersThisTurn := rfl,
      defendedThisTurn := rfl, defendedCardColorsThisTurn := rfl, attacksFragmentedThisTurn := rfl,
      combatResponseRestricted := hresponses, attacksAboveBasePower := hboosted,
      weaponHitsThisTurn := rfl, weaponHitSubtypesThisTurn := rfl, arcaneDamageThisTurn := rfl, heroDamageThisTurn := rfl,
      livingSourcesDamagingHeroesThisTurn := rfl,
      lifeLostThisTurn := rfl, nonArcaneDamageThisTurn := rfl, combatDamageDealersThisTurn := rfl,
      physicalDamageParticipantsThisTurn := rfl,
      sharpenedThisTurn := rfl, intimidatedOpponentsThisTurn := rfl,
      abilityActivationsThisTurn := rfl,
      tournament := rfl, chargedThisTurn := rfl, fusedTalentsThisTurn := rfl,
      activatedThisTurn := rfl, paidAbilityActivationsThisTurn := rfl,
      heroAbilityActivatedThisTurn := rfl, extraBowActivationsUsed := rfl,
      activeEffects := rfl,
      boostsThisTurn := rfl, boostCardsPlayedThisTurn := rfl, crankedThisTurn := rfl, crankEventsThisTurn := rfl, boostsOnChain := rfl,
      boostBanishedThisTurn := rfl, banishedSixPowerThisTurn := rfl, usurpersThisTurn := rfl,
      illusionistAttackDestroyedByPhantasmThisTurn := rfl,
      tookActionThisTurn := rfl,
      discardedSixPowerThisTurn := rfl, itemsDestroyedThisTurn := rfl, attackRecipientsThisTurn := rfl, firstAttacksTargetingThisTurn := rfl, heroAttacksThisTurn := rfl, pitchedCardFacesThisTurn := rfl,
      markedPlayers := rfl, transcendedThisTurn := rfl, cardColorsPlayedThisTurn := rfl,
      cardPlaysThisTurn := rfl,
      supertypesPlayedThisTurn := rfl,
      optionalRevealForPlay := rfl, ownReservedActivationCard := rfl, optionalDiscardForPlay := rfl,
      ownReservedActivationCostCards := rfl, ownReservedPlayCostObjects := rfl, declaredPlayCostObjectCount := fun _ _ => rfl, paidPlayPitches := fun _ => rfl,
      optionalPowerRevealForPlay := rfl,
      optionalBanishForPlay := rfl, fusionRequirementForPlay := rfl, additionalCostPaidForCard := rfl,
      topDeckAdditionalCostForPlay := rfl,
      handBanishAlternativeForPlay := rfl,
      effectCostBanishedForCard := rfl,
      declaredCardX := rfl,
      stackPlayFromArsenal := by
        funext id
        unfold GameState.stackPlayFromArsenal
        rw [GameState.zone_setZone_ne s (show Zone.stack ≠ .player q .hand from by intro he; cases he) l] <;> rfl,
      playedCardFromBanished := by
        funext id
        unfold GameState.playedCardFromBanished
        rw [GameState.zone_setZone_ne s (show Zone.stack ≠ .player q .hand from by intro he; cases he) l] <;> rfl,
      chargedColorForCard := by
        funext id
        unfold GameState.chargedColorForCard
        rw [GameState.zone_setZone_ne s (show Zone.stack ≠ .player q .hand from by intro he; cases he) l] <;> rfl,
      discardedCardForPlay := by
        funext id
        unfold GameState.discardedCardForPlay
        rw [GameState.zone_setZone_ne s (show Zone.stack ≠ .player q .hand from by intro he; cases he) l] <;> rfl,
      cardsEnteredBanishedThisTurn := rfl, banishedCardSupertypesThisTurn := rfl, usedBanishedPlaySources := rfl,
      cardsEnteredSoulThisTurn := rfl, drewCardThisTurn := rfl,
      colorsEnteredSoulThisTurn := rfl, soulEntryNamesThisTurn := rfl, colorsEnteredGraveyardThisTurn := rfl,
      playedWateryGraveFromGraveyardThisTurn := rfl, alliesEnteredGraveyardThisTurn := rfl,
      instantsEnteredGraveyardThisTurn := rfl, cardEnteredGraveyardThisTurn := rfl, auraActivityThisTurn := rfl, holoAuraEnteredThisTurn := rfl, destroyedCardsByPlayerThisTurn := rfl, auraCreationsThisTurn := rfl, crowdResponsesThisTurn := rfl,
      dieResultsThisTurn := rfl,
      objectsCreatedThisTurn := rfl, tokensControlledThisTurn := rfl, tokensLeftArenaThisTurn := rfl,
      clashesWonThisTurn := rfl,
      failedClashThisTurn := rfl,
      ownEffectGoldThisTurn := rfl,
      treasureIsland := rfl, playedFromBanishmentThisTurn := rfl,
      pendingTriggers := rfl, nonAttackActionsThisTurn := rfl, cardNamesPlayedThisTurn := rfl,
      nonAttackActionSupertypesThisTurn := rfl,
      attackActionCardsPlayedThisTurn := rfl,
      bloodDebtCardsPlayedThisTurn := rfl,
      handSizes := fun owner => by
        by_cases heq : owner = q
        · subst owner
          rw [GameState.zone_setZone_self]
          exact hlen
        · rw [GameState.zone_setZone_ne s (show Zone.player owner .hand ≠ .player q .hand from by
            intro he; cases he; exact heq rfl) l],
      visibleZones := fun z hns => by
        have hnez : z ≠ .player q .hand := by
          intro he; subst he; simp [Zone.isSecretTo, hne] at hns
        exact GameState.zone_setZone_ne s hnez l,
      arsenalSlots := fun owner =>
        GameState.zone_setZone_ne s (show Zone.player owner .arsenal ≠ .player q .hand from by
          intro he; cases he) l,
      arsenalSizes := fun owner => by
        rw [GameState.zone_setZone_ne s (show Zone.player owner .arsenal ≠ .player q .hand from by
          intro he; cases he) l],
      faceUpArsenal := fun owner => by
        unfold faceUpArsenalContents GameState.faceUpArsenalContents
        rw [GameState.zone_setZone_ne s (show Zone.player owner .arsenal ≠ .player q .hand from by
          intro he; cases he) l] <;> rfl,
      faceUpBanished := fun owner => by
        unfold GameState.faceUpBanishedContents
        rw [GameState.zone_setZone_ne s (show Zone.player owner .banished ≠ .player q .hand from by
          intro he; cases he) l] <;> rfl,
      deckSizes := fun owner => by
        have hnez : Zone.player owner .deck ≠ Zone.player q .hand := by intro he; cases he
        rw [GameState.zone_setZone_ne s hnez l] }

end Fab

end
