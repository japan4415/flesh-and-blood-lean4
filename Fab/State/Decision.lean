module

public import Fab.State.Zone
public import Fab.Card.Meld
public import Fab.State.Combat
public import Fab.Core.Cost
public import Fab.Core.Property
public import Fab.Card.IR.Effect
public import Fab.Rules.Triggers
public import Fab.Rules.Replacement

/-!
# Actors, actions, and continuation frames

All player choices and external random/tournament inputs are modeled explicitly as `Action`s
answering the top `Frame` of `GameState.pending` (design.md §3 P4-P5, §6.2).
Frames never store stale copies of board lists; they store only the question being asked.
-/

@[expose] public section

namespace Fab

/-- All seated players `[0, 1, ..., n - 1]`. -/
def allPlayers (n : Nat) : List PlayerId :=
  (List.range n).map PlayerId.mk

/-- Every seated player `p` with `p.n < n` belongs to `allPlayers n`. -/
theorem mem_allPlayers_iff {n : Nat} {p : PlayerId} :
    p ∈ allPlayers n ↔ p.n < n := by
  unfold allPlayers
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro h; exact ⟨p.n, h, by cases p; rfl⟩

/-- Who supplies an `Action` (design.md §6.2). -/
inductive Actor where
  /-- A seated player making a strategic choice. -/
  | player (p : PlayerId)
  /-- External randomness (deck shuffle, random first-player-chooser selection). -/
  | chance
  /-- Tournament clock signaling end-of-round time limit (TRP 4). -/
  | clock
  /-- Tournament judge signaling a loop draw (TRP 4). -/
  | judge
deriving DecidableEq, Repr, Hashable

/-- Whether an `Actor` is a human/AI player (only player actions are enumerated by
`legalActions`: design.md §6.3). -/
def Actor.isPlayer : Actor → Bool
  | .player _ => true
  | _ => false

/-- Content of an `Action` answering a decision frame or conceding (CR 4.1-4.5). -/
inductive ActionKind where
  /-- Chance selects which player chooses who goes first (CR 4.1.3). -/
  | chanceFirstChooser (p : PlayerId)
  /-- Chosen player picks who takes the first turn (CR 4.1.3). -/
  | pickFirstPlayer (first : PlayerId)
  /-- Pre-game loadout: move equipment or weapon `id` from inventory to its arena zone (CR 4.1.4). -/
  | loadoutEquip (id : ObjId)
  /-- Pre-game loadout: move deck-card `id` from inventory into the starting deck (CR 4.1.4). -/
  | loadoutToDeck (id : ObjId)
  /-- Pre-game loadout: finish configuring equipment and starting deck (CR 4.1.4). -/
  | loadoutDone
  /-- Chance provides a shuffled permutation of a zone (CR 4.1.5). -/
  | shuffleOrder (order : List ObjId)
  /-- Pass priority (CR 1.11, 4.3.3). -/
  | pass
  /-- Announce playing card `id` from hand or arsenal while holding priority (CR 5.1.1). -/
  | playCard (id : ObjId) (asInstant : Bool := false) (mode : MeldMode := .left)
  /-- Activate a weapon attack using weapon `weaponId` in the player's weapon zone (CR 1.4.3, 7.1). -/
  | attackWeapon (weaponId : ObjId)
  /-- Activate an indexed ability while holding priority. If the ability needs one target
  or a card selected to pay for it, supply that object in `target` (CR 5.2.2). -/
  | activateAbility (source : ObjId) (index : Nat) (target : Option ObjId := none)
      (secondTarget : Option ObjId := none)
  /-- Defend Step: declare card or equipment `id` as a defending card on the active link (CR 7.3). -/
  | defendCard (id : ObjId)
  /-- Defend Step: finish declaring defending cards for the active link (CR 7.3). -/
  | defendDone
  /-- Select modal branch index `idx` during play declaration or `Effect.chooseOne` (CR 5.1.2a). -/
  | pickMode (idx : Nat)
  /-- Declare a hero target for the card currently being played (CR 5.1.4a). -/
  | pickHeroTarget (hero : PlayerId)
  /-- Declare the weapon targeted by a card being played (CR 5.1.4a). -/
  | pickWeaponTarget (id : ObjId)
  /-- Pitch card `id` from hand to pay an asset cost during `choosePitch` (CR 1.14.3, 5.1.6). -/
  | pitchCard (id : ObjId)
  /-- Cancel and roll back an in-progress card play to the pre-play snapshot (CR 5.1.1). -/
  | cancelPlay
  /-- Answer an optional `"you may ..."` effect choice (I18). -/
  | pickMay (choice : Bool)
  /-- Declare X for a variable additional cost, or decline it (CR 5.1.3). -/
  | pickVariableResources (amount : Option Nat)
  /-- Chance provides a 6-sided die result (`1 ≤ roll ≤ 6`). -/
  | die6Roll (roll : Nat)
  /-- Pick a card from hand to place into the deck (e.g. Sink Below). -/
  | handToDeckPick (id : ObjId)
  /-- Select a card from hand for a discard effect (CR 8.5.5). -/
  | pickDiscardCard (id : ObjId)
  /-- Add a card to the selection or confirm it with `none` (CR 1.8.6, 8.5.20b). -/
  | pickShuffleCard (choice : Option ObjId)
  /-- Choose a card from hand to pay an additional cost (CR 5.1.9). -/
  | pickHandCostCard (id : ObjId)
  /-- Choose a graveyard card to banish as a play cost, or decline the optional cost (CR 5.1.3). -/
  | pickGraveyardCost (choice : Option ObjId)
  /-- Opt choice: place a viewed card on top or bottom. Omit the ID for the first candidate (CR 8.5.22). -/
  | optPick (putOnTop : Bool) (card : Option ObjId := none)
  /-- End Phase: put card `id` from hand face-down into an empty arsenal (CR 4.4.3b). -/
  | arsenalPut (id : ObjId)
  /-- End Phase: decline putting a card into the arsenal (CR 4.4.3b). -/
  | arsenalSkip
  /-- End Phase: put card `id` from pitch zone onto the bottom of owner's deck (CR 4.4.3c). -/
  | pitchReturnPick (id : ObjId)
  /-- Concede the game (CR 4.5). -/
  | concede
  /-- Tournament clock signals end-of-round time limit (current turn + 1 additional turn) (TRP 4). -/
  | timeExpired
  /-- Swiss round player offers an Intentional Draw to the opponent (TRP 4). -/
  | offerDraw
  /-- Swiss round opponent accepts a pending Intentional Draw offer (TRP 4). -/
  | acceptDraw
  /-- Swiss round opponent declines a pending Intentional Draw offer (TRP 4). -/
  | declineDraw
  /-- Tournament judge declares a draw due to an unbreakable mandatory loop (TRP 4). -/
  | judgeLoopDraw
  /-- Turn-player picks which seated player starts stacking simultaneous triggers (CR 6.6.6b). -/
  | pickTriggerStart (start : PlayerId)
  /-- Player picks a pending trigger to stack and declares its required target (CR 6.6.6). -/
  | pickTrigger (trigId : Nat) (hero : Option PlayerId := none) (objectTarget : Option ObjId := none)
      (secondObjectTarget : Option ObjId := none)
  /-- Add a graveyard target to the selected triggered layer (CR 6.6.6a). -/
  | pickTriggerGraveyardCard (id : ObjId)
  /-- Affected player chooses an optional/competing replacement effect ID or declines (CR 6.5.1). -/
  | pickReplacement (choice : Option Nat)
  /-- Declare a public object targeted by a card being played (CR 5.1.4a). -/
  | pickObjectTarget (id : ObjId)
deriving DecidableEq, Repr

/-- Translate a public combat recipient to the usual target selection input. -/
def AttackTarget.selection : AttackTarget → ActionKind
  | .hero p => .pickHeroTarget p
  | .ally id | .spectra id => .pickObjectTarget id

/-- A single decision input paired with its `Actor`. -/
structure Action where
  /-- Who performs the action. -/
  actor : Actor
  /-- What action is performed. -/
  kind : ActionKind
deriving DecidableEq, Repr

/-- Additional cost paid by choosing a card in hand or arsenal (CR 5.1.9). -/
inductive HandCardCost where
  /-- Place the chosen card in the deck at the given position. -/
  | putOnDeck (position : Pos) (fromArsenal : Bool := false)
  /-- Reserve a matching hand card for an activation before pitching any other cards. -/
  | reserveForActivation (assets : AssetCost) (filter : CardFilter := .any)
  /-- Put the chosen card into the hero's soul by charging. -/
  | charge
  /-- Discard a chosen matching card. -/
  | discard (filter : CardFilter)
  /-- Banish the chosen matching card face up. -/
  | banish (filter : CardFilter)
  /-- Reveal the chosen card and keep it in hand. -/
  | reveal (filter : CardFilter)
deriving DecidableEq, Repr

/-- The player's private zone that provides this play cost. -/
def HandCardCost.zoneKind : HandCardCost → ZoneKind
  | .putOnDeck _ true => .arsenal
  | _ => .hand

/-- Stages of selecting one viewed deck card and ordering those left for the bottom. -/
inductive DeckBottomSelection where
  /-- The chooser may see all these cards but may only select an eligible card. -/
  | lookedAt (cards : List ObjId)
  /-- The chooser must select every remaining viewed card in the final bottom-deck order. -/
  | order (count : Nat)
  /-- The chooser must put all these cards from other zones on the bottom of the deck. -/
  | moveToBottom (count : Nat)
  /-- The chooser may move any number from zero through this limit to the bottom. -/
  | moveUpToBottom (maximum : Nat)
  /-- Leave the viewed deck-top card in place or reorder it to the bottom. -/
  | viewedTop (owner : PlayerId)
deriving DecidableEq, Repr

/-- One possible hand-card payment and the Fusion talents it satisfies. -/
abbrev FusionMaterial := ObjId × List Talent

/-- Assign each revealed card one distinct matching talent (CR 8.3.17b). -/
def assignFusionCards : List (List Talent) → List Talent → Bool
  | [], _ => true
  | tags :: rest, available =>
    available.any fun tag => tags.contains tag && assignFusionCards rest (available.erase tag)

/-- Check a nonempty reveal set against both assignment and coverage (CR 8.3.17). -/
def FusionRequirement.isPaidBy (requirement : FusionRequirement) (selected : List FusionMaterial) : Bool :=
  let talents := selected.map Prod.snd
  let ids := selected.map Prod.fst
  !selected.isEmpty && ids == ids.eraseDups && assignFusionCards talents requirement.talents.eraseDups &&
    (!requirement.requiresAll || requirement.talents.all (talents.flatten.contains ·))

/-- Test whether a legal Fusion selection can be completed from the remaining hand. -/
def FusionRequirement.canComplete (requirement : FusionRequirement) (selected : List FusionMaterial)
    (candidates : List FusionMaterial) : Bool :=
  if requirement.isPaidBy selected then true
  else if selected.length >= requirement.talents.eraseDups.length then false
  else match candidates with
    | [] => false
    | candidate :: rest =>
      requirement.canComplete (candidate :: selected) rest || requirement.canComplete selected rest
termination_by candidates.length

/-- How to record public objects chosen as part of a card play. -/
inductive PlayTargetZone where
  /-- Targets are public cards in the chosen graveyard. -/
  | graveyard
  /-- Targets are face-up living cards in the arena. -/
  | livingArena
  /-- Targets are controlled public objects in the arena or on the stack. -/
  | controlledObjects
  /-- Opposing heroes targeted together by a hero-only attack. -/
  | attackHeroes
  /-- Required differently named public Action cards in the activating hero's banishment. -/
  | activationBanishedActions
  /-- Chosen permanents are reserved for the additional destruction cost. -/
  | additionalPermanentCost
  /-- Chosen permanents and hand cards reserved for a combined destruction/discard cost. -/
  | additionalMixedCost (modal : Bool)
  /-- Face-up banished cards chosen when declaring an activation with an X-soul cost. -/
  | activationBanishments
  /-- Non-asset cost paid for the selected modes. -/
  | countedModePayment
deriving DecidableEq, Repr

/-- A play waiting for a public object selection before asset payment. -/
structure PlayTargetDeclaration where
  /-- The target category determines how the confirmed objects are recorded. -/
  zone : PlayTargetZone := .graveyard
  /-- Layer receiving the targets. -/
  layer : ObjId
  /-- Whether this layer was played from the arsenal. -/
  fromArsenal : Bool
  /-- Mode selected for the play, if any. -/
  modeIndex : Option Nat
  /-- Assets required once the declaration is confirmed. -/
  cost : AssetCost
deriving DecidableEq, Repr

/-- Fixed play declaration and hand candidates for a pending Fusion reveal. -/
structure FusionSelection where
  /-- Layer being paid. -/
  layer : ObjId
  /-- Whether the layer was played from arsenal. -/
  fromArsenal : Bool
  /-- Its chosen modal index. -/
  modeIndex : Option Nat
  /-- Rule for the set of revealed talents. -/
  requirement : FusionRequirement
  /-- Eligible cards and their matching talents. This is private to the payer. -/
  materials : List FusionMaterial
deriving DecidableEq, Repr

/-- Look up selected private cards and collect their actual talents. -/
def FusionSelection.selectedMaterials (choice : FusionSelection) (selected : List ObjId) :
    List FusionMaterial :=
  selected.filterMap fun id => choice.materials.find? (·.1 == id)

/-- Keep only choices that leave a route to a valid Fusion payment. -/
def FusionSelection.continuations (choice : FusionSelection) (selected : List ObjId)
    (candidates : List ObjId) : List ObjId :=
  candidates.filter fun id =>
    let chosen := choice.selectedMaterials (id :: selected)
    let remaining := choice.selectedMaterials (candidates.erase id)
    choice.requirement.canComplete chosen remaining

/-- A play awaiting a reveal of distinct hand cards with enough combined power. -/
structure PowerRevealSelection where
  /-- Layer being paid. -/
  layer : ObjId
  /-- Whether the layer was played from arsenal. -/
  fromArsenal : Bool
  /-- Its chosen modal index. -/
  modeIndex : Option Nat
  /-- Required combined power. -/
  minimum : Nat
  /-- Eligible private hand cards with their effective power after paying assets. -/
  materials : List (ObjId × Nat)
deriving DecidableEq, Repr

/-- Total power available from all eligible cards. -/
def availableRevealPower (materials : List (ObjId × Nat)) : Nat :=
  (materials.map Prod.snd).sum

/-- Combined effective power of the cards selected so far. -/
def PowerRevealSelection.powerOf (choice : PowerRevealSelection) (selected : List ObjId) : Nat :=
  (selected.filterMap (fun id => (choice.materials.find? (·.1 == id)).map Prod.snd)).sum

/-- Resume an effect after a chosen card moves. -/
structure SelectionContinuation where
  /-- Player controlling the effect being resumed. -/
  controller : PlayerId
  /-- Source object of the suspended effect. -/
  source : ObjId
  /-- Whether the source was played from arsenal. -/
  fromArsenal : Bool
  /-- Numeric bindings available to the resumed effect. -/
  env : List (VarId × Int)
  /-- Predicate that determines which branch to run after the move. -/
  classify : CardFilter
  /-- Effect to run when the selected card matches the predicate. -/
  ifMatches : Effect
  /-- Effect to run when the selected card does not match. -/
  otherwise : Effect
  /-- Optionally bind the pitch of the selected card from before it moved. -/
  bindPitch : Option VarId := none
deriving DecidableEq, Repr

/-- Play awaiting a banishment payment with a bounded number of selected cards. -/
structure BanishPlaySelection where
  /-- The paid-for card layer. -/
  layer : ObjId
  /-- Whether the card was played from arsenal. -/
  fromArsenal : Bool
  /-- The declared mode of the played card. -/
  modeIndex : Option Nat
  /-- Minimum number of distinct cards required for payment. -/
  minimum : Nat
  /-- Maximum number of distinct cards allowed as payment. -/
  maximum : Nat
  /-- Zone from which to banish the selected cards. -/
  source : ZoneKind
  /-- Whether the selected cards pay printed Scrap costs. -/
  scrap : Bool := false
deriving DecidableEq, Repr

/-- Whether the chosen number of cards satisfies the declared banishment payment. -/
def BanishPlaySelection.accepts (payment : BanishPlaySelection) (count : Nat) : Bool :=
  decide (payment.minimum ≤ count ∧ count ≤ payment.maximum)

/-- Resolution choices and reward for one Decompose effect. -/
structure DecomposeSelection where
  /-- Cards that can satisfy one of the Earth requirements. -/
  earth : List ObjId
  /-- Cards that can satisfy the action requirement. -/
  actions : List ObjId
  /-- Source of the effect resumed after banishment. -/
  source : ObjId
  /-- Whether the resolving source was played from arsenal. -/
  fromArsenal : Bool
  /-- Numeric bindings available to the reward effect. -/
  env : List (VarId × Int)
  /-- Effect that runs once all three selected cards are banished. -/
  reward : Effect
deriving DecidableEq, Repr

/-- A legal completion assigns one distinct card to the action requirement and two to Earth. -/
def DecomposeSelection.canComplete (plan : DecomposeSelection) (selected available : List ObjId) : Bool :=
  let eligible := selected ++ available
  eligible.any fun action =>
    plan.actions.contains action &&
      let earthChosen := selected.erase action
      earthChosen.length ≤ 2 && earthChosen.all plan.earth.contains &&
        2 ≤ (eligible.erase action).countP plan.earth.contains

/-- Retain cards that can belong to a valid three-card payment with the current selection. -/
def DecomposeSelection.continuations (plan : DecomposeSelection) (selected candidates : List ObjId) :
    List ObjId :=
  candidates.filter fun id => plan.canComplete (id :: selected) (candidates.erase id)

/-- Private choices for one effect that moves a card from each hero's hand or arsenal. -/
structure HeldCardBatch where
  /-- Controller of the effect. -/
  controller : PlayerId
  /-- Source of the effect. -/
  source : ObjId
  /-- Whether the choices come from arsenals instead of hands. -/
  fromArsenal : Bool
  /-- Movement applied after collecting every required choice. -/
  destination : HeldCardMove
  /-- Heroes who have yet to choose, in clockwise order. -/
  remaining : List PlayerId
  /-- One selection per previous eligible hero, without moving the cards yet. -/
  selected : List ObjId := []
deriving DecidableEq, Repr

/-- Complete a public hand reveal after the chosen cards have been confirmed. -/
structure HandRevealSelection where
  /-- Number of hand cards to reveal publicly. -/
  count : Nat
  /-- The player whose hand the selected cards must still occupy. -/
  owner : PlayerId
  /-- The effect controller, who may differ from the player who chooses. -/
  controller : PlayerId
  /-- Effect source used to resolve any follow-up. -/
  source : ObjId
  /-- Instruction to apply after the chosen cards are revealed. -/
  followUp : HandRevealFollowUp
deriving DecidableEq, Repr

/-- Information needed to add counters to the objects a player selects. -/
structure CounterDistribution where
  /-- The ability source adding counters. -/
  source : ObjId
  /-- The counter placed for each occurrence of a selected object. -/
  kind : CounterKind
  /-- Number of counters per selection. -/
  amount : Nat := 1
  /-- Whether a player can spend more than one selection on the same object. -/
  mayRepeat : Bool := true
  /-- Remove all counters of this kind from each selected object. -/
  clearAll : Bool := false
  /-- Source filter and the available count on each donor when moving counters onto the effect source. -/
  transfer : Option (CardFilter × List (ObjId × Nat)) := none
deriving DecidableEq, Repr

/-- Follow-up after the effect's controller privately sees a deck prefix. -/
structure DeckPrefixPitchChoice where
  /-- The source of the effect, which sees the cards. -/
  source : ObjId
  /-- The player who may pitch from their deck. -/
  owner : PlayerId
  /-- Which viewed cards can be pitched. -/
  filter : CardFilter
  /-- Filter and token for viewed cards that eventually enter the graveyard. -/
  reward : CardFilter × CardId
deriving DecidableEq, Repr

/-- Extra instructions attached to a card selection while resolving an effect. -/
def groupedMaterialSlots (groups : List (List ObjId × Nat)) : List (List ObjId) :=
  groups.flatMap fun (choices, count) => List.replicate count choices

/-- Whether a selection can assign distinct objects to all slots and include the required objects. -/
def completeGroupedSelection : List (List ObjId) → List ObjId → List ObjId → Bool
  | [], _, required => required.isEmpty
  | group :: rest, available, required =>
    (group.filter available.contains).any fun id =>
      completeGroupedSelection rest (available.erase id) (required.erase id)

/-- Candidates that do not share a group with the selected object. -/
def removeSelectionGroupPeers (groups : List (List ObjId)) (chosen : ObjId)
    (candidates : List ObjId) : List ObjId :=
  candidates.filter fun id => id != chosen && !groups.any (fun group => group.contains chosen && group.contains id)

/-- Whether a selection can fill each remaining slot without repeating a group. -/
def hasDistinctSelection (groups : List (List ObjId)) : Nat → List ObjId → Bool
  | 0, _ => true
  | count + 1, candidates =>
    candidates.any fun id => hasDistinctSelection groups count (removeSelectionGroupPeers groups id candidates)

/-- How a pending public or private selection handles its chosen objects. -/
structure DeckSearchChoice where
  /-- Zone that receives the chosen cards before the deck is shuffled. -/
  destination : Zone
  /-- Original zone for cards added to the combat chain as defenders by an effect. -/
  defendingSource : Option ZoneKind := none
  /-- After banishing the selected hand cards, add those instances to the combat chain. -/
  defendAfterBanishment : Option ObjId := none
  /-- The defending hero when a different player chooses which card is added by the effect. -/
  defendingPlayer : Option PlayerId := none
  /-- Exact defense recipient chosen for each card before it moves to the combat chain (CR 7.0.5d). -/
  defendingTargets : List (ObjId × AttackTarget) := []
  /-- Source and rules for a privately inspected defender chosen by an attack reaction. -/
  defenderInspection : Option (ObjId × DefenderInspection) := none
  /-- Open hands and the hand requirement of each selectable weapon. -/
  weaponEquipCapacity : Option (Nat × List (ObjId × Nat)) := none
  /-- Attack target of a deck card put onto the stack by an attack-layer. -/
  attackingDeckCard : Option AttackTarget := none
  /-- Whether to reveal the chosen cards before moving them. -/
  reveal : Bool
  /-- Whether the player may finish without selecting a card. -/
  mayFail : Bool
  /-- Exact number of cards required by a public selection. -/
  exactSelectionCount : Option Nat := none
  /-- Whether this particular search instruction ends with a shuffle. -/
  shuffleAfter : Bool := true
  /-- This optional shuffle only happens if at least one chosen card actually moves. -/
  requireMoveForShuffle : Bool := false
  /-- Whose deck to shuffle when the selection is made by a different player. -/
  shuffleDeckOwner : Option PlayerId := none
  /-- Whether the actual move places the chosen cards face down. -/
  moveFaceDown : Bool := false
  /-- Put an aim counter on each arrow that entered the arsenal through this selection. -/
  loadedArrowAim : Bool := false
  /-- Owner whose banished selection returns to hand at their next end phase. -/
  banishReturnOwner : Option PlayerId := none
  /-- Permission granted to the selected card if it is moved to banished. -/
  playableDuration : Option Duration := none
  /-- Only selected cards matching this filter receive the play permission. -/
  playableFilter : CardFilter := .any
  /-- Grant this filtered permission without exposing whether the face-down card matches. -/
  faceDownPlayableFilter : Option CardFilter := none
  /-- Source and the exact number to banish before putting a random one into arsenal. -/
  randomArsenalAfterBanish : Option (ObjId × Nat) := none
  /-- Player credited with the selection effect's banishment, if specified. -/
  banishingPlayer : Option PlayerId := none
  /-- Controller and source to credit for resolving a chosen banishment. -/
  banishingSource : Option (PlayerId × ObjId) := none
  /-- Whether that permission allows the selected card to be played as though it were an instant. -/
  playAsInstant : Bool := false
  /-- Reduction in resource cost for the selected card played using this permission. -/
  resourceDiscount : Nat := 0
  /-- Cards viewed privately by the chooser independently of the selection's legal candidates. -/
  viewedCards : Option (List ObjId) := none
  /-- Pitch one chosen graveyard card using the indicated effect source and filter. -/
  graveyardPitch : Option (ObjId × CardFilter) := none
  /-- Source attack and power bonus after a card moves from graveyard to the deck. -/
  graveyardRecoveryPower : Option (ObjId × Int) := none
  /-- Resolve a pitch from these viewed cards without the ordinary selection moving them. -/
  pitchDeckPrefix : Option DeckPrefixPitchChoice := none
  /-- Reveal the selected cards privately to the chooser after selecting them, without moving them. -/
  inspectSelected : Bool := false
  /-- Source, hand owner, and limit for a later named banishment search. -/
  banishNameChoice : Option (ObjId × PlayerId × Nat) := none
  /-- The hand's owner and whether its actual discard draws a card for the chooser. -/
  discardSelection : Option (PlayerId × Bool) := none
  /-- Whether this selection grants the chooser temporary visibility of their deck. -/
  searchesDeck : Bool := true
  /-- Set the chosen card aside face down for its starting graveyard. -/
  stageStartingGraveyard : Bool := false
  /-- Fixed number of cards to draw if the selected cards actually move. -/
  drawOnSelection : Nat := 0
  /-- Draw one for each card actually moved from hand or arsenal to the owner's deck. -/
  drawForBottomedHeldCards : Bool := false
  /-- Reward bound to the source when a selected arsenal card is successfully bottomed. -/
  arsenalBottomReward : Option (ObjId × Effect) := none
  /-- Source, recipient, and token to create only after a selected card moves to the destination. -/
  tokenOnSelection : Option (PlayerId × ObjId × PlayerId × CardId) := none
  /-- Controller and source of a draw triggered by this selection. -/
  drawSource : Option (PlayerId × ObjId) := none
  /-- Controller and parameters of a shield that still needs its damage source. -/
  sourceShield : Option (ObjId × PlayerId × Nat × Bool × Option DamageKind) := none
  /-- Complete a public reveal after the specified number of hand cards is chosen. -/
  revealHandChoice : Option HandRevealSelection := none
  /-- Cards satisfying each requirement of a reveal, where one card can cover multiple groups. -/
  requiredRevealGroups : List (List ObjId) := []
  /-- Damage source instruction and recipient for the chosen Dagger order. -/
  flickDaggerOrder : Option (ObjId × PlayerId) := none
  /-- Source and current controller of the Aura token to borrow. -/
  borrowAuraFrom : Option (ObjId × PlayerId) := none
  /-- Recipient of a selection's draw when it differs from the chooser. -/
  drawRecipient : Option PlayerId := none
  /-- Source and conditional rewards for a chosen hand card actually moved into soul. -/
  soulEntryReward : Option (ObjId × SoulEntryReward) := none
  /-- Source and target for arcane damage equal to the cards actually added to hand. -/
  arcaneDamageOnHandSelection : Option (ObjId × PlayerId) := none
  /-- An extra counter for a single selected card entering the arena. -/
  entryCounter : Option CounterKind := none
  /-- Source and modifier for the card selected into arsenal until the end of this turn. -/
  arsenalEntryBonus : Option (ObjId × ArsenalEntryBonus) := none
  /-- Source and modifier for a banished hand card to put into arsenal on the next turn. -/
  delayedArsenalEntry : Option (ObjId × ArsenalEntryBonus) := none
  /-- The option alongside +1 power after an arrow was selected into arsenal. -/
  loadedArrowKeyword : Option KeywordInst := none
  /-- Keep the selected card in its deck and place it on top after any shuffle. -/
  putOnTopAfterShuffle : Bool := false
  /-- Resume a hand or arsenal effect after the chosen card is banished. -/
  banishContinuation : Option SelectionContinuation := none
  /-- Source and arcane damage when both kinds of action card are banished from one graveyard. -/
  banishedActionPairDamage : Option (ObjId × Nat) := none
  /-- Source and conditional power for a selected card that remains in banishment. -/
  banishedAttackPower : Option (ObjId × Talent × Int) := none
  /-- Source and printed modifier for the exact chosen attack card after it is banished. -/
  banishedAttackBonus : Option (ObjId × BanishedAttackBonus) := none
  /-- Grant a keyword to the source only if the effect actually recovers a card into hand. -/
  keywordOnHandMove : Option (ObjId × KeywordInst) := none
  /-- Look at the deck or order the viewed cards that remain there. -/
  bottomSelection : Option DeckBottomSelection := none
  /-- Destroy the source unless this many cards move from the specified zone to the destination. -/
  maintenancePayment : Option (ObjId × Nat × Zone) := none
  /-- The exact number of cards chosen in top-to-bottom order to put on top of the deck. -/
  topSelection : Option Nat := none
  /-- Keep the selected deck prefix in place and reorder it after selection. -/
  reorderTop : Bool := false
  /-- Also move the selected order ahead of any unselected card left in the inspected prefix. -/
  reorderSelectedOnTop : Bool := false
  /-- The looked-at deck's owner and groups of cards that share all their names (CR 9.2.2c). -/
  sameNameDeck : Option (PlayerId × List (List ObjId)) := none
  /-- At most one object per group may be selected. -/
  exclusiveGroups : List (List ObjId) := []
  /-- Completing the selection requires one object from each group. -/
  requiresOneFromEachGroup : Bool := false
  /-- Disjoint groups that cap how many selected objects may come from each group. -/
  cappedSelectionGroups : List (List ObjId × Nat) := []
  /-- Each material slot requires a distinct object, selected with all slots still satisfiable. -/
  requiredGroupedSelection : List (List ObjId) := []
  /-- Finish an optional additional play cost by revealing, preserving the cards' locations. -/
  fusion : Option FusionSelection := none
  /-- Finish an additional play cost by revealing cards with sufficient combined power. -/
  powerReveal : Option PowerRevealSelection := none
  /-- Activation layer, remaining asset cost, and exact number of cards to reserve. -/
  activationCardCost : Option (ObjId × AssetCost × Nat) := none
  /-- Confirm public targets without moving the selected cards. -/
  declarePlayTargets : Option PlayTargetDeclaration := none
  /-- This turn, cards selected into banishment return there if they would enter their owner's graveyard. -/
  rebanishOnGraveyard : Bool := false
  /-- Select which populated arsenal zone ceases to exist (CR 3.0.10c). -/
  clearArsenalOverflow : Bool := false
  /-- Continue an arsenal exchange with the selected card and the original arrow benefit. -/
  cycleArsenal : Option (ObjId × Subtype × KeywordInst) := none
  /-- Make any selected hidden Heave abilities public and queue them on confirmation. -/
  declareHeave : Bool := false
  /-- Finish playing a card by banishing selected cards as a cost. -/
  banishPayment : Option BanishPlaySelection := none
  /-- Move exactly three distinct cards satisfying a Decompose effect, or decline without moving any. -/
  decomposing : Option DecomposeSelection := none
  /-- Collect a private selection and move all selected cards after the last hero chooses. -/
  heldCardBatch : Option HeldCardBatch := none
  /-- Finish paying a play by charging the selected hand cards. -/
  chargePayment : Option (ObjId × Bool × Option Nat) := none
  /-- Source and kind of counter to add once per selection, allowing repeated choices. -/
  counterDistribution : Option CounterDistribution := none
deriving DecidableEq, Repr

/-- These selections leave the chosen objects in their current zones. -/
def DeckSearchChoice.keepsSelectedInZone (choice : DeckSearchChoice) : Bool :=
  choice.cycleArsenal.isSome || choice.declareHeave || choice.revealHandChoice.isSome || choice.sourceShield.isSome || choice.flickDaggerOrder.isSome ||
  choice.inspectSelected || choice.banishNameChoice.isSome || choice.discardSelection.isSome || choice.banishedAttackPower.isSome || choice.putOnTopAfterShuffle ||
    choice.reorderTop || choice.counterDistribution.isSome || choice.declarePlayTargets.isSome ||
    choice.heldCardBatch.isSome || choice.pitchDeckPrefix.isSome || choice.graveyardPitch.isSome || choice.borrowAuraFrom.isSome ||
    match choice.bottomSelection with
    | some (.order _) | some (.viewedTop _) => true
    | _ => false

/-- Order choices require every card; searches may fail if their completion instructions permit it. -/
def shuffleSelectionCanConfirm (selected : List ObjId) (search : Option DeckSearchChoice) : Bool :=
  search.all fun choice =>
    if let some count := choice.exactSelectionCount then
      selected.length == count || (choice.mayFail && selected.isEmpty)
    else if let some fusion := choice.fusion then
      fusion.requirement.isPaidBy (fusion.selectedMaterials selected)
    else if let some payment := choice.powerReveal then
      decide (payment.minimum ≤ payment.powerOf selected)
    else if let some (_, _, count) := choice.activationCardCost then
      if choice.mayFail then decide (selected.length ≤ count) else selected.length == count
    else if let some payment := choice.banishPayment then
      payment.accepts selected.length
    else if let some (_, count) := choice.randomArsenalAfterBanish then
      (choice.mayFail && selected.isEmpty) || selected.length == count
    else if let some plan := choice.decomposing then
      selected.isEmpty || (selected.length == 3 && plan.canComplete selected [])
    else if let some reveal := choice.revealHandChoice then
      match reveal.followUp with
      | .attackRewards _ _ => selected.length ≤ reveal.count
      | .talentCoverageAttackBonus .. =>
        (choice.mayFail && selected.isEmpty) || choice.requiredRevealGroups.all (fun group => selected.any group.contains)
      | _ => (choice.mayFail && selected.isEmpty) || selected.length == reveal.count
    else if let some (_, count, _) := choice.maintenancePayment then
      selected.length == count || (choice.mayFail && selected.isEmpty)
    else if choice.requiresOneFromEachGroup then
      (choice.mayFail && selected.isEmpty) || selected.length == choice.exclusiveGroups.length
    else if let some count := choice.topSelection then
      selected.length == count
    else match choice.bottomSelection with
    | some (.order count) => selected.length == count
    | some (.moveToBottom count) => selected.length == count || (choice.mayFail && selected.isEmpty)
    | some (.moveUpToBottom maximum) => selected.length ≤ maximum
    | _ => choice.mayFail || !selected.isEmpty

/-- Keep only choices that can still satisfy the selection's restrictions. -/
def shuffleSelectionRemaining (search : Option DeckSearchChoice) (selected candidates : List ObjId)
    (id : ObjId) : List ObjId :=
  if let some (_, limits) := (search.bind (·.counterDistribution)).bind (·.transfer) then
    candidates.filter fun donor => ((limits.lookup donor).getD 0) > (id :: selected).count donor
  else if search.any (fun choice => choice.counterDistribution.any (·.mayRepeat)) then candidates else
  let groups := (search.map (·.exclusiveGroups)).getD []
  let caps := (search.map (·.cappedSelectionGroups)).getD []
  let slots := (search.map (·.requiredGroupedSelection)).getD []
  let reserved := id :: selected
  let remaining := candidates.filter fun candidate =>
    candidate != id && !groups.any (fun group => group.contains id && group.contains candidate) &&
      caps.all (fun (group, limit) =>
        !group.contains candidate || decide (reserved.countP group.contains < limit)) &&
      (slots.isEmpty || completeGroupedSelection slots (reserved ++ candidates).eraseDups (candidate :: reserved))
  if let some choice := search.filter (fun choice => choice.declarePlayTargets.any
      (·.zone == .activationBanishedActions)) then
    let requiredAfterChoice := choice.exactSelectionCount.getD 0 - (reserved.length + 1)
    remaining.filter fun candidate =>
      hasDistinctSelection groups requiredAfterChoice (removeSelectionGroupPeers groups candidate remaining)
  else if let some (capacity, slots) := search.bind (·.weaponEquipCapacity) then
    let used := ((id :: selected).map (fun weapon => (slots.lookup weapon).getD 0)).sum
    remaining.filter fun candidate => (slots.lookup candidate).any (fun hands => decide (used + hands ≤ capacity))
  else if let some plan := search.bind (·.decomposing) then
    plan.continuations (id :: selected) remaining
  else if let some choice := search.filter (fun option => !option.requiredRevealGroups.isEmpty) then
    let uncovered := choice.requiredRevealGroups.filter (fun group => !(id :: selected).any group.contains)
    remaining.filter fun candidate => uncovered.any (·.contains candidate)
  else match search.bind (·.fusion) with
  | some fusion => fusion.continuations (id :: selected) remaining
  | none =>
    match search.bind (·.sameNameDeck) with
    | none => remaining
    | some (_, groups) => remaining.filter fun candidate =>
      groups.any fun group => (candidate :: id :: selected).all group.contains

/-- A direct deck-bottom selection preserves the order chosen by the player. -/
def shuffleSelectionPosition (search : Option DeckSearchChoice) : Pos :=
  match search with
  | none => .bottom
  | some choice => match choice.bottomSelection with
    | some (.moveToBottom _) | some (.moveUpToBottom _) => .bottom
    | _ => .top

/-- Order the actual movements so the first top selection ends up on top. -/
def shuffleSelectionMovers (search : Option DeckSearchChoice) (selected : List ObjId) : List ObjId :=
  if search.any (·.keepsSelectedInZone) then []
  else if search.any (·.topSelection.isSome) then selected
  else selected.reverse

/-- The continuation of the prevention stage of an arcane damage event (CR 6.5.1, 8.3.8). -/
inductive ArcaneDamageStep where
  /-- Select the first controller for the standard part of this damage event. -/
  | startStandard
  /-- Read the turn player's choice of the starting controller. -/
  | readStandardStarter
  /-- Apply standard choices in clockwise order, keeping unused optional replacements available. -/
  | standardGroup (first : PlayerId) (remaining : List PlayerId) (choosing : Bool := false)
      (declined : List Nat := [])
  /-- Read equipment selected for the current standard replacement before resuming that group. -/
  | chooseShatter (effect : ReplacementEffect) (first : PlayerId) (remaining : List PlayerId)
      (declined : List Nat) (candidates : List ObjId)
  /-- Apply token-creation replacements to a prevention reward before committing the damage. -/
  | rewardGroup (index : Nat) (remaining : List (PlayerId × Nat × Nat)) (count : Nat)
  /-- Read the turn player’s choice of which replacement controller begins. -/
  | readRewardStarter (index : Nat) (groups : List (PlayerId × Nat × Nat)) (count : Nat)
  /-- Read the count left after this player applied their replacements. -/
  | readRewardAmount (index : Nat) (remaining : List (PlayerId × Nat × Nat)) (choices : List Nat)
  /-- Complete damage or order another reward from the same prevention event. -/
  | finishRewardOrdering
  /-- Determine which prevention effects can still apply. -/
  | offer
  /-- Read the affected player's answer to the prevention prompt. -/
  | readChoice
  /-- Read the amount declared for a variable Arcane Barrier. -/
  | chooseBarrierAmount (effect : ReplacementEffect)
  /-- Pay the selected effect's cost before applying it. -/
  | pay (effect : ReplacementEffect)
  /-- Read another permanent chosen for destruction within the selected prevention effect. -/
  | selectPermanent (effect : ReplacementEffect) (selected : List ObjId)
deriving DecidableEq, Repr

/-- Optional additional payment offered when declaring a card (CR 5.1.3, 8.3.9). -/
inductive OptionalPlayCost where
  /-- Reserve a matching hand card for an optional discard as part of paying for play. -/
  | discardFromHand (filter : CardFilter)
  /-- Pay the adjusted costs and discard a matching card instead of the base resource cost. -/
  | discardInsteadOfResources (adjustedCost : AssetCost) (filter : CardFilter)
  /-- Reserve a matching hand card for an optional banishment as part of paying for play. -/
  | banishFromHand (filter : CardFilter)
  /-- Commit to putting one hand card on top of the deck as an additional cost. -/
  | putHandCardOnDeckTop
  /-- Commit to an optional additional cost that destroys controlled permanents. -/
  | destroyPermanents (filter : CardFilter) (count : Nat)
  /-- Add this number of resources to the announced asset cost. -/
  | resources (n : Nat)
  /-- Banish the top card of the deck after paying the assets. -/
  | boost (remaining : Nat := 1)
  /-- Choose whether to charge one card after paying resources. -/
  | charge
  /-- Reserve a matching hand card to reveal after asset payment (CR 8.3.17). -/
  | revealFromHand (filter : CardFilter)
  /-- Reserve enough effective power in hand to pay a declared reveal cost. -/
  | revealHandPower (filter : CardFilter) (minimum : Nat)
  /-- Choose whether to pay the multi-talent Fusion after paying assets. -/
  | fusion (requirement : FusionRequirement)
  /-- Replace the base resource cost with a hand-to-deck cost, retaining adjusted assets (CR 5.1.6c). -/
  | handCardInsteadOfResources (adjustedCost : AssetCost)
  /-- Replace base resources with banishment from hand while retaining other assets. -/
  | banishHandInsteadOfResources (adjustedCost : AssetCost)
  /-- Offer to remove an exact number of counters instead of paying base resources. -/
  | countersInsteadOfResources (adjusted : AssetCost) (filter : CardFilter) (kind : CounterKind) (count : Nat)
  /-- Offer one alternative destruction payment, retaining the later available alternatives. -/
  | permanentsInsteadOfResources (adjustedCost : AssetCost) (filter : CardFilter) (count : Nat)
      (remaining : List (CardFilter × Nat)) (discardAlternative : Option CardFilter := none)
  /-- Waive the card's base resource cost by declaring Rune Gate (CR 8.3.27). -/
  | runeGate (adjustedCost : AssetCost)
  /-- Use a banished-zone play permission that waives base resources. -/
  | waiveBanishedResources (adjustedCost : AssetCost)
  /-- Waive a weapon activation's base resources, or continue with its printed payment choices. -/
  | waiveWeaponBaseResources (adjustedCost : AssetCost) (otherChoices : List (CardFilter × Nat))
deriving DecidableEq, Repr

/-- Check an X declaration. An optional cost can be declined without choosing a value. -/
def validVariableResources (limit : Nat) (optional : Bool) (amount : Option Nat)
    (allowed : Option (List Nat) := none) : Bool :=
  match amount with
  | none => optional
  | some value => decide (value ≤ limit) && allowed.all (·.contains value)

/-- The pending optional resource payment of a resolving effect. -/
structure EffectResourcePayment where
  /-- Player paying for the resolving instruction. -/
  payer : PlayerId
  /-- Controller of the originating effect, who may differ from the payer. -/
  controller : PlayerId
  /-- Source for any effect contingent on non-payment. -/
  source : ObjId
  /-- Whether the source was played from arsenal. -/
  fromArsenal : Bool
  /-- Numeric bindings available to the contingent effect. -/
  env : List (VarId × Int)
  /-- Generic resource cost. -/
  amount : Nat
  /-- Instruction to resolve after the offer is declined. -/
  otherwise : Effect
  /-- Resolve this instruction only after the resource cost is paid. -/
  whenPaid : Effect := .nop
  /-- A hand card needed for the effect's other costs, unavailable for pitching. -/
  reservedHandCard : Option ObjId := none
deriving DecidableEq, Repr

/-- Continuation and original dice count for a single six-sided roll event. -/
structure Die6Roll where
  /-- Hero instructed to roll the dice. -/
  controller : PlayerId
  /-- Source of the resolving effect. -/
  source : ObjId
  /-- Whether the source was played from arsenal. -/
  fromArsenal : Bool
  /-- Variables carried through the resolving effect. -/
  env : List (VarId × Int)
  /-- Variable bound to the final kept face. -/
  bindVar : VarId
  /-- Effect selected by the final kept face. -/
  branches : DieBranchList
  /-- Effect to resolve after the selected branch. -/
  continuation : Effect
  /-- Additional dice already added to this roll event by replacement effects. -/
  extraDice : Nat
deriving DecidableEq, Repr

/-- Continuation after an effect's controller chooses who a card will defend (CR 7.0.5d). -/
inductive DefendingRecipientChoice where
  /-- Assign the selected cards to the separate defense groups before moving them. -/
  | cards (owner : PlayerId) (selected unassigned : List ObjId) (drawSame : Bool) (search : DeckSearchChoice)
  /-- Add the resolving effect's equipment to the chosen defense group. -/
  | equipment (source : ObjId) (fromArsenal : Bool) (env : List (VarId × Int)) (more : List Effect)
deriving DecidableEq, Repr

/-- Instructions that follow a pitch performed during an effect's resolution. -/
structure PitchEffectResume where
  /-- The zone that still holds the card while the player chooses a replacement. -/
  origin : ZoneKind
  /-- The controller of the resolving effect. -/
  controller : PlayerId
  /-- The object whose ability required the pitch. -/
  source : ObjId
  /-- Whether the effect's source card was played from arsenal. -/
  fromArsenal : Bool
  /-- Bound variables for the rest of the resolving effect. -/
  env : List (VarId × Int)
  /-- Instructions that always follow a completed pitch. -/
  onSuccess : Effect := .nop
  /-- Instructions to continue if the card cannot be pitched. -/
  onFailure : Effect := .nop
  /-- An additional instruction when the pitched face satisfies a condition. -/
  reward : Option (CardFilter × Effect) := none
deriving DecidableEq, Repr

/-- Return from a pitch replacement to the payment or effect that requested it. -/
inductive PitchReplacementResume where
  /-- Continue paying for an announced card with its chosen mode and cost. -/
  | play (layer : ObjId) (fromArsenal : Bool) (mode : Option Nat) (cost : AssetCost)
  /-- Continue paying for the prevention effect already in progress. -/
  | prevention
  /-- Finish one pitch inside a resolving card or ability and continue its instructions. -/
  | effect (plan : PitchEffectResume)
deriving DecidableEq, Repr

/-- Allow rollback only for an announcement whose remaining costs are being paid. -/
def PitchReplacementResume.canCancel : PitchReplacementResume → Bool
  | .play .. => true
  | .prevention | .effect _ => false

/-- The effect may pitch from a zone other than the player's hand. -/
def PitchReplacementResume.origin : PitchReplacementResume → ZoneKind
  | .effect plan => plan.origin
  | .play .. | .prevention => .hand

/-- Continuation stack frame: either a decision frame waiting for `step`, or a work frame
advanced automatically by `microStep` (design.md §6.2). -/
inductive Frame where
  /-- Chance decision: pick which player chooses who goes first (CR 4.1.3). -/
  | chanceFirstPlayer
  /-- Player decision: `chooser` selects who takes the first turn (CR 4.1.3). -/
  | chooseFirstPlayer (chooser : PlayerId)
  /-- Player decision: `p` incrementally configures armor, weapons, and deck from inventory
  (CR 4.1.4). -/
  | chooseLoadout (p : PlayerId)
  /-- Work frame: simultaneously reveal all non-Cloaked equipped cards in the arena (CR 4.1.4). -/
  | revealLoadouts
  /-- Chance decision: shuffle the contents of zone `z` (CR 4.1.5). -/
  | chanceShuffle (z : Zone)
  /-- Shuffle only the initial portion of a zone. -/
  | chanceShufflePrefix (z : Zone) (count : Nat)
  /-- Work frame: schedule opening Intellect draws for all players in turn order (CR 4.1.6). -/
  | openingDraws
  /-- Work frame: player `p` draws `n` cards one by one (CR 4.1.6, 4.4.3f). -/
  | draw (p : PlayerId) (n : Nat)
  /-- Work frame: begin the next turn for the next player in `turnOrder` (CR 4.0). -/
  | beginTurn
  /-- Work frame: Start Phase processing for turn-player `tp` (CR 4.2). -/
  | startPhaseWork (tp : PlayerId)
  /-- Work frame: Action Phase start, granting `tp` 1 AP and priority (CR 4.3.2). -/
  | actionPhaseStart (tp : PlayerId)
  /-- Player decision: `p` holds priority after `passCount` consecutive passes (CR 1.11, 4.3.3). -/
  | priority (p : PlayerId) (passCount : Nat)
  /-- Player decision: declare mode index for modal card `layerId` during play (CR 5.1.2a). -/
  | chooseMode (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool) (modeCount : Nat)
      (cost : AssetCost)
  /-- Player decision: choose an attack's recipient before paying (CR 1.4.5). -/
  | chooseAttackRecipient (p : PlayerId) (layer : ObjId) (candidates : List AttackTarget)
      (canFinish : Bool := false)
  /-- Player decision: order damage to several attack targets of one player (CR 7.5.2c). -/
  | chooseCombatDamageOrder (p : PlayerId) (candidates : List AttackTarget)
  /-- Player decision: choose which attack target a card will defend for an effect (CR 7.0.5d). -/
  | chooseDefendingRecipient (p : PlayerId) (candidates : List AttackTarget) (choice : DefendingRecipientChoice)
  /-- Player decision: declare a hero target for a card before paying for it (CR 5.1.4a). -/
  | choosePlayHero (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool) (modeIdx : Option Nat)
      (cost : AssetCost)
  /-- Player decision: choose the card-layer's weapon target before paying (CR 5.1.4a). -/
  | choosePlayWeapon (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool) (modeIdx : Option Nat)
      (cost : AssetCost) (candidates : List ObjId)
  /-- Work frame: calculate/pay asset costs for `layerId`, prompting pitch or rolling back (CR 5.1.5, 5.1.6). -/
  | playPayCost (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool) (modeIdx : Option Nat)
      (cost : AssetCost)
  /-- Work frame: pay the random-discard cost from the ordered hand and complete play
  (CR 5.1.9, 5.1.10). -/
  | payRandomDiscard (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
      (modeIdx : Option Nat) (count : Nat)
  /-- Work frame: banish the sampled cards and complete payment (CR 5.1.8). -/
  | payRandomBanish (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
      (modeIdx : Option Nat) (count : Nat) (fromHand : Bool)
  /-- Player decision: pitch a card from hand while paying `cost`, or cancel play (CR 1.14.3, 5.1.6). -/
  | choosePitch (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool) (modeIdx : Option Nat)
      (cost : AssetCost)
  /-- Player decision: declare an optional additional or alternative cost (CR 5.1.3). -/
  | chooseOptionalPlayCost (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
      (modeIdx : Option Nat) (cost : AssetCost) (extra : OptionalPlayCost)
  /-- Player decision: declare X for a variable resource cost (CR 5.1.3a). -/
  | chooseVariableResources (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
      (modeIdx : Option Nat) (cost : AssetCost) (limit : Nat) (optional : Bool := true)
      (allowed : Option (List Nat) := none)
  /-- Player decision: declare an optional banish cost before paying assets (CR 5.1.3, 5.1.6). -/
  | chooseGraveyardCost (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
      (modeIdx : Option Nat) (cost : AssetCost) (candidates : List ObjId)
  /-- Player decision: pay the additional cost by choosing a card from hand (CR 5.1.9). -/
  | chooseHandCardCost (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
      (modeIdx : Option Nat) (cost : HandCardCost)
  /-- Player decision: declare the permanents to destroy for an additional cost (CR 5.1.5). -/
  | choosePermanentCost (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
      (modeIdx : Option Nat) (cost : AssetCost) (remaining : Nat)
      (candidates selected : List ObjId)
  /-- Work frame: begin resolving the top layer of the stack LIFO (CR 5.3). -/
  | resolveStack
  /-- Work frame: finish resolving `layerId` (Go Again +1 AP, move to graveyard/arena, priority to active) (CR 5.3.4, 5.3.5). -/
  | finishResolve (layerId : ObjId)
  /-- Work frame: advance the Combat Chain to `step` for attack object `atkId` (CR 7.1-7.7). -/
  | combatStep (step : CombatStep) (atkId : ObjId)
  /-- Return permanents and clear the chain after its close-time layers resolve (CR 7.7.5). -/
  | finishCombatClose
  /-- Player decision: defending player `defender` incrementally picks defending cards from hand
  and/or equipment during Defend Step (CR 7.3). -/
  | defendPick (defender : PlayerId)
  /-- Work frame: run Game State Process to fixed point before granting priority (CR 1.10.2). -/
  | gameStateProcess
  /-- Work frame: 1-step effect IR interpreter continuation (CR 1.7, 6.0). -/
  | run (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool) (env : List (VarId × Int))
      (todo : List Effect)
  /-- Player decision: answer `"you may body; if you do, ifDone"` (I18). -/
  | chooseMay (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool) (env : List (VarId × Int))
      (body ifDone : Effect)
  /-- Player decision: choose 1 branch from `Effect.chooseOne` (CR 1.7). -/
  | chooseModal (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool) (env : List (VarId × Int))
      (modes : List Effect) (chooser : Option PlayerId := none)
  /-- Chance selects one outcome from an equally likely list of effects. -/
  | chanceEffect (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool) (env : List (VarId × Int))
      (outcomes : List Effect)
  /-- Chance decision: roll the next die. Keep individual faces until rerolls are settled. -/
  | chanceDie6 (batch : Die6Roll) (extra : Nat) (rolled : List Nat)
      (rerolls : Option (List (PlayerId × ObjId)) := none)
  /-- The turn-player chooses where clockwise outcome replacement starts (CR 6.5.2). -/
  | chooseDieRerollStart (turnPlayer : PlayerId) (batch : Die6Roll) (rolled : List Nat)
      (sources : List (PlayerId × ObjId))
  /-- Choose a reroll replacement you control, or keep the current roll (CR 8.5.28). -/
  | chooseDieReroll (player : PlayerId) (batch : Die6Roll) (rolled : List Nat)
      (sources : List ObjId) (later : List (PlayerId × ObjId))
  /-- Player decision: pick a card from hand to place into the deck at `pos`. -/
  | chooseHandToDeck (p : PlayerId) (pos : DeckPos)
  /-- Player selects cards before discarding them together (CR 8.5.5). -/
  | chooseDiscard (p : PlayerId) (remaining : Nat) (candidates selected : List ObjId)
      (resume : Option SelectionContinuation := none)
  /-- Player selects cards for a single shuffle effect. Cards move when the selection is confirmed. -/
  | chooseShuffleCards (p : PlayerId) (remaining : Nat) (candidates selected : List ObjId)
      (drawSame : Bool) (search : Option DeckSearchChoice := none)
  /-- Work frame: expose up to `n` cards for `Opt` for player `p` (CR 8.5.22). -/
  | optStep (p : PlayerId) (n : Nat)
  /-- Player decision: place any remaining viewed card. The first `topCount` deck cards
  have already been placed in their chosen top order (CR 8.5.22). -/
  | chooseOpt (p : PlayerId) (cardId : ObjId) (others : List ObjId := [])
      (topCount : Nat := 0) (bottomCount : Nat := 0)
  /-- Work frame: End Phase start, scheduling Arsenal, Pitch return, and cleanup (CR 4.4). -/
  | endPhaseStart (tp : PlayerId)
  /-- Work frame: check arsenal eligibility after end-phase triggers have resolved (CR 4.4.3b). -/
  | endPhaseArsenal (tp : PlayerId)
  /-- Player decision: `tp` may put 1 card from hand face-down into an empty arsenal (CR 4.4.3b). -/
  | chooseArsenal (tp : PlayerId)
  /-- Work frame: check if player `p` has cards in pitch zone to return to deck bottom (CR 4.4.3c). -/
  | returnPitch (p : PlayerId)
  /-- Player decision: `p` picks one card from pitch zone to place on deck bottom (CR 4.4.3c). -/
  | choosePitchOrder (p : PlayerId)
  /-- Work frame: untap permanents, clear all asset pools, and draw up to Intellect (CR 4.4.3d, 4.4.3e, 4.4.3f). -/
  | endTurnCleanup (tp : PlayerId)
  /-- Work frame: expire turn effects after all end-phase draws (CR 4.4.4). -/
  | endTurnFinish
  /-- Work frame: flush pending triggered abilities onto the stack via turn-player start choice (CR 6.6.6b). -/
  | flushTriggers
  /-- Player decision: turn-player picks which player begins stacking simultaneous triggers (CR 6.6.6b). -/
  | chooseTriggerStart (turnPlayer : PlayerId)
  /-- Player decision: player `p` picks one of their pending triggers to stack, then passes clockwise
  to `remainingPlayers` (CR 6.6.6b). -/
  | chooseTriggerOrder (p : PlayerId) (remainingPlayers : List PlayerId)
  /-- Player decision: declare the selected trigger's mode before putting it on the stack. -/
  | chooseTriggerMode (p : PlayerId) (remainingPlayers : List PlayerId) (trigger : PendingTrigger)
  /-- Player decision: declare exactly the required graveyard targets for the chosen trigger. -/
  | chooseTriggerGraveyard (p : PlayerId) (remainingPlayers : List PlayerId) (trigger : PendingTrigger)
      (remaining : Nat) (candidates selected : List ObjId)
  /-- Player decision: affected player selects a replacement effect ID (or `none` if optional)
  at `stage` (CR 6.5.1). -/
  | chooseReplacement (affected : PlayerId) (stage : ReplacementStage) (candidates : List Nat)
      (canDecline : Bool)
  /-- Choose the first resource replacement for one pitch (CR 6.5.1). -/
  | choosePitchResourceReplacement (payer : PlayerId) (card : ObjId) (sources : List ObjId)
      (resume : PitchReplacementResume)
  /-- The turn-player chooses the first affected player to apply replacements (CR 6.5.2). -/
  | chooseDamageOrder (turnPlayer controller : PlayerId) (source : ObjId)
      (damages : List (PlayerId × Nat)) (kind : DamageKind := .arcane)
  /-- Work: offer damage prevention, apply a choice, or settle its payment. -/
  | arcaneDamage (target : PlayerId) (effects : List ReplacementEffect) (damage : ReplacementState)
      (step : ArcaneDamageStep) (combatAttack : Option ObjId := none)
  /-- Decision: pitch a card to pay for the chosen prevention effect (CR 1.14.3). -/
  | choosePreventionPitch (p : PlayerId)
  /-- Decision: pay to avoid the alternative instruction during resolution (CR 1.14.3). -/
  | chooseEffectPayment (payment : EffectResourcePayment)
  /-- Work: pay from the pool or ask the paying player to pitch. -/
  | payEffectResources (payment : EffectResourcePayment)
  /-- Announce the required public object target before paying for a play (CR 5.1.4a). -/
  | choosePlayObject (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
      (modeIdx : Option Nat) (cost : AssetCost) (candidates : List ObjId)
  /-- Choose which opponent receives the resolving Affliction (CR 8.2.11c). -/
  | chooseAfflictionController (p : PlayerId) (layerId : ObjId) (candidates : List PlayerId)
deriving DecidableEq, Repr

/-- Whether a frame is an automatic work frame processed by `microStep`. -/
def Frame.isWork : Frame → Bool
  | .revealLoadouts => true
  | .openingDraws => true
  | .draw _ _ => true
  | .beginTurn => true
  | .startPhaseWork _ => true
  | .actionPhaseStart _ => true
  | .playPayCost _ _ _ _ _ => true
  | .payRandomDiscard _ _ _ _ _ | .payRandomBanish _ _ _ _ _ _ => true
  | .resolveStack => true
  | .finishResolve _ => true
  | .combatStep _ _ | .finishCombatClose => true
  | .gameStateProcess => true
  | .run _ _ _ _ _ => true
  | .optStep _ _ => true
  | .endPhaseStart _ => true
  | .endPhaseArsenal _ => true
  | .returnPitch _ => true
  | .endTurnCleanup _ => true
  | .endTurnFinish => true
  | .flushTriggers => true
  | .arcaneDamage _ _ _ _ _ => true
  | .payEffectResources _ => true
  | _ => false

/-- Acknowledge a private observation before the next game event, leaving the cards in place (CR 8.5.11). -/
def acknowledgePrivateCards (player : PlayerId) (ids : List ObjId) : List Frame :=
  let view : DeckSearchChoice := {
    destination := .player player .deck, reveal := false, mayFail := true,
    shuffleAfter := false, searchesDeck := false, viewedCards := some ids }
  if ids.isEmpty then [] else [.chooseShuffleCards player 0 [] [] false (some view)]

end Fab

end
