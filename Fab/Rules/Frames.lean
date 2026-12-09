module

public import Fab.Rules.Move
public import Fab.Rules.Reorder
public import Fab.Rules.Objects
public import Fab.Rules.Interp
public import Fab.Rules.Combat
public import Fab.Rules.CombatKeywords
public import Fab.Rules.Upf
public import Fab.Rules.Advanced
public import Fab.Rules.Actions.Draw
public import Fab.Rules.Actions.Pitch
public import Fab.Tournament.Loop

/-!
# Frame transitions and automatic work (`microStep`)

Implements applying player/chance answers (`applyFrame`, `applyAction`) and single-step
automatic work (`microStep`) for:
- Start-of-Game Procedure (CR 4.1)
- Turn structure: Start Phase (CR 4.2), Action Phase (CR 4.3), End Phase (CR 4.4)
- End-of-turn procedure: optional Arsenal placement (CR 4.4.3b), Pitch-to-deck-bottom ordering
  (CR 4.4.3c), untap (CR 4.4.3d), clearing all asset pools (CR 4.4.3e), and Intellect refill
  with Turn 1 both-player draw (CR 4.4.3f)
- Concession (CR 4.5)
-/

@[expose] public section

namespace Fab

/-- Clockwise turn order starting from `first` among `n` seated players (CR 4.1.3). -/
def clockwiseFrom (n : Nat) (first : PlayerId) : List PlayerId :=
  (List.range n).map fun i => ⟨(first.n + i) % n⟩

/-- Next player clockwise after `p` in `turnOrder`. Defaults to `p` if `turnOrder` is empty. -/
def nextInOrder (order : List PlayerId) (p : PlayerId) : PlayerId :=
  match order.idxOf? p with
  | none => order.headD p
  | some idx =>
    if order.isEmpty then p
    else order.getD ((idx + 1) % order.length) p

/-- Whether the hero permits a deck card to start in the arena (CR 4.1.5b). -/
def setupPermanentAllowed (s : GameState) (p : PlayerId) (card : CardDef) : Bool :=
  card.isDeckCard && ((s.zone (.player p .hero)).head?.bind s.objectFace?).any (fun hero =>
    hero.abilities.any fun
      | .setupPermanent filter => cardFaceMatches filter card.front
      | _ => false)

/-- Whether another card can be selected for the starting deck (CR 4.1.4). -/
def loadoutDeckHasRoom (s : GameState) (p : PlayerId) : Bool :=
  match s.config.startingDeckSize with
  | .exact maxSize =>
    (s.zone (.player p .deck)).length + (s.zone (.player p .permanent)).length < maxSize
  | .atLeast _ => true

/-- Determine the target arena zone when player `p` equips card `id` from inventory during
Start-of-Game loadout, or `none` if `id` cannot be legally equipped right now (CR 4.1.4). -/
def loadoutEquipDest? (s : GameState) (p : PlayerId) (id : ObjId) : Option Zone :=
  if id ∈ s.zone (.player p .inventory) then
    match s.cardDefOf? id with
    | none => none
    | some c =>
      if c.isEvoDeckEquipment then none else
      match c.equipSlot? with
      | some .head =>
        if (s.zone (.player p .head)).isEmpty then some (.player p .head) else none
      | some .chest =>
        if (s.zone (.player p .chest)).isEmpty then some (.player p .chest) else none
      | some .arms =>
        if (s.zone (.player p .arms)).isEmpty then some (.player p .arms) else none
      | some .legs =>
        if (s.zone (.player p .legs)).isEmpty then some (.player p .legs) else none
      | none =>
        if s.canEquipInWeaponZone p c then some (.player p .weapon)
        else if c.isEquipment && c.front.keywords.contains .modular then
          if (s.zone (.player p .head)).isEmpty then some (.player p .head)
          else if (s.zone (.player p .chest)).isEmpty then some (.player p .chest)
          else if (s.zone (.player p .arms)).isEmpty then some (.player p .arms)
          else if (s.zone (.player p .legs)).isEmpty then some (.player p .legs)
          else none
        else if (s.zone (.player p .permanent)).isEmpty && loadoutDeckHasRoom s p &&
            setupPermanentAllowed s p c then
          some (.player p .permanent)
        else
          none
  else
    none

/-- Whether player `p` may move `id` from inventory to their starting deck during loadout
(CR 4.1.4). -/
def loadoutCanAddDeck (s : GameState) (p : PlayerId) (id : ObjId) : Bool :=
  if id ∈ s.zone (.player p .inventory) then
    match s.cardDefOf? id with
    | some c => c.isDeckCard && loadoutDeckHasRoom s p
    | none => false
  else
    false

/-- Whether player `p` has enough cards in their starting deck to finish loadout for the
configured format (CR 4.1.4). -/
def loadoutCanFinish (s : GameState) (p : PlayerId) : Bool :=
  let deckSize := (s.zone (.player p .deck)).length + (s.zone (.player p .permanent)).length
  decide (s.config.startingDeckSize.Satisfied deckSize)

/-- Effective hero intellect of player `p`, defaulting to 4 if absent (CR 2.4, 4.1.6). -/
def GameState.intellectOf (s : GameState) (p : PlayerId) : Nat :=
  let hero := (s.heroZoneObjects p).head?.bind s.characteristics
  clampNonNeg ((hero.bind (·.intellect)).getD 4)

/-- How many cards player `p` needs to draw to refill up to their hero's Intellect
(0 if already at or above Intellect) (CR 4.4.3f). -/
def GameState.refillCount (s : GameState) (p : PlayerId) : Nat :=
  s.intellectOf p - (s.zone (.player p .hand)).length

/-- Flip a single object face-up if it does not have `Cloaked` (CR 4.1.4). -/
def revealObject (db : CardDB) (o : Object) : Object :=
  let isCloaked :=
    match o.kind.cardId? with
    | some cid =>
      match db.find? cid with
      | some c => c.front.keywords.contains .cloaked
      | none => false
    | none => false
  if isCloaked then o else { o with faceDown := false }

/-- `revealObject` preserves `kind`. -/
theorem revealObject_kind (db : CardDB) (o : Object) :
    (revealObject db o).kind = o.kind := by
  unfold revealObject
  dsimp only
  split <;> (try split) <;> (try split) <;> rfl

/-- `revealObject` preserves `owner`. -/
theorem revealObject_owner (db : CardDB) (o : Object) :
    (revealObject db o).owner = o.owner := by
  unfold revealObject
  dsimp only
  split <;> (try split) <;> (try split) <;> rfl

/-- All equipped objects and selected starting permanents across all players. -/
def loadoutArenaIds (s : GameState) : List ObjId :=
  (allPlayers s.playerCount).flatMap fun p =>
    s.zone (.player p .head) ++ s.zone (.player p .chest) ++
    s.zone (.player p .arms) ++ s.zone (.player p .legs) ++
    s.zone (.player p .weapon) ++ s.zone (.player p .permanent)

/-- Preserve a selected loadout object's facing if another source gives it Cloaked. -/
def revealLoadoutObject (db : CardDB) (keepFaceDown : Bool) (o : Object) : Object :=
  if keepFaceDown then o else revealObject db o

/-- Simultaneously reveal the loadout across all players (CR 4.1.4, 4.1.6). -/
def revealAllLoadouts (s : GameState) : GameState :=
  let objs' := (loadoutArenaIds s).foldl (fun m id =>
    match m[id.n]? with
    | some o => m.insert id.n (revealLoadoutObject s.cards (s.equipmentEquipsFaceDown id) o)
    | none => m) s.objects
  { s with objects := objs' }

/-- Helper lemma: updating existing entries in `objects` via `foldl` preserves key membership,
`kind`, and `owner`. -/
theorem foldl_reveal_preserves (db : CardDB) (keepFaceDown : ObjId → Bool)
    (ids : List ObjId) (m : Std.ExtTreeMap Nat Object) :
    let m' := ids.foldl (fun acc id =>
      match acc[id.n]? with
      | some o => acc.insert id.n (revealLoadoutObject db (keepFaceDown id) o)
      | none => acc) m
    (∀ (k : Nat), k ∈ m' ↔ k ∈ m) ∧
    (∀ (k : Nat), (m'[k]?).map Object.kind = (m[k]?).map Object.kind) ∧
    (∀ (k : Nat), (m'[k]?).map Object.owner = (m[k]?).map Object.owner) := by
  induction ids generalizing m with
  | nil => exact ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩
  | cons id rest ih =>
    dsimp only [List.foldl_cons]
    cases hg : m[id.n]? with
    | none => exact ih m
    | some o =>
      dsimp only
      have hin : id.n ∈ m := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [hg]; rfl)
      have hstep := ih (m.insert id.n (revealLoadoutObject db (keepFaceDown id) o))
      have kind : (revealLoadoutObject db (keepFaceDown id) o).kind = o.kind := by
        unfold revealLoadoutObject
        split
        · rfl
        · exact revealObject_kind db o
      have owner : (revealLoadoutObject db (keepFaceDown id) o).owner = o.owner := by
        unfold revealLoadoutObject
        split
        · rfl
        · exact revealObject_owner db o
      refine ⟨?_, ?_, ?_⟩
      · intro k
        rw [hstep.1 k]
        simp only [Std.ExtTreeMap.mem_insert, Nat.compare_eq_eq]
        constructor
        · rintro (rfl | hk); exact hin; exact hk
        · intro hk; exact Or.inr hk
      · intro k
        rw [hstep.2.1 k]
        by_cases hk : id.n = k
        · subst hk
          simp only [Std.ExtTreeMap.getElem?_insert, Nat.compare_eq_eq, ↓reduceIte, hg,
            Option.map_some, kind]
        · simp only [Std.ExtTreeMap.getElem?_insert, Nat.compare_eq_eq, hk, ↓reduceIte]
      · intro k
        rw [hstep.2.2 k]
        by_cases hk : id.n = k
        · subst hk
          simp only [Std.ExtTreeMap.getElem?_insert, Nat.compare_eq_eq, ↓reduceIte, hg,
            Option.map_some, owner]
        · simp only [Std.ExtTreeMap.getElem?_insert, Nat.compare_eq_eq, hk, ↓reduceIte]

/-- `revealAllLoadouts` preserves `WF`. -/
theorem revealAllLoadouts_wf {s : GameState} (hwf : s.WF) :
    (revealAllLoadouts s).WF := by
  unfold revealAllLoadouts
  exact GameState.WF.congr_mem hwf rfl
    (foldl_reveal_preserves s.cards s.equipmentEquipsFaceDown (loadoutArenaIds s) s.objects).1 rfl rfl

/-- `revealAllLoadouts` preserves `OwnerOk`. -/
theorem revealAllLoadouts_ownerOk {s : GameState} (hok : s.OwnerOk) :
    (revealAllLoadouts s).OwnerOk := by
  refine ⟨fun p k hk id hid o hobj => ?_⟩
  have hown := (foldl_reveal_preserves s.cards s.equipmentEquipsFaceDown (loadoutArenaIds s) s.objects).2.2 id.n
  change (revealAllLoadouts s).objects[id.n]? = some o at hobj
  have hzone : (revealAllLoadouts s).zone (.player p k) = s.zone (.player p k) := rfl
  rw [hzone] at hid
  unfold revealAllLoadouts at hobj
  dsimp only at hobj
  rw [hobj] at hown
  cases hg : s.objects[id.n]? with
  | none => rw [hg] at hown; simp at hown
  | some o0 =>
    rw [hg] at hown
    simp only [Option.map_some, Option.some.injEq] at hown
    rw [hown]
    exact hok.owner p k hk id hid o0 hg

/-- `revealAllLoadouts` preserves `physIds` (I1). -/
theorem revealAllLoadouts_physIds (s : GameState) :
    (revealAllLoadouts s).physIds = s.physIds := by
  unfold GameState.physIds
  have hids : (revealAllLoadouts s).zoneIds = s.zoneIds := rfl
  rw [hids]
  apply filterMap_congr_mem
  intro id _
  have hk := (foldl_reveal_preserves s.cards s.equipmentEquipsFaceDown (loadoutArenaIds s) s.objects).2.1 id.n
  simp only [GameState.obj?, revealAllLoadouts]
  cases h1 : ((loadoutArenaIds s).foldl (fun m id =>
      match m[id.n]? with
      | some o => m.insert id.n (revealLoadoutObject s.cards (s.equipmentEquipsFaceDown id) o)
      | none => m) s.objects)[id.n]? with
  | none =>
    rw [h1] at hk
    cases h2 : s.objects[id.n]? with
    | none => rfl
    | some o2 => rw [h2] at hk; simp at hk
  | some o1 =>
    rw [h1] at hk
    cases h2 : s.objects[id.n]? with
    | none => rw [h2] at hk; simp at hk
    | some o2 =>
      rw [h2] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      simp [hk]

/-- Turn-player selected for turn index `turnIdx` (0-based before increment) from `turnOrder`. -/
def turnPlayerAt (order : List PlayerId) (turnIdx : Nat) : PlayerId :=
  if order.isEmpty then ⟨0⟩
  else order.getD (turnIdx % order.length) ⟨0⟩

/-- Standard frame sequence for a single turn of turn-player `tp`: Start Phase → Action Phase →
End Phase (CR 4.2-4.4). -/
def turnFrames (tp : PlayerId) : List Frame :=
  [.startPhaseWork tp, .actionPhaseStart tp, .endPhaseStart tp]

/-- Draw frames scheduled during End Phase cleanup (CR 4.4.3f):
- On Turn 1 (first turn of the game), **all** players draw up to their hero's Intellect.
- On Turn ≥ 2, **only** the turn-player `tp` draws up to their hero's Intellect. -/
def endPhaseDrawFrames (s : GameState) (tp : PlayerId) : List Frame :=
  let targets := if s.turn = 1 then s.turnOrder else [tp]
  targets.map fun q => Frame.draw q (s.refillCount q)

/-- The acting player can observe their own card reserved for an activation's separate cost. -/
def selectedActivationBottomCard (s : GameState) (payer : PlayerId) (layerId : ObjId) : Option ObjId :=
  (s.layerMeta.get? layerId.n).bind fun info =>
    if info.controller == payer then info.activationHandCard else none

/-- Cards the payer reserved for the additional discard cost of an activation. -/
def selectedActivationCostCards (s : GameState) (payer : PlayerId) (layerId : ObjId) : List ObjId :=
  ((s.layerMeta.get? layerId.n).filter (·.controller == payer) |>.map (·.activationCostCards)).getD []

/-- Keep a card reserved while pitching the assets for its activation. -/
def paymentSource? (s : GameState) (payer : PlayerId) (layerId : ObjId) : Option ObjId :=
  (selectedActivationBottomCard s payer layerId).orElse fun _ => (s.obj? layerId).bind fun layer =>
    match layer.kind with
    | .layer source _ _ false => some source
    | _ => none

/-- Find hand cards that contribute to a declared Fusion, ignoring a possible pitch (CR 8.3.17). -/
def fusionMaterials (s : GameState) (p : PlayerId) (requirement : FusionRequirement)
    (excluded : Option ObjId := none) : List FusionMaterial :=
  (s.zone (.player p .hand)).filterMap fun id => do
    if excluded == some id then none else
      let face ← s.objectFace? id
      let tags := (requirement.talents.eraseDups).filter fun tag => face.supertypes.contains (.talent tag)
      if tags.isEmpty then none else some (id, tags)

/-- Eligible hand cards with live power for a reveal cost, ignoring a possible pitch. -/
def powerRevealMaterials (s : GameState) (p : PlayerId) (filter : CardFilter)
    (excluded : Option ObjId := none) : List (ObjId × Nat) :=
  (s.zone (.player p .hand)).filterMap fun id => do
    if excluded == some id || !(s.objectFace? id).any (cardFaceMatches filter) then none
    else (s.characteristics id).map fun card => (id, (card.power.getD 0).toNat)

/-- Mandatory random banishment that is paid after the card's asset-costs (CR 5.1.7, 5.1.8). -/
def randomBanishPlayCost? (card : CardDef) : Option (Nat × Bool) :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .banishRandom count fromHand, optional := false, cond := none }], .. } =>
    some (count, fromHand)
  | _ => none

/-- The source and bounds of a mandatory unfiltered banishment cost. -/
def selectedBanishPlayCost? (card : CardDef) : Option (Bool × Nat × Option Nat) :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .banishCardsFromSoul count, optional := false, cond := none }], .. } =>
    some (true, count, some count)
  | some { extraCosts := [{ cost := .banishChosenCardsFromSoul, optional := false, cond := none }], .. } =>
    some (true, 1, none)
  | some { extraCosts := [{ cost := .banishFromGraveyard filter count, optional := false, cond := none }], .. } =>
    if filter == CardFilter.any then some (false, count, some count) else none
  | _ => none

/-- The filter for a graveyard payment whose size is the chosen value of X. -/
def variableGraveyardBanishCost? (card : CardDef) : Option CardFilter :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .banishVariableFromGraveyard filter, optional := false, cond := none }], .. } =>
    some filter
  | _ => none

/-- Public graveyard cards eligible to pay an X banishment cost. -/
def variableGraveyardBanishChoices (s : GameState) (p : PlayerId) (filter : CardFilter) : List ObjId :=
  (s.faceUpGraveyardContents p).filter (matchesPublicCombatCard s filter)

/-- A card with a mandatory banishment cost can be announced only when it can be paid. -/
def hasSelectedBanishPlayCost (s : GameState) (p : PlayerId) (card : CardDef) : Bool :=
  (selectedBanishPlayCost? card).all fun (fromSoul, count, _) =>
    decide (count ≤ (if fromSoul then s.zone (.player p .soul) else s.faceUpGraveyardContents p).length)

/-- Whether the play permits charging multiple cards with one selection. -/
def hasRepeatableChargeCost (card : CardDef) : Bool :=
  card.front.playEffect.any (·.extraCosts == [{ cost := .chargeAnyNumber, optional := true }])

/-- The player's zone from which a random additional cost selects cards. -/
def randomBanishCostZone (p : PlayerId) (fromHand : Bool) : Zone :=
  .player p (if fromHand then .hand else .graveyard)

/-- Random graveyard costs select only public cards even in the presence of Watery Grave. -/
def randomBanishCostCards (s : GameState) (p : PlayerId) (fromHand : Bool) : List ObjId :=
  if fromHand then s.zone (.player p .hand) else s.faceUpGraveyardContents p

/-- The cost remains payable after removing the play or pitch card from its zone. -/
def canReserveRandomBanishCost (s : GameState) (p : PlayerId) (excluded : ObjId)
    (card : CardDef) : Bool :=
  (randomBanishPlayCost? card).all fun (count, fromHand) =>
    decide (count ≤ ((randomBanishCostCards s p fromHand).filter (· != excluded)).length)

/-- Test that a required printed face remains in hand after excluding a card. -/
def hasMatchingCardInHand (s : GameState) (player : PlayerId) (filter : CardFilter)
    (excluded : Option ObjId := none) : Bool :=
  (s.zone (.player player .hand)).any fun candidate =>
    excluded != some candidate && (s.objectFace? candidate).any (cardFaceMatches filter)

/-- Whether paying a mandatory additional cost would require a currently prohibited reveal. -/
def cardPlayRevealCostBlocked (s : GameState) (card : CardDef) : Bool :=
  s.drawRevealSearchProhibited && card.front.playEffect.any fun effect =>
    effect.extraCosts.any fun entry =>
      !entry.optional && match entry.cost with
      | .revealHandCard _ | .revealHandCardsForPower _ _ | .singleFusion _ | .fusion _ => true
      | _ => false

/-- Read a required additional cost that banishes a single card from hand. -/
def requiredHandBanishPlayCost? (card : CardDef) : Option CardFilter :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .banishHandCard filter, optional := false, cond := none }], .. } =>
    some filter
  | _ => none

/-- Check that the player can preserve a required banishment payment. -/
def hasRequiredHandBanishPlayCost (s : GameState) (p : PlayerId) (excluded : ObjId)
    (card : CardDef) : Bool :=
  (requiredHandBanishPlayCost? card).all fun filter => hasMatchingCardInHand s p filter (some excluded)

/-- Read the printed limit and permitted sources of a destruction/discard play cost. -/
def mixedPlayCost? (card : CardDef) : Option (CardFilter × Nat × Nat × Bool) :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .destroyOrDiscard filter limit modeCap, optional, cond := none }], .. } =>
    some (filter, limit, modeCap, optional)
  | _ => none

/-- Exact objects the payer reserved for this play cost. -/
def reservedPlayCostObjects (s : GameState) (p : PlayerId) (layer : ObjId) : List ObjId :=
  ((s.layerMeta.get? layer.n).filter (·.controller == p)).bind (·.permanentCost) |>.getD []

/-- The payment may pitch any usable hand card while keeping its effect-cost payable. -/
def canPitchPaymentCard (s : GameState) (p : PlayerId) (layerId id : ObjId) : Bool :=
  canPitchCard s p id &&
    (paymentSource? s p layerId != some id &&
      !(selectedActivationCostCards s p layerId).contains id &&
      !(reservedPlayCostObjects s p layerId).contains id &&
      (s.cardDefOf? layerId).all (fun card =>
        canReserveRandomBanishCost s p id card && hasRequiredHandBanishPlayCost s p id card) &&
      (s.fusionRequirementForPlay layerId).all
        (fun wanted => wanted.canComplete [] (fusionMaterials s p wanted (some id))) &&
      (s.optionalPowerRevealForPlay layerId).all (fun (filter, minimum) =>
        decide (minimum ≤ availableRevealPower (powerRevealMaterials s p filter (some id)))) &&
      (s.optionalRevealForPlay layerId).all (fun filter =>
        (s.zone (.player p .hand)).any fun remaining =>
          remaining != id && (s.objectFace? remaining).any (cardFaceMatches filter)) &&
      (!(s.topDeckAdditionalCostForPlay layerId || s.handBanishAlternativeForPlay layerId) ||
        (s.zone (.player p .hand)).any (· != id)) &&
      (s.optionalDiscardForPlay layerId).all (fun filter => hasMatchingCardInHand s p filter (some id)) &&
      (s.optionalBanishForPlay layerId).all (fun filter => hasMatchingCardInHand s p filter (some id)))

/-- Pitchable cards for the announced layer (CR 1.14.3b, 5.1.7, 5.1.8). -/
def paymentPitchableCards (s : GameState) (p : PlayerId) (layerId : ObjId) : List ObjId :=
  (s.zone (.player p .hand)).filter (canPitchPaymentCard s p layerId)

/-- An asset deficit can be paid by pitching a usable card from hand (CR 1.14.3b). -/
def canPitchForCost (s : GameState) (p : PlayerId) (cost : AssetCost)
    (reserved : Option ObjId := none) : Bool :=
  (0 < (s.poolOf p).resourceDeficit cost || 0 < (s.poolOf p).chiDeficit cost) &&
  (pitchableCards s p).any (fun id => reserved != some id)

/-- Whether the defense reaction can defend this link from its original zone (CR 7.4.2d, 8.3.4). -/
def canLinkTakeDefenseReaction (s : GameState) (link : ChainLink) (p : PlayerId)
    (fromHand : Bool) (isBlock : Bool := false) : Bool :=
  link.attackedHeroes.contains p && (isBlock || linkCanAddNonBlockDefense s link) &&
    !(fromHand && (activeAttackForbidsHandDefense s ||
      (linkHasKeyword s link .dominate && 1 ≤ link.defendingFromHand.length)))

/-- A hero under attack may activate Defense Reaction abilities during reactions (CR 7.4.2b). -/
def canActivateDefenseReaction (s : GameState) (p : PlayerId) : Bool :=
  s.combat.any fun chain =>
    chain.step == .reaction && chain.activeLink?.any (fun link => link.attackedHeroes.contains p)

/-- Active arena cards may grant matching attacks a defense-reaction restriction (CR 6.2.3). -/
def arenaForbidsDefenseReactions (s : GameState) (attack : ObjId) (origin : ZoneKind) : Bool :=
  ((s.obj? attack).any fun object => object.kind.isCard && !object.faceDown) &&
  (s.characteristics attack).any fun chars =>
    !chars.abilitiesLost && ((activationArenaZones s).flatMap s.zone).any fun source =>
      (s.obj? source).any (!·.faceDown) &&
        ((s.objectFace? source).map (·.abilities)).any (fun abilities =>
          abilities.any fun
            | .static_ none (.allAttacks filter) (.forbidDefenseReactionsFrom zone) =>
              (if zone == .hand then origin == .hand else origin == .arsenal) &&
                (s.objectFace? attack).any (fun face => cardFaceMatches filter
                  { face with types := chars.types, subtypes := chars.subtypes, supertypes := chars.supertypes
                              power := chars.basePower, cost := chars.baseCost, keywords := chars.keywords })
            | _ => false) &&
        (s.characteristics source).any (fun arena => arena.controller == chars.controller && !arena.abilitiesLost)

/-- Whether a card play from this zone is prohibited by this attack's defense-reaction restrictions. -/
def linkForbidsDefenseReactions (s : GameState) (link : ChainLink) (origin : ZoneKind) : Bool :=
  let printed := (link.attack.map (activeAttackPrintedAbilities s)).getD []
  link.attack.any (fun attack => arenaForbidsDefenseReactions s attack origin) ||
  (printed ++ linkActiveGrantedAbilities s link).any fun
    | .static_ none .self_ .forbidDefenseReactionsOnAttack => true
    | .static_ (some .playedFromBanished) .self_ .forbidDefenseReactionsOnAttack => link.playedFromBanished
    | .static_ (some .playedFromOwnBanished) .self_ .forbidDefenseReactionsOnAttack =>
      link.playedFromBanished && link.attackLki.owner == link.attacker
    | .static_ none .self_ (.forbidDefenseReactionsFrom .hand) => origin == .hand
    | .static_ none .self_ (.forbidDefenseReactionsFrom .arsenal) => origin == .arsenal
    | _ => false

/-- A charge-dependent single attack target is declared only after the player has charged. -/
def attackTargetEnabled (s : GameState) (p : PlayerId) (card : CardDef) : Bool :=
  !(card.front.playEffect.any (·.attackTargetRequiresCharge)) || s.chargedThisTurn.contains p

/-- A card or selected mode with a required single-attack target needs a matching active attack. -/
def hasRequiredAttackTarget (s : GameState) (p : PlayerId) (card : CardDef) (modeIdx : Option Nat) : Bool :=
  let number := modeIdx.bind fun index =>
    card.front.playEffect.bind (fun effect => effect.modes[index]?.bind (·.weaponPowerCounterModeCount))
  let active := s.combat.bind CombatChain.activeLink?
  let modeLegal := number.all fun required =>
    (active.bind (·.attackSource)).any fun weapon =>
      (s.obj? weapon).any (fun object => min 4 (1 + object.counterCount .plusOnePower) == required)
  modeLegal && match singleAttackTargetSpec card modeIdx with
  | none => true
  | some spec =>
    !attackTargetEnabled s p card ||
      active.any (fun link => (matchingActiveAttack s link spec).isSome)

/-- Whether the declaring player may play a card of the specified color. -/
def canPlayColor (s : GameState) (p : PlayerId) (color : ColorStrip) : Bool :=
  !s.activeEffects.any fun effect =>
    effect.target == .player p && effect.op == .cantPlayColor color && !effect.waitsForNextTurn

/-- Check play history and the color gained by this declaration. -/
def cardModeColorAllowed (s : GameState) (p : PlayerId) (id : ObjId) (card : CardDef) (idx : Nat) : Bool :=
  let mode := card.front.playEffect.bind (fun definition => definition.modes[idx]?)
  (mode.bind (·.otherPlayedColor)).all (fun (color, required) =>
    s.playedOtherColorThisTurn p color id == required) &&
    (mode.bind (·.addedPlayColor)).all (canPlayColor s p)

/-- At least one printed mode must have its required attack target before the card can be played. -/
def attackReactionCanTarget (s : GameState) (p : PlayerId) (card : CardDef) : Bool :=
  let modeCount := (card.front.playEffect.map (·.modes.length)).getD 0
  if modeCount = 0 then hasRequiredAttackTarget s p card none
  else (List.range modeCount).any fun idx => hasRequiredAttackTarget s p card (some idx)

/-- Whether a face-up arena permanent can be attacked through Spectra (CR 8.3.14a). -/
def attackableWithSpectra (s : GameState) (id : ObjId) : Bool :=
  ((s.zone .combatChain).contains id ||
      (allPlayers s.playerCount).any (fun player => (s.zone (.player player .permanent)).contains id)) &&
    (s.obj? id).any (fun obj => !obj.faceDown) &&
    (s.characteristics id).any (fun card => card.keywords.contains .spectra)

/-- Check a live arena grant that lets a matching attack target a nonadjacent hero or ally. -/
def attackMayTargetAnyOpposingHero (s : GameState) (p : PlayerId) (source : ObjId)
    (ally : Bool := false) : Bool :=
  (((installedArenaZones s).flatMap s.zone) ++ s.equippedCardIds p).eraseDups.any fun provider =>
    (s.obj? provider).any (!·.faceDown) &&
      (s.characteristics provider).any (fun chars => !chars.abilitiesLost &&
        (s.objectFace? provider).any (fun face => face.abilities.any fun
          | .static_ none (.allMatchingCards filter) .attackAnyOpposingHero =>
            !ally && matchesPublicCombatCard s filter source (includeTokens := true)
          | .static_ none (.allAttacks filter) .attackAnyOpposingHero =>
            chars.controller == p && !ally && matchesPublicCombatCard s filter source (includeTokens := true)
          | .static_ none (.allAttacks filter) .attackAnyOpposingHeroOrAlly =>
            chars.controller == p && matchesPublicCombatCard s filter source (includeTokens := true)
          | _ => false))

/-- Find the arena object represented by a paid attack activation. -/
def attackProxySource? (s : GameState) (layer : ObjId) : Option ObjId := do
  let object ← s.obj? layer
  match object.kind with
  | .attackProxy source _ => some source
  | _ => none

/-- Perched only prohibits attacking an Ally while it is equipped. -/
def isEquippedPerched (s : GameState) (id : ObjId) : Bool :=
  (s.characteristics id).any fun chars =>
    chars.keywords.contains .perched && (s.equippedCardIds chars.controller).contains id

/-- Recheck target identity, visibility and current controller (CR 1.4.5, 7.2.2c). -/
def validAttackRecipient (s : GameState) (p : PlayerId) (target : AttackTarget)
    (source : Option ObjId := none) (attack : Option ObjId := none) : Bool :=
  let rangeGrant := s.activeEffects.any fun effect =>
    !effect.waitsForNextTurn && (match effect.target, effect.op with
      | .player player, .extraTurnOnLethalDamage _ => player == p
      | .nextAttack filter, .attackAnyOpposingHero => effect.controller == p && attack.isNone &&
          (filter == .any || source.any (fun id => matchesPublicCombatCard s filter id (includeTokens := true)))
      | .playTrackedCard id, .attackAnyOpposingHero => effect.controller == p && attack == some id
      | _, _ => false)
  let allowed (hero : PlayerId) (ally : Bool) :=
    canAttackTargetUpf s p hero || (hero != p && s.turnOrder.contains hero &&
      s.lifeOf hero > 0 && ((!ally && rangeGrant) ||
        source.any (fun card => attackMayTargetAnyOpposingHero s p card ally)))
  match target with
  | .hero hero => s.lifeOf hero > 0 && allowed hero false
  | .ally id =>
    !isEquippedPerched s id && (AttackTarget.defendingHero s target).any (fun hero => allowed hero true) &&
      (livingPermanent? s id).isSome
  | .spectra id =>
    let living := !isEquippedPerched s id && (livingPermanent? s id).isSome
    (AttackTarget.defendingHero s target).any (fun hero =>
      canAttackTargetUpf s p hero || (living && allowed hero true)) &&
      (attackableWithSpectra s id || living)

/-- A Palace event's targets are all living heroes, without a range or self-target restriction. -/
def validPalaceAttackRecipient (s : GameState) : AttackTarget → Bool
  | .hero player => s.turnOrder.contains player && playerStillAlive s player
  | _ => false

/-- A proxy's source must still be available when a paid attack enters the chain (CR 1.4.3c, 7.2.2c). -/
def canEnterAttackLayer (s : GameState) (attack : ObjId) (info : LayerInfo) : Bool :=
  let sourceAvailable := match (s.obj? attack).map (·.kind) with
    | some (.attackProxy source _) =>
      (attackSourceEntryZone s info.controller source).isSome ||
        ((s.zone .combatChain).contains source &&
          (s.characteristics source).any (fun chars => chars.controller == info.controller))
    | some _ => true
    | none => false
  let legal := fun target =>
    if isPalaceAttackEvent s attack then validPalaceAttackRecipient s target
    else validAttackRecipient s info.controller target (some ((attackProxySource? s attack).getD attack)) (some attack)
  sourceAvailable && (if info.attackTargetsExplicit || !info.additionalAttackRecipients.isEmpty then
    (info.attackRecipient.toList ++ info.additionalAttackRecipients).any legal
  else
    info.attackRecipient.all legal)

/-- Keep all of the declared targets that still exist as the attack resolves (CR 7.2.2c). -/
def normalizeLayerAttackRecipients (s : GameState) (layer : ObjId) (info : LayerInfo) : GameState :=
  if info.additionalAttackRecipients.isEmpty then s else
    let source := (attackProxySource? s layer).getD layer
    let legal := (info.attackRecipient.toList ++ info.additionalAttackRecipients).filter fun target =>
      if isPalaceAttackEvent s layer then validPalaceAttackRecipient s target
      else validAttackRecipient s info.controller target (some source) (some layer)
    let recorded := { info with attackRecipient := legal.head?, additionalAttackRecipients := legal.drop 1 }
    { s with layerMeta := s.layerMeta.insert layer.n recorded }

/-- Target revalidation changes only the layer metadata. -/
theorem normalizeLayerAttackRecipients_fields (s : GameState) (layer : ObjId) (info : LayerInfo) :
    let next := normalizeLayerAttackRecipients s layer info
    next.config = s.config ∧ next.objects = s.objects ∧ next.zones = s.zones ∧
    next.nextId = s.nextId ∧ next.playRollback = s.playRollback ∧
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold normalizeLayerAttackRecipients
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A proxy cannot outlive its physical source on the same chain (CR 1.4.3c, 7.7.2c). -/
def linkAttackExists (s : GameState) (link : ChainLink) : Bool :=
  let stillLinked := (s.zone .combatChain).contains
  link.attack.any stillLinked && link.attackSource.all stillLinked

/-- Restrictions associated with the physical source when declaring an attack (CR 1.4.5a). -/
def attackSourceTargetRestrictions (s : GameState) (source : ObjId) : List PlayerId :=
  s.activeEffects.filterMap fun effect =>
    if effect.op == .forbidAttackingEffectController && effect.target == .obj source &&
        !effect.waitsForNextTurn then some effect.controller else none

/-- Arena zones that may hold a non-hero attack target, in declaration order. -/
def attackTargetArenaZones (players : List PlayerId) : List Zone :=
  (players.map fun player => .player player .permanent) ++ [.combatChain] ++
    players.flatMap fun player => ZoneKind.equipmentSlots.map (.player player)

/-- Public candidates for declaring a new attack, excluding prohibited hero targets. -/
def availableAttackRecipients (s : GameState) (p : PlayerId) (source : Option ObjId) : List AttackTarget :=
  let heroes := s.turnOrder.map AttackTarget.hero
  let arena := (attackTargetArenaZones s.turnOrder).flatMap s.zone
  let objects := arena.map fun id => if attackableWithSpectra s id then .spectra id else .ally id
  let prohibited := (source.map (attackSourceTargetRestrictions s)).getD []
  (heroes ++ objects).eraseDups.filter fun target =>
    validAttackRecipient s p target source &&
      (match target with | .hero hero => !prohibited.contains hero | _ => true)

/-- Public candidates for the attack's target declaration, respecting mandatory targets (CR 1.4.5a). -/
def attackRecipientChoices (s : GameState) (p : PlayerId) (source : Option ObjId := none) : List AttackTarget :=
  let candidates := availableAttackRecipients s p source
  let required := candidates.filter fun candidate =>
    match candidate with
    | .hero _ => false
    | .ally id | .spectra id =>
      let requirement := Ability.static_ none .self_ .mustBeAttackTarget
      let temporary := s.activeEffects.any fun effect =>
        effect.target == .obj id && effect.controller != p && !effect.waitsForNextTurn &&
          effect.op == .grantAttackAbility requirement
      temporary || ((s.characteristics id).any (fun chars => !chars.abilitiesLost) &&
        (s.objectFace? id).any (fun face => face.abilities.contains requirement))
  if required.isEmpty then candidates else required

/-- The equipped cards that govern a hero-only attack's declaration. -/
def attackHeroLimitFilter? (s : GameState) (source : ObjId) : Option CardFilter :=
  ((s.cardDefOf? source).bind (·.front.playEffect)).bind (·.attackHeroLimitByEquipped)

/-- A restricted source may still attack a permitted target, or explicitly choose no targets. -/
def hasPermittedAttackRecipient (s : GameState) (p : PlayerId) (source : ObjId) : Bool :=
  (attackHeroLimitFilter? s source).isSome || (attackSourceTargetRestrictions s source).isEmpty ||
    !(availableAttackRecipients s p (some source)).isEmpty

/-- Whether a controlled public object bars voluntary plays and activations of owned cards. -/
def ownedCardAnnouncementDenied (s : GameState) (p : PlayerId) (card : ObjId) : Bool :=
  (s.obj? card).any (·.owner == p) && ((activationArenaZones s).flatMap s.zone).any fun source =>
    (s.obj? source).any (!·.faceDown) &&
      (s.objectFace? source).any (·.abilities.contains (.static_ none .self_ .forbidControllerOwnedAnnouncements)) &&
      (s.characteristics source).any (fun live => live.controller == p && !live.abilitiesLost)

/-- A weapon attack needs a legal recipient in addition to the normal activation conditions. -/
def canDeclareWeaponAttack (s : GameState) (p : PlayerId) (source : ObjId) : Bool :=
  !ownedCardAnnouncementDenied s p source && canAttackWithWeapon s p source && hasPermittedAttackRecipient s p source

/-- Read a non-attack card's instructions to attack with its declared arena weapon. -/
def cardWeaponAttackSubtype? (card : CardDef) : Option Subtype :=
  card.front.playEffect.bind fun effect =>
    match effect.body with
    | .prim (.arenaAttack subtype) => some subtype
    | _ => none

/-- Public weapon or Dagger objects matching the card's single declared target (CR 1.8.5). -/
def cardWeaponTargetChoices (s : GameState) (p : PlayerId) (card : CardDef) : Option (List ObjId) := do
  let effect ← card.front.playEffect
  let [spec] := effect.targets | none
  if let .dagger who offLink := spec.kind then
    if spec.minCount != 1 || spec.maxCount != some 1 || spec.filter != .any then none else
      some (((activationArenaZones s).flatMap s.zone).filter (controlsDagger s (evalPlayerRef s p who) · offLink))
  else
    let controller ← match spec.kind with
      | .weapon who => some (some (evalPlayerRef s p who))
      | .anyWeapon | .anyDagger => some none
      | _ => none
    let arena := (activationArenaZones s).flatMap s.zone
    let candidates := if spec.kind == .anyDagger then s.zone .stack ++ arena else arena
    if spec.minCount != 1 || spec.maxCount != some 1 then none else
      some (candidates.filter fun id =>
        (s.obj? id).any (fun obj => !obj.faceDown) &&
          match s.objectFace? id, s.characteristics id with
          | some face, some chars =>
            let matchesKind := if spec.kind == .anyDagger then
              chars.subtypes.contains .dagger && (s.obj? id).any (·.kind.cardId?.isSome)
              else chars.types.contains .weapon
            let eligibleAttack := (cardWeaponAttackSubtype? card).all fun subtype =>
              chars.subtypes.contains subtype &&
                s.sharpenedThisTurn.any (·.target == id) &&
                decide (0 < s.attacksWithWeaponThisTurn p id) &&
                !(availableAttackRecipients s p (some id)).isEmpty
            controller.all (· == chars.controller) && matchesKind && eligibleAttack &&
              cardFaceMatches spec.filter { face with
                name := chars.name, splitNames := chars.names,
                types := chars.types, subtypes := chars.subtypes, keywords := chars.keywords,
                cost := chars.baseCost }
          | _, _ => false)

/-- Public banished objects may be played by another hero if an effect grants that permission. -/
def banishedPlayCandidates (s : GameState) (player : PlayerId) : List ObjId :=
  let publiclyAvailable := (allPlayers s.playerCount).flatMap s.faceUpBanishedContents
  let privateOffers := (s.zone (.player player .banished)).filter fun id =>
    s.activeEffects.any fun effect =>
      effect.controller == player && effect.target == .obj id &&
        match effect.op with
        | .allowFaceDownBanishedPlay _ => true
        | _ => false
  (publiclyAvailable ++ privateOffers).eraseDups

/-- Watery Grave cards exposed by a source that permits playing them from the graveyard. -/
def wateryGravePlayCandidates (s : GameState) (p : PlayerId) : List ObjId :=
  let permitted := (s.zone (.player p .hero)).any fun id =>
    (s.obj? id).any (!·.faceDown) &&
      (s.characteristics id).any (fun chars => chars.controller == p && !chars.abilitiesLost) &&
      (s.objectFace? id).any (fun face => face.abilities.any fun
        | .static_ none .self_ (.playWateryGraveAfterColor color) =>
          s.colorsEnteredGraveyardThisTurn.contains (p, color)
        | _ => false)
  if permitted then
    (s.faceUpGraveyardContents p).filter (fun id => faceUpObjectHasKeyword s .wateryGrave id)
  else []

/-- A hero with functional public abilities, for its controller's play permissions. -/
def playPermissionHero? (s : GameState) (p : PlayerId) : Option ObjId :=
  (s.heroTargetObject? p).filter fun hero =>
    (s.obj? hero).any (!·.faceDown) &&
      (s.characteristics hero).any (fun live => live.controller == p && !live.abilitiesLost)

/-- The visible deck top, withholding a changed card until a play or resolving layer is complete. -/
def visibleDeckTopId? (s : GameState) (p : PlayerId) : Option ObjId :=
  let canLook := ((playPermissionHero? s p).bind s.objectFace?).any fun hero =>
    hero.abilities.any fun
    | .static_ none .self_ .lookAtOwnDeckTop => true
    | _ => false
  let deck := Zone.player p .deck
  let resolving := s.pending.findSome? fun
    | .finishResolve layer => s.layerMeta.get? layer.n
    | _ => none
  ((s.zone deck).head?).filter fun top =>
    s.phase != .setup && canLook &&
      (s.playRollback.all fun before => (before.zones.getD deck.key []).head? == some top) &&
      (resolving.all fun info => info.deckTopsAtResolution.lookup p == some top)

/-- A functional deck-play permission for the specified card. -/
def deckTopPlayGrant? (s : GameState) (p : PlayerId) (id : ObjId) : Option DeckTopPlayGrant := do
  let face ← s.objectFace? id
  let _ ← face.cost
  if face.xCostFactor != 0 then none else
  let hero ← playPermissionHero? s p
  let heroFace ← s.objectFace? hero
  heroFace.abilities.zipIdx.findSome? fun (ability, index) =>
    match ability with
    | .static_ none .self_ (.playDeckTopAsInstant filter surcharge) =>
      if cardFaceMatches filter face && !s.activatedThisTurn.contains (hero, index) then
        some ({ source := hero, abilityIndex := index, resourceSurcharge := surcharge } : DeckTopPlayGrant)
      else none
    | _ => none

/-- A remaining permission to play one matching card from this player's graveyard. -/
def ContinuousEffect.matchesGraveyardPlay (effect : ContinuousEffect) (p : PlayerId) (face : CardFace) : Bool :=
  match effect.op with
  | .allowOneMatchingGraveyardPlay filter =>
    effect.controller == p && effect.target == .player p && !effect.waitsForNextTurn && cardFaceMatches filter face
  | _ => false

/-- Public graveyard cards allowed by their abilities or by a grant for a specific object. -/
def graveyardPlayCandidates (s : GameState) (p : PlayerId) : List ObjId :=
  let wateryGrave := wateryGravePlayCandidates s p
  (s.faceUpGraveyardContents p).filter fun id =>
    wateryGrave.contains id || s.activeEffects.any fun effect =>
      (effect.controller == p && effect.target == .obj id && !effect.waitsForNextTurn &&
        (effect.op == .allowGraveyardPlay || effect.op == .allowGraveyardPlayWaivesBaseResources)) ||
        (s.objectFace? id).any (effect.matchesGraveyardPlay p)

/-- An unused permission to announce the visible top card as an instant. -/
def deckTopInstantPlay? (s : GameState) (p : PlayerId) : Option (ObjId × DeckTopPlayGrant) :=
  (visibleDeckTopId? s p).bind fun id => (deckTopPlayGrant? s p id).map (id, ·)

/-- Own or annexed arsenal cards the acting player can announce, with their original zone owners. -/
def arsenalPlayOrigins (s : GameState) (p : PlayerId) : List (PlayerId × ObjId) :=
  let claims := s.activeEffects.filterMap fun effect =>
    match effect.target, effect.op with
    | .player owner, .annexFaceUpArsenal =>
      if effect.waitsForNextTurn then none else some (effect.controller, owner)
    | _, _ => none
  let locked := claims.any (fun (controller, owner) => owner == p && controller != p)
  let own := (s.zone (.player p .arsenal)).filter fun id =>
    !locked || !(s.faceUpArsenalContents p).contains id
  let foreign := (claims.filterMap fun (controller, owner) =>
    if controller == p && owner != p then some owner else none).eraseDups
  own.map (p, ·) ++ foreign.flatMap fun owner => (s.faceUpArsenalContents owner).map (owner, ·)

/-- Card IDs that might supply plays during priority (CR 5.1.1a). -/
def playCardCandidateIds (s : GameState) (p : PlayerId) : List ObjId :=
  s.zone (.player p .hand) ++ (arsenalPlayOrigins s p).map Prod.snd ++ banishedPlayCandidates s p ++
    graveyardPlayCandidates s p ++ ((deckTopInstantPlay? s p).map Prod.fst).toList

/-- Whether an active permission waives the printed resource cost of this banished card. -/
def banishedPlayWaivesResources (s : GameState) (p : PlayerId) (id : ObjId) : Bool :=
  s.activeEffects.any fun effect =>
    effect.controller == p && !effect.waitsForNextTurn &&
      match effect.op with
      | .waiveBanishedZoneResources owner filter =>
        effect.target == .player p && (s.faceUpBanishedContents owner).contains id &&
          matchesPublicCombatCard s filter id
      | .waiveBanishedCardResources => effect.target == .obj id
      | _ => false

/-- A graveyard permission may waive the printed cost while preserving all further charges. -/
def graveyardPlayWaivesResources (s : GameState) (p : PlayerId) (id : ObjId) : Bool :=
  s.activeEffects.any fun effect =>
    effect.controller == p && effect.target == .obj id &&
      effect.op == .allowGraveyardPlayWaivesBaseResources && !effect.waitsForNextTurn

/-- Read a hero's functional permission to play a card from its controller's banished zone. -/
def heroAllowsBanishedPlay (s : GameState) (p : PlayerId) (card : ObjId) : Bool :=
  (s.zone (.player p .banished)).contains card && (s.heroTargetObject? p).any fun hero =>
    (s.characteristics hero).any (fun live => live.controller == p && !live.abilitiesLost) &&
      (s.objectFace? hero).any (fun face => face.abilities.any fun
        | .static_ none .self_ (.playMatchingFromBanished filter) => matchesPublicCombatCard s filter card
        | _ => false)

/-- One-use permissions currently applicable to this exact face-up banished card. -/
def banishedPlayGroups (s : GameState) (p : PlayerId) (id : ObjId) : List ObjId :=
  let live := if !(s.zone (.player p .banished)).contains id then [] else
    ((installedArenaZones s).flatMap s.zone).filter fun source =>
      !s.usedBanishedPlaySources.contains source &&
        (s.installedStaticModifiers source).any fun
          | (controller, _, .self_, .playOneMatchingFromBanished filter) =>
            controller == p && matchesPublicCombatCard s filter id
          | _ => false
  let granted := s.activeEffects.filterMap fun effect =>
    if effect.controller != p || effect.waitsForNextTurn || effect.op != .allowOneBanishedPlay then none else
    match effect.target with
    | .obj target => if target == id then some effect.source else none
    | .cardPlaysBy player filter _ =>
      if player == p && (s.zone (.player p .banished)).contains id && matchesPublicCombatCard s filter id then
        some effect.source
      else none
    | _ => none
  let bloodDebt := if isFaceUpBloodDebt s id && (s.faceUpBanishedContents p).contains id &&
      s.heroHasStaticModifier p .playOneBloodDebtFromBanishment then
      (s.heroTargetObject? p).toList.filter (!s.usedBanishedPlaySources.contains ·)
    else []
  (granted ++ live ++ bloodDebt).eraseDups

/-- A face-up banished card needs an applicable origin permission (CR 5.1.1a). -/
def hasBanishedPlayPermission (s : GameState) (p : PlayerId) (id : ObjId)
    (asInstant : Bool := false) (includeWaiver : Bool := true) (includeGroup : Bool := true) : Bool :=
  let printed := !asInstant && (s.zone (.player p .banished)).contains id &&
    (s.characteristics id).any (fun chars => !chars.abilitiesLost) &&
    (s.objectFace? id).any fun face =>
      face.abilities.any fun ability =>
        match ability with
        | .static_ none .self_ .playableFromBanished => true
        | .static_ (some .nonAttackActionPlayedThisTurn) .self_ .playableFromBanished =>
          s.nonAttackActionsThisTurn.contains p
        | .static_ (some .banishedSixPowerThisTurn) .self_ .playableFromBanished =>
          s.banishedSixPowerThisTurn.contains p
        | .static_ (some .usurpedThisTurn) .self_ .playableFromBanished =>
          s.usurpersThisTurn.contains p
        | .static_ (some .opposingSoulNonempty) .self_ .playableFromBanished =>
          s.opposingSoulNonempty p
        | .static_ (some .sourceBanishedFromHandThisTurn) .self_ .playableFromBanished =>
          (s.obj? id).any (·.banishedFromHandOnTurn == some s.turn)
        | .static_ (some .sourceBoostBanishedThisTurn) .self_ .playableFromBanished =>
          s.boostBanishedThisTurn.any (fun (banished, _) => banished == id)
        | _ => false
  let granted := s.activeEffects.any fun effect =>
    effect.controller == p && effect.target == .obj id && !effect.waitsForNextTurn &&
      match effect.op with
      | .allowBanishedPlayAsInstant _ => true
      | .allowDiscountedBanishedPlay _ => !asInstant
      | .allowBanishedPlayInActionPhase => !asInstant && s.phase == .actionPhase && s.active == some p
      | .allowBanishedPlay attack =>
        !asInstant && attack.all (fun source => ((s.combat.bind CombatChain.activeLink?).bind (·.attack)) == some source)
      | _ => false
  let faceDownGrant := !asInstant && (s.zone (.player p .banished)).contains id &&
    s.activeEffects.any fun effect =>
      effect.controller == p && effect.target == .obj id && !effect.waitsForNextTurn &&
        match effect.op with
        | .allowFaceDownBanishedPlay filter => (s.printedObjectFace? id).any (cardFaceMatches filter)
        | _ => false
  faceDownGrant || ((banishedPlayCandidates s p).contains id &&
    (s.obj? id).any (fun obj => !obj.faceDown) &&
    (printed || granted || (!asInstant && includeGroup && !(banishedPlayGroups s p id).isEmpty) ||
      (!asInstant && heroAllowsBanishedPlay s p id) ||
      (includeWaiver && !asInstant && banishedPlayWaivesResources s p id)))

/-- Check Rune Gate using only face-up Runechants the acting player currently controls (CR 8.3.27). -/
def canRuneGate (s : GameState) (p : PlayerId) (id : ObjId) : Bool :=
  (s.zone (.player p .banished)).contains id &&
    (s.obj? id).any (fun card => !card.faceDown && card.owner == p) &&
    (s.characteristics id).any (fun chars => !chars.abilitiesLost && chars.keywords.contains .runeGate) &&
    (s.objectFace? id).any fun face =>
      face.cost.any fun cost =>
        decide (cost.resources ≤ (controlledRunechants s p).length)

/-- Check origin permission, or a specific grant to play the banished card at instant speed. -/
def canPlayFromBanished (s : GameState) (p : PlayerId) (id : ObjId) (asInstant : Bool := false) : Bool :=
  (banishedPlayCandidates s p).contains id &&
    !(s.activeEffects.any fun effect =>
      effect.target == .player p && effect.op == .cantPlayFromBanished && !effect.waitsForNextTurn) &&
    (hasBanishedPlayPermission s p id asInstant || (!asInstant && canRuneGate s p id))

/-- Resource discount granted by this player's instant-speed permission for a banished card. -/
def banishedPlayDiscount (s : GameState) (p : PlayerId) (id : ObjId) : Nat :=
  if canPlayFromBanished s p id then
    s.activeEffects.foldl (fun amount effect =>
      if effect.controller != p || effect.target != .obj id || effect.waitsForNextTurn then amount else
      match effect.op with
      | .allowBanishedPlayAsInstant discount | .allowDiscountedBanishedPlay discount => amount + discount
      | _ => amount) 0
  else 0

/-- Whether this effect allows a matching card to be played as an instant, or is used up by its play. -/
def ContinuousEffect.appliesInstantTiming (effect : ContinuousEffect) (p : PlayerId) (face : CardFace)
    (arsenalCard : Option ObjId := none) (activeLink : Option LinkId := none) (consume : Bool := false) : Bool :=
  let affected := match effect.target with
    | .player player => player == p
    | .playTrackedCard card => effect.controller == p && arsenalCard == some card
    | _ => false
  affected && !effect.waitsForNextTurn &&
    match effect.op with
    | .nextCardAsInstant filter _ link drawOnUse =>
      (face.hasType .action || (consume && drawOnUse)) &&
        (link.isNone || activeLink == link) && cardFaceMatches filter face
    | .nextCardAsInstantWithEntryCounter filter _ =>
      (face.hasType .action || consume) && cardFaceMatches filter face
    | .playMatchingCardsAsInstant filter =>
      !consume && face.hasType .action && cardFaceMatches filter face
    | _ => false

/-- Among eligible timing permissions, select one that rewards the explicit announcement at instant speed. -/
def rewardedInstantPermission? (s : GameState) (p : PlayerId) (card : ObjId) (face : CardFace) : Option Nat :=
  let arsenal := if s.locate card == some (.player p .arsenal) && (s.obj? card).any (!·.faceDown)
    then some card else none
  let link := (s.combat.bind CombatChain.activeLink?).map (·.linkId)
  (s.activeEffects.find? fun effect =>
    (match effect.op with
     | .nextCardAsInstant _ _ _ true | .nextCardAsInstantWithEntryCounter _ _ => true
     | _ => false) && effect.appliesInstantTiming p face arsenal link).map (·.id)

/-- Targets printed on the card or selected play-time mode (CR 5.1.4a). -/
def cardPlayTargets (card : CardDef) (modeIdx : Option Nat) : List TargetSpec :=
  (card.front.playEffect.map fun effect =>
    (modeIdx.bind (fun idx => effect.modes[idx]?)).map (·.targets) |>.getD effect.targets).getD []

/-- Public living heroes and arena occupants satisfying the target restriction (CR 1.8.5). -/
def livingCardChoices (s : GameState) (p : PlayerId) (opposingOnly : Bool) : List ObjId :=
  let players := allPlayers s.playerCount
  let heroes := players.flatMap fun player =>
    if s.lifeOf player > 0 && (!opposingOnly || player != p) then
      (s.zone (.player player .hero)).filter (fun target => (s.obj? target).any (fun obj => !obj.faceDown))
    else []
  let arena := (attackTargetArenaZones players).flatMap s.zone
  let permanents := arena.filter fun target =>
    (livingPermanent? s target).any (fun (controller, _) => !opposingOnly || controller != p)
  (heroes ++ permanents).eraseDups

/-- Filter living target objects by their current public characteristics. -/
def livingTargetChoices (s : GameState) (p : PlayerId) (spec : TargetSpec) : List ObjId :=
  match spec.kind with
  | .livingCard opposingOnly =>
    (livingCardChoices s p opposingOnly).filter fun id =>
      spec.filter == .any || match s.objectFace? id, s.characteristics id with
      | some face, some chars =>
        cardFaceMatches spec.filter { face with
          types := chars.types, subtypes := chars.subtypes, supertypes := chars.supertypes
          name := chars.name, splitNames := chars.names, color := chars.color, extraColors := chars.extraColors
          cost := chars.baseCost, power := chars.basePower, defense := chars.baseDefense,
          keywords := chars.keywords }
      | _, _ => false
  | _ => []

/-- Two independently declared, required living targets, in printed order. -/
def pairedLivingTargetSpecs (targets : List TargetSpec) : Option (TargetSpec × TargetSpec) := do
  let [first, second] := targets | none
  let .livingCard _ := first.kind | none
  let .livingCard _ := second.kind | none
  if first.minCount == 1 && second.minCount == 1 && first.maxCount == some 1 && second.maxCount == some 1 then
    some (first, second)
  else none

/-- Public living cards satisfying a declared play-time target (CR 5.1.4a). -/
def cardPlayLivingChoices (s : GameState) (p : PlayerId) (card : CardDef)
    (modeIdx : Option Nat) : Option (List ObjId) := do
  let [spec] := cardPlayTargets card modeIdx | none
  let .livingCard _ := spec.kind | none
  if spec.minCount != 1 || spec.maxCount != some 1 then none
  else some (livingTargetChoices s p spec)

/-- Check an attack's availability and live printed filter, including earlier links and pending layers. -/
def matchesAttackOnChainOrQueue (s : GameState) (id : ObjId) (filter : CardFilter) : Bool :=
  let link := s.combat.bind fun chain => chain.links.find? (·.attack == some id)
  let inCombat := (s.zone .combatChain).contains id && link.isSome
  let inQueue := (s.zone .stack).contains id && isAttackLayer s id
  let source := match (s.obj? id).map Object.kind with
    | some (.attackProxy source _) => source
    | _ => id
  let live := (s.characteristics id).orElse (fun _ => s.characteristics source)
  (inCombat || (inQueue && !filter.requiresOnCombatChain)) &&
    (!filter.requiresResolvedFragment || s.attacksFragmentedThisTurn.contains id) &&
    (filter == .any || match s.objectFace? source, live with
  | some face, some live =>
    let tags := live.supertypes ++ s.attackScopedSupertypes id ++ s.chainAttackSupertypes live.controller
    let matching := filter.exactBasePower.all (fun value => live.basePower == some value) &&
      filter.maxBasePower.all (fun maximum => live.basePower.any (· ≤ maximum)) &&
      cardFaceMatches { filter with keywords := [], exactBasePower := none, maxBasePower := none } { face with
      name := live.name, splitNames := live.names, types := live.types, subtypes := live.subtypes, supertypes := tags
      cost := live.baseCost, power := live.power, defense := live.defense }
    let keywords := (live.keywords ++ ((link.map (·.grantedKeywords)).getD [])).filter
      (fun keyword => !(s.attackObjectKeywordDenials id).contains keyword)
    matching && (!filter.isWeaponAttack || live.types.contains .weapon) &&
      filter.keywords.all keywords.contains && (!filter.requiresContract || !live.abilitiesLost)
  | _, _ => false)

/-- Controller of the declared attack itself, including an attack in the queue. -/
def declaredAttackController? (s : GameState) (id : ObjId) : Option PlayerId :=
  let linked := (s.combat.bind fun chain => chain.links.find? (·.attack == some id)).map (·.attacker)
  linked.orElse fun _ => if (s.zone .stack).contains id && isAttackLayer s id then
    (s.obj? id).map (·.controller)
    else none

/-- The live defenders of attacks matching the specified source characteristics. -/
def combatDefenderChoices (s : GameState) (filter : CardFilter) : List ObjId :=
  ((s.combat.map (·.links)).getD []).flatMap fun link =>
    if link.attack.any (fun id => matchesAttackOnChainOrQueue s id filter) then
      link.defending.filter (s.zone .combatChain).contains
    else []

/-- Find live attacking cards with this hero as their attack-target, including earlier chain links. -/
def attackCardsTargetingHero (s : GameState) (p : PlayerId) (filter : CardFilter) : List ObjId :=
  (s.combat.toList.flatMap (·.links)).filterMap fun link => do
    if !link.targetsHero || link.defender != p then none else
    let id ← link.attackingCard?
    if !(s.zone .combatChain).contains id ||
        !(s.obj? id).any (fun object => !object.faceDown && object.kind.cardId?.isSome) then none else
    let face ← s.objectFace? id
    let chars ← s.characteristics id
    let granted := if link.attack == some id then link.grantedKeywords else []
    let keywords := if chars.abilitiesLost then [] else chars.keywords ++ granted
    if cardFaceMatches filter { face with
        name := chars.name, splitNames := chars.names, keywords, types := chars.types,
        subtypes := chars.subtypes, supertypes := chars.supertypes } then some id else none

/-- Public combat card candidates for the supplied target specification. -/
def combatCardTargetCandidates (s : GameState) : TargetKind → Option (List ObjId)
  | .anyEquipment => some (((activationArenaZones s).flatMap s.zone).filter fun id =>
      (s.characteristics id).any (·.types.contains .equipment))
  | .combatCard => some (s.zone .stack ++ s.zone .combatChain)
  | .attackingOrDefendingCard => some (((s.combat.map (·.links)).getD []).flatMap
      (fun link => link.attackingCard?.toList ++ link.defending) |>.filter (s.zone .combatChain).contains)
  | .stackCard => some (s.zone .stack)
  | .anyAura => some ((((activationArenaZones s).flatMap s.zone) ++ s.zone .stack).filter fun id =>
      matchesPublicCombatCard s { subtypes := [.aura] } id (includeTokens := true))
  | .cardDefendingAttack filter => some (combatDefenderChoices s filter)
  | _ => none

/-- Recognize a public card target that is bound directly as an object reference. -/
def isPublicCardTarget : TargetKind → Bool
  | .combatCard | .attackingOrDefendingCard | .stackCard | .stackCardCostBelowControlled _ | .cardDefendingAttack _ | .attackOnChainOrQueue | .anyEquipment
  | .anyDagger | .frozenCard | .activeAttackingCard | .attackAboveBasePower | .controlledAttackOnChainOrQueue | .frozenPermanent
  | .cardInZone .controller .graveyard | .cardInZone .opposingHero .graveyard
  | .cardInZone .controller .arsenal
  | .permanent _ | .anyPermanent | .opposingPermanent | .anyAura | .aura .controller | .equipmentItemOrWeapon => true
  | _ => false

/-- Options for a single declared public object. -/
def publicCardTargetChoices (s : GameState) (p : PlayerId) (spec : TargetSpec) : Option (List ObjId) :=
  if spec.minCount != 1 || spec.maxCount != some 1 then none
  else if spec.kind == .frozenCard && spec.filter == .any then
    some s.frozenCardChoices
  else if spec.kind == .activeAttackingCard then
    some (matchingActiveAttackingCard? s spec.filter).toList
  else if spec.kind == .attackOnChainOrQueue || spec.kind == .controlledAttackOnChainOrQueue then
    some ((s.zone .stack ++ s.zone .combatChain).filter fun id =>
      matchesAttackOnChainOrQueue s id spec.filter &&
        (spec.kind != .controlledAttackOnChainOrQueue || (s.characteristics id).any (·.controller == p)))
  else if spec.kind == .attackAboveBasePower then
    some ((attacksAboveBasePower s).filter (matchesAttackOnChainOrQueue s · spec.filter))
  else if let .stackCardCostBelowControlled permanents := spec.kind then
    let count := (permanentDestructionChoices s p permanents).length
    some ((s.zone .stack).filter fun id =>
      matchesPublicCombatCard s spec.filter id (announced := true) &&
      (s.characteristics id).any (fun face => face.baseCost.any (·.resources < count)))
  else if spec.kind == .cardInZone .controller .graveyard then
    some ((s.zone (.player p .graveyard)).filter (matchesPublicCombatCard s spec.filter ·))
  else if spec.kind == .cardInZone .opposingHero .graveyard then
    let others := s.turnOrder.filter fun owner => owner != p && s.lifeOf owner > 0
    some ((others.flatMap fun owner => s.zone (.player owner .graveyard)).filter
      (matchesPublicCombatCard s spec.filter ·))
  else if spec.kind == .cardInZone .controller .arsenal then
    some ((s.faceUpArsenalContents p).filter (matchesPublicCombatCard s spec.filter ·))
  else if spec.kind == .frozenPermanent then
    some ((destructionCandidates s spec.filter).filter fun id =>
      s.isFrozen id && (s.characteristics id).any (fun chars => !chars.types.contains .hero))
  else if spec.kind == .anyPermanent || spec.kind == .opposingPermanent then
    some ((destructionCandidates s spec.filter).filter fun id =>
      (s.characteristics id).any (fun chars =>
        !chars.types.contains .hero && (spec.kind != .opposingPermanent || chars.controller != p)))
  else if spec.kind == .anyDagger then
    some ((s.zone .stack ++ (activationArenaZones s).flatMap s.zone).eraseDups.filter fun id =>
      (s.obj? id).any (·.kind.cardId?.isSome) &&
        matchesPublicCombatCard s { spec.filter with subtypes := insertUnique .dagger spec.filter.subtypes } id
          (includeTokens := true))
  else if spec.kind == .equipmentItemOrWeapon then
    some ((equipmentItemOrWeaponChoices s).filter fun id =>
      matchesPublicCombatCard s spec.filter id (includeTokens := true))
  else if spec.kind == .aura .controller then
    (combatCardTargetCandidates s .anyAura).map fun candidates =>
      (candidates.filter fun id =>
        (s.characteristics id).any (·.controller == p) &&
          matchesPublicCombatCard s spec.filter id (includeTokens := true)).eraseDups
  else if let .permanent holder := spec.kind then
    some (permanentDestructionChoices s (evalPlayerRef s p holder) spec.filter)
  else if let some candidates := combatCardTargetCandidates s spec.kind then
    let includeTokens := spec.kind == .stackCard || spec.kind == .anyAura
    some ((candidates.filter fun id => matchesPublicCombatCard s spec.filter id includeTokens).eraseDups)
  else none

/-- Two required public objects declared in printed order. -/
def pairedPublicTargetSpecs (targets : List TargetSpec) : Option (TargetSpec × TargetSpec) := do
  let [first, second] := targets | none
  if isPublicCardTarget first.kind && isPublicCardTarget second.kind &&
      first.minCount == 1 && second.minCount == 1 && first.maxCount == some 1 && second.maxCount == some 1 then
    some (first, second)
  else none

/-- One required living object followed by a required public card, as declared by two meld halves. -/
def livingThenPublicTargetSpecs (targets : List TargetSpec) : Option (TargetSpec × TargetSpec) := do
  let [first, second] := targets | none
  let .livingCard _ := first.kind | none
  if isPublicCardTarget second.kind && first.minCount == 1 && second.minCount == 1 &&
      first.maxCount == some 1 && second.maxCount == some 1 then some (first, second)
  else none

/-- A required public object followed by a required hero target. -/
def publicObjectThenHero (targets : List TargetSpec) : Bool :=
  match targets with
  | [first, second] => isPublicCardTarget first.kind && second == { kind := .hero }
  | _ => false

/-- Read the resource cost of a public target, preserving an absent cost. -/
def objectTargetResourceCost (s : GameState) (target : ObjId) : Option Nat :=
  (s.characteristics target).bind (·.cost.map AssetCost.resources)

/-- Identify a declaration requiring three or more independent, ungrouped public objects. -/
def hasMultiplePublicTargets (targets : List TargetSpec) : Bool :=
  2 < targets.length && targets.all (fun spec =>
    isPublicCardTarget spec.kind && spec.minCount == 1 && spec.maxCount == some 1 && !spec.distinctFromEarlier)

/-- Check public chain-link requirements when allowing a modal declaration. -/
def modeChainLinkCountAllowed (s : GameState) (p : PlayerId) (card : CardDef) (index : Nat) : Bool :=
  let required := card.front.playEffect.bind (fun effect => effect.modes[index]?.bind (·.chainLinkCount))
  required.all fun (tag, minimum, maximum) =>
    let count := s.controlledChainLinkCount p tag
    minimum ≤ count && maximum.all (fun limit => count ≤ limit)

/-- Options for the next public object target in a play declaration. -/
def cardPlayObjectChoices (s : GameState) (p : PlayerId) (card : CardDef)
    (modeIdx : Option Nat) : Option (List ObjId) := do
  let targets := cardPlayTargets card modeIdx
  if let some (first, second) := pairedLivingTargetSpecs targets then
    let later := livingTargetChoices s p second
    return (livingTargetChoices s p first).filter fun id =>
      later.any (fun other => !second.distinctFromEarlier || other != id)
  if let some (first, second) := pairedPublicTargetSpecs targets then
    let earlier ← publicCardTargetChoices s p first
    let later ← publicCardTargetChoices s p second
    return earlier.filter fun id => later.any (fun other => !second.distinctFromEarlier || other != id)
  if hasMultiplePublicTargets targets then
    let choices ← targets.mapM (publicCardTargetChoices s p)
    return if choices.any List.isEmpty then [] else choices.head?.getD []
  if let some (first, second) := livingThenPublicTargetSpecs targets then
    let later ← publicCardTargetChoices s p second
    return (livingTargetChoices s p first).filter fun id =>
      later.any (fun other => !second.distinctFromEarlier || other != id)
  let spec ← match targets with
    | [spec] => some spec
    | [spec, _] => if publicObjectThenHero targets then some spec else none
    | _ => none
  let candidates := (publicCardTargetChoices s p spec).orElse fun _ => cardPlayLivingChoices s p card modeIdx
  if card.front.playEffect.any (·.requiresExactXObjectCost) then
    candidates.map (·.filter (fun target => (objectTargetResourceCost s target).isSome))
  else candidates

/-- A printed mode must allow a legal declaration of its public object targets. -/
def cardModeHasObjectTargets (s : GameState) (p : PlayerId) (card : CardDef) (index : Nat) : Bool :=
  modeChainLinkCountAllowed s p card index && (cardPlayObjectChoices s p card (some index)).all (!·.isEmpty)

/-- Public candidates for one common target spec across this card's separately declared modes. -/
def countedModeTargetChoices (s : GameState) (p : PlayerId) (card : CardDef) : List ObjId :=
  match card.front.playEffect with
  | some play =>
    let targets := (play.modes.head?.map (·.targets)).getD []
    let weaponSpec := { card with front := { card.front with playEffect := some { play with targets } } }
    (cardWeaponTargetChoices s p weaponSpec).orElse (fun _ => targets.head?.bind (publicCardTargetChoices s p))
      |>.getD []
  | none => []

/-- Allow only repeat counts enshrined by the rules for this mode. -/
def canPickCountedMode (s : GameState) (layer : ObjId) (spec : CountedModePlay) (index : Nat) : Bool :=
  (s.layerMeta.get? layer.n).any fun info =>
    info.countedModeCount.any (fun count => info.countedModeIndices.length < count) &&
      info.countedModeIndices.count index < spec.repeatLimit

/-- A printed play mode is available when its declaration condition and required attack target are legal. -/
def canPickCardMode (s : GameState) (p : PlayerId) (layerId : ObjId) (idx : Nat) : Bool :=
  !(((s.layerMeta.get? layerId.n).map (·.orderedPlayModes)).getD []).contains idx &&
  (s.cardDefOf? layerId).all fun card =>
    if let some counted := card.front.playEffect.bind (·.countedModes) then
      canPickCountedMode s layerId counted idx
    else
      cardModeColorAllowed s p layerId card idx && hasRequiredAttackTarget s p card (some idx) &&
        cardModeHasObjectTargets s p card idx &&
        (card.front.playEffect.bind (·.modes[idx]?)).all fun mode =>
          mode.materialCount.all fun need => (mixedPlayCost? card).any fun (_, _, cap, _) =>
            need == min cap (reservedPlayCostObjects s p layerId).length

/-- Read the printed target groups of a construction action. -/
def constructRequirements (card : CardDef) : List (CardFilter × Nat) :=
  match card.front.playEffect.map EffectDef.body with
  | some (.prim (.transform (.construct requirements)))
  | some (.prim (.transform (.constructEquipped requirements))) => requirements
  | _ => []

/-- A modal card requires at least one available set of object targets before announcement. -/
def cardPlayCanTargetObjects (s : GameState) (p : PlayerId) (card : CardDef) : Bool :=
  let limit := card.front.playEffect.bind (·.attackHeroLimitByEquipped)
  let modes := (card.front.playEffect.map (·.modes.length)).getD 0
  let groups := constructMaterialGroups s p (constructRequirements card)
  if !groups.isEmpty then
    completeGroupedSelection (groupedMaterialSlots groups) ((groups.flatMap Prod.fst).eraseDups) []
  else if let some filter := limit then s.countMatchingEquippedCards p filter > 0
  else if (card.front.playEffect.bind (·.countedModes)).isSome then true
  else if modes == 0 then (cardPlayObjectChoices s p card none).all (!·.isEmpty)
  else (List.range modes).any (cardModeHasObjectTargets s p card)


/-- A mandatory cost that discards one selected card as part of playing a card (CR 5.1.9). -/
def singleDiscardPlayCost? (card : CardDef) : Option CardFilter :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .discardChoice filter 1, optional := false, cond := none }], .. } =>
    some filter
  | _ => none

/-- Determine if the hand contains a payment candidate besides the card being played. -/
def hasSingleDiscardPlayCost (s : GameState) (p : PlayerId) (id : ObjId) (card : CardDef) : Bool :=
  (singleDiscardPlayCost? card).all fun filter =>
    (s.zone (.player p .hand)).any fun candidate =>
      candidate != id && (s.objectFace? candidate).any (cardFaceMatches filter)

/-- Read a mandatory hand-card cost that places the payment at a fixed deck position. -/
def singleHandDeckPlayCost? (card : CardDef) : Option Pos :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .putHandCardOnDeckBottom, optional := false, cond := none }], .. } =>
    some .bottom
  | some { extraCosts := [{ cost := .putHandCardAtDeckIndex preceding, optional := false, cond := none }], .. } =>
    some (.index preceding)
  | _ => none

/-- At announcement, an indexed deck cost requires a different card in the payer's hand.
Bottom-of-deck costs are checked after mode selection with the remaining costs. -/
def hasHandDeckPlayCost (s : GameState) (p : PlayerId) (id : ObjId) (card : CardDef) : Bool :=
  match singleHandDeckPlayCost? card with
  | some (.index _) => (s.zone (.player p .hand)).any (· != id)
  | _ => true

/-- A mandatory destruction payment whose size depends on the chosen X. -/
def variablePermanentDestructionCost? (card : CardDef) : Option CardFilter :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .destroyVariablePermanents filter, optional := false, cond := none }], .. } =>
    some filter
  | _ => none

/-- A mandatory tap payment whose size depends on the declared X. -/
def variablePermanentTapCost? (card : CardDef) : Option CardFilter :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .tapVariablePermanents filter, optional := false, cond := none }], .. } =>
    some filter
  | _ => none

/-- Untapped permanents available to the player at announcement and at payment. -/
def permanentTapCostChoices (s : GameState) (p : PlayerId) (filter : CardFilter) : List ObjId :=
  (controlledPermanentsMatching s p filter).eraseDups.filter fun id =>
    (s.obj? id).any (!·.tapped)

/-- A supported optional destruction payment, selected before ordinary resources are paid. -/
def optionalPermanentPlayCost? (card : CardDef) : Option (CardFilter × Nat) :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .destroyPermanent filter (count + 1), optional := true, cond := none }], .. } =>
    some (filter, count + 1)
  | _ => none

/-- The optional selection of any matching permanent, confirmed before payment. -/
def anyPermanentPlayCost? (card : CardDef) : Option (List PermanentCostFilter) :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .destroyAnyPermanents filters, optional := true, cond := none }], .. } =>
    some filters
  | _ => none

/-- Union of the eligible controlled permanents in an optional cost. -/
def optionalPermanentCostChoices (s : GameState) (p : PlayerId)
    (filters : List PermanentCostFilter) : List ObjId :=
  (filters.flatMap fun selection =>
    (controlledPermanentsMatching s p selection.filter).filter fun id =>
      !selection.requiresCardObject || (s.obj? id).any (·.kind.isCard)).eraseDups

/-- A supported mandatory payment that destroys a number of matching controlled permanents. -/
def singlePermanentPlayCost? (card : CardDef) (declaredX : Nat := 0) : Option (CardFilter × Nat) :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .destroyPermanent filter count, optional := false, cond := none }], .. } =>
    some (filter, count)
  | _ => (variablePermanentDestructionCost? card).map (·, declaredX)

/-- Each declared permanent must be available before a player starts paying. -/
def hasPermanentPlayCost (s : GameState) (p : PlayerId) (card : CardDef) : Bool :=
  (singlePermanentPlayCost? card).all fun (filter, count) =>
    decide (count ≤ (permanentDestructionChoices s p filter).length)

/-- Check that there is a payable destruction or discard before announcing a mandatory mixed cost. -/
def hasMixedPlayCost (s : GameState) (p : PlayerId) (id : ObjId) (card : CardDef) : Bool :=
  (mixedPlayCost? card).all fun (filter, _, _, optional) =>
    optional || !(permanentDestructionChoices s p filter).isEmpty || hasMatchingCardInHand s p filter (some id)

/-- A required arsenal cost is only payable with an arsenal card other than the announced card. -/
def hasArsenalBottomPlayCost (s : GameState) (p : PlayerId) (id : ObjId) (card : CardDef) : Bool :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .putArsenalCardOnDeckBottom false, optional := false, cond := none }], .. } =>
    (s.zone (.player p .arsenal)).any (· != id)
  | _ => true

/-- Functional permanents can limit the number of non-attack action cards each hero plays. -/
def nonAttackActionLimitReached (s : GameState) (p : PlayerId) : Bool :=
  let count := s.nonAttackActionsThisTurn.count p
  ((activationArenaZones s).flatMap s.zone).any fun source =>
    (s.obj? source).any (fun obj => !obj.faceDown) &&
      (s.characteristics source).any (fun chars => !chars.abilitiesLost) &&
      (((s.objectFace? source).map (·.abilities)).getD []).any fun
        | .static_ none .self_ (.limitNonAttackActionCards limit) => decide (limit ≤ count)
        | _ => false

/-- The hero's continuous timing permissions for its controller's arsenal cards. -/
def heroAllowsArsenalInstant (s : GameState) (player : PlayerId) (card : CardFace) : Bool :=
  s.active.any (· != player) && (s.zone (.player player .hero)).any fun hero =>
    (s.obj? hero).any (fun obj => !obj.faceDown) &&
      (s.characteristics hero).any (fun chars => chars.controller == player && !chars.abilitiesLost) &&
      (((s.objectFace? hero).map (·.abilities)).getD []).any fun
        | .static_ none .self_ (.playArsenalAsInstantOffTurn filter) => cardFaceMatches filter card
        | _ => false

/-- A face-up arena source can grant its controller instant timing for matching prints. -/
def arenaAllowsInstantPlay (s : GameState) (player : PlayerId) (card : CardFace) : Bool :=
  ((activationArenaZones s).flatMap s.zone).any fun source =>
    (s.obj? source).any (!·.faceDown) &&
    ((((s.objectFace? source).map (·.abilities)).getD []).any fun
      | .static_ none .self_ (.playMatchingCardsAsInstant filter) => cardFaceMatches filter card
      | _ => false) &&
    (s.characteristics source).any (fun chars => chars.controller == player && !chars.abilitiesLost)

/-- A face-up arena source may prohibit opponents from playing or activating on its controller's turn. -/
def opposingAnnouncementsProhibited (s : GameState) (p : PlayerId) : Bool :=
  s.active.any fun active => p != active && ((activationArenaZones s).flatMap s.zone).any fun source =>
    (s.obj? source).any (fun obj => !obj.faceDown) &&
      ((((s.objectFace? source).map (·.abilities)).getD []).any fun
        | .static_ none .self_ .prohibitOpposingAnnouncementsOnYourTurn => true
        | _ => false) &&
      (s.characteristics source).any (fun chars => chars.controller == active && !chars.abilitiesLost)

/-- A functional public attack can stop opposing instant cards and native instant abilities. -/
def opposingInstantsProhibited (s : GameState) (p : PlayerId) : Bool :=
  let stack := s.zone .stack
  (stack ++ s.zone .combatChain).any fun id =>
    (stack.contains id || s.isSourceAttacking id) &&
      (s.obj? id).any (!·.faceDown) &&
      ((s.objectFace? id).any fun face => face.abilities.any fun
        | .static_ none .self_ .prohibitOpposingInstantsWhileAttackingOrOnStack => true
        | _ => false) &&
      (s.characteristics id).any (fun chars => chars.controller != p && !chars.abilitiesLost)

/-- Whether player `p` may announce playing card `id` from an allowed zone while holding priority
(CR 5.1.1, 4.3, 3.2.2, 7.1, 7.4, 7.6).
- Instants: playable anytime on priority.
- Actions: own Action Phase, empty stack, ≥1 AP, and either combat chain closed or (for Attack
  Action cards) in Resolution Step to continue a combat chain.
- Attack Reactions: Reaction Step as the attacking player (CR 7.4).
- Defense Reactions: Reaction Step as the defending player, respecting Dominate from hand (CR 7.4, 8.3.4). -/
def canPlayCard (s : GameState) (p : PlayerId) (id : ObjId) (asInstant : Bool := false)
    (mode : MeldMode := .left) : Bool :=
  let fromHand := id ∈ s.zone (.player p .hand)
  let arsenal := (arsenalPlayOrigins s p).find? (·.2 == id)
  let fromArsenal := arsenal.isSome
  let fromGraveyard := (s.zone (.player p .graveyard)).contains id &&
    (graveyardPlayCandidates s p).contains id
  let fromDeck := asInstant && (deckTopInstantPlay? s p).any (·.1 == id)
  if !opposingAnnouncementsProhibited s p && !ownedCardAnnouncementDenied s p id && !s.isFrozen id &&
      !arsenal.any (fun (owner, _) => !(s.arsenalCardFreezeSources owner id).isEmpty) &&
      (fromHand || fromArsenal || canPlayFromBanished s p id || fromGraveyard || fromDeck) then
    match s.baseCardDefOf? id with
    | none => false
    | some registered =>
      let face := s.withOwnedHeroClasses id (registered.declaredSplitFace mode)
      let c := { registered with front := s.withOwnedAbilitySuppression id face }
      let meetsRequirement := c.front.playRequirement.all fun
        | .boostedAtLeast count => decide (count ≤ s.boostsThisTurn.count p)
        | .needsChainLinks supertype count => decide (count ≤ s.controlledChainLinkCount p supertype)
        | .controlsNamedArenaObject names => s.controlsNamedArenaObject p names
        | .controlledPermanentCountGe filter minimum =>
          decide (minimum ≤ s.visibleControlledPermanentCount p filter)
        | .controlsExactlyRunechants count => (controlledRunechants s p).length == count
        | .banishedSixPowerThisTurn => s.banishedSixPowerThisTurn.contains p
        | .colorEnteredSoulThisTurn color => s.colorsEnteredSoulThisTurn.contains (p, color)
        | .banishedBloodDebtAtLeast count => decide (count ≤ bloodDebtCount s p)
        | .playedBloodDebtAtLeast count => decide (count ≤ s.bloodDebtCardsPlayedThisTurn.count p)
        | .discardedSixPowerThisTurn => s.discardedSixPowerThisTurn.contains p
        | .attackedWithWeaponThisTurn => s.weaponAttackersThisTurn.contains p
        | .illusionistAttackDestroyedByPhantasmThisTurn => s.illusionistAttackDestroyedByPhantasmThisTurn.contains p
        | .firstActionOfTurn => s.active == some p && !s.tookActionThisTurn.contains p
        | .weaponAttacksAtLeast count => count ≤ s.weaponAttacksThisTurn.countP (fun (player, _) => player == p)
        | .outsideHand => !fromHand
        | .arsenalOnly => fromArsenal
        | .damagedThisTurn => s.tookDamage p
        | .dealtPhysicalDamageThisTurn => s.combatDamageDealersThisTurn.contains p
        | .pitchedMatchingThisTurn filter => s.pitchedMatchingThisTurn p filter
        | .activeLinkDefender filter =>
          (s.combat.bind CombatChain.activeLink?).any fun link => linkDefendedByMatching s link filter
        | .activeHeroAttack =>
          (s.combat.bind CombatChain.activeLink?).any (fun link => !link.attackLki.subtypes.contains .ally)
        | .wageredOnActiveLink =>
          (s.combat.bind CombatChain.activeLink?).any fun link => link.pendingWagers.any (·.controller == p)
        | .unmarked => !isPlayerMarked s p
      -- An arrow can only be played from arsenal while its player controls a bow (CR 8.2.6).
      let arrowAllowed :=
        if (s.characteristics id).any (fun chars => chars.subtypes.contains .arrow) then
          fromArsenal && ((activationArenaZones s).flatMap s.zone).any fun bow =>
            (s.obj? bow).any (fun obj => !obj.faceDown) &&
              (s.characteristics bow).any (fun chars =>
                chars.controller == p && chars.types.contains .weapon && chars.subtypes.contains .bow)
        else true
      let arsenalRequired := s.activeEffects.any fun effect =>
        effect.target == .player p && effect.op == .onlyPlayFromArsenal && !effect.waitsForNextTurn
      let playSupertypes := if registered.splitRight.isSome then c.front.supertypes else
        ((s.characteristics id).map (·.supertypes)).getD c.front.supertypes
      let restrictedSupertype := s.activeEffects.any fun effect =>
        match effect.target, effect.op with
        | .player player, .onlyPlayWithSupertype supertype =>
          player == p && !effect.waitsForNextTurn && !playSupertypes.contains supertype
        | _, _ => false
      let printedTiming := c.front.instantTiming.any fun
        | .offTurn => s.active.any (· != p)
        | .afterOtherNonAttackAction tag => hasPlayedOtherNonAttackAction s p id tag
        | .afterArcaneDamage => s.hasDealtArcaneDamage p false
        | .afterArcaneDamageToOpponent => s.hasDealtArcaneDamage p true
        | .afterCrowdResponse response => s.crowdResponsesThisTurn.contains (p, response)
        | .afterFusion => s.hasFusedThisTurn p
        | .afterCardEnteredSoul => s.cardsEnteredSoulThisTurn.contains p
        | .controlsNamedArenaObject names => s.controlsNamedArenaObject p names
        | .afterHeroLifeLoss => !s.lifeLostThisTurn.isEmpty
        | .higherLifeThanEachOpponent =>
          s.turnOrder.all fun hero => hero == p || s.lifeOf hero ≤ 0 || s.lifeLessThan hero p
        | .lowerLifeThanEachOpponent =>
          s.turnOrder.all fun hero => hero == p || s.lifeOf hero ≤ 0 || s.lifeLessThan p hero
      let hasTimingPermission := fromDeck || printedTiming || (fromArsenal && heroAllowsArsenalInstant s p c.front) ||
        arenaAllowsInstantPlay s p c.front || s.activeEffects.any (·.appliesInstantTiming p c.front
          (if fromArsenal && (s.obj? id).any (!·.faceDown) then some id else none)
          ((s.combat.bind CombatChain.activeLink?).map (·.linkId)))
      let basePower := if registered.splitRight.isSome then c.front.power
        else (s.characteristics id).bind (·.basePower)
      let restrictedPower := c.front.hasType .action && c.front.hasSubtype .attack &&
        (basePower.any (s.prohibitsAttackActionPower p) || s.prohibitsAttacksAtPower p basePower)
      let restrictedCost := c.front.cost.any (s.prohibitsPitchOrPlayCost p)
      let legalColors := (s.obj? id).all fun obj =>
        (s.withOwnedBasePropertyLoss obj c.front).colors.all (canPlayColor s p)
      let colorChoices := (c.front.playEffect.map (·.modes.filterMap (·.addedPlayColor))).getD []
      let hasColorChoice := colorChoices.isEmpty || colorChoices.any (canPlayColor s p)
      let restrictedActionCards := c.front.hasType .action &&
        (s.prohibitsActionCategory p (c.front.hasSubtype .attack || c.front.hasType .weapon) ||
          s.actionCardKindLimitReached p (c.front.hasSubtype .attack) ||
          (!c.front.hasSubtype .attack && nonAttackActionLimitReached s p))
      let prohibitedDefenseReaction := c.front.hasType .defenseReaction &&
        s.activeEffects.any (fun effect => effect.op == .forbidDefenseReactionCardPlays && !effect.waitsForNextTurn)
      let restrictedResponse := (c.front.hasType .instant || c.front.hasType .defenseReaction || asInstant ||
          (c.front.hasType .action && canPlayFromBanished s p id true)) && combatResponseRestricted s p
      if !registered.meldModes.contains mode || s.isCardNameRestricted id (some mode) (forPlay := true) (fromHand := fromHand) (announcing := some p) ||
          !c.isDeckCardType || !legalColors || !hasColorChoice || !meetsRequirement || cardPlayRevealCostBlocked s c ||
          !hasSingleDiscardPlayCost s p id c ||
          !hasHandDeckPlayCost s p id c || !hasPermanentPlayCost s p c ||
          !canReserveRandomBanishCost s p id c || !hasRequiredHandBanishPlayCost s p id c ||
          !hasArsenalBottomPlayCost s p id c || !hasMixedPlayCost s p id c ||
          !hasSelectedBanishPlayCost s p c ||
          !attackReactionCanTarget s p c ||
          !arrowAllowed || (arsenalRequired && !fromArsenal) || restrictedPower || restrictedCost ||
          prohibitedDefenseReaction || restrictedResponse || restrictedActionCards || restrictedSupertype ||
          (c.front.hasType .instant && opposingInstantsProhibited s p) ||
          !cardPlayCanTargetObjects s p c ||
          (cardWeaponTargetChoices s p c).any List.isEmpty ||
          (asInstant && !hasTimingPermission) then
        false
      else if c.front.hasType .instant &&
          (registered.splitRight.isNone || !c.front.hasType .action) then
        true
      else if c.front.hasType .action && (asInstant || canPlayFromBanished s p id true) then
        s.canTakeAction p
      else if c.front.hasType .action then
        let chainOk :=
          match s.combat with
          | none => true
          | some cc => cc.step == .resolution &&
            (c.front.hasSubtype .attack || (cardWeaponAttackSubtype? c).isSome)
        s.phase == .actionPhase &&
        s.active == some p &&
        (s.zone .stack).isEmpty &&
        chainOk &&
        s.canTakeAction p &&
        1 ≤ (s.poolOf p).actionPoints
      else if c.front.hasType .attackReaction then
        match s.combat with
        | some cc =>
          cc.step == .reaction &&
          match cc.activeLink? with
          | some link => link.attacker == p && !link.isPalaceEventAttack
          | none => false
        | none => false
      else if c.front.hasType .defenseReaction then
        match s.combat with
        | some cc =>
          cc.step == .reaction &&
          match cc.activeLink? with
          | some link =>
            let focused := if link.additionalAttackRecipients.isEmpty then link else link.focusAttackRecipient (.hero p) p
            canLinkTakeDefenseReaction s link p fromHand (c.front.hasType .block) &&
              linkAllowsDefender s focused id &&
              !linkForbidsDefenseReactions s link
                (if fromHand then .hand else if fromArsenal then .arsenal
                 else if fromGraveyard then .graveyard else .banished)
          | none => false
        | none => false
      else
        false
  else
    false

/-- The number of additional targets offered with the attack's optional resource cost. -/
def attackExtraTargetCount (s : GameState) (layer : ObjId) : Nat :=
  ((s.cardDefOf? layer).bind (·.front.playEffect)).map (·.additionalAttackTargets) |>.getD 0

/-- Whether the optional cost has enough distinct legal targets to declare. -/
def canDeclareExtraAttackTargets (s : GameState) (p : PlayerId) (layer : ObjId) : Bool :=
  let count := attackExtraTargetCount s layer
  count == 0 || count < (availableAttackRecipients s p (some layer)).length

/-- An announced attack can have the Crush label from a pending matching effect. -/
def declaredAttackHasCrush (s : GameState) (p : PlayerId) (layer : ObjId) : Bool :=
  matchesDamageCard s layer { keywords := [.crush] } ||
    s.activeEffects.any fun effect =>
      effect.controller == p && !effect.waitsForNextTurn &&
        match effect.target, effect.op with
        | .nextAttack filter, .grantAttackAbility (.triggered .onCrush ..)
        | .nextAttackCard filter, .grantAttackAbility (.triggered .onCrush ..)
        | .nextAttack filter, .grantKeyword .crush
        | .nextAttackCard filter, .grantKeyword .crush => matchesDamageCard s layer filter
        | _, _ => false

/-- Whether this one-use permission matches the attack action card being played. -/
def ContinuousEffect.allowsAdditionalAttackHero (effect : ContinuousEffect) (s : GameState)
    (p : PlayerId) (layer : ObjId) : Bool :=
  effect.controller == p && !effect.waitsForNextTurn &&
    match effect.target, effect.op with
    | .nextAttackCard filter, .mayAttackAdditionalHero =>
      matchesDamageCard s layer filter && declaredAttackHasCrush s p layer
    | _, _ => false

/-- Ask for a recipient when the attacking player has a genuine choice. -/
def attackRecipientPromptForSource (s : GameState) (p : PlayerId) (layer source : ObjId) : Option Frame :=
  let info := s.layerMeta.getD layer.n { controller := p }
  let required := if info.payAdditionalResources then attackExtraTargetCount s layer else 0
  let optional := if (s.obj? layer).any (·.kind.isCard) then
    s.activeEffects.countP (fun effect => effect.allowsAdditionalAttackHero s p layer)
    else 0
  let candidates := availableAttackRecipients s p (some source)
  let heroes := candidates.filter fun | .hero _ => true | _ => false
  match info.attackRecipient with
  | some first =>
    let selected := first :: info.additionalAttackRecipients
    let additional := info.additionalAttackRecipients.length
    if additional < required then
      some (.chooseAttackRecipient p layer (candidates.filter (!selected.contains ·)))
    else if additional < required + optional then
      let remaining := heroes.filter (!selected.contains ·)
      if remaining.isEmpty then none else some (.chooseAttackRecipient p layer remaining true)
    else none
  | none =>
    let primary := attackRecipientChoices s p (some source)
    match primary with
    | [] => none
    | [.hero hero] =>
      if required == 0 && (optional == 0 || heroes.length ≤ 1) &&
          hero == evalPlayerRef s p .opposingHero then none
      else some (.chooseAttackRecipient p layer primary)
    | _ => some (.chooseAttackRecipient p layer primary)

/-- Declare optional additional targets after declaring the corresponding cost, before paying it. -/
def attackRecipientFramesForSource (s : GameState) (p : PlayerId) (layer source : ObjId)
    (next : Frame) (rest : List Frame) : List Frame :=
  let pending := next :: rest
  match next with
  | .chooseOptionalPlayCost _ _ _ _ _ (.resources _) =>
    if 0 < attackExtraTargetCount s layer then pending
    else (attackRecipientPromptForSource s p layer source).toList ++ pending
  | _ => (attackRecipientPromptForSource s p layer source).toList ++ pending

/-- Add target selection before a regular attack pays its costs. -/
def attackRecipientFrames (s : GameState) (p : PlayerId) (layer : ObjId) (next : Frame)
    (rest : List Frame) : List Frame :=
  if isAttackLayer s layer && (attackHeroLimitFilter? s layer).isNone then
    attackRecipientFramesForSource s p layer ((attackProxySource? s layer).getD layer) next rest
  else next :: rest

/-- Strip a trailing `.combatStep .close _` frame when chaining a new attack during Resolution
Step so the Combat Chain remains open for Link 2+ (CR 7.6). -/
def dropPendingClose : List Frame → List Frame
  | .combatStep .close _ :: tail => tail
  | rest => rest

/-- Base `AssetCost` of playing card `c`, applying resource floor semantics (CR 5.1.5). -/
def cardPlayCost (c : CardDef) : AssetCost :=
  let base := c.front.cost.getD {}
  let ap := if c.front.hasType .action then max base.actionPoints 1 else base.actionPoints
  { base with actionPoints := ap }

/-- Check whether an effect increases the cost of the player's next action. -/
def ContinuousEffect.isNextActionCostFor (effect : ContinuousEffect) (p : PlayerId) : Bool :=
  !effect.waitsForNextTurn && effect.target == .nextActionBy p &&
    (match effect.op with | .addCostRes _ => true | _ => false)

/-- Consume the next-action surcharge and one use of each action allowance on a paid action. -/
def effectsAfterPayingAction (effects : List ContinuousEffect) (p : PlayerId) : List ContinuousEffect :=
  (effects.filter (fun effect => !effect.isNextActionCostFor p)).map fun effect =>
    match effect.op with
    | .limitActions remaining =>
      if effect.duration == .thisActionPhase && effect.target == .player p then
        { effect with op := .limitActions (remaining - 1) }
      else effect
    | _ => effect

/-- Sum the waiting increases before applying any discounts (CR 5.1.7). -/
def nextActionSurcharge (s : GameState) (p : PlayerId) : Nat :=
  s.activeEffects.foldl (fun total effect =>
    match effect.op with
    | .addCostRes n => if effect.isNextActionCostFor p then total + n else total
    | _ => total) 0

/-- Resource surcharges applying to the player's first attack (CR 5.1.7). -/
def nextAttackSurcharge (s : GameState) (p : PlayerId) : Nat :=
  s.activeEffects.foldl (fun total effect =>
    match effect.target, effect.op with
    | .nextAttackBy player, .addCostRes amount =>
      if player == p && !effect.waitsForNextTurn then total + amount else total
    | _, _ => total) 0

/-- Read ongoing weapon attack cost modifiers from functional arena abilities (CR 5.2.2b). -/
def installedWeaponAttackCostModifier (s : GameState) (p : PlayerId) (weapon : CardFace) : Int :=
  ((activationArenaZones s).flatMap s.zone).foldl (fun total source =>
    if (s.obj? source).any (fun object => !object.faceDown) &&
        (s.characteristics source).any (fun chars => chars.controller == p && !chars.abilitiesLost) then
      let abilities := ((s.objectFace? source).map (·.abilities)).getD []
      abilities.foldl (fun running ability =>
        match ability with
        | .static_ condition (.allAttacks filter) (.modifyCost amount) =>
          if cardFaceMatches filter weapon && condition.all (evalCondition s p source false) then
            running + amount else running
        | .static_ none (.allAttacks filter) (.modifyCostPerOpposingHero amount) =>
          if cardFaceMatches filter weapon then running + amount * Int.ofNat (s.opposingHeroCount p) else running
        | .static_ none .self_ (.discountFirstNamedWeaponAttack name amount) =>
          if weapon.names.contains name && !s.paidWeaponAttackNamesThisTurn.contains (p, name) then
            running - Int.ofNat amount else running
        | _ => running) total
    else total) 0

/-- The public face used to match prepared attack activation discounts. -/
def attackActivationFace? (s : GameState) (source : ObjId) : Option CardFace := do
  let printed ← s.objectFace? source
  let live ← s.characteristics source
  return { printed with
    name := live.name, splitNames := live.names, types := live.types, subtypes := live.subtypes,
    supertypes := live.supertypes, keywords := live.keywords, power := live.power }

/-- Read a prepared discount matching the characteristics of a card play or activation. -/
def ContinuousEffect.cardPlayOrActivationDiscount (effect : ContinuousEffect) (p : PlayerId)
    (supertypes : List Supertype) : Nat :=
  match effect.target, effect.op with
  | .player player, .discountNextCardPlayOrActivation supertype amount =>
    if player == p && !effect.waitsForNextTurn && supertypes.contains supertype then amount else 0
  | _, _ => 0

/-- Sum matching play and activation discounts while combat is open. -/
def cardPlayOrActivationDiscount (s : GameState) (p : PlayerId) (supertypes : List Supertype) : Nat :=
  if s.combat.isNone then 0 else
  s.activeEffects.foldl (fun total effect => total + effect.cardPlayOrActivationDiscount p supertypes) 0

/-- Read a resource discount reserved for this player's next activation. -/
def ContinuousEffect.nextActivationDiscount (effect : ContinuousEffect) (p : PlayerId)
    (subtypes : List Subtype := []) : Nat :=
  match effect.target, effect.op with
  | .player player, .discountNextActivation amount =>
    if player == p && !effect.waitsForNextTurn then amount else 0
  | .player player, .discountNextActivationSubtype kind amount =>
    if player == p && !effect.waitsForNextTurn && subtypes.contains kind then amount else 0
  | _, _ => 0

/-- Sum the resource discounts that apply to the next paid activation. -/
def nextActivationDiscount (s : GameState) (p : PlayerId) (subtypes : List Subtype := []) : Nat :=
  s.activeEffects.foldl (fun total effect => total + effect.nextActivationDiscount p subtypes) 0

/-- Sum resource discounts for this exact source's activated abilities. -/
def activationSourceDiscount (s : GameState) (p : PlayerId) (source : ObjId) : Nat :=
  s.activeEffects.foldl (fun total effect =>
    match effect.target, effect.op with
    | .obj id, .discountActivationFromSource amount =>
      if effect.controller == p && id == source && !effect.waitsForNextTurn then total + amount else total
    | _, _ => total) 0

/-- Apply prepared attack activation discounts for a weapon or ally (CR 5.2.2b). -/
def preparedAttackActivationResources (s : GameState) (p : PlayerId) (source : ObjId)
    (face : Option CardFace) (base : Int) : Nat :=
  (s.activeEffects.foldl (fun total effect =>
    let applies := match effect.target with
      | .nextWeaponAttack id => id == source
      | .weaponAttacks id => id == source
      | .nextAttack filter | .allAttacks filter => face.any (fun card => cardFaceMatches filter card)
      | _ => false
    if effect.controller == p && applies && !effect.waitsForNextTurn then
      match effect.op with
      | .addCostRes amount => total + Int.ofNat amount
      | .subCostRes amount => total - Int.ofNat amount
      | _ => total
    else total) base).toNat

/-- Whether a live grant lets this player waive base resources for the next attack with this weapon. -/
def mayWaiveWeaponAttackBaseResources (s : GameState) (p : PlayerId) (weapon : ObjId) : Bool :=
  s.activeEffects.any fun effect =>
    match effect.target, effect.op with
    | .player player, .waiveWeaponAttackBaseResources ordinal subtype =>
      player == p && !effect.waitsForNextTurn &&
        (s.characteristics weapon).any (·.subtypes.contains subtype) &&
        s.weaponAttacksThisTurn.countP (fun (attacker, subtypes) => attacker == p && subtypes.contains subtype) + 1 == ordinal
    | _, _ => false

/-- Apply the ongoing and next-attack modifiers before flooring the payment at zero (CR 5.2.2b). -/
def nextWeaponAttackResourceCost (s : GameState) (p : PlayerId) (weapon : ObjId) (base : Nat) : Nat :=
  let face := attackActivationFace? s weapon
  let staticModifier := (face.map (installedWeaponAttackCostModifier s p)).getD 0
  let sourceModifier := ((s.characteristics weapon).map fun chars =>
    (weaponStaticModifiers s weapon chars).foldl (fun total modifier =>
      match modifier with
      | .modifyCost delta => total + delta
      | _ => total) 0).getD 0
  let discount := cardPlayOrActivationDiscount s p ((face.map (·.supertypes)).getD [])
  preparedAttackActivationResources s p weapon face
    (Int.ofNat base + staticModifier + sourceModifier - Int.ofNat (discount + nextActivationDiscount s p ((face.map (·.subtypes)).getD [])))

/-- Read payment surcharges from currently functional installed cards. -/
def installedPaymentSurcharge (s : GameState) (p : PlayerId) : Nat :=
  ((installedArenaZones s).flatMap s.zone).foldl (fun total source =>
    if !(s.obj? source).any (fun object => !object.faceDown) then total else
    match s.characteristics source with
    | some chars =>
      if chars.abilitiesLost then total else
      let abilities := ((s.objectFace? source).map (·.abilities)).getD []
      abilities.foldl (fun running ability =>
        match ability with
        | .static_ none (.player .controller) (.addPaymentCost amount) =>
          if chars.controller == p then running + amount else running
        | .static_ none .self_ (.addOpposingPaymentCost amount) =>
          if chars.controller != p then running + amount else running
        | _ => running) total
    | none => total) 0

/-- Add the increases applying to every card play and activation by this player (CR 5.1.7, 5.2.2b). -/
def paymentResourceSurcharge (s : GameState) (p : PlayerId) : Nat :=
  s.activeEffects.foldl (fun total effect =>
    match effect.target, effect.op with
    | .player player, .addCostRes amount =>
      let active := effect.duration != .whileSourceInArena ||
        ((activationArenaZones s).flatMap s.zone).contains effect.source
      if player == p && !effect.waitsForNextTurn && active then total + amount else total
    | _, _ => total) (installedPaymentSurcharge s p)

/-- Count face-up permanents with a given card ID using their effective controller. -/
def controlledPermanentCount (s : GameState) (p : PlayerId) (card : CardId) : Nat :=
  let permanents := (allPlayers s.playerCount).flatMap fun owner => s.zone (.player owner .permanent)
  (permanents.filter fun obj =>
    (s.obj? obj).any (fun o => !o.faceDown && o.kind.cardId? == some card) &&
      (s.characteristics obj).any (fun chars => chars.controller == p)).length

/-- Count the specified counters on matching visible permanents controlled by this player. -/
def controlledMatchingCounterTotal (s : GameState) (p : PlayerId) (filter : CardFilter)
    (kind : CounterKind) : Nat :=
  (permanentDestructionChoices s p filter).foldl (fun total id =>
    total + ((s.obj? id).map (·.counterCount kind)).getD 0) 0

/-- Resource adjustments from the announced card's own static abilities (CR 5.1.7). -/
def cardStaticResourceAdjustment (s : GameState) (p : PlayerId) (card : CardDef)
    (fromBanished : Bool := false) (source : Option ObjId := none) : Int :=
  card.front.abilities.foldl (fun total ability =>
    match ability with
    | .static_ none .self_ (.modifyPlayCostPerPermanent permanent delta) =>
      total + delta * Int.ofNat (controlledPermanentCount s p permanent)
    | .static_ none .self_ (.modifyPlayCostPerMatchingPermanent filter delta) =>
      total + delta * Int.ofNat (s.visibleControlledPermanentCount p filter)
    | .static_ none .self_ (.modifyPlayCostPerEquipped filter delta) =>
      total + delta * Int.ofNat (s.countMatchingEquippedCards p filter)
    | .static_ none .self_ (.modifyPlayCostPerActiveDefender delta) =>
      let defenders := ((s.combat.bind CombatChain.activeLink?).map s.liveDefenderCount).getD 0
      total + delta * Int.ofNat defenders
    | .static_ (some .usurpedThisTurn) .self_ (.modifyCost delta) =>
      if s.usurpersThisTurn.contains p then total + delta else total
    | .static_ (some (.equippedCountGe filter minimum)) .self_ (.modifyCost delta) =>
      if minimum ≤ s.countMatchingEquippedCards p filter then total + delta else total
    | .static_ none .self_ (.modifyPlayCostPerRunechant delta) =>
      total + delta * Int.ofNat (controlledRunechants s p).length
    | .static_ none .self_ (.modifyPlayCostPerCharge delta) =>
      total + delta * Int.ofNat (s.chargedThisTurn.count p)
    | .static_ none .self_ .discountByDaggerDamage =>
      total - Int.ofNat (daggerDamageDealtOnChain s p)
    | .static_ none .self_ (.modifyPlayCostPerCounter filter kind delta) =>
      total + delta * Int.ofNat (controlledMatchingCounterTotal s p filter kind)
    | .static_ (some (.prevChainLinkNamed name)) .self_ (.modifyCost delta) =>
      if (s.combat.bind CombatChain.activeLink?).any (fun prior => (s.linkAttackNames prior).contains name) then
        total + delta else total
    | .static_ (some (.prevChainLinkNameContains word)) .self_ (.modifyCost delta) =>
      if (s.combat.bind CombatChain.activeLink?).any (fun prior =>
          ({ name := "", splitNames := s.linkAttackNames prior } : CardFace).containsNameWords word) then
        total + delta else total
    | .static_ (some .attackingMarkedHero) .self_ (.modifyCost delta) =>
      if (s.combat.bind CombatChain.activeLink?).any (fun link =>
        link.targetsHero && isPlayerMarked s link.defender) then total + delta else total
    | .static_ none .self_ (.modifyPlayCostPerChainLink supertype delta) =>
      total + delta * Int.ofNat (s.controlledChainLinkCount p supertype)
    | .static_ (some .attackSourceSharpened) .self_ (.modifyCost delta) =>
      let weapon := (s.combat.bind CombatChain.activeLink?).bind (·.attackSource)
      if weapon.any (fun id => s.sharpenedThisTurn.any (·.target == id)) then total + delta else total
    | .static_ (some condition@(.compareLifeToOtherHeroes _)) .self_ (.modifyCost delta) =>
      if evalCondition s p ⟨0⟩ false condition then total + delta else total
    | .static_ (some .lessGoldThanOpponent) .self_ (.modifyCost delta) =>
      if s.lessGoldThanOpponent p then total + delta else total
    | .static_ (some (.controlledTokenThisTurn token)) .self_ (.modifyCost delta) =>
      if s.tokensControlledThisTurn.contains (p, token) then total + delta else total
    | .static_ (some .drewCardThisTurn) .self_ (.modifyCost delta) =>
      if s.drewCardThisTurn.contains p then total + delta else total
    | .static_ (some (.crowdResponseThisTurn response)) .self_ (.modifyCost delta) =>
      if s.crowdResponsesThisTurn.contains (p, response) then total + delta else total
    | .static_ (some .intimidatedOpponentThisTurn) .self_ (.modifyCost delta) =>
      if s.intimidatedOpponentsThisTurn.contains p then total + delta else total
    | .static_ (some .playedFromBanished) .self_ (.modifyCost delta) =>
      if fromBanished then total + delta else total
    | .static_ (some .playedFromOwnBanished) .self_ (.modifyCost delta) =>
      if fromBanished && (source.bind s.obj?).all (·.owner == p) then total + delta else total
    | .static_ (some (.controlledPermanentCountGe filter minimum)) .self_ (.modifyCost delta) =>
      if minimum ≤ s.visibleControlledPermanentCount p filter then total + delta else total
    | _ => total) 0

/-- Check whether a play-specific cost modifier applies to this player and card (CR 5.1.7). -/
def ContinuousEffect.appliesCardPlayCost (effect : ContinuousEffect) (s : GameState)
    (p : PlayerId) (face : CardFace) : Bool :=
  !effect.waitsForNextTurn && match effect.target with
  | .cardPlaysBy affected filter _ => affected == p && cardFaceMatches filter face
  | .nextDefendingHeroPlay filter =>
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      link.defender == p && cardFaceMatches filter face)
  | _ => false

/-- Resource adjustments from functional equipped cards that modify matching card plays (CR 5.1.7). -/
def equippedCardPlayCostModifier (s : GameState) (p : PlayerId) (face : CardFace) : Int :=
  (s.equippedCardIds p).foldl (fun total source =>
    if (s.obj? source).any (!·.faceDown) &&
        (s.characteristics source).any (fun chars => chars.controller == p && !chars.abilitiesLost) then
      let abilities := ((s.objectFace? source).map (·.abilities)).getD []
      abilities.foldl (fun running ability =>
        match ability with
        | .static_ condition (.allMatching .controller filter) (.modifyCost amount) =>
          if cardFaceMatches filter face && condition.all (evalCondition s p source false) then
            running + amount else running
        | _ => running) total
    else total) 0

/-- Play cost adjustments from the player's functional hero. -/
def heroCardPlayCostModifier (s : GameState) (p : PlayerId) (card : CardFace) : Int :=
  ((s.heroTargetObject? p).toList.flatMap fun hero =>
    if (s.characteristics hero).any (fun live => live.controller == p && !live.abilitiesLost) then
      ((s.objectFace? hero).map (·.abilities)).getD []
    else []).foldl (fun total ability => match ability with
      | .static_ none (.allMatching .controller filter) (.modifyCostPerOpposingHero delta) =>
        if cardFaceMatches filter card then total + delta * Int.ofNat (s.opposingHeroCount p) else total
      | _ => total) 0

/-- Supertypes of a card as announced, including grants prepared for its next play. -/
def cardPlayPaymentSupertypes (s : GameState) (p : PlayerId) (card : CardDef) (source : Option ObjId) :
    List Supertype :=
  let live := source.bind fun id =>
    if card.splitRight.isSome && (s.obj? id).any (fun object => object.splitPlay.isNone) then none
    else (s.characteristics id).map (·.supertypes)
  s.activeEffects.foldl (fun tags effect =>
    if effect.waitsForNextTurn then tags else
    match effect.target, effect.op with
    | .player player, .nextPlayedCardSupertype supertype =>
      if player == p then insertUnique supertype tags else tags
    | .nextAttackCard filter, .nextPlayedCardSupertype supertype =>
      if effect.controller == p && cardFaceMatches filter card.front then insertUnique supertype tags else tags
    | _, _ => tags) (live.getD card.front.supertypes)

/-- Arena-wide costs watching cards played by any hero while their source stays tapped. -/
def tappedArenaPlayCostModifier (s : GameState) (face : CardFace) : Int :=
  ((activationArenaZones s).flatMap s.zone).eraseDups.foldl (fun total source =>
    if !(s.obj? source).any (fun object => !object.faceDown && object.tapped) ||
        (s.characteristics source).any (·.abilitiesLost) then total else
    (((s.objectFace? source).map (·.abilities)).getD []).foldl (fun sum ability =>
      match ability with
      | .static_ (some .sourceTapped) (.allMatchingCards filter) (.modifyCost delta) =>
        if cardFaceMatches filter face then sum + delta else sum
      | _ => sum) total) 0

/-- Resource adjustments applying to the announced action (CR 5.1.7). -/
def cardResourceAdjustment (s : GameState) (p : PlayerId) (card : CardDef)
    (fromBanished : Bool := false) (source : Option ObjId := none) : Int :=
  let playCost : Int := s.activeEffects.foldl (fun total effect =>
    if effect.appliesCardPlayCost s p card.front then
      match effect.op with
      | .addCostRes amount => total + Int.ofNat amount
      | .subCostRes amount => total - Int.ofNat amount
      | .addCostPerRunechant amount => total + amount * Int.ofNat (controlledRunechants s p).length
      | _ => total
    else total) 0
  let discount := cardPlayOrActivationDiscount s p (cardPlayPaymentSupertypes s p card source)
  Int.ofNat (paymentResourceSurcharge s p) + playCost - Int.ofNat discount +
  cardStaticResourceAdjustment s p card fromBanished source +
  equippedCardPlayCostModifier s p card.front + heroCardPlayCostModifier s p card.front +
  tappedArenaPlayCostModifier s card.front +
  (if card.front.hasType .action then
    let attackSurcharge := if card.front.hasSubtype .attack then nextAttackSurcharge s p else 0
    s.activeEffects.foldl (fun total effect =>
      match effect.target with
      | .nextAttackCard filter | .nextAttack filter =>
        if card.front.hasSubtype .attack && effect.controller == p &&
            !filter.isWeaponAttack && cardFaceMatches filter card.front then
          match effect.op with
          | .addCostRes n => total + Int.ofNat n
          | .subCostRes n => total - Int.ofNat n
          | _ => total
        else total
      | _ => total) (Int.ofNat (nextActionSurcharge s p + attackSurcharge))
  else 0)

/-- Arena discounts for the first card with a positive cost property played each turn (CR 2.2.4). -/
def firstCardResourceDiscount (s : GameState) (p : PlayerId) (base : Nat) : Nat :=
  if base == 0 || s.cardPlaysThisTurn.any (fun play => play.player == p && play.baseResourceCost > 0) then 0 else
  ((allPlayers s.playerCount).flatMap fun owner => s.zone (.player owner .permanent)).foldl (fun total source =>
    (s.installedStaticModifiers source).foldl (fun sum modifier =>
      match modifier with
      | (controller, _, .self_, .discountFirstCardWithPositiveCost amount) =>
        if controller == p then sum + amount else sum
      | _ => sum) total) 0

/-- Apply the announcing player's action and next-attack cost modifiers (CR 5.1.7). -/
def modifiedCardPlayCost (s : GameState) (p : PlayerId) (card : CardDef)
    (additionalResources : Nat := 0) (banishedDiscount : Nat := 0)
    (replaceBaseResources : Bool := false) (baseCost : Option AssetCost := none)
    (fromBanished : Bool := false) (declaredX : Nat := 0) (source : Option ObjId := none) : AssetCost :=
  let printed := match baseCost with
    | none => cardPlayCost card
    | some cost =>
      if card.front.hasType .action then { cost with actionPoints := max cost.actionPoints 1 }
      else cost
  let deckSurcharge := (source.bind fun id =>
    (s.layerMeta.get? id.n).bind (·.deckTopPlayGrant)).map (·.resourceSurcharge) |>.getD 0
  let base := Int.ofNat ((if replaceBaseResources then 0 else printed.resources) + additionalResources + deckSurcharge)
  let x := declaredX * card.front.xCostFactor
  let firstDiscount := firstCardResourceDiscount s p (printed.resources + x)
  let fixed := card.front.hasFixedCombatValues &&
    !source.any (fun id => (s.characteristics id).any (·.abilitiesLost))
  let resources := if fixed then (if replaceBaseResources then 0 else printed.resources)
    else clampNonNeg
      (base + cardResourceAdjustment s p card fromBanished source - Int.ofNat (banishedDiscount + firstDiscount))
  { printed with resources }

/-- The declared attack recipients, including the sole default hero when no choice is needed. -/
def attackRecipientsForPayment (s : GameState) (p : PlayerId) (layer : ObjId) : List AttackTarget :=
  let info := s.layerMeta.getD layer.n { controller := p }
  let declared := info.attackRecipient.toList ++ info.additionalAttackRecipients
  if info.attackTargetsExplicit || !declared.isEmpty then declared else
    let target := if ((s.cardDefOf? layer).bind cardWeaponAttackSubtype?).isSome then info.weaponTarget else none
    let source := (attackProxySource? s layer).or target |>.getD layer
    match attackRecipientChoices s p (some source) with
    | [.hero hero] => [.hero hero]
    | _ => []

/-- Identify the one-use discounts that apply to this attack's declared hero. -/
def namedHeroAttackDiscounts (s : GameState) (p : PlayerId) (layer : ObjId) : List (Nat × Nat) :=
  let available := s.activeEffects.filterMap fun effect =>
    if effect.target == .player p && !effect.waitsForNextTurn then
      match effect.op with
      | .discountNextAttackTargetingHeroName name amount => some (effect.id, name, amount)
      | _ => none
    else none
  if available.isEmpty || !isAttackLayer s layer then [] else
    let heroes := (attackRecipientsForPayment s p layer).filterMap fun | .hero hero => some hero | _ => none
    available.filterMap fun (id, name, amount) =>
      if heroes.any (fun hero => heroNamed s hero name) then some (id, amount) else none

/-- Apply ongoing discounts on cards attacking an infected hero. -/
def infectedHeroAttackPaymentCost (s : GameState) (p : PlayerId) (layer : ObjId) (cost : AssetCost) : AssetCost :=
  match (s.obj? layer).any (·.kind.isCard), s.objectFace? layer with
  | true, some face =>
    if !face.hasType .action || !face.hasSubtype .attack then cost else
    let discount := s.activeEffects.foldl (fun total effect =>
      match effect.op with
      | .discountPlayAttackingInfectedHero filter amount =>
        if effect.target == .player p && !effect.waitsForNextTurn && cardFaceMatches filter face then
          total + amount else total
      | _ => total) 0
    if discount != 0 && (attackRecipientsForPayment s p layer).any
        (fun | .hero hero => s.isInfected hero | _ => false) then
      { cost with resources := cost.resources - discount }
    else cost
  | _, _ => cost

/-- Apply recipient-dependent discounts after attack targets have been declared (CR 5.1.4, 5.1.7). -/
def attackRecipientPaymentCost (s : GameState) (p : PlayerId) (layer : ObjId) (cost : AssetCost) : AssetCost :=
  if (s.characteristics layer).any (·.fixedCombatValues) then cost else
  let cost := infectedHeroAttackPaymentCost s p layer cost
  let namedDiscount := (namedHeroAttackDiscounts s p layer).foldl (fun total (_, amount) => total + amount) 0
  { cost with resources := cost.resources - namedDiscount }

/-- Number of play-time modes (`ModeSpec`s) declared on `c`'s `playEffect` (CR 5.1.2a). -/
def cardModeCount (c : CardDef) : Nat :=
  match c.front.playEffect with
  | some ed => ed.modes.length
  | none => 0

/-- Extract the discrete resolution `Effect` of card `c` given an optional chosen mode index. -/
def cardResolveEffect (c : CardDef) (modeIdx : Option Nat) : Effect :=
  match c.front.playEffect with
  | none => .nop
  | some ed =>
    match modeIdx with
    | some idx =>
      match ed.modes[idx]? with
      | some ms => ms.body
      | none => ed.body
    | none => ed.body

/-- Matching targets in the controller's graveyard (CR 1.8.5d). -/
def graveyardTargetChoices (s : GameState) (p : PlayerId) (filter : CardFilter) : List ObjId :=
  (s.faceUpGraveyardContents p).filter fun id =>
    (s.objectFace? id).any (cardFaceMatches filter)

/-- Before an attack joins the chain, Combo reads its last existing attack (CR 8.3.6). -/
def playCostCondition (s : GameState) (p : PlayerId) (source : ObjId) (fromArsenal : Bool) :
    Condition → Bool
  | .prevChainLinkNamed name =>
    (s.combat.bind CombatChain.activeLink?).any (fun link => (s.linkAttackNames link).contains name)
  | condition => evalCondition s p source fromArsenal condition

/-- Whether this answer is affordable in the pool or by pitching. -/
def canAnswerEffectPayment (s : GameState) (payment : EffectResourcePayment) (accept : Bool) : Bool :=
  !accept || decide (payment.amount ≤ potentialResourceEnergy s payment.payer payment.reservedHandCard)

/-- A resolving effect may reserve a card for another part of its payment. -/
def canPitchForEffect (s : GameState) (p : PlayerId) (id : ObjId) (rest : List Frame) : Bool :=
  canPitchCard s p id && match rest with
    | .payEffectResources payment :: _ => payment.reservedHandCard != some id
    | _ => true

/-- Hand cards that can still be pitched for a resolving payment or for prevention. -/
def effectPitchableCards (s : GameState) (p : PlayerId) (rest : List Frame) : List ObjId :=
  (s.zone (.player p .hand)).filter (fun id => canPitchForEffect s p id rest)

/-- Bound the offered X choices by the energy available to pay the printed cost (CR 5.1.3a). -/
def printedXLimit (s : GameState) (p : PlayerId) (card : CardDef)
    (banishedDiscount : Nat := 0) (fromBanished : Bool := false) (source : Option ObjId := none) : Nat :=
  let base := cardPlayCost card
  let available := Int.ofNat (potentialResourceEnergy s p) - Int.ofNat (base.resources + base.chi)
  let firstDiscount := firstCardResourceDiscount s p (base.resources + card.front.xCostFactor)
  (available - cardResourceAdjustment s p card fromBanished source +
    Int.ofNat (banishedDiscount + firstDiscount)).toNat / card.front.xCostFactor

/-- A supported one-card Fusion reveal is offered only with an eligible hand card. -/
def revealPaymentFrame (s : GameState) (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
    (modeIdx : Option Nat) (cost : AssetCost) (filter : CardFilter) : Frame :=
  let eligible := (s.zone (.player p .hand)).any fun id =>
    (s.objectFace? id).any (cardFaceMatches filter)
  if eligible && !s.drawRevealSearchProhibited then
    .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.revealFromHand filter)
  else .playPayCost p layerId fromArsenal modeIdx cost

/-- Offer the next payable alternative before moving to ordinary asset payment. -/
def permanentResourcePaymentFrame (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
    (modeIdx : Option Nat) (cost adjusted : AssetCost) (discardAlternative : Option CardFilter) :
    List (CardFilter × Nat) → Frame
  | [] =>
    match discardAlternative with
    | some filter => .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.discardInsteadOfResources adjusted filter)
    | none => .playPayCost p layerId fromArsenal modeIdx cost
  | (filter, count) :: remaining =>
    .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost
      (.permanentsInsteadOfResources adjusted filter count remaining discardAlternative)

/-- Declare supported variable or additional costs before asset payment (CR 5.1.3, 5.1.6). -/
def cardPaymentFrame (s : GameState) (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
    (modeIdx : Option Nat) (cost : AssetCost) (offerBoost : Bool := true) : Frame :=
  let card := s.cardDefOf? layerId
  let face : Option CardFace := card.map (·.front)
  let playEffect : Option EffectDef := face.bind (·.playEffect)
  let info := s.layerMeta.getD layerId.n { controller := p }
  let discount := info.banishedResourceDiscount
  let printedLimit := card.bind fun c =>
    if info.variableResources.isSome then none
    else
      let permanents := ((variablePermanentDestructionCost? c).map fun filter =>
        (permanentDestructionChoices s p filter).length).orElse fun _ =>
        (variablePermanentTapCost? c).map fun filter => (permanentTapCostChoices s p filter).length
      if c.front.xCostFactor == 0 then permanents
      else
        let assets := if info.waivesBaseResources then 0
          else printedXLimit s p c discount info.fromBanished (some layerId)
        let graveyard := (variableGraveyardBanishCost? c).map fun filter =>
          (variableGraveyardBanishChoices s p filter).length
        some (min assets (min (graveyard.getD assets) (permanents.getD assets)))
  let boostOffers := if !offerBoost then 0 else
    let granted := ((attackLayerFace? s layerId).filter (!·.2)).map (fun (attack, _) =>
      s.activeEffects.countP fun effect =>
        effect.controller == p && !effect.waitsForNextTurn && match effect.target, effect.op with
        | .nextAttackCard filter, .grantKeyword .boost =>
          !filter.isWeaponAttack && cardFaceMatches filter attack
        | _, _ => false) |>.getD 0
    let printed := (face.map (·.keywords.count .boost)).getD 0
    min (printed + granted) (s.zone (.player p .deck)).length
  let permanentAlternatives := ((playEffect.map (·.permanentsInsteadOfResources)).getD []).filter
    fun (filter, count) => decide (0 < count ∧ count ≤ (permanentDestructionChoices s p filter).length)
  let withoutBase := (card.map fun definition =>
    modifiedCardPlayCost s p definition (banishedDiscount := discount) (replaceBaseResources := true)
      (fromBanished := info.fromBanished) (source := some layerId)).getD cost
  let adjusted := { withoutBase with actionPoints := cost.actionPoints }
  let discardAlternative := (playEffect.bind (·.discardInsteadOfResources)).filter fun filter =>
    (s.zone (.player p .hand)).any fun id =>
      (s.objectFace? id).any (cardFaceMatches filter) &&
      ((s.poolOf p).canPay adjusted || canPitchForCost s p adjusted (some id))
  if let some alternate := info.banishedWaiverAlternative then
    .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.waiveBanishedResources alternate)
  else if let some alternate := info.runeGateAlternative then
    .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.runeGate alternate)
  else if let some limit := printedLimit then
    .chooseVariableResources p layerId fromArsenal modeIdx cost limit false
  else if 0 < boostOffers then
    .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.boost boostOffers)
  else if (face.any (fun face => face.keywords.contains .beatChest)) &&
      hasMatchingCardInHand s p { minPower := some 6 } then
    .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.discardFromHand { minPower := some 6 })
  else if !info.runeGated && !info.waivesBaseResources && !permanentAlternatives.isEmpty then
    permanentResourcePaymentFrame p layerId fromArsenal modeIdx cost adjusted discardAlternative permanentAlternatives
  else if !info.waivesBaseResources &&
      playEffect.any (fun effect => effect.handCardInsteadOfResources || effect.banishHandInsteadOfResources) &&
      !(s.zone (.player p .hand)).isEmpty then
    let choice := if playEffect.any (·.banishHandInsteadOfResources) then
      OptionalPlayCost.banishHandInsteadOfResources adjusted
      else .handCardInsteadOfResources adjusted
    .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost choice
  else if let some filter := discardAlternative.filter (fun _ => !info.waivesBaseResources) then
    .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.discardInsteadOfResources adjusted filter)
  else match playEffect with
  | some { extraCosts := [{ cost := .countersInsteadOfResources filter kind count, optional := true, cond := none }], .. } =>
    let available := (counterGatherChoices s p layerId kind filter).map Prod.snd |>.sum
    if !info.waivesBaseResources && 0 < count && count ≤ available then
      .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.countersInsteadOfResources adjusted filter kind count)
    else .playPayCost p layerId fromArsenal modeIdx cost
  | some { extraCosts := [{ cost := .chargeHandCard, optional := true, cond := none }], .. } =>
    if (s.zone (.player p .hand)).isEmpty then .playPayCost p layerId fromArsenal modeIdx cost
    else .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost .charge
  | some { extraCosts := [{ cost := .putHandCardOnDeckTop, optional := true, cond := none }], .. } =>
    if (s.zone (.player p .hand)).isEmpty then .playPayCost p layerId fromArsenal modeIdx cost
    else .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost .putHandCardOnDeckTop
  | some { extraCosts := [{ cost := .revealHandCard filter, optional := true, cond := none }], .. } =>
    revealPaymentFrame s p layerId fromArsenal modeIdx cost filter
  | some { extraCosts := [{ cost := .revealHandCardsForPower filter minimum, optional := true, cond := none }], .. } =>
    if !s.drawRevealSearchProhibited && minimum ≤ availableRevealPower (powerRevealMaterials s p filter) then
      .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.revealHandPower filter minimum)
    else .playPayCost p layerId fromArsenal modeIdx cost
  | some { extraCosts := [{ cost := .singleFusion talent, optional := true, cond := none }], .. } =>
    revealPaymentFrame s p layerId fromArsenal modeIdx cost { supertypes := [.talent talent] }
  | some { extraCosts := [{ cost := .fusion requirement, optional := true, cond := none }], .. } =>
    if !s.drawRevealSearchProhibited && requirement.canComplete [] (fusionMaterials s p requirement) then
      .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.fusion requirement)
    else .playPayCost p layerId fromArsenal modeIdx cost
  | some { extraCosts := [{ cost := .payResources extra, optional := true, cond := none }], .. } =>
    if canDeclareExtraAttackTargets s p layerId then
      .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.resources extra)
    else .playPayCost p layerId fromArsenal modeIdx cost
  | some { extraCosts := [{ cost := .payX, optional := true, cond := cond }],
           onPayX := some (filter, _), .. } =>
    if cond.all (playCostCondition s p layerId fromArsenal) then
      .chooseVariableResources p layerId fromArsenal modeIdx cost
        (graveyardTargetChoices s p filter).length
    else .playPayCost p layerId fromArsenal modeIdx cost
  | some { extraCosts := [{ cost := .banishFromGraveyard filter 1, optional := true, cond := none }], .. } =>
    let candidates := graveyardTargetChoices s p filter
    if candidates.isEmpty then .playPayCost p layerId fromArsenal modeIdx cost
    else .chooseGraveyardCost p layerId fromArsenal modeIdx cost candidates
  | some { extraCosts := [{ cost := .banishHandCard filter, optional := true, cond := none }], .. } =>
    let eligible := (s.zone (.player p .hand)).any fun id =>
      (s.objectFace? id).any (cardFaceMatches filter) &&
        cost.resources + cost.chi ≤ potentialResourceEnergy s p (some id)
    if eligible then .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.banishFromHand filter)
    else .playPayCost p layerId fromArsenal modeIdx cost
  | some { extraCosts := [{ cost := .destroyPermanent filter (count + 1), optional := true, cond := none }], .. } =>
    if count + 1 ≤ (permanentDestructionChoices s p filter).length then
      .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost (.destroyPermanents filter (count + 1))
    else .playPayCost p layerId fromArsenal modeIdx cost
  | some { extraCosts := [{ cost := .destroyPermanent filter (count + 1), optional := false, cond := none }], .. } =>
    let candidates := permanentDestructionChoices s p filter
    .choosePermanentCost p layerId fromArsenal modeIdx cost (count + 1) candidates []
  | some { extraCosts := [{ cost := .destroyOrDiscard filter limit modeCap, optional, cond := none }], .. } =>
    let permanents := permanentDestructionChoices s p filter
    let hand := (s.zone (.player p .hand)).filter fun id =>
      (s.objectFace? id).any (cardFaceMatches filter)
    let selection : DeckSearchChoice := {
      destination := .player p .graveyard, reveal := false, mayFail := optional, shuffleAfter := false,
      searchesDeck := false, cappedSelectionGroups := [(permanents, limit), (hand, limit)],
      exactSelectionCount := if optional then none else some 1,
      declarePlayTargets := some {
        zone := .additionalMixedCost (modeCap > 0), layer := layerId, fromArsenal, modeIndex := modeIdx, cost } }
    .chooseShuffleCards p (if optional then 2 * limit else 1) (permanents ++ hand) [] false (some selection)
  | some { extraCosts := [{ cost := .destroyAnyPermanents filters, optional := true, cond := none }], .. } =>
    let candidates := optionalPermanentCostChoices s p filters
    if candidates.isEmpty then .playPayCost p layerId fromArsenal modeIdx cost else
    let selection : DeckSearchChoice := {
      destination := .player p .graveyard, reveal := false, mayFail := true, shuffleAfter := false,
      searchesDeck := false, declarePlayTargets := some {
        zone := .additionalPermanentCost, layer := layerId, fromArsenal, modeIndex := modeIdx, cost } }
    .chooseShuffleCards p candidates.length candidates [] false (some selection)
  | some { extraCosts := [{ cost := .destroyVariablePermanents filter, optional := false, cond := none }], .. } =>
    let count := info.variableResources.getD 0
    if count == 0 then .playPayCost p layerId fromArsenal modeIdx cost
    else .choosePermanentCost p layerId fromArsenal modeIdx cost count
      (permanentDestructionChoices s p filter) []
  | some { extraCosts := [{ cost := .tapVariablePermanents filter, optional := false, cond := none }], .. } =>
    let count := info.variableResources.getD 0
    if count == 0 then .playPayCost p layerId fromArsenal modeIdx cost
    else .choosePermanentCost p layerId fromArsenal modeIdx cost count
      (permanentTapCostChoices s p filter) []
  | _ => .playPayCost p layerId fromArsenal modeIdx cost

/-- A required hero followed by a bounded selection of living targets they control. -/
def heroAndLivingPlaySpec? : List TargetSpec → Option TargetSpec
  | [{ kind := .hero, filter := filter, minCount := 1, maxCount := some 1, .. },
     spec@{ kind := .livingCard false, minCount := 0, maxCount := some _, .. }] =>
    if filter == .any then some spec else none
  | _ => none

/-- Legal candidates for a hero declared before paying for a card (CR 5.1.4a). -/
def cardPlayHeroChoices (s : GameState) (p : PlayerId) (layerId : ObjId)
    (modeIdx : Option Nat) : List PlayerId :=
  let targets := ((s.cardDefOf? layerId).map (cardPlayTargets · modeIdx)).getD []
  if targets == [{ kind := .opposingHero }] then s.turnOrder.filter (· != p)
  else if (heroAndLivingPlaySpec? targets).isSome ||
      ((s.cardDefOf? layerId).bind (·.front.playEffect) |>.bind (·.variablePlayTargets)) ==
        some .zeroCostAurasOfTargetHero then
    s.turnOrder.filter (fun hero => s.lifeOf hero > 0)
  else s.turnOrder

/-- Find cards that the controller can spend on the declared modes. -/
def countedModePaymentChoices (s : GameState) (p : PlayerId) : CountedModePayment → List ObjId
  | .destroyPermanents filter =>
    (permanentDestructionChoices s p filter).filter fun id => (destroyObject s id).2.contains (.destroyed id)
  | .banishSoul =>
    (s.zone (.player p .soul)).filter fun id => (banishManyObjs s p false [id]).2.any fun
      | .banished _ _ false (some player) => player == p
      | _ => false

/-- Carry out each declaration in order, with a nonpayable number excluded before it can be picked. -/
def countedModePlayFrame (s : GameState) (p : PlayerId) (layer : ObjId) (card : CardDef)
    (rules : CountedModePlay) (fromArsenal : Bool) (cost : AssetCost) : Frame :=
  let info := s.layerMeta.getD layer.n { controller := p }
  let targets := countedModeTargetChoices s p card
  let payments := countedModePaymentChoices s p rules.payment
  let modeCount := (card.front.playEffect.map (·.modes.length)).getD 0
  let pay := Frame.playPayCost p layer fromArsenal none cost
  match info.countedModeCount with
  | none =>
    let upper := min payments.length (modeCount * rules.repeatLimit)
    let limit := if targets.isEmpty then 0 else upper
    .chooseVariableResources p layer fromArsenal none cost limit false (some (List.range (limit + 1)))
  | some 0 => pay
  | some count =>
    if info.countedModeIndices.length < count then .chooseMode p layer fromArsenal modeCount cost
    else if info.countedModeTargets.length < count then
      .choosePlayObject p layer fromArsenal none cost targets
    else if info.permanentCost.isSome then pay
    else
      let choice : DeckSearchChoice := {
        destination := .player p .graveyard, reveal := false, mayFail := false
        shuffleAfter := false, searchesDeck := false, exactSelectionCount := some count
        declarePlayTargets := some { zone := .countedModePayment, layer, fromArsenal, modeIndex := none, cost } }
      .chooseShuffleCards p count payments [] false (some choice)

/-- Select target declaration or cost payment after any required mode has been chosen (CR 5.1.4a). -/
def cardPlayTargetFrame (s : GameState) (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
    (modeIdx : Option Nat) (cost : AssetCost) : Frame :=
  let pay := cardPaymentFrame s p layerId fromArsenal modeIdx cost
  let chooseLiving (eligible : List ObjId) (maximum : Nat) :=
    if maximum == 0 || eligible.isEmpty then pay else
    let selection : DeckSearchChoice := {
      destination := .player p .permanent, reveal := false, mayFail := true, shuffleAfter := false
      searchesDeck := false, declarePlayTargets := some {
        zone := .livingArena, layer := layerId, fromArsenal, modeIndex := modeIdx, cost } }
    .chooseShuffleCards p maximum eligible [] false (some selection)
  match s.cardDefOf? layerId with
  | none => pay
  | some card =>
    let targets := cardPlayTargets card modeIdx
    let materials := groupedMaterialSlots (constructMaterialGroups s p (constructRequirements card))
    if let some counted := card.front.playEffect.bind (·.countedModes) then
      countedModePlayFrame s p layerId card counted fromArsenal cost
    else if !materials.isEmpty then
      let available := materials.flatten.eraseDups
      let candidates := available.filter fun id => completeGroupedSelection materials available [id]
      let declaration : DeckSearchChoice := {
        destination := .player p .permanent, reveal := false, mayFail := false, shuffleAfter := false
        searchesDeck := false, exactSelectionCount := some materials.length, requiredGroupedSelection := materials
        declarePlayTargets := some { zone := .controlledObjects, layer := layerId, fromArsenal, modeIndex := modeIdx, cost } }
      .chooseShuffleCards p materials.length candidates [] false (some declaration)
    else if let some filter := card.front.playEffect.bind (·.attackHeroLimitByEquipped) then
      let heroes := (availableAttackRecipients s p (some layerId)).filterMap fun target =>
        match target with
        | .hero hero => s.heroTargetObject? hero
        | _ => none
      let limit := min heroes.length (s.countMatchingEquippedCards p filter)
      let selection : DeckSearchChoice := {
        destination := .player p .hero, reveal := false, mayFail := true, shuffleAfter := false
        searchesDeck := false, declarePlayTargets := some {
          zone := .attackHeroes, layer := layerId, fromArsenal, modeIndex := modeIdx, cost } }
      .chooseShuffleCards p limit heroes [] false (some selection)
    else if let some group := card.front.playEffect.bind (·.variablePlayTargets) then
      let info := s.layerMeta.getD layerId.n { controller := p }
      if group == .zeroCostAurasOfTargetHero && info.heroTarget.isNone then
        .choosePlayHero p layerId fromArsenal modeIdx cost
      else
        let eligible := match group with
          | .controlled filter => (controlledCounterTargets s p filter true).erase layerId
          | .zeroCostAurasOfTargetHero => (info.heroTarget.map (zeroCostAuraTargets s)).getD []
          | .auraTokens => auraTokenTargets s
        match info.variableResources with
        | none =>
          let available := if let some filter := variablePermanentTapCost? card then
              (permanentTapCostChoices s p filter).length
            else if info.waivesBaseResources then 0 else
              printedXLimit s p card info.banishedResourceDiscount info.fromBanished (some layerId)
          .chooseVariableResources p layerId fromArsenal modeIdx cost (min available eligible.length) false
            (some (List.range (eligible.length + 1)))
        | some 0 => pay
        | some count =>
          let selection : DeckSearchChoice := {
            destination := .player p .permanent
            reveal := false
            mayFail := false
            shuffleAfter := false
            searchesDeck := false
            exactSelectionCount := some count
            declarePlayTargets := some {
              zone := .controlledObjects
              layer := layerId
              fromArsenal := fromArsenal
              modeIndex := modeIdx
              cost := cost } }
          .chooseShuffleCards p count eligible [] false (some selection)
    else if card.front.playEffect.any (·.requiresExactXObjectCost) then
      let candidates := (cardPlayObjectChoices s p card modeIdx).getD []
      let info := s.layerMeta.getD layerId.n { controller := p }
      match info.variableResources with
      | none =>
        let xLimit := if info.waivesBaseResources then 0 else
          printedXLimit s p card info.banishedResourceDiscount info.fromBanished (some layerId)
        let allowed := (candidates.filterMap (objectTargetResourceCost s)).eraseDups
        .chooseVariableResources p layerId fromArsenal modeIdx cost xLimit false (some allowed)
      | some x =>
        .choosePlayObject p layerId fromArsenal modeIdx cost
          (candidates.filter (fun target => objectTargetResourceCost s target == some x))
    else if let some spec := heroAndLivingPlaySpec? targets then
      match (s.layerMeta.get? layerId.n).bind (·.heroTarget) with
      | none => .choosePlayHero p layerId fromArsenal modeIdx cost
      | some owner =>
        let eligible := (livingTargetChoices s p spec).filter fun id =>
          (livingPermanent? s id).any (·.1 == owner)
        chooseLiving eligible (spec.maxCount.getD 0)
    else
    match targets, cardPlayObjectChoices s p card modeIdx, cardWeaponTargetChoices s p card with
    | [{ kind := .cardInZone .controller .graveyard, minCount := 0, maxCount := some maximum, filter, .. }], _, _ =>
      let graveyard := Zone.player p .graveyard
      let eligible := (s.zone graveyard).filter fun id => matchesPublicCombatCard s filter id
      if maximum == 0 || eligible.isEmpty then pay else
      let selection : DeckSearchChoice :=
        { destination := graveyard, reveal := false, mayFail := true, shuffleAfter := false,
          searchesDeck := false, declarePlayTargets := some { layer := layerId, fromArsenal, modeIndex := modeIdx, cost } }
      .chooseShuffleCards p maximum eligible [] false (some selection)
    | [spec@{ kind := .livingCard _, minCount := 0, .. }], _, _ =>
      let counted := card.front.playEffect.bind (·.livingTargetCapByPermanents)
      let limit := (counted.map (fun filter => (controlledPermanentsMatching s p filter).eraseDups.length)).getD
        (spec.maxCount.getD 0)
      chooseLiving (livingTargetChoices s p spec) limit
    | _, some targets, _ => .choosePlayObject p layerId fromArsenal modeIdx cost targets
    | _, none, some weapons => .choosePlayWeapon p layerId fromArsenal modeIdx cost weapons
    | _, none, none =>
      let body := cardResolveEffect card modeIdx
      let needsPair := targets == [{ kind := .hero }, { kind := .hero }] &&
        match body with
        | .prim (.arcaneDamageToMany (.pair (.ownerOfSlot 0) (.ownerOfSlot 1) _)) => true
        | _ => false
      let needsSingle := (targets == [{ kind := .hero }] || targets == [{ kind := .opposingHero }]) &&
        (body.bindHeroTarget p).isSome
      if needsPair || needsSingle then .choosePlayHero p layerId fromArsenal modeIdx cost else pay

/-- Bind the unique attack target before payment. Hero targets use their existing choice frame. -/
def cardAttackTarget? (s : GameState) (p : PlayerId) (layerId : ObjId) (modeIdx : Option Nat) : Option ObjId := do
  let card ← s.cardDefOf? layerId
  if !attackTargetEnabled s p card then none else
  let spec ← singleAttackTargetSpec card modeIdx
  let link ← s.combat.bind CombatChain.activeLink?
  matchingActiveAttack s link spec

/-- Record an automatically declared attack target in the layer's metadata. -/
def layerMetaWithAttackTarget (s : GameState) (p : PlayerId) (layerId : ObjId)
    (target : Option ObjId) : Std.ExtTreeMap Nat LayerInfo :=
  match target with
  | none => s.layerMeta
  | some attack =>
    let info := s.layerMeta.getD layerId.n { controller := p }
    s.layerMeta.insert layerId.n { info with attackTarget := some attack }

mutual

/-- Bind the declared living targets, suppressing each instruction with an invalid target. -/
def bindLivingCardTargets (targets : List (Option ObjId × Option PlayerId)) : Effect → Option Effect
  | .prim (.dealDamageToLiving kind (.slot index) amount preventable) =>
    let (target, hero) := targets[index]?.getD (none, none)
    some (match hero with
      | some player => .prim (.dealDamage kind (.seated player) amount preventable)
      | none => (target.map fun id => Effect.prim (.dealDamageToLiving kind (.declared id) amount preventable)).getD .nop)
  | .prim (.revealDeckTop (.damageTargetThenShuffle count filter kind (.inl (.slot index)))) =>
    let (target, hero) := targets[index]?.getD (none, none)
    let chosen := (hero.map Sum.inr).or (target.map fun id => Sum.inl (ObjRef.declared id))
    some ((chosen.map fun aim =>
      Effect.prim (.revealDeckTop (.damageTargetThenShuffle count filter kind aim))).getD .nop)
  | .prim (.destroyCards player (.allyAtCost (.slot 0) token)) =>
    let (target, hero) := targets[0]?.getD (none, none)
    some (if hero.isSome then .nop else
      (target.map fun id => Effect.prim (.destroyCards player (.allyAtCost (.declared id) token))).getD .nop)
  | .prim (.destroyFrozenAlly (.slot 0)) =>
    let (target, hero) := targets[0]?.getD (none, none)
    some (if hero.isSome then .nop else
      (target.map fun id => Effect.prim (.destroyFrozenAlly (.declared id))).getD .nop)
  | .grant (.obj (.slot index)) .cantUntap duration =>
    let target := targets[index]?.bind Prod.fst
    some ((target.map fun id => Effect.grant (.obj (.declared id)) .cantUntap duration).getD .nop)
  | .prim (.putHandCardIntoSoul optional reward eligible) =>
    match reward.arcaneDamage with
    | some (.inl (.slot index), amount) =>
      let (target, hero) := targets[index]?.getD (none, none)
      let recipient := (hero.map (Sum.inr ∘ PlayerRef.seated)).or (target.map (Sum.inl ∘ ObjRef.declared))
      some (.prim (.putHandCardIntoSoul optional
        { reward with arcaneDamage := recipient.map (·, amount) } eligible))
    | _ => none
  | .prim (.preventAllDamageOnce player filter (some (.slot index))) =>
    let target := targets[index]?.bind Prod.fst
    some ((target.map fun id =>
      Effect.prim (.preventAllDamageOnce player filter (some (.declared id)))).getD .nop)
  | .prim (.tapCards (.selected (.slot index) tapped)) =>
    let target := targets[index]?.bind Prod.fst
    some ((target.map fun id => Effect.prim (.tapCards (.selected (.declared id) tapped))).getD .nop)
  | .prim (.arcaneDamageToMany (.fromHeroToLiving (.slot index) amount)) =>
    let (target, hero) := targets[index]?.getD (none, none)
    some (match hero with
      | some player => .prim (.arcaneDamageToMany (.fromHero (.seated player) amount))
      | none => (target.map fun id => Effect.prim (.arcaneDamageToMany (.fromHeroToLiving (.declared id) amount))).getD .nop)
  | .ifThen (.heroInGame (.ownerOfSlot index)) yes no =>
    match targets[index]?.bind Prod.snd with
    | none => bindLivingCardTargets targets no
    | some player =>
      some (.ifThen (.heroInGame (.seated player))
        ((yes.bindHeroTarget player index).getD yes) ((no.bindHeroTarget player index).getD no))
  | .ifThen condition yes no => do
    let granted ← bindLivingCardTargets targets yes
    let otherwise ← bindLivingCardTargets targets no
    return .ifThen condition granted otherwise
  | .may yes no => do
    let granted ← bindLivingCardTargets targets yes
    let otherwise ← bindLivingCardTargets targets no
    return .may granted otherwise
  | .mayTapPermanent filter reward =>
    (bindLivingCardTargets targets reward).map (.mayTapPermanent filter)
  | .banishChosen player zone optional classify yes no eligible excluded => do
    let ifBanished ← bindLivingCardTargets targets yes
    let otherwise ← bindLivingCardTargets targets no
    return .banishChosen player zone optional classify ifBanished otherwise eligible excluded
  | .seq effects => (bindLivingCardTargetsInList targets effects).map .seq
  | .bindNumber slot value body => (bindLivingCardTargets targets body).map (.bindNumber slot value)
  | .prim (.destroy .self_) => some (.prim (.destroy .self_))
  | .prim (.removeCounter .self_ kind amount) => some (.prim (.removeCounter .self_ kind amount))
  | .prim (.banishCardToPlay .self_ duration rebanish suppressed) =>
    some (.prim (.banishCardToPlay .self_ duration rebanish suppressed))
  | .prim (.putGraveyardCardOnDeck .controller filter bottom mayDecline bonus limit reveal) =>
    some (.prim (.putGraveyardCardOnDeck .controller filter bottom mayDecline bonus limit reveal))
  | .grant .self_ (.grantKeyword keyword) duration =>
    some (.grant .self_ (.grantKeyword keyword) duration)
  | .grant .self_ (.addPower amount) duration =>
    some (.grant .self_ (.addPower amount) duration)
  | .prim (.amp .controller amount) => some (.prim (.amp .controller amount))
  | .prim (.createToken .controller token amount counters) =>
    some (.prim (.createToken .controller token amount counters))
  | .prim (.createTokenAmount .controller token amount goAgainThreshold entryCounter) =>
    some (.prim (.createTokenAmount .controller token amount goAgainThreshold entryCounter))
  | .prim (.preventNextDamage .controller count duration kind token maximum) =>
    some (.prim (.preventNextDamage .controller count duration kind token maximum))
  | .nop => some .nop
  | _ => none

/-- Bind the declared targets throughout the supported sequence. -/
def bindLivingCardTargetsInList (targets : List (Option ObjId × Option PlayerId)) : EffectList → Option EffectList
  | .nil => some .nil
  | .cons head tail => do
    let first ← bindLivingCardTargets targets head
    let rest ← bindLivingCardTargetsInList targets tail
    return .cons first rest

end

/-- Bind a single living target for earlier play and trigger callers. -/
def bindLivingCardTarget (target : Option ObjId) (hero : Option PlayerId) : Effect → Option Effect :=
  bindLivingCardTargets [(target, hero)]

/-- Bind one declared target. A missing indexed target suppresses this instruction. -/
def bindPublicCardRef (targets : List (Option ObjId)) (index : Nat) (instruction : ObjRef → Effect) : Effect :=
  match targets[index]? with
  | some (some id) => instruction (.declared id)
  | some none => .nop
  | none => instruction (.slot index)

mutual

/-- Bind the chosen public cards, skipping effects that depend on an invalid target (CR 1.8.9, 5.3.4b). -/
def bindCombatCardTargets (targets : List (Option ObjId)) (attackSlots : List Bool) : Effect → Effect
  | .grant (.attacksWithWeapon (.slot index)) modifier duration =>
    bindPublicCardRef targets index fun ref => .grant (.attacksWithWeapon ref) modifier duration
  | .grant (.obj (.slot index)) modifier duration =>
    bindPublicCardRef targets index fun ref =>
      let target := match ref with
        | .declared id => if attackSlots[index]?.getD false then .paidAttack id else .obj ref
        | _ => .obj ref
      .grant target modifier duration
  | .prim (.moveCard (.slot index) zone position faceDown) =>
    bindPublicCardRef targets index fun ref => .prim (.moveCard ref zone position faceDown)
  | .prim (.banish (.slot index) faceDown) =>
    bindPublicCardRef targets index fun ref => .prim (.banish ref faceDown)
  | .prim (.banishCardToPlay (.slot index) duration rebanish suppressed) =>
    bindPublicCardRef targets index fun ref => .prim (.banishCardToPlay ref duration rebanish suppressed)
  | .prim (.phantasmOperation (.negate (.slot index))) =>
    bindPublicCardRef targets index fun ref => .prim (.phantasmOperation (.negate ref))
  | .prim (.freezeObject (.slot index) duration unfreeze) =>
    bindPublicCardRef targets index fun ref => .prim (.freezeObject ref duration unfreeze)
  | .prim (.destroy (.slot index)) =>
    bindPublicCardRef targets index fun ref => .prim (.destroy ref)
  | .onAttackHitThisTurn watch@{ weapon := .targetSlot index, .. } body =>
    match targets[index]?.join with
    | some weapon => .onAttackHitThisTurn { watch with weapon := .exact weapon } body
    | none => .nop
  | .destroyAttackSourceOnCombatClose (.slot index) =>
    bindPublicCardRef targets index .destroyAttackSourceOnCombatClose
  | .prim (.transform (.targetedToken filter card (.slot index) power)) =>
    bindPublicCardRef targets index fun ref => .prim (.transform (.targetedToken filter card ref power))
  | .prim (.transform (.invocation filter (.slot index))) =>
    bindPublicCardRef targets index fun ref => .prim (.transform (.invocation filter ref))
  | .prim (.transform (.awaken (.slot index))) =>
    bindPublicCardRef targets index fun ref => .prim (.transform (.awaken ref))
  | .prim (.transform (.copyAttackFace (.slot index) face)) =>
    bindPublicCardRef targets index fun ref => .prim (.transform (.copyAttackFace ref face))
  | .prim (.equipmentOperation (.destroyEvoMaterial (.gainLowCostItem previous (.slot index)) material)) =>
    bindPublicCardRef targets index fun ref =>
      .prim (.equipmentOperation (.destroyEvoMaterial (.gainLowCostItem previous ref) material))
  | .prim (.clearCountersWithReward (.slot index) kind reward) =>
    bindPublicCardRef targets index fun ref => .prim (.clearCountersWithReward ref kind reward)
  | .prim (.removeAllCounters (.slot index) kind) =>
    bindPublicCardRef targets index fun ref => .prim (.removeAllCounters ref kind)
  | .prim (.removeCounter (.slot index) kind amount) =>
    bindPublicCardRef targets index fun ref => .prim (.removeCounter ref kind amount)
  | .prim (.removeWeaponCounter (.slot index) kind reward optional follow) =>
    bindPublicCardRef targets index fun ref => .prim (.removeWeaponCounter ref kind reward optional follow)
  | .prim (.addCounter (.slot index) counter amount) =>
    bindPublicCardRef targets index fun ref => .prim (.addCounter ref counter amount)
  | .seq body => .seq (bindCombatCardTargetList targets attackSlots body)
  | .may accept decline =>
    .may (bindCombatCardTargets targets attackSlots accept) (bindCombatCardTargets targets attackSlots decline)
  | .ifThen (.targetAttackOrdinal (.slot index) ordinal) result otherwise =>
    bindPublicCardRef targets index fun ref =>
      .ifThen (.targetAttackOrdinal ref ordinal) (bindCombatCardTargets targets attackSlots result)
        (bindCombatCardTargets targets attackSlots otherwise)
  | .banishChosen player zone optional classify result otherwise eligible excluded =>
    .banishChosen player zone optional classify (bindCombatCardTargets targets attackSlots result)
      (bindCombatCardTargets targets attackSlots otherwise) eligible excluded
  | .ifThen (.targetAttackAttacksMarkedHero (.slot index)) result otherwise =>
    bindPublicCardRef targets index fun ref =>
      .ifThen (.targetAttackAttacksMarkedHero ref) (bindCombatCardTargets targets attackSlots result)
        (bindCombatCardTargets targets attackSlots otherwise)
  | .ifThen (.targetCounterGe (.slot index) kind minimum) result otherwise =>
    bindPublicCardRef targets index fun ref =>
      .ifThen (.targetCounterGe ref kind minimum) (bindCombatCardTargets targets attackSlots result)
        (bindCombatCardTargets targets attackSlots otherwise)
  | .ifThen (.targetAttackHasKeyword (.slot index) keyword) result otherwise =>
    bindPublicCardRef targets index fun ref =>
      .ifThen (.targetAttackHasKeyword ref keyword) (bindCombatCardTargets targets attackSlots result)
        (bindCombatCardTargets targets attackSlots otherwise)
  | .ifThen (.targetAttackHasGoAgain (.slot index)) result otherwise =>
    bindPublicCardRef targets index fun ref =>
      .ifThen (.targetAttackHasGoAgain ref) (bindCombatCardTargets targets attackSlots result)
        (bindCombatCardTargets targets attackSlots otherwise)
  | .ifThen condition result otherwise =>
    .ifThen condition (bindCombatCardTargets targets attackSlots result) (bindCombatCardTargets targets attackSlots otherwise)
  | other => other

/-- Bind the chosen cards to each modifier in the effect sequence. -/
def bindCombatCardTargetList (targets : List (Option ObjId)) (attackSlots : List Bool) : EffectList → EffectList
  | .nil => .nil
  | .cons effect rest =>
    .cons (bindCombatCardTargets targets attackSlots effect) (bindCombatCardTargetList targets attackSlots rest)

end

/-- Bind a play or trigger with a single public object target. -/
def bindCombatCardTarget (target : Option ObjId) (attack : Bool) : Effect → Effect :=
  bindCombatCardTargets [target] [attack]

/-- Bind one separately declared living target using its live legality at resolution. -/
def playLivingTargetBinding (s : GameState) (info : LayerInfo) (spec : TargetSpec) (index : Nat) :
    Option ObjId × Option PlayerId :=
  let target := info.playLivingTargets[index]?.filter (livingTargetChoices s info.controller spec).contains
  (target, target.bind fun id => s.turnOrder.find? (fun player => s.isHeroTarget player id))

/-- A melded layer with two targets has no effect if neither declaration is still legal. -/
def meldedTargetsInvalid (s : GameState) (layer : ObjId) (info : LayerInfo) : Bool :=
  (s.obj? layer).any (·.splitPlay == some .both) &&
    (s.cardDefOf? layer).any fun card =>
      let targets := cardPlayTargets card info.modeIdx
      if let some (right, left) := pairedLivingTargetSpecs targets then
        (playLivingTargetBinding s info right 0).1.isNone &&
          (playLivingTargetBinding s info left 1).1.isNone
      else if let some (right, left) := livingThenPublicTargetSpecs targets then
        (playLivingTargetBinding s info right 0).1.isNone &&
          !(info.playObjectTarget.any ((publicCardTargetChoices s info.controller left).getD []).contains)
      else false

/-- Bind every chosen mode independently, including a paid mode whose target has since become invalid. -/
def resolveCountedModes (s : GameState) (card : CardDef) (play : EffectDef) (info : LayerInfo) : Effect :=
  let valid := countedModeTargetChoices s info.controller card
  let attack := (play.modes.head?.bind (·.targets.head?)).any fun target =>
    target.kind == .attackOnChainOrQueue || target.kind == .controlledAttackOnChainOrQueue
  .seqL ((info.countedModeIndices.zip info.countedModeTargets).filterMap fun (index, target) => do
    let mode ← play.modes[index]?
    if valid.contains target then some (bindCombatCardTarget (some target) attack mode.body) else none)

/-- Capture matching base abilities just after the original play or defend event. -/
def recordReplicatedChainFaces (s : GameState) (layers : Std.ExtTreeMap Nat LayerInfo) (id : ObjId) :
    Std.ExtTreeMap Nat LayerInfo :=
  match (s.printedObjectFace? id).bind (·.playEffect) |>.bind (·.replicateChainAbilities) with
  | none => layers
  | some filter =>
    if (s.characteristics id).any (·.abilitiesLost) then layers else
    let prior := layers.getD id.n { controller := ((s.obj? id).map (·.controller)).getD ⟨0⟩ }
    let sources := (s.matchingChainBaseFaces id filter).map fun (_, _, face) => face
    layers.insert id.n { prior with replicatedChainFaces := sources }

mutual

/-- Copy the parts of a resolution that can run without the donor's unannounced targets. -/
def inheritedResolutionWithoutTargets (count : Nat) : Effect → Effect
  | .seq effects => .seq (inheritedResolutionListWithoutTargets count effects)
  | .ifThen condition yes no =>
    if (List.range count).any fun index =>
      ((Effect.ifThen condition .nop .nop).bindHeroTarget ⟨0⟩ index).isSome then .nop
    else .ifThen condition (inheritedResolutionWithoutTargets count yes)
      (inheritedResolutionWithoutTargets count no)
  | .may yes no =>
    match inheritedResolutionWithoutTargets count yes, inheritedResolutionWithoutTargets count no with
    | .nop, .nop => .nop
    | accept, decline => .may accept decline
  | effect =>
    if (List.range count).any fun index => (effect.bindHeroTarget ⟨0⟩ index).isSome then .nop
    else
      let publicTargets := List.replicate count (none : Option ObjId)
      let livingTargets := List.replicate count ((none, none) : Option ObjId × Option PlayerId)
      let bound := bindCombatCardTargets publicTargets [] effect
      (bindLivingCardTargets livingTargets bound).getD bound

/-- Filter one copied sequence without treating independent instructions as targets. -/
def inheritedResolutionListWithoutTargets (count : Nat) : EffectList → EffectList
  | .nil => .nil
  | .cons effect rest => .cons (inheritedResolutionWithoutTargets count effect)
      (inheritedResolutionListWithoutTargets count rest)

end

/-- Read the card-layer's resolution effect with its declared target bound. -/
def cardLayerEffect (s : GameState) (layerId : ObjId) (info : LayerInfo) : Effect :=
  match s.cardDefOf? layerId with
  | none => .nop
  | some card =>
    let melded := (s.obj? layerId).any (·.splitPlay == some .both)
    let card := if !melded then card else
      (s.baseCardDefOf? layerId).map (fun original =>
        let side := if info.meldRightResolved then MeldMode.left else .right
        let face := s.withOwnedHeroClasses layerId (original.declaredSplitFace side)
        { card with front := s.withOwnedAbilitySuppression layerId face }) |>.getD card
    let targets := cardPlayTargets card info.modeIdx
    let effect := if info.orderedPlayModes.isEmpty then cardResolveEffect card info.modeIdx
      else Effect.seqL (info.orderedPlayModes.map fun index => cardResolveEffect card (some index))
    let copied := info.replicatedChainFaces.filterMap fun face => do
      let resolve ← face.playEffect
      -- Inherited costs, modes, and targets were absent from the completed declaration.
      if !resolve.modes.isEmpty || (!resolve.targets.isEmpty && resolve.requiresValidObjectTarget) then none
      else if resolve.targets.isEmpty then some resolve.body
      else some (inheritedResolutionWithoutTargets resolve.targets.length resolve.body)
    let effect := if copied.isEmpty then effect else .seqL (effect :: copied)
    if let some play := card.front.playEffect.filter (·.countedModes.isSome) then resolveCountedModes s card play info
    else if melded && targets.isEmpty then effect
    else if info.weaponTarget.any (fun id => !(cardWeaponTargetChoices s info.controller card).any (·.contains id)) then
      .nop
    else if let .prim (.flickDagger (.slot 0) target offLink outcome) := effect then
      (info.weaponTarget.map fun id => Effect.prim (.flickDagger (.declared id) target offLink outcome)).getD .nop
    else if let .prim (.arcaneDamageToMany (.livingObjects amount [] none)) := effect then
      match targets with
      | [spec@{ kind := .livingCard _, minCount := 0, .. }] =>
        let legal := livingTargetChoices s info.controller spec
        .prim (.arcaneDamageToMany (.livingObjects amount (info.playLivingTargets.filter legal.contains)))
      | _ => effect
    else if let some (first, second) := pairedLivingTargetSpecs targets then
      (bindLivingCardTargets [playLivingTargetBinding s info first 0, playLivingTargetBinding s info second 1]
        effect).getD .nop
    else if melded && !info.playLivingTargets.isEmpty && targets.any (fun spec =>
        match spec.kind with | .livingCard _ => true | _ => false) then
      match targets with
      | [spec] =>
        let (target, hero) := playLivingTargetBinding s info spec (if info.meldRightResolved then 1 else 0)
        if target.isSome then (bindLivingCardTarget target hero effect).getD .nop else .nop
      | _ => .nop
    else if let some (first, second) := pairedPublicTargetSpecs targets then
      let validate (spec : TargetSpec) (target : Option ObjId) :=
        target.filter ((publicCardTargetChoices s info.controller spec).getD []).contains
      bindCombatCardTargets [validate first info.playObjectTarget, validate second info.secondPlayObjectTarget]
        [first.kind == .attackOnChainOrQueue, second.kind == .attackOnChainOrQueue] effect
    else if hasMultiplePublicTargets targets then
      let selected := targets.zipIdx.map fun (spec, index) =>
        info.declaredPublicPlayTargets[index]?.filter ((publicCardTargetChoices s info.controller spec).getD []).contains
      bindCombatCardTargets selected (targets.map (fun spec => spec.kind == .attackOnChainOrQueue)) effect
    else if let some target := info.playObjectTarget then
      let valid := (cardPlayObjectChoices s info.controller card info.modeIdx).any (·.contains target) &&
        (!card.front.playEffect.any (·.requiresExactXObjectCost) ||
          info.variableResources.any (fun x => objectTargetResourceCost s target == some x))
      let targetsAttack := targets.any (fun spec =>
        spec.kind == .attackOnChainOrQueue || spec.kind == .controlledAttackOnChainOrQueue ||
          spec.kind == .attackAboveBasePower)
      if !valid && card.front.playEffect.any (·.requiresValidObjectTarget) then .nop
      else if targets.any (isPublicCardTarget ∘ TargetSpec.kind) then
        let selected := if valid then some target else none
        match effect with
        | .unlessPayResources (.ownerOfSlot 0) amount declined =>
          let payer := if targetsAttack then selected.bind (declaredAttackController? s) else none
          (payer.map fun player => Effect.unlessPayResources (.seated player) amount
            (bindCombatCardTarget selected targetsAttack declined)).getD .nop
        | _ =>
          let followsAttack := targetsAttack || (targets.any (·.kind == .combatCard) &&
            matchesAttackOnChainOrQueue s target .attackAction)
          let bound := bindCombatCardTarget selected followsAttack effect
          if publicObjectThenHero targets then
            (info.heroTarget.bind (fun hero => bound.bindHeroTarget hero 1)).getD bound
          else if targets.any (·.kind == .stackCard) then
            let owner := (selected.bind s.obj?).map (·.owner)
            (owner.bind bound.bindHeroTarget).getD bound
          else if targets.any (fun spec => match spec.kind with | .stackCardCostBelowControlled _ => true | _ => false) then
            let controller := ((s.obj? target).map (·.controller)).or info.playStackTargetController
            (controller.bind bound.bindHeroTarget).getD bound
          else bound
      else if !valid then .nop
      else
        let hero := (s.locate target).bind fun
          | .player player .hero => some player
          | _ => none
        (bindLivingCardTarget (some target) hero effect).getD .nop
    else match effect, info.heroTarget, info.secondHeroTarget with
    | .prim (.arcaneDamageToMany (.pair (.ownerOfSlot 0) (.ownerOfSlot 1) amount)), some first, some second =>
      .prim (.dealArcaneDamageToPair (.seated first) (.seated second) amount)
    | _, target, _ => (target.bind effect.bindHeroTarget).getD effect

/-- Whether the card-layer is a defense reaction. -/
def isDefenseReactionLayer (s : GameState) (id : ObjId) : Bool :=
  (s.cardDefOf? id).any fun card => card.front.hasType .defenseReaction

/-- Live opponents of the resolving Affliction's controller (CR 8.2.11c). -/
def afflictionControllerChoices (s : GameState) (p : PlayerId) : List PlayerId :=
  s.turnOrder.filter fun opponent => opponent != p && decide (0 < s.lifeOf opponent)

/-- An Affliction is declared for an opponent as it enters, without targeting them. -/
def afflictionControllerPrompt? (s : GameState) (layerId : ObjId) (info : LayerInfo) : Option Frame := do
  if !(s.zone .stack).contains layerId || !(s.characteristics layerId).any (·.subtypes.contains .affliction) then
    none
  else
    let controller := (s.obj? layerId).map (·.controller) |>.getD info.controller
    let choices := afflictionControllerChoices s controller
    if 1 < choices.length && !(info.afflictionController.any choices.contains) then
      some (.chooseAfflictionController controller layerId choices)
    else none

/-- The destination controller when a card resolves as a permanent. -/
def resolvedPermanentController (s : GameState) (layerId : ObjId) (info : LayerInfo) : Option PlayerId :=
  if (s.characteristics layerId).any (·.subtypes.contains .affliction) then
    let controller := (s.obj? layerId).map (·.controller) |>.getD info.controller
    let choices := afflictionControllerChoices s controller
    (info.afflictionController.filter choices.contains).or choices.head?
  else
    let permanent := (s.cardDefOf? layerId).any fun c =>
      c.front.hasSubtype .aura || c.front.hasSubtype .item ||
        c.front.hasSubtype .landmark || c.front.hasSubtype .ally ||
        c.front.hasSubtype .ash || c.front.hasSubtype .invocation || c.front.hasSubtype .figment
    if permanent then some info.controller else none

/-- Check printed, declared, or newly acquired Go Again at layer resolution (CR 5.3.5, 8.3.5). -/
def resolvedLayerGoAgain (s : GameState) (layerId : ObjId) (info : LayerInfo) : Bool :=
  let acquired := (s.zone .stack).contains layerId &&
    (s.characteristics layerId).any fun chars =>
      chars.types.contains .action && !chars.subtypes.contains .attack &&
        chars.keywords.contains .goAgain
  let watery := info.firstWateryGravePlay && grantFirstWateryGraveGoAgain s info.controller
  s.active == some info.controller && s.phase == .actionPhase &&
    (info.goAgain || acquired || watery) && layerCanGainGoAgain s layerId info.controller &&
    !meldedTargetsInvalid s layerId info

/-- Collect all registered abilities that observe an actual Go Again resolution (CR 8.3.5). -/
def goAgainResolutionTriggers (s : GameState) (p : PlayerId) : List (PendingTrigger × Bool) :=
  s.delayedTriggers.filterMap fun trigger =>
    match trigger.watch with
    | .goAgainThisTurn turn target =>
      if trigger.controller != p || turn != s.turn then none else
      some ({
        id := trigger.id, source := trigger.source, controller := p
        sourceLki := trigger.sourceLki.getD (captureLki s trigger.source p)
        effect := trigger.effect, livingTarget := some target : PendingTrigger
      }, false)
    | _ => none

/-- Recheck whether a defense reaction can become a defender when it resolves (CR 5.3.2b). -/
def canResolveDefenseReaction (s : GameState) (layerId : ObjId) (info : LayerInfo) : Bool :=
  let isBlock := (s.characteristics layerId).any (·.types.contains .block)
  (s.combat.bind CombatChain.activeLink?).any fun link =>
    let focused := if link.additionalAttackRecipients.isEmpty then link
      else link.focusAttackRecipient (.hero info.controller) info.controller
    canLinkTakeDefenseReaction s link info.controller
      (!info.fromArsenal && !info.fromBanished && !info.fromGraveyard) isBlock &&
      linkAllowsDefender s focused layerId &&
      !linkForbidsDefenseReactions s link
        (if info.fromArsenal then .arsenal else if info.fromBanished then .banished
         else if info.fromGraveyard then .graveyard else .hand)

/-- Bind pending defense modifiers to all matching cards in the same defense event (CR 7.0.5e). -/
def nextDefendGroupEffects (s : GameState) (player : PlayerId) (defenders : List ObjId)
    (effects : List ContinuousEffect) : List ContinuousEffect :=
  effects.map fun effect =>
    if effect.waitsForNextTurn then effect else
    match effect.target with
    | .nextMatchingDefender affected filter =>
      if affected != player then effect else
      match defenders.find? (matchesPublicCombatCard s filter · (includeTokens := true)) with
      | some id => { effect with target := .obj id, duration := .thisTurn }
      | none => effect
    | _ =>
      let matching := match effect.target with
        | .nextDefendGroup affected filter =>
          if affected != player then [] else
            defenders.filter (matchesPublicCombatCard s filter · (includeTokens := true))
        | .nextDefendObject id => defenders.filter (· == id)
        | _ => []
      if matching.isEmpty then effect else
        { effect with target := .objects matching, duration := .thisCombatChain }

/-- Apply a next-defender effect to the first defending card, in declaration order (CR 7.3.2c). -/
def nextDefendEffects (s : GameState) (p : PlayerId) (id : ObjId) (sourceLayer : Option ObjId := none) :
    List ContinuousEffect :=
  let matchesDefender (filter : CardFilter) :=
    match s.objectFace? id, s.characteristics id with
    | some printed, some effective =>
      cardFaceMatches filter { printed with keywords := effective.keywords }
    | _, _ => false
  let adjusted := s.activeEffects.filterMap fun effect =>
    match effect.target with
    | .nextDefend filter =>
      if effect.controller != p || sourceLayer == some effect.source then some effect
      else if matchesDefender filter then
        some { effect with target := .obj id, duration := .thisChainLink }
      else none
    | _ => some effect
  if sourceLayer.isSome then nextDefendGroupEffects s p [id] adjusted else adjusted

/-- Keep a defense reaction's card-specific modifier when it becomes a defender. The engine
rekeys the object on this move, while its defense effect still applies (CR 3.0.9, 5.3.6b). -/
def defenseReactionEffects (effects : List ContinuousEffect) (layer card : ObjId) :
    List ContinuousEffect :=
  effects.map fun effect =>
    let followed := effect.followPlayedCard layer card
    match effect.op with
    | .addDefense _ =>
      if effect.target == .obj layer && effect.duration == .thisChainLink then
        { effect with target := .obj card, source := if effect.source == layer then card else effect.source }
      else
        followed
    | _ => followed

/-- Roll back an in-progress card play to the saved pre-play snapshot (CR 5.1.1), falling back to
`fallback` if no snapshot was present. -/
def rollbackPlay (s : GameState) (fallback : List Frame) : GameState :=
  match s.playRollback with
  | some snap => s.restore snap
  | none => { s with pending := fallback }

/-- Spend `cost` from player `p`'s pool when `canPay` holds, using chi for generic resources only
as needed (CR 1.14.2b, 5.1.6). -/
def spendAssetCost (s : GameState) (p : PlayerId) (cost : AssetCost) : Option GameState :=
  let pool := s.poolOf p
  let chiForRes := cost.resources - pool.resources
  match pool.spend cost chiForRes with
  | some pool' => some (s.setPool p pool')
  | none => none

/-- Resume the original effect when its optional cost is declined. -/
def EffectResourcePayment.onDecline (payment : EffectResourcePayment) : Frame :=
  .run payment.controller payment.source payment.fromArsenal payment.env [payment.otherwise]

/-- Pay after accepting the offer, allowing the player to pitch until the cost is covered. -/
def payEffectResources (s : GameState) (payment : EffectResourcePayment) (rest : List Frame) : GameState :=
  let cost : AssetCost := { resources := payment.amount }
  match spendAssetCost s payment.payer cost with
  | some paid =>
    let next := if payment.whenPaid == .nop then rest
      else .run payment.controller payment.source payment.fromArsenal payment.env [payment.whenPaid] :: rest
    { paid with pending := next }
  | none =>
    if canPitchForCost s payment.payer cost payment.reservedHandCard then
      { s with pending := .choosePreventionPitch payment.payer :: .payEffectResources payment :: rest }
    else { s with pending := payment.onDecline :: rest }

/-- Whether a face-up object is controlled equipment with the required counter, if any (CR 1.8.5). -/
def equipmentControlledBy (s : GameState) (controller : Option PlayerId) (id : ObjId)
    (counter : Option CounterKind) : Bool :=
  (s.obj? id).any (fun o => !o.faceDown && counter.all fun kind => decide (0 < o.counterCount kind)) &&
    (s.characteristics id).any (fun c => controller.all (· == c.controller) && c.types.contains .equipment)

/-- A target must still be equipment in the arena controlled by the required player (CR 1.8.9, 3.1). -/
def matchesTriggerEquipment (s : GameState) (controller : Option PlayerId) (id : ObjId)
    (counter : Option CounterKind) : Bool :=
  ((activationArenaZones s).flatMap s.zone).contains id && equipmentControlledBy s controller id counter

/-- Face-up aura permanents eligible for a declaration, including auras used as attacks. -/
def triggerAuraChoices (s : GameState) (controller : Option PlayerId) (filter : CardFilter) : List ObjId :=
  (destructionCandidates s { filter with subtypes := .aura :: filter.subtypes }).filter fun id =>
    (s.characteristics id).any fun chars => controller.all (· == chars.controller)

/-- Face-up permanents, including equipment currently defending on the chain. -/
def triggerPermanentChoices (s : GameState) (filter : CardFilter) : List ObjId :=
  let equipment := ((s.combat.map (·.links)).getD []).flatMap fun link =>
    link.defendingEquipmentOrigins.map Prod.fst
  let defending := equipment.filter fun id =>
    (s.zone .combatChain).contains id && matchesPublicCombatCard s filter id (includeTokens := true)
  (destructionCandidates s filter ++ defending).eraseDups.filter fun id =>
    (s.characteristics id).any (!·.types.contains .hero)

/-- Match defending cards by their current public face and defending status (CR 1.8.5). -/
def defendingTargetChoices (s : GameState) (filter : CardFilter) : List ObjId :=
  (combatDefenderChoices s .any).eraseDups.filter fun id =>
    matchesPublicCombatCard s filter id (includeTokens := true)

/-- Enumerate the distinct pairs from the public list in a stable order. -/
def livingTargetPairs : List ObjId → List (Option PlayerId × Option ObjId × Option ObjId)
  | [] => []
  | target :: rest => rest.map (fun second => (none, some target, some second)) ++ livingTargetPairs rest

/-- Legal declarations for a pending trigger. Equipment defending on the chain is in the arena. -/
def PendingTrigger.targetChoices (t : PendingTrigger) (s : GameState) :
    List (Option PlayerId × Option ObjId) :=
  if let some spec := t.optionalAttackTarget then
    let attacks := ((s.zone .stack ++ s.zone .combatChain).filter
      (matchesAttackOnChainOrQueue s · spec.filter)).eraseDups
    (none, none) :: attacks.map (fun attack => (none, some attack))
  else if let some filter := t.defendingTarget then
    (defendingTargetChoices s filter).map fun id => (none, some id)
  else if let some offLink := t.daggerTarget then
    let daggers := ((activationArenaZones s).flatMap s.zone).filter (controlsDagger s t.controller · offLink)
    let heroes := if t.effect.needsDaggerHeroDeclaration then
      s.turnOrder.filterMap fun player => if (s.heroTargetObject? player).isSome then some (some player) else none
      else [none]
    daggers.flatMap fun dagger => heroes.map (fun hero => (hero, some dagger))
  else if t.permanentFreezeTarget then (freezablePermanents s).map fun id => (none, some id)
  else if let some player := t.itemTarget then (controlledLowCostItems s player).map fun id => (none, some id)
  else if let some filter := t.permanentTarget then (triggerPermanentChoices s filter).map fun id => (none, some id)
  else match t.auraTarget, t.equipmentTarget, t.livingTarget with
  | some (p, spec), _, _ =>
    let auras := match t.effect with
      | .prim (.banishedCardEffect (.untilAuraLeaves _ maximumCost)) =>
        temporaryBanishAuraChoices s t.controller maximumCost
      | _ => triggerAuraChoices s p spec.filter
    let targets := (auras.filter (fun id => !spec.excludeSource || id != t.source)).map fun id => (none, some id)
    if spec.minCount == 0 then (none, none) :: targets else targets
  | none, some (p, counter), _ =>
    ((activationArenaZones s).flatMap s.zone).filterMap fun id =>
      if equipmentControlledBy s p id counter then some (none, some id) else none
  | none, none, some spec =>
    let targets := (livingTargetChoices s t.controller spec).map fun id => (none, some id)
    if spec.minCount == 0 then (none, none) :: targets else targets
  | none, none, none =>
    if t.effect.needsHeroObjectDeclaration then
      (s.turnOrder.filter (fun player => (s.heroTargetObject? player).isSome)).map (fun player => (some player, none))
    else (t.heroChoices s.turnOrder).map fun p => (p, none)

/-- Include an optional second living object while preserving the single-target projection. -/
def PendingTrigger.targetDeclarations (t : PendingTrigger) (s : GameState) :
    List (Option PlayerId × Option ObjId × Option ObjId) :=
  let base := (t.targetChoices s).map fun (hero, first) => (hero, first, none)
  let pairs := (t.livingTarget.filter (·.maxCount == some 2)).map fun spec =>
    livingTargetPairs (livingTargetChoices s t.controller spec)
  base ++ pairs.getD []

/-- Match a declaration against a trigger and its target choices (CR 6.6.6a). -/
def PendingTrigger.matchesDeclaration (t : PendingTrigger) (s : GameState) (id : Nat) (p : PlayerId)
    (hero : Option PlayerId) (objectTarget : Option ObjId) (secondTarget : Option ObjId := none) : Bool :=
  t.id == id && t.controller == p && (t.targetDeclarations s).contains (hero, objectTarget, secondTarget)

/-- Advance to the next player in `order` who still controls at least one pending triggered ability,
returning `[.chooseTriggerOrder q rem]` or `[]` when all pending triggers are stacked (CR 6.6.6b). -/
def nextTriggerFrame (s : GameState) : List PlayerId → List Frame
  | [] => []
  | q :: rem =>
    if s.pendingTriggers.any (fun t => t.controller == q) then
      [.chooseTriggerOrder q rem]
    else
      nextTriggerFrame s rem

/-- Players receive no priority in the Start or End Phase (CR 4.2.1, 4.4.1). -/
def phaseResolvesWithoutPriority (phase : Phase) : Bool :=
  phase == .startPhase || phase == .endPhase

/-- Start, End and Close Step layers resolve while no player receives priority (CR 7.7.4). -/
def resolvesWithoutPriority (s : GameState) : Bool :=
  phaseResolvesWithoutPriority s.phase || s.combat.any (·.step == .close)

/-- Recognize an activated attack-layer which puts a searched card into the attack queue. -/
def searchesDeckForAttack : Effect → Bool
  | .prim (.heroGroup (.attackWithSearchedCard _)) => true
  | _ => false

/-- A generated attack may start once its previous link is resolved. -/
def generatedAttackWindow (s : GameState) : Bool :=
  s.combat.all (fun chain => chain.step == .resolution || chain.step == .layer)

/-- A proxy created by an effect waits for the current link to reach its Resolution Step. -/
def resolvableStack (s : GameState) : List ObjId :=
  (s.zone .stack).filter fun id =>
    !(s.layerMeta.get? id.n).any (·.generatedAttack) || generatedAttackWindow s

/-- A waiting attack starts immediately when its previous link and ordinary layers have resolved. -/
def generatedAttackReady (s : GameState) : Bool :=
  generatedAttackWindow s && !(s.zone .stack).isEmpty &&
    (s.zone .stack).all (fun id => (s.layerMeta.get? id.n).any (·.generatedAttack))

/-- Continue resolving remaining layers in an automatic phase or step. -/
def afterLayerResolution (s : GameState) : Frame :=
  if resolvesWithoutPriority s || generatedAttackReady s then .resolveStack
  else if (s.zone .stack).isEmpty && s.combat.any (·.step == .layer) then .combatStep .close ⟨0⟩
  else .priority (s.active.getD ⟨0⟩) 0

/-- A neutral Palace attack can eliminate its turn player while other players remain. -/
def palaceCombatTurnPlayerDefeated (s : GameState) : Bool :=
  (s.combat.bind CombatChain.activeLink?).any ChainLink.isPalaceEventAttack &&
    s.active.any (fun player => !playerStillAlive s player)

/-- Start a neutral attack's remaining priority with the next living seat when its turn player died. -/
def palaceCombatPriorityPlayer (s : GameState) : PlayerId :=
  let turnPlayer := s.active.getD ⟨0⟩
  if palaceCombatTurnPlayerDefeated s then
    ((clockwiseFrom s.playerCount turnPlayer).find? (fun player =>
      s.turnOrder.contains player && playerStillAlive s player)).getD turnPlayer
  else turnPlayer

/-- The source of a resolving ability layer, or the resolving card itself. -/
def resolvingSource (s : GameState) (layer : ObjId) : ObjId :=
  match (s.obj? layer).map Object.kind with
  | some (.layer src _ _ _) => src
  | _ => layer

/-- Recognize supported targets for a trigger affecting living objects. -/
def livingTriggerSpec? (effect : EffectDef) : Option TargetSpec := do
  let [spec] := effect.targets | none
  let .livingCard _ := spec.kind | none
  match effect.body with
  | .prim (.arcaneDamageToMany (.livingObjects _ [] none)) =>
    if spec.minCount == 0 && spec.maxCount == some 2 then some spec else none
  | _ =>
    if spec.minCount > 1 || spec.maxCount != some 1 ||
        (bindLivingCardTarget (some ⟨0⟩) none effect.body).isNone then none
    else some spec

/-- A supported trigger whose target is the single active attack (CR 6.6.6a). -/
def attackTriggerSpec? (effect : EffectDef) : Option TargetSpec := do
  let [spec] := effect.targets | none
  match effect.body with
  | .unlessPayResources _ _ (.grant (.obj (.slot 0)) _ _) =>
    if spec == { kind := .anyAttack, filter := spec.filter } then some spec else none
  | .grant (.obj (.slot 0)) _ _
  | .ifThen _ (.grant (.obj (.slot 0)) _ _) (.grant (.obj (.slot 0)) _ _) =>
    if spec == { kind := .attackOnChainOrQueue, filter := spec.filter, minCount := 0 } then some spec else none
  | _ => none

/-- Identify a triggered defense modifier that needs a single defending card. -/
def defendingTriggerFilter? (effect : EffectDef) : Option CardFilter := do
  let [{ kind := .cardDefendingAttack attack, filter, minCount := 1, maxCount := some 1, .. }] := effect.targets | none
  if attack != .any then none else
    match effect.body with
    | .grant (.obj (.slot 0)) (.addDefense _) .thisChainLink
    | .grant (.obj (.slot 0)) .halveBaseDefenseRoundedUp .thisTurn => some filter
    | _ => none

/-- Check Dagger declarations for direct flicks and optional flicks that destroy their target. -/
def daggerTriggerTarget? (effect : EffectDef) : Option Bool := do
  let declaresHero := effect.body.needsDaggerHeroDeclaration
  let daggerTargets := if declaresHero && effect.targets.drop 1 == [{ kind := .hero }] then effect.targets.take 1
    else if declaresHero then [] else effect.targets
  let [{ kind := .dagger .controller offLink, minCount := 1, maxCount := some 1, filter := filter, .. }] :=
    daggerTargets | none
  if filter != .any then none else
    match effect.body with
    | .prim (.flickDagger (.slot 0) _ restrict _)
    | .seq (.cons (.may (.prim (.flickDagger (.slot 0) _ restrict _)) .nop)
        (.cons (.prim (.destroy (.slot 0))) .nil)) =>
      if restrict == offLink then some offLink else none
    | _ => none

/-- Recognize a single equipment target and its optional counter requirement. -/
def equipmentTriggerCounter? (effect : EffectDef) : Option (Option CounterKind) := do
  let [spec] := effect.targets | none
  if spec != { kind := spec.kind } then none else
  match spec.kind, effect.body with
  | .equipment .defendingHero, .prim (.addCounter (.slot 0) _ _) => some none
  | .equipmentWithCounter .defendingHero counter, .prim (.destroy (.slot 0)) => some (some counter)
  | _, _ => none

/-- Recognize a targeted activation lock that can affect any equipment in the arena. -/
def anyEquipmentTrigger (effect : EffectDef) : Bool :=
  effect.targets == [{ kind := .anyPermanent, filter := { types := [.equipment] } }] &&
    effect.body == .prim (.lockEquipmentActivations (.slot 0))

/-- Recognize a triggered effect's supported aura declaration. -/
def auraTriggerTarget? (effect : EffectDef) (damageRecipient : Option PlayerId) :
    Option (Option PlayerId × TargetSpec) := do
  let [spec] := effect.targets | none
  match effect.body with
  | .prim (.banishedCardEffect (.untilAuraLeaves (.slot 0) _))
  | .decompose (.prim (.moveCard (.slot 0) .deck .bottom false)) =>
    if spec == { kind := .anyAura, filter := spec.filter, minCount := 0 } then some (none, spec) else none
  | .prim (.banish (.slot 0) _) =>
    if spec == { kind := .aura .defendingHero, filter := spec.filter, minCount := 0 } then
      damageRecipient.map fun player => (some player, spec)
    else none
  | .prim (.moveCard (.slot 0) .deck .bottom false) =>
    if spec == { kind := .anyAura, filter := spec.filter, excludeSource := true } then some (none, spec) else none
  | .prim (.destroy (.slot 0)) | .destroyThen (.slot 0) _ =>
    if spec != { kind := spec.kind, filter := spec.filter } then none else
    match spec.kind with
    | .aura .defendingHero => damageRecipient.map fun player => (some player, spec)
    | .anyPermanent =>
      if spec.filter.subtypes.contains .aura then some (none, spec) else none
    | _ => none
  | _ => none

/-- A trigger that freezes one public permanent while its own source remains in the arena. -/
def permanentFreezeTrigger (effect : EffectDef) : Bool :=
  effect.targets == [{ kind := .anyPermanent }] &&
    effect.body == .prim (.freezeObject (.slot 0) true false)

/-- Recognize a triggered instruction removing a counter from its declared permanent. -/
def permanentCounterTrigger? (effect : EffectDef) : Option CardFilter := do
  let [spec] := effect.targets | none
  if spec != { kind := .anyPermanent, filter := spec.filter } then none else
  match effect.body with
  | .prim (.removeCounter (.slot 0) _ _) => some spec.filter
  | _ => none

/-- Recognize a defense trigger targeting a low-cost item controlled by the attacking hero. -/
def attackingHeroItemTrigger (effect : EffectDef) : Bool :=
  effect.targets == [{ kind := .permanent .attackingHero, filter := .lowCostItem }] &&
    effect.body == .prim (.equipmentOperation (.destroyEvoMaterial (.gainLowCostItem .attackingHero (.slot 0))))

/-- Whether the engine supports the required declarations for a triggered effect (CR 6.6.6a). -/
def supportsTriggerTargets (effect : EffectDef) (damageRecipient : Option PlayerId := none) : Bool :=
  effect.targets.isEmpty || (livingTriggerSpec? effect).isSome || (attackTriggerSpec? effect).isSome ||
    anyEquipmentTrigger effect || attackingHeroItemTrigger effect || (daggerTriggerTarget? effect).isSome ||
    (defendingTriggerFilter? effect).isSome || permanentFreezeTrigger effect || (permanentCounterTrigger? effect).isSome ||
    (effect.targets == [{ kind := .hero }] &&
      (effect.body.needsHeroObjectDeclaration || (effect.body.bindHeroTarget ⟨0⟩).isSome)) ||
    (effect.targets == [{ kind := .opposingHero }] &&
      (effect.body.bindOpposingHeroTarget ⟨0⟩).isSome) ||
    (damageRecipient.isSome && (equipmentTriggerCounter? effect).isSome) ||
    (auraTriggerTarget? effect damageRecipient).isSome

/-- Only legal modes can be declared, and a selected mode must declare its target first. -/
def PendingTrigger.canChooseMode (trig : PendingTrigger) (s : GameState) (index : Nat) : Bool :=
  trig.selectedModeTarget.isNone && index < trig.modes.length &&
    (trig.modeTargets[index]?.join).all fun spec =>
      !((publicCardTargetChoices s trig.controller spec).getD []).isEmpty

/-- Eligible targets for the public object slot of the chosen trigger mode. -/
def PendingTrigger.chosenModeTargets (trig : PendingTrigger) (s : GameState) : List ObjId :=
  (trig.selectedModeTarget.bind (publicCardTargetChoices s trig.controller)).getD []

/-- Find matching triggers and their once-per-turn flags (CR 6.6). -/
def matchingCardTriggers (s : GameState) (source : ObjId) (controller : PlayerId) (fromArsenal : Bool)
    (abilities : List Ability) (matchesEvent : Trigger → Option Condition → Bool)
    (matchesOrdinal : Option Nat → Bool := Option.isNone) (damageRecipient : Option PlayerId := none) :
    List (PendingTrigger × Bool) :=
  abilities.zipIdx.filterMap fun (ability, abilityIdx) =>
    match ability with
    | .triggered trigger once ordinal cond eff =>
      let spec := attackTriggerSpec? eff
      let target := (spec.filter (·.minCount == 1)).bind fun rule =>
        (s.combat.bind CombatChain.activeLink?).bind fun link =>
          (matchingActiveAttack s link rule).map (rule, ·)
      let targetedModes := eff.modes.any fun mode => !mode.targets.isEmpty
      let supportedModes := eff.modes.isEmpty || (eff.targets.isEmpty &&
        (eff.modes.all fun mode => mode.onAttack.isNone && match mode.targets with
          | [] => true
          | [target] => eff.triggerModeCount.isNone && isPublicCardTarget target.kind &&
              target.minCount == 1 && target.maxCount == some 1
          | _ => false) &&
        (!targetedModes || eff.modes.any fun mode => mode.targets.head?.all fun target =>
          !((publicCardTargetChoices s controller target).getD []).isEmpty))
      if matchesOrdinal ordinal && matchesEvent trigger cond && supportsTriggerTargets eff damageRecipient && supportedModes &&
          eff.extraCosts.isEmpty && (spec.all (·.minCount == 0) || target.isSome) then
        some ({
          id := 0
          source := source
          sourceLki := captureLki s source controller
          controller := controller
          abilityIdx := abilityIdx
          fromArsenal := fromArsenal
          effect := if eff.modes.isEmpty then eff.body else .nop
          modes := eff.modes.map (·.body)
          modeTargets := if targetedModes then eff.modes.map (·.targets.head?) else []
          modeCount := eff.triggerModeCount
          requiresOpposingHero := eff.targets == [{ kind := .opposingHero }]
          equipmentTarget := if anyEquipmentTrigger eff then some (none, none) else
            (equipmentTriggerCounter? eff).bind fun counter =>
              damageRecipient.map (fun player => (some player, counter))
          auraTarget := auraTriggerTarget? eff damageRecipient
          permanentTarget := permanentCounterTrigger? eff
          attackTarget := target
          optionalAttackTarget := spec.filter (·.minCount == 0)
          daggerTarget := daggerTriggerTarget? eff
          permanentFreezeTarget := permanentFreezeTrigger eff
          defendingTarget := defendingTriggerFilter? eff
          livingTarget := livingTriggerSpec? eff }, once)
      else none
    | _ => none

/-- Collect matching triggers with no additional costs or per-turn limits (CR 6.6). -/
def collectCardTriggers (s : GameState) (source : ObjId) (controller : PlayerId) (fromArsenal : Bool)
    (abilities : List Ability) (matchesEvent : Trigger → Option Condition → Bool)
    (damageRecipient : Option PlayerId := none) :
    List PendingTrigger :=
  let triggers := (matchingCardTriggers s source controller fromArsenal abilities matchesEvent
    (damageRecipient := damageRecipient)).filterMap
    fun (trigger, once) => if once then none else some trigger
  triggers.zipIdx.map fun (trigger, idx) => { trigger with id := s.nextTimestamp + idx }

/-- Collect relevant abilities on installed arena objects under the player's control (CR 1.7.4, 3.0.14b). -/
def installedCardTriggers (s : GameState) (p : PlayerId) (matchesEvent : Trigger → Bool)
    (matchesOrdinal : Option Nat → Bool := Option.isNone) (includeAttackingAuras : Bool := false)
    (includeDefendingEquipment : Bool := false) :
    List (PendingTrigger × Bool) :=
  let installed := (installedArenaZones s).flatMap s.zone
  let sources := if includeAttackingAuras then installed ++ installedAurasOnChain s else installed
  let sources := if includeDefendingEquipment then sources ++ (s.zone .combatChain).filter (fun id =>
      (s.characteristics id).any (·.types.contains .equipment))
    else sources
  sources.flatMap fun source =>
    if (s.characteristics source).any (fun c => c.controller == p && !c.abilitiesLost) &&
        (s.obj? source).any (fun obj => !obj.faceDown) then
      let abilities := ((s.objectFace? source).map (·.abilities)).getD []
      matchingCardTriggers s source p false abilities (matchesOrdinal := matchesOrdinal) fun event cond =>
        matchesEvent event && (cond.map (evalCondition s p source false)).getD true
    else []

/-- Offer face-down equipment triggers privately before the simultaneous abilities are stacked. -/
def cloakedStartOffers (s : GameState) (p : PlayerId) : List Frame :=
  (s.equippedCardIds p).flatMap fun source =>
    if !(s.obj? source).any (fun object => object.faceDown && object.controller == p) then [] else
    let abilities := ((s.objectFace? source).map (·.abilities)).getD []
    abilities.zipIdx.filterMap fun
      | (.triggered .onOptionalStartOfTurnFaceDownEquipped false none none _, index) =>
        some (.chooseMay p source false []
          (.prim (.equipmentOperation (.face (.announceOptionalEquippedTrigger index)))) .nop)
      | _ => none

/-- Offer each qualifying face-down equipment ability only to the hero who was hit. -/
def cloakedHitOffers (s : GameState) (link : ChainLink) : List Frame :=
  let defender := link.defender
  if !link.hit || !link.targetsHero || s.result.isSome || decide (s.lifeOf defender ≤ 0) then [] else
    (s.equippedCardIds defender).flatMap fun source =>
      if !(s.obj? source).any (fun object => object.faceDown && object.controller == defender) then [] else
      let abilities := ((s.objectFace? source).map (·.abilities)).getD []
      abilities.zipIdx.filterMap fun
        | (.triggered (.onOptionalHitFaceDownEquipped criterion) false none none _, index) =>
          let qualifies := match criterion with
            | .attackKeyword keyword => linkHasKeyword s link keyword
            | .attackerUsedReaction => link.attackReactionUsed
            | .attackAboveBasePower => linkPowerExceedsBase s link
            | _ => false
          if qualifies then some (.chooseMay defender source false []
            (.prim (.equipmentOperation (.face (.announceOptionalEquippedTrigger index)))) .nop)
          else none
        | _ => none

/-- Observe an opponent's first off-turn card play or ability activation (CR 6.6). -/
def opponentFirstOffTurnTriggers (s : GameState) (actor : PlayerId) (event : Trigger)
    (priorPlay priorAbility : Bool) : List (PendingTrigger × Bool) :=
  (livingPlayers s).filter (· != actor) |>.flatMap fun observer =>
    installedCardTriggers s observer fun trigger =>
      trigger == event && s.active.any (· != actor) && !priorPlay && !priorAbility

/-- Collect triggers when the player finishes paying an activated ability (CR 5.2.2). -/
def paidActivationTriggers (s : GameState) (p : PlayerId) (activated : Option ObjId := none)
    (sourceFace : Option CardFace := none)
    (pitch : Option (Nat × List CardFace) := none) (currentRecorded : Bool := true) :
    List (PendingTrigger × Bool) :=
  let recurring := s.delayedTriggers.filterMap fun trigger =>
    match trigger.watch with
    | .activatedAbilityThroughNextTurn hero _ =>
      if hero != p then none else
        some ({ id := trigger.id, source := trigger.source, controller := trigger.controller
                sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
                effect := trigger.effect }, false)
    | _ => none
  let own := activated.toList.flatMap fun source =>
    let matchesPayment : Trigger → Bool
      | .onSelfActivateAbility => true
      | .onSelfActivateAbilityMatchingPitch index filter =>
        pitch.any fun (paidIndex, cards) => paidIndex == index && cards.any (cardFaceMatches filter)
      | _ => false
    (installedCardTriggers s p matchesPayment).filter (fun (trigger, _) => trigger.source == source)
  let observations := installedCardTriggers s p fun
    | .onActivateAbility => true
    | .onActivateAbilityFrom filter => sourceFace.any (cardFaceMatches filter)
    | _ => false
  let priorAbilities := s.abilityActivationsThisTurn.countP (fun q => q == p) -
    (if currentRecorded then 1 else 0)
  let observers := opponentFirstOffTurnTriggers s p .onOpponentFirstOffTurnAbility
    (s.cardPlaysThisTurn.any (·.player == p)) (0 < priorAbilities)
  observations ++ own ++ recurring ++ observers

/-- Match the printed abilities of a mentor in its owner's arsenal (Monarch errata). -/
def mentorArsenalTriggers (s : GameState) (p : PlayerId) (facingDown : Bool)
    (matchesEvent : Trigger → Bool) : List (PendingTrigger × Bool) :=
  (s.zone (.player p .arsenal)).flatMap fun source =>
    if (s.obj? source).any (fun object => object.faceDown == facingDown) then
      match s.objectFace? source with
      | some face =>
        if !face.hasType .mentor || (s.characteristics source).any (·.abilitiesLost) then [] else
        let matched := matchingCardTriggers s source p false face.abilities fun event condition =>
          matchesEvent event && condition.all (evalCondition s p source false)
        if facingDown then matched.map (fun (trigger, once) =>
          ({ trigger with sourceLki := { cardId := none, name := "", owner := p, controller := p } }, once))
        else matched
      | none => []
    else []

/-- Find arena abilities triggered by the card just discarded (CR 3.10, 6.6.5). -/
def discardEventTriggers (s : GameState) (p : PlayerId) (discarded : ObjId) (atRandom : Bool := false) :
    List (PendingTrigger × Bool) :=
  match s.objectFaceWithLivePower? discarded with
  | none => []
  | some face =>
    let own := matchingCardTriggers s discarded p false face.abilities fun trigger condition =>
      (trigger == .onSelfDiscard || (atRandom && trigger == .onSelfDiscardAtRandom)) &&
        condition.all (evalCondition s p discarded false)
    let installed := installedCardTriggers s p fun
      | .onDiscard filter duringAction =>
        (!duringAction || (s.phase == .actionPhase && s.active == some p)) &&
          cardFaceMatches filter face
      | .onDiscardAtRandom filter => atRandom && cardFaceMatches filter face
      | _ => false
    let delayed := if !atRandom then [] else s.delayedTriggers.filterMap fun trigger =>
      match trigger.watch with
      | .randomDiscardForRevealThisTurn turn filter =>
        if trigger.controller == p && turn == s.turn && cardFaceMatches filter face then
          some ({ id := trigger.id, source := trigger.source, controller := p
                  sourceLki := trigger.sourceLki.getD (captureLki s trigger.source p)
                  effect := .prim (.banishDiscardedThenRevealForDraw discarded filter) : PendingTrigger }, false)
        else none
      | _ => none
    own ++ installed ++ delayed

/-- Collect abilities that trigger on discards for the announced card's actual payment. -/
def cardPaymentDiscardTriggers (s : GameState) (payer : PlayerId) (card : CardFace)
    (events : List Event) : List (PendingTrigger × Bool) :=
  events.flatMap fun
    | .discarded player id =>
      if player != payer then [] else
        let abilities := ((s.objectFace? id).map (·.abilities)).getD []
        matchingCardTriggers s id player false abilities fun trigger condition =>
          match trigger with
          | .onSelfDiscardToPayFor filter =>
            cardFaceMatches filter card && condition.all (evalCondition s player id false)
          | _ => false
    | _ => []

/-- Observe the firing of a Trap, even if its triggered layer will ultimately do nothing. -/
def trapTriggerObservers (s : GameState) (trigger : PendingTrigger) : List (PendingTrigger × Bool) :=
  if !trigger.sourceLki.subtypes.contains .trap then [] else
  match s.combat.bind CombatChain.activeLink? with
  | none => []
  | some link =>
    (installedCardTriggers s trigger.controller (· == .onControlledTrapTriggered)).map fun (observer, once) =>
      match observer.effect with
      | .prim (.dealDamage kind .attackingHero amount preventable) =>
        ({ observer with effect := .prim (.dealDamage kind (.seated link.attacker) amount preventable) }, once)
      | _ => (observer, once)

/-- Queue abilities in event order, consuming a once-per-turn use as soon as it triggers (CR 6.6.5e). -/
def queueCardTriggers (s : GameState) (candidates : List (PendingTrigger × Bool)) : GameState :=
  let append (used : List (ObjId × Nat)) (pending : List PendingTrigger)
      (trigger : PendingTrigger) (once : Bool) :=
    let key := (trigger.source, trigger.abilityIdx)
    if once && used.contains key then (used, pending)
    else (if once then key :: used else used, trigger :: pending)
  let collected := candidates.foldl (fun (used, pending) (trigger, once) =>
    if once && used.contains (trigger.source, trigger.abilityIdx) then (used, pending)
    else
      let accepted := append used pending trigger once
      (trapTriggerObservers s trigger).foldl
        (fun (spent, queued) (observer, limited) => append spent queued observer limited) accepted)
    (s.triggeredThisTurn, [])
  let triggers := collected.2.reverse.zipIdx.map fun (trigger, idx) =>
    { trigger with id := s.nextTimestamp + idx }
  { s with
    triggeredThisTurn := collected.1
    pendingTriggers := if triggers.isEmpty then s.pendingTriggers else s.pendingTriggers ++ triggers
    nextTimestamp := s.nextTimestamp + triggers.length }

/-- Consume limited trigger uses without creating layers when a hit effect is suppressed (CR 6.6.5f). -/
def consumeSuppressedTriggerUses (s : GameState) (suppressed : Bool)
    (candidates : List (PendingTrigger × Bool)) : GameState :=
  { s with
    triggeredThisTurn := if suppressed then (queueCardTriggers s candidates).triggeredThisTurn else s.triggeredThisTurn }

/-- Find abilities on the pitched card and controlled permanents that observe the pitch. -/
def pitchEventTriggers (s : GameState) (p : PlayerId) (pitched : ObjId) : List (PendingTrigger × Bool) :=
  let abilities := ((s.objectFace? pitched).map (·.abilities)).getD []
  let triggers := matchingCardTriggers s pitched p false abilities fun trigger cond =>
    trigger == .onPitch && cond.all (evalCondition s p pitched false)
  let controllerTriggers := match s.objectFace? pitched with
    | none => []
    | some face => installedCardTriggers s p fun
      | .onControlledPitch filter => cardFaceMatches filter face
      | _ => false
  triggers ++ controllerTriggers.map fun (trigger, once) =>
    let effect := match trigger.effect with
      | .prim (.banishedCardEffect (.banishPitchedCard none)) =>
        .prim (.banishedCardEffect (.banishPitchedCard (some pitched)))
      | other => other
    ({ trigger with effect }, once)

/-- Queue pitch triggers without interrupting the payment that caused them (CR 6.6.6). -/
def queuePitchTriggers (s : GameState) (p : PlayerId) (pitched : ObjId) : GameState :=
  queueCardTriggers s (pitchEventTriggers s p pitched)

/-- Classify the layer whose resolution contains the current effect (CR 5.3, 1.7.4i). -/
def resolvingActionOrActivation (s : GameState) (rest : List Frame) : Bool :=
  let resolving := rest.findSome? fun
    | .finishResolve layer => some layer
    | _ => none
  resolving.any fun layer =>
    let qualifying := match (s.obj? layer).map Object.kind with
      | some (.layer _ _ _ false) => true
      | some (.card _ _) | some (.createdCard _) => (s.characteristics layer).any (fun card => card.types.contains .action)
      | _ => false
    (s.zone .stack).head? == some layer && qualifying

/-- Collect outside-arena triggers for cards moved from their deck into public view (CR 1.7.4i). -/
def faceUpDeckMoveTriggers (s : GameState) : Event → List (PendingTrigger × Bool)
  | .moved _ id (.player owner .deck) destination =>
    let publicDestination := match destination with
      | .player _ .deck | .player _ .hand | .player _ .inventory | .player _ .outside => false
      | _ => true
    if publicDestination &&
        (s.obj? id).any (fun obj => !obj.faceDown && obj.owner == owner) &&
        (s.characteristics id).any (fun chars => !chars.abilitiesLost) then
      let abilities := ((s.objectFace? id).map (·.abilities)).getD []
      matchingCardTriggers s id owner false abilities fun trigger cond =>
        trigger == .onDeckMoveFaceUp && (cond.map (evalCondition s owner id false)).getD true
    else []
  | _ => []

/-- Collect the banished card's own abilities once it is publicly in banishment (CR 6.6.5, 8.5.1). -/
def banishedCardTriggers (s : GameState) (events : List Event) (event : Event) :
    List (PendingTrigger × Bool) := Id.run do
  let .banished owner id false _ := event | return []
  let origin := events.findSome? fun
    | .moved _ moved origin (.player recipient .banished) =>
      if moved == id && recipient == owner then some origin else none
    | _ => none
  let some face := s.objectFace? id | return []
  if !(s.characteristics id).any (fun chars => !chars.abilitiesLost) then return []
  let fromHandOrDeck := origin.any fun zone =>
    match zone with
    | .player _ .hand | .player _ .deck => true
    | _ => false
  return matchingCardTriggers s id owner false face.abilities fun trigger condition =>
    (trigger == .onBanish || (fromHandOrDeck && trigger == .onBanishedFromHandOrDeck)) &&
      condition.all (evalCondition s owner id false)

/-- The optional inventory ability triggers after a Blood Debt loss reaches its printed life total. -/
def inventoryBloodDebtTriggers (s : GameState) (p : PlayerId) : List (PendingTrigger × Bool) :=
  if s.result.isSome || s.losesOwnedBaseProperty p .printedAbilities then [] else
    (s.zone (.player p .inventory)).flatMap fun source =>
      let back := (s.baseCardDefOf? source).bind (·.back)
      match back with
      | some face =>
        (matchingCardTriggers s source p false face.abilities fun trigger condition =>
          match trigger with
          | .onBloodDebtLifeThreshold life =>
            s.lifeOf p == Int.ofNat life && condition.all (evalCondition s p source false)
          | _ => false).map fun (trigger, limited) =>
            ({ trigger with sourceLki := { trigger.sourceLki with name := face.name, names := face.names } }, limited)
      | none => []

/-- Bind a hero's concealment trigger to the exact object that entered their banishment. -/
def heroBanishmentEntryTriggers (s : GameState) : Event → List (PendingTrigger × Bool)
  | .moved _ id origin (.player player .banished) =>
    if origin == .player player .banished then [] else
    let printed := installedCardTriggers s player (· == .onCardInOwnBanishment)
    printed.map fun (trigger, once) =>
      let choice : PublicConcealChoice := { scope := .banished (.seated player) }
      ({ trigger with effect := .prim (.concealPublicCards (.finish choice [id])) }, once)
  | _ => []

/-- Bind each installed source's choice to the exact card that publicly entered banishment. -/
def chosenNameBanishTriggers (s : GameState) (event : Event) : List (PendingTrigger × Bool) :=
  match event with
  | .banished _ id false _ =>
    let names := (s.characteristics id).map (·.allNames) |>.getD []
    if names.isEmpty then [] else
      let triggers := (allPlayers s.playerCount).flatMap fun player =>
        installedCardTriggers s player (· == .onChosenNameBanished) (includeAttackingAuras := true)
      triggers.filterMap fun (trigger, once) =>
        if (chosenChainCardName s trigger.source).any names.contains then
          let conceal := Effect.prim (.concealPublicCards (.finish { scope := .anyBanished } [id]))
          some ({ trigger with effect := conceal }, once)
        else none
  | _ => []

/-- Installed abilities triggered by a face-up card moving from deck to banishment. -/
def deckBanishTriggers (s : GameState) : Event → List (PendingTrigger × Bool)
  | .moved _ id (.player owner .deck) (.player destination .banished) =>
    if owner != destination || !(s.obj? id).any (fun obj => !obj.faceDown) then [] else
      match s.objectFace? id, s.characteristics id with
      | some face, some chars =>
        let effective := { face with
          types := chars.types, subtypes := chars.subtypes, supertypes := chars.supertypes,
          cost := chars.baseCost }
        (installedCardTriggers s owner fun
          | .onDeckCardBanished filter => cardFaceMatches filter effective
          | _ => false).map fun (trigger, once) =>
            match trigger.effect with
            | .prim (.installBanishedEventCard none) =>
              ({ trigger with effect := .prim (.installBanishedEventCard (some id)) }, once)
            | _ => (trigger, once)
      | _, _ => []
  | _ => []

/-- Observe an arena entry and preserve the exact new permanent for its pending effects. -/
def controlledPermanentEntryTriggers (s : GameState) (entering : ObjId) : List (PendingTrigger × Bool) :=
  match s.characteristics entering with
  | none => []
  | some card =>
    (installedCardTriggers s card.controller fun
      | .onControlledPermanentEnters filter => matchesPublicCombatCard s filter entering (includeTokens := true)
      | _ => false).map fun (trigger, once) =>
        let effect := match trigger.effect with
          | .prim (.moveCounterToEnteringPermanent kind none false) =>
            .prim (.moveCounterToEnteringPermanent kind (some entering))
          | .prim (.tapCards (.supportEnteringAlly resources none)) =>
            .prim (.tapCards (.supportEnteringAlly resources (some entering)))
          | other => other
        ({ trigger with effect }, once)

/-- Preserve the identity of a departing card that must be excluded from its own resolution choice. -/
def excludeDepartedBanishSource (new : ObjId) : Effect → Effect
  | .banishChosen player zone optional classify yes no eligible (some .self_) =>
    .banishChosen player zone optional classify yes no eligible (some (.declared new))
  | .ifThen condition yes no =>
    .ifThen condition (excludeDepartedBanishSource new yes) (excludeDepartedBanishSource new no)
  | body => body

/-- Use the departing object's public abilities immediately before it left (CR 6.6.5). -/
def leavingArenaTriggers (before : GameState) : Event → List (PendingTrigger × Bool)
  | .moved source next origin destination =>
    let active := match origin with
      | .player _ .soul => false
      | _ => origin.isArena
    let leftArena := active && !destination.isArena
    let leftChain := origin == .combatChain && destination != .combatChain
    if (leftArena || leftChain) &&
        (before.obj? source).any (fun obj => !obj.faceDown) then
      match before.characteristics source with
      | some chars =>
        if chars.abilitiesLost then []
        else
          let abilities := ((before.objectFace? source).map (·.abilities)).getD []
          let triggers := matchingCardTriggers before source chars.controller false abilities fun trigger condition =>
            ((leftArena && (trigger == .onLeaveArena || trigger == .onAttackOrLeaveArena)) ||
              (leftChain && trigger == .onLeaveCombatChain)) &&
              condition.all (evalCondition before chars.controller source false)
          triggers.map fun (trigger, once) => ({ trigger with effect := excludeDepartedBanishSource next trigger.effect }, once)
      | none => []
    else []
  | _ => []

/-- Collect an arena object's own destruction or Usurp ability using its previous public state. -/
def destructionEventTriggers (before : GameState) (event : Event) : List (PendingTrigger × Bool) :=
  let sourceAndTrigger := match event with
    | .destroyed source => some (source, Trigger.onDestroy, none)
    | .usurped _ attack source => some (source, Trigger.onUsurped, some attack)
    | _ => none
  sourceAndTrigger.toList.flatMap fun (source, wanted, attack) =>
    if !(before.locate source).any Zone.isArena || !(before.obj? source).any (fun obj => !obj.faceDown) then []
    else match before.characteristics source, before.objectFace? source with
      | some chars, some face =>
        if chars.abilitiesLost then [] else
          let ceased := wanted == .onDestroy && (before.obj? source).any (fun obj => !obj.kind.isCard)
          let granted := (before.combat.bind (fun chain =>
            chain.links.find? (·.attack == some source))).map (·.grantedAbilities)
          let fromArsenal := (before.combat.bind (fun chain =>
            chain.links.find? (·.attack == some source))).any (·.playedFromArsenal)
          let abilities := face.abilities ++ granted.getD []
          let triggers := matchingCardTriggers before source chars.controller fromArsenal abilities fun trigger cond =>
            (trigger == wanted || (ceased && (trigger == .onLeaveArena || trigger == .onAttackOrLeaveArena))
              || (ceased && before.locate source == some .combatChain && trigger == .onLeaveCombatChain)) &&
              cond.all (evalCondition before chars.controller source fromArsenal)
          triggers.map fun (pending, once) =>
            let effect := match attack, pending.effect with
              | some id, .grant .self_ modifier duration => .grant (.paidAttack id) modifier duration
              | _, body => body
            ({ pending with effect }, once)
      | _, _ => []

/-- Keep destruction history even when no ability was functioning when a card was destroyed. -/
def destructionHistory (before after : GameState) (events : List Event) : List (PlayerId × CardFace) :=
  events.filterMap (destroyedArenaCard? before) ++ after.destroyedCardsThisTurn

/-- Collect arena observers of a destruction, using the destroyed object's last known
characteristics and its new object ID if it moved to a graveyard (CR 6.6.5). -/
def controlledDestructionTriggers (before after : GameState) (events : List Event) (event : Event) :
    List (PendingTrigger × Bool) := Id.run do
  let .destroyed destroyed := event | return []
  let some (controller, effective) := destroyedArenaCard? before event | return []
  let moved := if !(before.obj? destroyed).any (·.kind.isCard) || effective.hasType .token then none else do
    let id ← events.findSome? fun
      | .moved old id _ (.player _ .graveyard) => if old == destroyed then some id else none
      | _ => none
    if (after.obj? id).any (!·.faceDown) then some id else none
  let previous := destructionHistory before before (events.takeWhile (· != event))
  let observing := installedCardTriggers before controller (fun
    | .onControlledDestroyed filters _ => filters.any (cardFaceMatches · effective)
    | .onSelfOrControlledDestroyed _ => true
    | .onFirstControlledDestroyed filter =>
      cardFaceMatches filter effective &&
        !previous.any (fun (owner, card) => owner == controller && cardFaceMatches filter card)
    | _ => false) (includeAttackingAuras := true) (includeDefendingEquipment := true)
  return observing.filterMap fun (pending, once) => do
    let printed ← before.objectFace? pending.source
    let ability ← printed.abilities[pending.abilityIdx]?
    if (match ability with
        | .triggered (.onSelfOrControlledDestroyed filter) _ _ _ _ =>
          pending.source != destroyed && !cardFaceMatches filter effective
        | _ => false) then none else
    let recovery : Option Effect := do
      let id ← moved
      let .triggered (.onControlledDestroyed _ (some filter)) _ _ _ _ := ability | none
      if cardFaceMatches filter effective then
        -- Entering the graveyard created a new, initially public object with zero concealments.
        some (.prim (.putCardIntoSoul (.declared id) (observedConcealments := some 0)))
      else none
    let body := (recovery.map fun move => Effect.seqL [pending.effect, move]).getD pending.effect
    some ({ pending with effect := body }, once)

/-- Triggered abilities granted to an arena object by its active bindings. -/
def boundPermanentAbilities (s : GameState) (host : ObjId) : List Ability :=
  (s.boundPermanentModifiers host).filterMap fun (_, _, _, modifier) =>
    match modifier with
    | .grantTrigger trigger condition body targets =>
      some (.triggered trigger false none condition { body, targets })
    | _ => none

/-- Collect death abilities from an Ally's public state just before it ceases to exist (CR 8.2.8a). -/
def allyDeathTriggers (before after : GameState) (events : List Event) : List (PendingTrigger × Bool) :=
  ((activationArenaZones before).flatMap before.zone).flatMap fun id =>
    if (after.locate id).any Zone.isArena || !(before.obj? id).any (fun obj => !obj.faceDown) then []
    else match before.characteristics id, before.objectFace? id with
    | some chars, some base =>
      if chars.types.contains .hero || !chars.subtypes.contains .ally || chars.life.isNone ||
          (!chars.abilitiesLost && chars.keywords.contains .incarnate) then []
      else
        let owner := chars.controller
        let face := { base with
          name := chars.name
          splitNames := chars.names
          supertypes := chars.supertypes
          types := chars.types
          subtypes := chars.subtypes
          keywords := chars.keywords
          color := chars.color, extraColors := chars.extraColors
          cost := chars.cost
          power := chars.power
          defense := chars.defense }
        let own := if chars.abilitiesLost then [] else
          matchingCardTriggers before id owner false (base.abilities ++ boundPermanentAbilities before id) fun trigger cond =>
            trigger == .onDeath && cond.all (evalCondition before owner id false)
        let diedAttacking := (events.contains (.destroyed id) || events.contains (.allyDiedInBanishment id)) &&
          before.combat.any fun chain =>
            chain.step != .layer && chain.step != .resolution && chain.step != .close &&
              chain.activeLink?.any (fun link => link.attackSource == some id)
        let observed := installedCardTriggers before owner fun
          | .onControlledAttackingAllyDies => diedAttacking
          | .onControlledAllyDeath filter _ => cardFaceMatches filter face
          | _ => false
        let graveyardCard := events.findSome? fun
          | .moved departed arrived _ (.player holder .graveyard) =>
            if departed == id && (after.faceUpGraveyardContents holder).contains arrived then some arrived
            else none
          | _ => none
        own ++ observed.map fun (pending, once) =>
          let banishes := ((before.objectFace? pending.source).bind (·.abilities[pending.abilityIdx]?)).any fun
            | .triggered (.onControlledAllyDeath _ true) _ _ _ _ => true
            | _ => false
          let effect := if banishes then
            (graveyardCard.map fun card =>
              Effect.seqL [.prim (.banish (.declared card) true), pending.effect]).getD pending.effect
            else pending.effect
          ({ pending with effect }, once)
    | _, _ => []

/-- Collect live Mirage defenders of non-Illusionist six-power attacks on the chain (CR 8.3.25). -/
def mirageDefenders (s : GameState) (chain : CombatChain) : List ObjId :=
  (chain.links.flatMap fun link =>
    let defenders := link.defending.filter fun id =>
      (s.zone .combatChain).contains id && (s.obj? id).any (fun obj => !obj.faceDown) &&
        (s.characteristics id).any fun chars => !chars.abilitiesLost && chars.keywords.contains .mirage
    if defenders.isEmpty || s.linkHasSupertype link (.class_ .illusionist) || linkAttackPower s link < 6
    then [] else defenders).eraseDups

/-- State-based combat triggers that are currently satisfied (CR 6.6.5c). -/
def defendedThresholdTriggers (s : GameState) (chain : CombatChain) : List (PendingTrigger × Bool) :=
  let attackers := chain.links.flatMap fun link =>
    match link.attackSource.or link.attack with
    | none => []
    | some source =>
      match s.characteristics source with
      | some chars =>
        if chars.abilitiesLost || !(s.obj? source).any (fun obj => !obj.faceDown) then []
        else
          let abilities := ((s.objectFace? source).map (·.abilities)).getD []
          matchingCardTriggers s source chars.controller link.playedFromArsenal abilities fun event cond =>
            match event with
            | .onDefendedThreshold minimum =>
              sourceDefendedByAtLeast s source minimum &&
                cond.all (evalCondition s chars.controller source link.playedFromArsenal)
            | .onDefendedAbovePower =>
              (s.zone .combatChain).contains source &&
                link.defending.any (fun id => (s.zone .combatChain).contains id &&
                  decide (Int.ofNat (linkAttackPower s link) < cardDefenseOnLink s link id)) &&
                cond.all (evalCondition s chars.controller source link.playedFromArsenal)
            | _ => false
      | none => []
  let defenders := if chain.step == .close then [] else chain.links.flatMap fun link =>
    if !linkAttackExists s link then [] else link.defending.flatMap fun source =>
      if !(s.zone .combatChain).contains source || (s.obj? source).any (·.faceDown) then [] else
      match s.characteristics source, s.objectFace? source with
      | some chars, some face =>
        if chars.abilitiesLost then [] else
        matchingCardTriggers s source chars.controller false face.abilities fun event condition =>
          match event with
          | .onDefendingAttackAtLeast minimum excluded =>
            !s.linkHasSupertype link excluded && minimum ≤ linkAttackPower s link &&
              condition.all (evalCondition s chars.controller source false)
          | _ => false
      | _, _ => []
  attackers ++ defenders

/-- Each live qualifying defense can independently trigger Phantasm (CR 8.3.13a). -/
def phantasmDefenses (s : GameState) (chain : CombatChain) : List (ObjId × ObjId) :=
  if chain.step == .close then [] else
    chain.links.flatMap fun link =>
      match link.attack with
      | some attack =>
        if linkAttackExists s link && linkHasKeyword s link .phantasm then
          link.defending.filterMap fun id =>
            if (s.zone .combatChain).contains id && triggersPhantasmDef s id then some (attack, id) else none
        else []
      | none => []

/-- Queue an empty-soul state trigger only when an instance of that ability is not already waiting. -/
def emptySoulTriggers (s : GameState) : List (PendingTrigger × Bool) :=
  let isWaiting (source : ObjId) (index : Nat) :=
    s.pendingTriggers.any (fun trigger => trigger.source == source && trigger.abilityIdx == index) ||
      (s.zone .stack).any (fun layer =>
        (s.obj? layer).any fun object =>
          match object.kind with
          | .layer origin _ abilityIndex true => origin == source && abilityIndex == index
          | _ => false)
  (activationArenaZones s).flatMap s.zone |>.eraseDups |>.flatMap fun source =>
    if !(s.obj? source).any (fun card => !card.faceDown) then [] else
      match s.characteristics source, s.objectFace? source with
      | some chars, some face =>
        if chars.abilitiesLost || !(s.zone (.player chars.controller .soul)).isEmpty then [] else
          (matchingCardTriggers s source chars.controller false face.abilities fun event cond =>
            event == .onOwnSoulEmpty && cond.all (evalCondition s chars.controller source false)).filter
            fun (trigger, _) => !isWaiting source trigger.abilityIdx
      | _, _ => []

/-- Queue newly satisfied combat and arena conditions before the next priority window (CR 6.6.5c). -/
def queueCombatStateTriggers (s : GameState) : GameState :=
  let active := (s.combat.map (mirageDefenders s)).getD []
  let previous := (s.combat.map (·.mirageDefenders)).getD []
  let mirage : List (PendingTrigger × Bool) := active.filterMap fun source => do
    if previous.contains source then none else
      let chars ← s.characteristics source
      return ({ id := 0, source, controller := chars.controller
                sourceLki := captureLki s source chars.controller
                effect := .prim (.destroy .self_) }, false)
  let thresholds := (s.combat.map (defendedThresholdTriggers s)).getD []
  let key (trigger : PendingTrigger × Bool) := (trigger.1.source, trigger.1.abilityIdx)
  let previouslyDefended := (s.combat.map (·.defendedThresholds)).getD []
  let newlyDefended := thresholds.filter fun candidate => !(previouslyDefended.contains (key candidate))
  let currentPhantasms := (s.combat.map (phantasmDefenses s)).getD []
  let priorPhantasms := (s.combat.map (·.phantasmDefenses)).getD []
  let phantasms : List (PendingTrigger × Bool) := currentPhantasms.filterMap fun (attack, defender) => do
    if priorPhantasms.contains (attack, defender) then none else
      let controller ← declaredAttackController? s attack
      return ({ id := 0, source := attack, controller
                sourceLki := captureLki s attack controller
                effect := .prim (.phantasmOperation (.resolve attack defender)) }, false)
  let queued := queueCardTriggers s (mirage ++ newlyDefended ++ phantasms ++ emptySoulTriggers s)
  { s with
    combat := s.combat.map (fun chain =>
      { chain with
        mirageDefenders := active
        defendedThresholds := thresholds.map key
        phantasmDefenses := currentPhantasms })
    pendingTriggers := queued.pendingTriggers
    triggeredThisTurn := queued.triggeredThisTurn
    nextTimestamp := queued.nextTimestamp }

/-- Detect an entry into the graveyard using the destination object (CR 6.6). -/
def graveyardEntryTriggers (s : GameState) (effectController : Option PlayerId) :
    Event → List (PendingTrigger × Bool)
  | .moved _ source fromZone (.player owner .graveyard) =>
    if fromZone == .player owner .graveyard then [] else
      let abilities := ((s.objectFace? source).map (·.abilities)).getD []
      if (s.characteristics source).any (fun chars => !chars.abilitiesLost) then
        matchingCardTriggers s source owner false abilities fun trigger condition =>
          (trigger == .onEnterGraveyard ||
            (fromZone != .combatChain && trigger == .onEnterGraveyardOutsideCombat) ||
            (trigger == .onEnterGraveyardByOpponentEffect && effectController.any (· != owner))) &&
          condition.all (evalCondition s owner source false)
      else []
  | _ => []

/-- Compare public arena objects around a rule event, preserving departed token identities. -/
def tokenDepartureHistory (before after : GameState) (events : List Event := []) :
    List (ObjId × String) :=
  let remaining := (activationArenaZones after).flatMap after.zone
  let departures := ((activationArenaZones before).flatMap before.zone).filterMap fun id => do
    let object ← before.obj? id
    let .token _ := object.kind | none
    if object.faceDown || remaining.contains id || events.any (fun
        | .transformedToken token _ => token == id
        | _ => false) then none
    else (before.characteristics id).map (fun face => (id, face.name))
  departures.foldl (fun history entry => insertUnique entry history) after.tokensLeftArenaThisTurn

/-- Complete state checks and queue abilities from cards cleared during them. -/
def processGameStateWithDeaths (s : GameState) : GameState :=
  let cleared := clearOrphanedSubcards (settleDefeatedUpfPlayers s)
  let outcome := gspRunWithMoves cleared.1
  let settled := outcome.1
  let events := cleared.2 ++ outcome.2
  let deaths := allyDeathTriggers s settled events ++ events.flatMap (graveyardEntryTriggers settled none)
  let queued := queueCombatStateTriggers (queueCardTriggers settled deaths)
  { settled with
    combat := queued.combat
    pendingTriggers := queued.pendingTriggers
    triggeredThisTurn := queued.triggeredThisTurn
    nextTimestamp := queued.nextTimestamp }

/-- Graveyard-entry abilities observed by a face-up card as it leaves the arena (CR 8.3.41). -/
def wateryGraveTriggers (before after : GameState) : Event → List (PendingTrigger × Bool)
  | .moved old source origin (.player owner .graveyard) =>
    if !origin.isArena || before.locate old != some origin ||
        after.locate source != some (.player owner .graveyard) ||
        !(before.obj? old).any (!·.faceDown) ||
        !(before.characteristics old).any (fun chars => !chars.abilitiesLost && chars.controller == owner) then []
    else if before.isSourceDefending old then
      let abilities := ((before.objectFace? old).map (·.abilities)).getD []
      (matchingCardTriggers before old owner false abilities fun trigger condition =>
        trigger == .onDefendingGraveyardEntry && condition.all (evalCondition before owner old false)).map
          fun (trigger, once) => ({ trigger with source }, once)
    else if faceUpObjectHasKeyword before .wateryGrave old then
      [({ id := 0, source, controller := owner, sourceLki := captureLki before old owner
          effect := .prim .concealSourceInGraveyard }, false)]
    else []
  | _ => []

/-- Observe actual Disease destruction once for each live printed name, across the whole turn. -/
def firstDiseaseDestructionTriggers (before after : GameState) (events : List Event) :
    List String × List (PendingTrigger × Bool) :=
  let effects := after.delayedTriggers.filter fun delayed =>
    delayed.watch == .firstDiseaseDestructionThisTurn after.turn
  events.foldl (fun (names, queued) event =>
    let disease := do
      let .destroyed id := event | none
      let object ← before.obj? id
      let .token cardId := object.kind | none
      let chars ← before.characteristics id
      if !object.faceDown && chars.subtypes.contains .disease then
        some (chars.name, chars.controller, cardId)
      else none
    match disease with
    | none => (names, queued)
    | some (name, owner, cardId) =>
      if names.contains name then (names, queued) else
        let added := if !after.turnOrder.contains owner || after.lifeOf owner ≤ 0 then [] else
          effects.map fun delayed =>
            ({ id := delayed.id, source := delayed.source, controller := delayed.controller,
               sourceLki := delayed.sourceLki.getD (captureLki before delayed.source delayed.controller),
               effect := .prim (.createToken (.seated owner) cardId 1) }, false)
        (name :: names, queued ++ added)) (after.destroyedDiseaseNamesThisTurn, [])

/-- Record only actual item destructions, attributed to the controller before the event. -/
def itemDestructionControllers (before : GameState) (events : List Event)
    (seen : List PlayerId) : List PlayerId :=
  events.foldl (fun players event =>
    match event with
    | .destroyed source =>
      match before.obj? source, before.characteristics source with
      | some object, some live =>
        if !object.faceDown && live.subtypes.contains .item then insertUnique live.controller players else players
      | _, _ => players
    | _ => players) seen

/-- Collect a counter state trigger when its source becomes functional without its counters. -/
def initialEmptyCounterTriggers (s : GameState) (id : ObjId) (fromArsenal : Bool := false) :
    List (PendingTrigger × Bool) :=
  match s.obj? id, s.characteristics id, s.objectFace? id with
  | some object, some chars, some face =>
    if object.faceDown || chars.abilitiesLost then [] else
      matchingCardTriggers s id chars.controller fromArsenal face.abilities fun trigger cond =>
        match trigger with
        | .onCountersEmptied kind => object.counterCount kind == 0 &&
            cond.all (evalCondition s chars.controller id fromArsenal)
        | _ => false
  | _, _, _ => []

/-- Collect the installed ability after the last counter of this kind has been removed. -/
def emptiedCounterTriggers (s : GameState) : Event → List (PendingTrigger × Bool)
  | .countersEmptied source kind =>
    match s.characteristics source with
    | some chars =>
      if chars.abilitiesLost then [] else
        let abilities := ((s.objectFace? source).map (·.abilities)).getD []
        matchingCardTriggers s source chars.controller false abilities fun trigger cond =>
          trigger == .onCountersEmptied kind &&
            cond.all (evalCondition s chars.controller source false)
    | none => []
  | _ => []

/-- Obtain the destination owner and the card's power at the origin of a banished-zone entry (CR 3.0.7a). -/
def banishedEntryPower (before after : GameState) (event : Event) : Option (PlayerId × Int) := do
  let .moved id current origin (.player owner .banished) := event | none
  let original ← before.obj? id
  let moved ← after.obj? current
  if !moved.kind.isCard || !publicDuringMove origin original.faceDown moved.faceDown then none else
    let attack := if origin == .combatChain then
        before.combat.bind (fun chain => chain.links.find? (·.attack == some id))
      else none
    let power ← (attack.map fun link => Int.ofNat (linkAttackPower before link)).or
      ((before.characteristics id).bind (·.power))
    some (owner, power)

/-- Record the power of banished cards, including power modifiers on an attack's chain link. -/
def recordBanishedEntryPowers (before after : GameState) (events : List Event) : List PlayerId :=
  events.foldl (fun players event =>
    match banishedEntryPower before after event with
    | some (owner, power) => if 6 ≤ power then insertUnique owner players else players
    | none => players) after.banishedSixPowerThisTurn

/-- Collect arena abilities observing the power of a card entering their controller's banished zone. -/
def banishedEntryPowerTriggers (before after : GameState) (event : Event) : List (PendingTrigger × Bool) :=
  match banishedEntryPower before after event with
  | some (owner, power) => installedCardTriggers after owner fun
    | .onCardEnteredBanishedAtPower minimum => decide (Int.ofNat minimum ≤ power)
    | _ => false
  | none => []

/-- Record final power and power comparisons for triggered effects when their attacks leave the chain. -/
def rememberDepartedAttackPower (before after : GameState) (events : List Event) : GameState :=
  let departed := events.filterMap fun
    | .moved id _ .combatChain _ | .destroyed id =>
      if before.locate id != some .combatChain || after.locate id == some .combatChain then none else
      (before.combat.bind fun chain => chain.links.find? (·.attack == some id)).map (id, ·)
    | _ => none
  let departedLink (id : ObjId) := departed.findSome? fun (attack, link) =>
    if id == attack then some link else none
  let updatePower (tracked : Option (ObjId × Nat)) := tracked.map fun (attack, known) =>
    (attack, ((departedLink attack).map (linkAttackPower before)).getD known)
  let updateComparison (tracked : Option (ObjId × Bool)) := tracked.map fun (attack, known) =>
    (attack, ((departedLink attack).map (linkPowerExceedsBase before)).getD known)
  let metadata := (after.zone .stack).foldl (fun metadata layer =>
    match metadata.get? layer.n with
    | some info =>
      if info.triggerAttackPowerCheck.isNone && info.triggerSourceAttackPower.isNone then metadata else
      metadata.insert layer.n { info with
        triggerAttackPowerCheck := updateComparison info.triggerAttackPowerCheck
        triggerSourceAttackPower := updatePower info.triggerSourceAttackPower }
    | none => metadata) after.layerMeta
  { after with
    layerMeta := if departed.isEmpty then after.layerMeta else metadata
    pendingTriggers := if departed.isEmpty then after.pendingTriggers else
      after.pendingTriggers.map fun trigger =>
        { trigger with sourceAttackPower := updatePower trigger.sourceAttackPower } }

/-- Record creation history shared by ordinary effects and rewards from damage prevention. -/
def creationHistory (s : GameState) (events : List Event) :
    List PlayerId × List (PlayerId × CardId) × List PlayerId :=
  events.foldl (fun (auraActivity, tokens, auraCreations) event =>
    let record (creator : PlayerId) (card : CardId) :=
      let seen := (creator, card) :: tokens
      if (s.cards.find? card).any (fun c => c.front.hasSubtype .aura) then
        (insertUnique creator auraActivity, seen, creator :: auraCreations)
      else (auraActivity, seen, auraCreations)
    match event with
    | .tokenCreated creator _ card => record creator card
    | .cardCreated creator _ _ card _ => record creator card
    | _ => (auraActivity, tokens, auraCreations))
    (s.auraActivityThisTurn, s.objectsCreatedThisTurn, s.auraCreationsThisTurn)

/-- Installed observers trigger once per creation instruction, even when it makes several tokens. -/
def installedTokenCreationTriggers (s : GameState) (events : List Event) : List (PendingTrigger × Bool) :=
  (events.filterMap (fun
    | .tokenCreated creator _ card => some (creator, card)
    | _ => none)).eraseDups.flatMap fun (creator, card) =>
      installedCardTriggers s creator (· == .onCreateToken card)

/-- Record token control by recipients of creation and control-change events. -/
def tokenControlHistory (s : GameState) (events : List Event) : List (PlayerId × CardId) :=
  events.foldl (fun controlled event =>
    match event with
    | .tokenCreated _ recipient card => insertUnique (recipient, card) controlled
    | .changedControl id previous recipient =>
      match (s.obj? id).map Object.kind with
      | some (ObjectKind.token token) =>
        insertUnique (recipient, token) (insertUnique (previous, token) controlled)
      | _ => controlled
    | _ => controlled) s.tokensControlledThisTurn

/-- Collect once per departing aura, including tokens that cease to exist without a zone move. -/
def delayedAuraDepartureTriggers (before after : GameState) (events : List Event) :
    List (PendingTrigger × Bool) :=
  let watched := before.delayedTriggers.filter fun trigger => match trigger.watch with
    | .arenaAuraDepartureThisTurn turn _ => turn == before.turn
    | _ => false
  if watched.isEmpty then [] else
  let leftArena (zone : Zone) : Bool := zone.isArena && match zone with
    | .player _ .soul => false
    | _ => true
  let sources := (events.filterMap fun
    | .moved source _ origin destination =>
      if leftArena origin && !destination.isArena then some source else none
    | .destroyed source | .banished _ source _ _ =>
      if (before.locate source).any leftArena && !(after.locate source).any leftArena then some source else none
    | _ => none).eraseDups
  sources.flatMap fun source =>
    watched.filterMap fun trigger => do
      let .arenaAuraDepartureThisTurn _ filter := trigger.watch | none
      if !(before.characteristics source).any (·.controller == trigger.controller) ||
          !matchesPublicCombatCard before { filter with subtypes := .aura :: filter.subtypes }
            source (includeTokens := true) then none else
      some ({
        id := 0, source := trigger.source, controller := trigger.controller
        sourceLki := trigger.sourceLki.getD (captureLki before trigger.source trigger.controller)
        effect := trigger.effect : PendingTrigger }, false)

/-- Collect functional abilities observing each Aura that actually leaves a graveyard. -/
def graveyardAuraDepartureTriggers (before : GameState) : Event → List (PendingTrigger × Bool)
  | .moved source _ (.player owner .graveyard) destination =>
    if destination == .player owner .graveyard ||
        !matchesPublicCombatCard before { subtypes := [.aura] } source then [] else
    installedCardTriggers before owner (· == .onAuraLeavesGraveyard) (includeAttackingAuras := true)
  | _ => []

/-- Collect arena departures and prevention costs when the enclosing rule handles damage itself. -/
def queueArenaDepartures (before after : GameState) (events : List Event) : GameState :=
  let after := rememberDepartedAttackPower before after events
  let (names, copied) := firstDiseaseDestructionTriggers before after events
  let creations := creationHistory after events
  let creationTriggers := events.flatMap fun
    | .tokenCreated creator _ card => mentorArsenalTriggers after creator false (· == .onCreateToken card)
    | .attackActionDestroyedByPhantasm controller _ =>
      installedCardTriggers before controller (· == .onControlledAttackActionDestroyedByPhantasm)
    | .illusionistAttackDestroyedByPhantasm controller _ =>
      installedCardTriggers before controller (· == .onControlledIllusionistAttackDestroyedByPhantasm)
    | _ => []
  let queued := queueCardTriggers after (allyDeathTriggers before after events ++ copied ++
    delayedAuraDepartureTriggers before after events ++ (events.flatMap fun event =>
    leavingArenaTriggers before event ++ destructionEventTriggers before event ++
      controlledDestructionTriggers before after events event ++
      graveyardEntryTriggers after none event ++ graveyardAuraDepartureTriggers before event ++
      wateryGraveTriggers before after event ++ emptiedCounterTriggers after event ++ chosenNameBanishTriggers after event ++
      banishedEntryPowerTriggers before after event) ++ creationTriggers ++ installedTokenCreationTriggers after events)
  { after with
    combat := combatWithDepartingAttackLki before after events
    itemsDestroyedThisTurn := itemDestructionControllers before events after.itemsDestroyedThisTurn
    destroyedCardsThisTurn := destructionHistory before after events
    tokensLeftArenaThisTurn := tokenDepartureHistory before after events
    banishedSixPowerThisTurn := recordBanishedEntryPowers before after events
    destroyedDiseaseNamesThisTurn := names
    auraActivityThisTurn := creations.1
    objectsCreatedThisTurn := creations.2.1
    auraCreationsThisTurn := creations.2.2
    tokensControlledThisTurn := tokenControlHistory after events
    triggeredThisTurn := queued.triggeredThisTurn
    pendingTriggers := queued.pendingTriggers
    nextTimestamp := queued.nextTimestamp }

/-- Decide a banish-based Contract from public characteristics at the event (CR 8.5.39). -/
def ContractBanishFilter.matches (before after : GameState) (owner : PlayerId)
    (card source : ObjId) (criterion : ContractBanishFilter) (face : CardFace) : Bool :=
  match criterion with
  | .matching filter => cardFaceMatches filter face
  | .reaction => face.hasType .attackReaction || face.hasType .defenseReaction
  | .defenseAtMost maximum => face.defense.any (fun defense => decide (defense ≤ maximum))
  | .noClassOrTalent =>
    let supertypes := ((after.characteristics card).map (·.supertypes)).getD face.supertypes
    supertypes.all (· == .generic)
  | .infectedOwner => before.isInfected owner
  | .chosenCardName => (chosenChainCardName before source).any face.names.contains

/-- Contracts on face-up attacks remain active on the combat chain (CR 8.4.7, 8.5.39). -/
def activeAttackContractTriggers (s : GameState) (performer : PlayerId)
    (eventMatches : ObjId → Trigger → Bool) : List (PendingTrigger × Bool) :=
  ((s.combat.map (·.links)).getD []).flatMap fun link =>
    if link.attacker != performer then [] else
    match link.attack with
    | none => []
    | some source =>
      matchingCardTriggers s source performer link.playedFromArsenal
        (activeAttackPrintedAbilities s source) fun trigger condition =>
          eventMatches source trigger &&
            condition.all (evalCondition s performer source link.playedFromArsenal)

/-- A public banish may separately fulfill each active Contract of the performing player. -/
def contractBanishTriggers (before after : GameState) : Event → List (PendingTrigger × Bool)
  | .banished owner card false (some banisher) =>
    if owner == banisher then [] else
    match after.objectFace? card with
    | none => []
    | some face =>
      let attacks := activeAttackContractTriggers before banisher fun source trigger =>
        match trigger with
        | .onCompleteBanishContract criterion => criterion.matches before after owner card source face
        | _ => false
      let defenses := ((before.combat.map (·.links)).getD []).flatMap fun link =>
        link.defending.flatMap fun source =>
          if !(before.zone .combatChain).contains source ||
              !(before.characteristics source).any (fun chars => chars.controller == banisher && !chars.abilitiesLost)
          then [] else
            let abilities := ((before.objectFace? source).map (·.abilities)).getD []
            matchingCardTriggers before source banisher false abilities fun trigger condition =>
              match trigger with
              | .onCompleteDefendingBanishContract criterion =>
                criterion.matches before after owner card source face &&
                  condition.all (evalCondition before banisher source false)
              | _ => false
      attacks ++ defenses
  | _ => []

/-- Evaluate hit Contracts before the hit removes a mark from its recipient. -/
def contractHeroHitTriggers (s : GameState) (attacker defender : PlayerId) : List (PendingTrigger × Bool) :=
  activeAttackContractTriggers s attacker fun _ trigger =>
    match trigger with
    | .onCompleteHitContract .infected => s.isInfected defender
    | .onCompleteHitContract (.hasSupertype supertype) =>
      (s.zone (.player defender .hero)).any fun hero =>
        (s.characteristics hero).any (·.supertypes.contains supertype)
    | .onCompleteHitContract (.markedHeroNamed name) => s.markedPlayers.contains defender && heroNamed s defender name
    | _ => false

/-- A hit can fulfill a Contract carried by any of the attacker's active attacking cards. -/
def contractHitTriggers (s : GameState) (link : ChainLink) : List (PendingTrigger × Bool) :=
  if link.targetsHero then contractHeroHitTriggers s link.attacker link.defender else []

/-- A disease creation may complete each matching Contract for its actual creator. -/
def contractCreationTriggers (before : GameState) (event : Event) : List (PendingTrigger × Bool) :=
  match event with
  | .tokenCreated creator recipient token =>
    if creator != recipient && (before.cards.find? token).any (·.front.hasSubtype .disease) then
      activeAttackContractTriggers before creator (fun _ trigger => trigger == .onCompleteDiseaseCreationContract)
    else []
  | _ => []

/-- Queue a reward and its observers for each distinct completed Contract (CR 8.5.39). -/
def queueContractCompletions (s : GameState) (rewards : List (PendingTrigger × Bool)) : GameState :=
  let completed := rewards.foldl (fun (active, collected) reward =>
    let player := reward.1.controller
    let watches (trigger : DelayedTrigger) : Option Bool :=
      if trigger.controller != player then none else
      match trigger.watch with
      | .contractCompletedThisTurn turn once => if turn == s.turn then some once else none
      | _ => none
    let delayed := active.filterMap fun trigger =>
      if (watches trigger).isSome then some
        ({ id := trigger.id, source := trigger.source, controller := trigger.controller,
           sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller),
           effect := trigger.effect : PendingTrigger }, false)
      else none
    let installed := installedCardTriggers s player (· == .onContractCompleted)
    let waiting := active.filter (fun trigger => watches trigger != some true)
    (waiting, collected ++ (reward :: (installed ++ delayed)))) (s.delayedTriggers, [])
  let history := rewards.foldl (fun players reward => reward.1.controller :: players)
    s.completedContractsThisTurn
  queueCardTriggers { s with delayedTriggers := completed.1, completedContractsThisTurn := history } completed.2

/-- Collect the attack's abilities that trigger when its Fragment resolves (CR 8.3.43a). -/
def fragmentEventTriggers (s : GameState) (attack : ObjId)
    (attacker defender : PlayerId) : List (PendingTrigger × Bool) :=
  if !(s.characteristics attack).any (fun chars => !chars.abilitiesLost) then [] else
    let abilities := ((s.objectFace? attack).map (·.abilities)).getD []
    let triggers := matchingCardTriggers s attack attacker false abilities fun trigger condition =>
      trigger == .onFragment && condition.all (evalCondition s attacker attack false)
    triggers.map fun (trigger, once) =>
      match trigger.effect with
      | .prim (.dealDamage kind .defendingHero amount preventable) =>
        ({ trigger with effect := .prim (.dealDamage kind (.seated defender) amount preventable) }, once)
      | _ => (trigger, once)

/-- Record public cards banished by an effect on the exact corresponding attack link. -/
def recordAttackBanishments (s : GameState) (chain : Option CombatChain) (source : ObjId)
    (events : List Event) : Option CombatChain :=
  let entries := events.filterMap fun
    | .banished _ id false _ => (s.objectFace? id).map (id, ·)
    | _ => none
  if entries.isEmpty then chain else
  chain.map fun combat =>
    { combat with links := combat.links.map fun link =>
      if link.attack == some source then { link with sourcedBanishments := link.sourcedBanishments ++ entries }
      else link }

/-- Collect the source's abilities for a public banish attributable to its own effect (CR 6.6). -/
def sourceBanishTriggers (before after : GameState) (source : ObjId) (event : Event) :
    List (PendingTrigger × Bool) := Id.run do
  let .banished _ card false (some player) := event | return []
  let some face := after.objectFace? card | return []
  if !(before.obj? source).any (fun obj => !obj.faceDown) ||
      !(before.characteristics source).any (fun chars => chars.controller == player && !chars.abilitiesLost) then
    return []
  let abilities := ((before.objectFace? source).map (·.abilities)).getD []
  return matchingCardTriggers before source player false abilities fun trigger condition =>
    match trigger with
    | .onThisBanishesCard filters =>
      filters.any (fun filter => cardFaceMatches filter face) &&
        condition.all (evalCondition after player source false)
    | .onThisBanishesMatchingCard property =>
      let history := (after.combat.bind fun chain => chain.links.find? (·.attack == some source)).map
        (·.sourcedBanishments) |>.getD []
      history.any (fun (id, other) => id != card &&
        match property with
        | .color => face.color.any (fun color => other.color == some color)
        | .name => face.names.any other.names.contains) &&
        condition.all (evalCondition after player source false)
    | _ => false

mutual

/-- Bind the defender's public identity when a hit trigger is created (CR 6.6.5, 7.2.3b). -/
def Effect.bindDefendingHero (p : PlayerId) : Effect → Effect
  | .ifThen (.compareLifeToHero .defendingHero ordering) yes no =>
    .ifThen (.compareLifeToHero (.seated p) ordering) (yes.bindDefendingHero p) (no.bindDefendingHero p)
  | .prim (.searchDeck .defendingHero filter maximum destination reveal playable shuffle exact cap top repetitions) =>
    .prim (.searchDeck (.seated p) filter maximum destination reveal playable shuffle exact cap top repetitions)
  | .prim (.banishThroughFirstOtherName .defendingHero) =>
    .prim (.banishThroughFirstOtherName (.seated p))
  | .prim (.banishNamedDeckTop .defendingHero token name) =>
    .prim (.banishNamedDeckTop (.seated p) token name)
  | .prim (.draw .defendingHero count origin) => .prim (.draw (.seated p) count origin)
  | .prim (.clash .defendingHero award mayBottom revealed continuing) =>
    .prim (.clash (.seated p) award mayBottom revealed continuing)
  | .prim (.revealHandSubset owner count all (.optionalArcaneFromMatchingCard filter .defendingHero)) =>
    .prim (.revealHandSubset owner count all (.optionalArcaneFromMatchingCard filter (.seated p)))
  | .prim (.heroGroup (.defeatHero .defendingHero)) => .prim (.heroGroup (.defeatHero (.seated p)))
  | .prim (.heroGroup (.controlledDaggersHitHero .defendingHero)) =>
    .prim (.heroGroup (.controlledDaggersHitHero (.seated p)))
  | .prim (.flickDagger dagger .defendingHero offLink outcome) =>
    .prim (.flickDagger dagger (.seated p) offLink outcome)
  | .prim (.markHero .defendingHero) => .prim (.markHero (.seated p))
  | .prim (.createToken .defendingHero token count counters) =>
    .prim (.createToken (.seated p) token count counters)
  | .prim (.discardChoice .defendingHero filter (.zoneCountPlus .defendingHero zone matching offset)) =>
    .prim (.discardChoice (.seated p) filter (.zoneCountPlus (.seated p) zone matching offset))
  | .prim (.discardChoice .defendingHero filter count) => .prim (.discardChoice (.seated p) filter count)
  | .prim (.removeWeaponCounter weapon kind token optional (some (.defendingHero, reward))) =>
    .prim (.removeWeaponCounter weapon kind token optional (some (.seated p, reward)))
  | .prim (.destroyCards .defendingHero selection) => .prim (.destroyCards (.seated p) selection)
  | .prim (.equipmentOperation (.takeEquippedEquipment .defendingHero selected)) =>
    .prim (.equipmentOperation (.takeEquippedEquipment (.seated p) selected))
  | .prim (.equipmentOperation (.clearCountersByEquippedCount .defendingHero equipped targets kind)) =>
    .prim (.equipmentOperation (.clearCountersByEquippedCount (.seated p) equipped targets kind))
  | .prim (.revealDeckTop (.compareAttackPower .defendingHero bonus power)) =>
    .prim (.revealDeckTop (.compareAttackPower (.seated p) bonus power))
  | .prim (.revealDeckTop (.grantCombatStats .defendingHero filter power defense)) =>
    .prim (.revealDeckTop (.grantCombatStats (.seated p) filter power defense))
  | .prim (.tapCards (.heroOrPermanent .defendingHero filter selected)) =>
    .prim (.tapHeroOrPermanent (.seated p) filter selected)
  | .prim (.tapCards (.heroesAndAllies (some .defendingHero))) =>
    .prim (.tapCards (.heroesAndAllies (some (.seated p))))
  | .prim (.lookAtDeckTop .defendingHero .look) =>
    .prim (.lookAtDeckTop (.seated p) .look)
  | .destroyDeckTop player filter reward onlyIfMatching =>
    .destroyDeckTop (if player == .defendingHero then .seated p else player)
      filter (reward.bindDefendingHero p) onlyIfMatching
  | .prim (.destroyItemsForDamage .defendingHero selected confirmed) =>
    .prim (.destroyItemsForDamage (.seated p) selected confirmed)
  | .prim (.equipmentOperation (.createFrostbiteAt (.eachOf .defendingHero) selected)) =>
    .prim (.equipmentOperation (.createFrostbiteAt (.eachOf (.seated p)) selected))
  | .prim (.destroyOneArsenal .defendingHero filter reward) =>
    .prim (.destroyOneArsenal (.seated p) filter reward)
  | .prim (.chooseArsenalToTurnFaceUp .defendingHero mayDecline selected filter counter permitInstant bonus) =>
    .prim (.chooseArsenalToTurnFaceUp (.seated p) mayDecline selected filter counter permitInstant bonus)
  | .prim (.discardHand .defendingHero drawFewer) => .prim (.discardHand (.seated p) drawFewer)
  | .prim (.chooseSteamCounterRemoval .defendingHero) =>
    .prim (.chooseSteamCounterRemoval (.seated p))
  | .onPlayerEndPhase who body =>
    .onPlayerEndPhase (if who == .defendingHero then .seated p else who) (body.bindDefendingHero p)
  | .prim (.prepareGraveyardPlay (.choose .defendingHero filter duration)) =>
    .prim (.prepareGraveyardPlay (.choose (.seated p) filter duration))
  | .prim (.banishArsenal .defendingHero) => .prim (.banishArsenal (.seated p))
  | .prim (.banishOneArsenal .defendingHero filter) => .prim (.banishOneArsenal (.seated p) filter)
  | .prim (.arsenalEffect (.banishWithDeckTop .defendingHero choice)) =>
    .prim (.arsenalEffect (.banishWithDeckTop (.seated p) choice))
  | .prim (.arsenalEffect (.banishUntilLinkMisses .defendingHero selected)) =>
    .prim (.arsenalEffect (.banishUntilLinkMisses (.seated p) selected))
  | .prim (.banishChosenSoulCard .defendingHero mayDecline) =>
    .prim (.banishChosenSoulCard (.seated p) mayDecline)
  | .prim (.banishedCardEffect (.concealAll .defendingHero)) => .prim (.banishedCardEffect (.concealAll (.seated p)))
  | .prim (.banishedCardEffect (.concealAllAndExchangeLife .defendingHero)) =>
    .prim (.banishedCardEffect (.concealAllAndExchangeLife (.seated p)))
  | .prim (.banishedCardEffect (.moveIntimidatedToGraveyard .defendingHero)) =>
    .prim (.banishedCardEffect (.moveIntimidatedToGraveyard (.seated p)))
  | .prim (.banishedCardEffect (.destroyIntimidated .defendingHero)) =>
    .prim (.banishedCardEffect (.destroyIntimidated (.seated p)))
  | .mayPayResources player amount paid =>
    .mayPayResources (if player == .defendingHero then .seated p else player) amount (paid.bindDefendingHero p)
  | .prim (.concealPublicCards instruction) =>
    let bind (choice : PublicConcealChoice) :=
      let scope := match choice.scope with
        | .banished .defendingHero => PublicConcealScope.banished (.seated p)
        | .graveyard (some .defendingHero) => .graveyard (some (.seated p))
        | .equippedCloaked .defendingHero => .equippedCloaked (.seated p)
        | other => other
      { choice with scope }
    .prim (.concealPublicCards (match instruction with
      | .choose choice selected => .choose (bind choice) selected
      | .payUpTo choice amount => .payUpTo (bind choice) amount
      | .finish .. => instruction))
  | .prim (.banishTopDeck .defendingHero count faceDown) => .prim (.banishTopDeck (.seated p) count faceDown)
  | .prim (.banishTopWithPlayPermission filter duration (.top .defendingHero)) =>
    .prim (.banishTopWithPlayPermission filter duration (.top (.seated p)))
  | .prim (.lookDeckToBanish .defendingHero count filter mayDecline permission) =>
    .prim (.lookDeckToBanish (.seated p) count filter mayDecline permission)
  | .prim (.banishSameNameFromDeckTop .defendingHero count) =>
    .prim (.banishSameNameFromDeckTop (.seated p) count)
  | .bindBanishTopCount player count filter bindVar next onlyIfMatched =>
    .bindBanishTopCount (if player == .defendingHero then .seated p else player) count filter bindVar
      (next.bindDefendingHero p) onlyIfMatched
  | .banishChosen player zone optional classify yes no eligible excluded =>
    let owner := if player == .defendingHero then PlayerRef.seated p else player
    .banishChosen owner zone optional classify (yes.bindDefendingHero p) (no.bindDefendingHero p) eligible excluded
  | .discardChosen chooser eligible classify yes no pitch =>
    let chooser := if chooser == .defendingHero then PlayerRef.seated p else chooser
    .discardChosen chooser eligible classify (yes.bindDefendingHero p) (no.bindDefendingHero p) pitch
  | .prim (.loseLife .defendingHero amount) => .prim (.loseLife (.seated p) amount)
  | .prim (.restrictNamedCard name (.playerThroughNextTurn .defendingHero)) =>
    .prim (.restrictNamedCard name (.playerThroughNextTurn (.seated p)))
  | .prim (.banishSoulAndLoseLife .defendingHero) => .prim (.banishSoulAndLoseLife (.seated p))
  | .prim (.loseLifeForActionPlays .defendingHero amount) =>
    .prim (.loseLifeForActionPlays (.seated p) amount)
  | .prim (.tokenForAbilityActivations .defendingHero token) =>
    .prim (.tokenForAbilityActivations (.seated p) token)
  | .prim (.dealDamage kind .defendingHero (.controlledEquipment .defendingHero) preventable) =>
    .prim (.dealDamage kind (.seated p) (.controlledEquipment (.seated p)) preventable)
  | .prim (.dealDamage kind .defendingHero amount preventable) => .prim (.dealDamage kind (.seated p) amount preventable)
  | .prim (.putRandomHandCardsOnBottom .defendingHero count sampled) =>
    .prim (.putRandomHandCardsOnBottom (.seated p) count sampled)
  | .prim (.putHandOnDeck .defendingHero position) => .prim (.putHandOnDeck (.seated p) position)
  | .grant (.hero .defendingHero) mod dur => .grant (.hero (.seated p)) mod dur
  | .grant (.player .defendingHero) mod dur => .grant (.player (.seated p)) mod dur
  | .grant (.allMatching .defendingHero filter) mod dur =>
    .grant (.allMatching (.seated p) filter) mod dur
  | .grant (.playerActionsAndAttacks .defendingHero) mod dur =>
    .grant (.playerActionsAndAttacks (.seated p)) mod dur
  | .grant (.nextDefendGroup .defendingHero filter) mod dur =>
    .grant (.nextDefendGroup (.seated p) filter) mod dur
  | .grant (.nextMatchingDefender .defendingHero filter) mod dur =>
    .grant (.nextMatchingDefender (.seated p) filter) mod dur
  | .grant (.firstAttackNextTurn .defendingHero) mod dur =>
    .grant (.firstAttackNextTurn (.seated p)) mod dur
  | .grant (.firstAttackActionNextTurn .defendingHero) mod dur =>
    .grant (.firstAttackActionNextTurn (.seated p)) mod dur
  | .grant (.firstActionNextTurn .defendingHero) mod dur =>
    .grant (.firstActionNextTurn (.seated p)) mod dur
  | .unlessPayResources .defendingHero amount declined =>
    .unlessPayResources (.seated p) amount (declined.bindDefendingHero p)
  | .prim (.permanentControl (.transfer previous next filter draw chosen)) =>
    let bind (player : PlayerRef) := if player == .defendingHero then PlayerRef.seated p else player
    .prim (.transferPermanent (bind previous) (bind next) filter draw chosen)
  | .prim (.permanentControl (.nameAndReturnAura .defendingHero chosen)) =>
    .prim (.permanentControl (.nameAndReturnAura (.seated p) chosen))
  | .prim (.permanentControl (.returnNamedAuras .defendingHero)) =>
    .prim (.permanentControl (.returnNamedAuras (.seated p)))
  | .prim (.permanentControl (.takeAuraTokenUntilEnd .defendingHero chosen)) =>
    .prim (.permanentControl (.takeAuraTokenUntilEnd (.seated p) chosen))
  | .prim (.permanentControl (.stealUntilActionPhaseEnd .defendingHero filter untap chosen)) =>
    .prim (.permanentControl (.stealUntilActionPhaseEnd (.seated p) filter untap chosen))
  | .prim (.permanentControl (.stealItems .defendingHero amount chosen)) =>
    .prim (.permanentControl (.stealItems (.seated p) amount chosen))
  | .prim (.permanentControl (.stealGold .defendingHero fallback chosen damage)) =>
    .prim (.permanentControl (.stealGold (.seated p) fallback chosen damage))
  | .prim (.permanentControl (.demandGold .defendingHero damage remaining chosen)) =>
    .prim (.permanentControl (.demandGold (.seated p) damage remaining chosen))
  | .prim (.lookAtPrivateEquipmentOrArsenal .defendingHero) =>
    .prim (.lookAtPrivateEquipmentOrArsenal (.seated p))
  | .prim (.lookAtHand .defendingHero) => .prim (.lookAtHand (.seated p))
  | .prim (.privateCardMove (.chooseBanishNameFromHand .defendingHero count)) =>
    .prim (.privateCardMove (.chooseBanishNameFromHand (.seated p) count))
  | .prim (.inspectAndBanishFromHand .defendingHero permission filter) =>
    .prim (.inspectAndBanishFromHand (.seated p) permission filter)
  | .prim (.banishedCardEffect (.matchDeckTopInHand .defendingHero)) =>
    .prim (.banishedCardEffect (.matchDeckTopInHand (.seated p)))
  | .prim (.inspectAndDiscardFromHand .defendingHero filter draw) =>
    .prim (.inspectAndDiscardFromHand (.seated p) filter draw)
  | .prim (.inspectAndBottomHandCard .defendingHero filter reward) =>
    .prim (.inspectAndBottomHandCard (.seated p) filter reward)
  | .prim (.revealDeckTop (.rewardCount count filter (.damageHeroOrAlly .defendingHero multiplier))) =>
    .prim (.revealDeckTop (.rewardCount count filter (.damageHeroOrAlly (.seated p) multiplier)))
  | .prim (.revealDeckTop (.rewardCount count filter (.weakenEquipment .defendingHero))) =>
    .prim (.revealDeckTop (.rewardCount count filter (.weakenEquipment (.seated p))))
  | .prim (.revealDeckTop (.banishFromHandOnMatch .defendingHero filter)) =>
    .prim (.revealDeckTop (.banishFromHandOnMatch (.seated p) filter))
  | .prim (.revealHand .defendingHero) => .prim (.revealHand (.seated p))
  | .prim (.revealHandThenMove .defendingHero filter destination) =>
    .prim (.revealHandThenMove (.seated p) filter destination)
  | .prim (.revealHandSubset .defendingHero count offTurn followUp) =>
    .prim (.revealHandSubset (.seated p) count offTurn followUp)
  | .prim (.privateCardMove (.revealHandAndArsenal .defendingHero filter)) =>
    .prim (.privateCardMove (.revealHandAndArsenal (.seated p) filter))
  | .prim (.revealAndDiscardHand .defendingHero filter redraw) =>
    .prim (.revealAndDiscardHand (.seated p) filter redraw)
  | .prim (.intimidate .defendingHero) => .prim (.intimidate (.seated p))
  | .ifThen (.zoneCountGe .defendingHero zone filter count) yes no =>
    .ifThen (.zoneCountGe (.seated p) zone filter count) (yes.bindDefendingHero p) (no.bindDefendingHero p)
  | .ifThen (.zoneEmpty .defendingHero zone) yes no =>
    .ifThen (.zoneEmpty (.seated p) zone) (yes.bindDefendingHero p) (no.bindDefendingHero p)
  | .ifThen condition hit other =>
    .ifThen condition (hit.bindDefendingHero p) (other.bindDefendingHero p)
  | .seq effects => .seq (effects.bindDefendingHero p)
  | .chooseOne effects chooser =>
    let chooser := if chooser == .defendingHero then PlayerRef.seated p else chooser
    .chooseOne (effects.bindDefendingHero p) chooser
  | .destroyPermanentChoice chooser filter optional yes no controller =>
    let bind (ref : PlayerRef) := if ref == .defendingHero then PlayerRef.seated p else ref
    .destroyPermanentChoice (bind chooser) filter optional (yes.bindDefendingHero p) (no.bindDefendingHero p)
      (controller.map bind)
  | .may body done => .may (body.bindDefendingHero p) (done.bindDefendingHero p)
  | .destroyThen target body => .destroyThen target (body.bindDefendingHero p)
  | other => other

/-- Bind the same defending hero throughout a sequence of hit effects. -/
def EffectList.bindDefendingHero (p : PlayerId) : EffectList → EffectList
  | .nil => .nil
  | .cons effect rest => .cons (effect.bindDefendingHero p) (rest.bindDefendingHero p)

end

/-- Preserve the defender for the trigger body and all of its undeclared modes. -/
def PendingTrigger.bindDefendingHero (trigger : PendingTrigger) (p : PlayerId) : PendingTrigger :=
  { trigger with effect := trigger.effect.bindDefendingHero p
                 modes := trigger.modes.map (·.bindDefendingHero p) }

/-- Collect damage triggers from the source, preserving the recipient when it was a hero. -/
def sourceDamageTriggers (s : GameState) (hero : Option PlayerId) (amount : Nat) (source : ObjId)
    (kind : DamageKind := .physical) : List (PendingTrigger × Bool) :=
  if s.isSourceDefending source ||
      !(s.locate source).any (fun zone => zone == .stack || (activationArenaZones s).contains zone) ||
      !(s.obj? source).any (fun obj => !obj.faceDown) then [] else
  match s.characteristics source with
  | some chars =>
    if chars.abilitiesLost then [] else
    let link := s.combat.bind fun chain => chain.links.find? (·.attack == some source)
    let frozenArsenalTriggers := if kind != .arcane then [] else
      hero.toList.flatMap fun recipient =>
        s.activeEffects.filterMap fun effect =>
          if effect.target == .playTrackedCard source && effect.op == .destroyFrozenArsenalOnArcaneDamage &&
              !effect.waitsForNextTurn then
            some (Ability.triggered (.onDealDamage 1 true) false none none {
              body := .prim (.destroyFrozenArsenal (.seated recipient)) })
          else none
    let ongoing := s.activeEffects.filterMap fun effect =>
      match effect.target, effect.op with
      | .obj id, .grantAttackAbility ability =>
        if id == source && !effect.waitsForNextTurn then some ability else none
      | _, _ => none
    let abilities := ((s.objectFace? source).map (·.abilities)).getD [] ++
      ((link.map (·.grantedAbilities)).getD []) ++ frozenArsenalTriggers ++ ongoing
    (matchingCardTriggers s source chars.controller false abilities (damageRecipient := hero)
      fun trigger condition =>
        (match trigger with
        | .onDealDamage minimum heroOnly => amount >= minimum && (!heroOnly || hero.isSome)
        | .onFirstDamageToHero => 0 < amount && hero.isSome
        | .onFirstDamageToDefendingHero =>
          0 < amount && hero.any (fun player => link.any (·.defender == player))
        | .onDealDamageToHeroWithTalent talent => amount > 0 && hero.any (s.heroHasTalent · talent)
        | .onDealDamageAtLeastEquipment =>
          hero.any (fun target => 0 < amount && s.controlledEquipmentCount target ≤ amount)
        | .onDealDamageToOpponent => 0 < amount && hero.any (· != chars.controller)
        | .onThisDealsOrReceivesDamage => 0 < amount
        | _ => false) && condition.all (evalCondition s chars.controller source false)).map fun (trigger, once) =>
        let trigger := match trigger.effect with
          | .prim (.attackHitReward (.createToken player token)) =>
            { trigger with effect := .prim (.createToken player token amount) }
          | .prim (.attackHitReward (.gainLife player)) =>
            { trigger with effect := .prim (.gainLife player (.const (Int.ofNat amount))) }
          | .prim (.permanentControl (.stealItems victim 0 [])) =>
            { trigger with effect := .prim (.permanentControl (.stealItems victim amount)) }
          | _ => trigger
        ((hero.map trigger.bindDefendingHero).getD trigger, once)
  | none => []

/-- Use the receiving permanent's abilities from immediately before the damage. -/
def livingDamageReceiverTriggers (s : GameState) (target : ObjId) : List (PendingTrigger × Bool) :=
  match s.characteristics target, s.objectFace? target with
  | some chars, some face =>
    if chars.abilitiesLost then [] else
      matchingCardTriggers s target chars.controller false face.abilities fun trigger condition =>
        trigger == .onThisDealsOrReceivesDamage && condition.all (evalCondition s chars.controller target false)
  | _, _ => []

/-- Collect first-damage abilities once per damage instruction, including simultaneous damage. -/
def firstDamageDealtTriggers (before after : GameState) (player : PlayerId) (events : List Event) :
    List (PendingTrigger × Bool) :=
  if after.result.isSome then [] else
  let firstArcane := !before.hasDealtArcaneDamage player false && events.any (fun
    | .damageDealt _ .arcane amount | .damageDealtToLivingCard _ .arcane amount => decide (0 < amount)
    | _ => false)
  let firstOpposingHero := !before.heroDamageThisTurn.any (fun (source, target) =>
    source == some player && target != player) && events.any (fun
    | .damageDealt target _ amount => target != player && decide (0 < amount)
    | _ => false)
  let receiving := (events.filterMap fun
    | .damageDealt target _ amount =>
      if target != player && amount > 0 then some target else none
    | _ => none).eraseDups
  let firstReceived := receiving.filter fun target =>
    !before.heroDamageThisTurn.any fun (source, recipient) =>
      recipient == target && source.any (· != target)
  let observers := firstReceived.flatMap fun target =>
    (installedCardTriggers after target (· == .onFirstOpposingHeroDamageThisTurn)
      (includeAttackingAuras := true)).map fun (trigger, once) =>
        (trigger.bindDefendingHero player, once)
  (installedCardTriggers after player (fun
    | .onFirstArcaneDamageThisTurn => firstArcane
    | .onFirstDamageToOpposingHeroThisTurn => firstOpposingHero
    | _ => false) (includeAttackingAuras := true)) ++ observers

/-- Collect each participant's triggers for one positive damage event. -/
def damageParticipantTriggers (s : GameState) (controller target : Option PlayerId) :
    List (PendingTrigger × Bool) :=
  (controller.toList ++ target.toList).eraseDups.flatMap fun player =>
    installedCardTriggers s player
      (fun trigger => trigger == .onControllerDealsOrReceivesDamage ||
        (controller == some player && trigger == .onControllerDealsDamage))
      (includeAttackingAuras := true)

/-- Collect arena abilities observing positive damage to an opponent by a controlled source. -/
def controlledDamageTriggers (s : GameState) (controller target : PlayerId) (amount : Nat) (source : Option ObjId) :
    List (PendingTrigger × Bool) :=
  if target == controller then [] else
    let observes := fun
      | Trigger.onControlledSourceDamagesOpponent => true
      | .onControlledSourceDamagesOpponentFor expected => amount == expected
      | .onControlledCardDamagesOpponent filter => source.any (matchesDamageCard s · filter)
      | _ => false
    (installedCardTriggers s controller observes
      (includeAttackingAuras := true)).map fun (trigger, once) =>
      (trigger.bindDefendingHero target, once)

/-- Collect a source card's link-wide abilities for one hit against an opposing hero. -/
def heroHitOnSourceLinkTriggers (s : GameState) (link : ChainLink) (attacker target : PlayerId) :
    List (PendingTrigger × Bool) :=
  if attacker == target || attacker != link.attacker then [] else
  match link.attack with
  | none => []
  | some source =>
    let abilities := activeAttackPrintedAbilities s source ++ linkActiveGrantedAbilities s link
    let triggered := matchingCardTriggers s source attacker link.playedFromArsenal abilities
      (damageRecipient := some target) fun kind condition =>
        kind == .onHeroHitOnSourceLink &&
          condition.all (evalCondition s attacker source link.playedFromArsenal)
    triggered.map fun (trigger, once) =>
      (trigger.bindDefendingHero target, once)

/-- Count uninterrupted hits ending at the active link (CR 7.5.3). -/
def consecutiveChainHits (s : GameState) : Nat :=
  ((s.combat.map (·.links)).getD []).takeWhile (·.didHit) |>.length

/-- Abilities a continuous effect grants to this object (CR 6.3.6). -/
def grantedContinuousAbilities (s : GameState) (source : ObjId) : List Ability :=
  s.activeEffects.filterMap fun effect =>
    match effect.target, effect.op with
    | .obj id, .grantAttackAbility ability => if id == source then some ability else none
    | .objects ids, .grantAttackAbility ability => if ids.contains source then some ability else none
    | .matchingCard _ _, .grantAttackAbility ability =>
      if (s.characteristics source).any (fun chars => effect.appliesTo chars source) then some ability else none
    | _, _ => none

/-- Granted abilities available to this attack card or weapon. -/
def grantedAttackAbilities (s : GameState) (source : ObjId) : List Ability :=
  if attackAbilitiesLost s source then [] else grantedContinuousAbilities s source

/-- Abilities on attacking cards that observe an owned source's hit against a hero on the chain. -/
def ownedSubtypeHitTriggers (s : GameState) (owner target : PlayerId) (subtypes : List Subtype) :
    List (PendingTrigger × Bool) :=
  if subtypes.isEmpty then [] else
  let observers := installedCardTriggers s owner fun
    | .onOwnedSubtypeHitHero subtype => subtypes.contains subtype
    | _ => false
  let bound := observers.map fun (trigger, once) => (trigger.bindDefendingHero target, once)
  bound ++ ((s.combat.map (·.links)).getD [] |>.flatMap fun link =>
    link.attack.toList.flatMap fun source =>
      if !(s.characteristics source).any (fun chars => chars.controller == owner && !chars.abilitiesLost) then [] else
      let abilities := activeAttackPrintedAbilities s source ++ linkActiveGrantedAbilities s link
      (matchingCardTriggers s source owner link.playedFromArsenal abilities
        (damageRecipient := some target) fun trigger condition =>
          match trigger with
          | .onOwnedSubtypeHitHeroOnChain subtype =>
            subtypes.contains subtype && condition.all (evalCondition s owner source link.playedFromArsenal)
          | _ => false).map fun (trigger, once) => (trigger.bindDefendingHero target, once))

/-- Match a delayed hit effect against the source and recipient of a dagger flick. -/
def DelayedTrigger.matchesFlickedDaggerHit (trigger : DelayedTrigger) (s : GameState)
    (controller target : PlayerId) (dagger : ObjId) : Bool :=
  match trigger.watch with
  | .attackHitThisTurn turn watch =>
    let weaponMatches := match watch.weapon with
      | .any => true
      | .playTarget | .targetSlot _ => false
      | .exact weapon => weapon == dagger
    turn == s.turn && watch.includeFlickedDaggers && weaponMatches &&
      (!watch.controllerOnly || trigger.controller == controller) &&
      watch.defenderTalent.all (s.heroHasTalent target) &&
      (!watch.markedHeroOnly || isPlayerMarked s target) &&
      matchesPublicCombatCard s watch.filter dagger false true
  | _ => false

/-- Bind the actual permanent responsible for a weapon attack trigger. -/
def Effect.bindTriggerAttackSource (effect : Effect) (weapon : ObjId) : Effect :=
  match effect with
  | .prim (.addCounter .triggerAttackSource kind amount) => .prim (.addCounter (.declared weapon) kind amount)
  | .grant .triggerAttackSource modifier duration => .grant (.obj (.declared weapon)) modifier duration
  | .grant (.nextAttackWithWeapon .triggerAttackSource) modifier duration =>
    .grant (.nextAttackWithWeapon (.declared weapon)) modifier duration
  | .prim (.removeWeaponCounter .triggerAttackSource kind token optional reward) =>
    .prim (.removeWeaponCounter (.declared weapon) kind token optional reward)
  | .may body otherwise => .may (body.bindTriggerAttackSource weapon) (otherwise.bindTriggerAttackSource weapon)
  | .destroyThen target body => .destroyThen target (body.bindTriggerAttackSource weapon)
  | other => other

/-- Bind the recipient and the final damage of a delayed hit before it goes on the stack. -/
def Effect.bindHeroHitDamage (effect : Effect) (target : PlayerId) (dealt : Nat) : Effect :=
  match effect with
  | .prim (.destroyCards .defendingHero (.ownedAuraForHit none)) =>
    .prim (.destroyCards (.seated target) (.ownedAuraForHit (some dealt)))
  | other => other.bindDefendingHero target

/-- Consume each one-use delayed effect on its first matching dagger hit, including in a batch. -/
def firstDelayedFlickedDaggerHits (s : GameState) (events : List Event) (waiting : List DelayedTrigger) :
    List DelayedTrigger × List (PendingTrigger × Bool) :=
  events.foldl (fun (scheduled, hits) event =>
    match event with
    | .flickedDaggerHit controller target dagger dealt =>
      let (ready, later) := scheduled.partition fun trigger =>
        match trigger.watch with
        | .attackHitThisTurn _ watch => watch.once && trigger.matchesFlickedDaggerHit s controller target dagger
        | _ => false
      let queued := ready.map fun trigger =>
        let pending : PendingTrigger := {
          id := trigger.id, source := trigger.source, controller := trigger.controller
          sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
          effect := (trigger.effect.bindTriggerAttackSource dagger).bindHeroHitDamage target dealt }
        (pending, false)
      (later, hits ++ queued)
    | _ => (scheduled, hits)) (waiting, [])

/-- Queue the dagger's hit effects and the link's first consecutive hit independently. -/
def flickedDaggerHitTriggers (before after : GameState) (controller target : PlayerId)
    (dagger : ObjId) (dealt : Nat) : List (PendingTrigger × Bool) :=
  if after.result.isSome then [] else
  let abilities := (((before.objectFace? dagger).map (·.abilities)).getD []) ++
    grantedAttackAbilities before dagger
  let count := after.weaponHitsThisTurn.count dagger
  let own := if (before.characteristics dagger).any (fun chars => !chars.abilitiesLost) then
    (matchingCardTriggers before dagger controller false abilities (damageRecipient := some target)
      (fun kind cond => (kind == .onHit || kind == .onHitHero) &&
        cond.all (evalCondition before controller dagger false))
      (fun ordinal => ordinal.all (· == count))).map fun (trigger, once) =>
        (trigger.bindDefendingHero target, once)
    else []
  let streak := consecutiveChainHits after
  let newAttackActionLink := (before.combat.bind CombatChain.activeLink?).any fun link =>
    link.attacker == controller && !link.didHit && link.attackSource.isNone &&
      (link.attack.bind before.characteristics).any (fun chars =>
        chars.types.contains .action && chars.subtypes.contains .attack)
  let consecutive := if newAttackActionLink then installedCardTriggers after controller fun
      | .onConsecutiveHitLink minimum => minimum ≤ streak
      | _ => false
    else []
  let observed := (before.obj? dagger).toList.flatMap fun obj =>
    let subtypes := ((before.characteristics dagger).map (·.subtypes)).getD []
    ownedSubtypeHitTriggers before obj.owner target subtypes
  let arena := (installedCardTriggers before controller fun
    | .onControlledWeaponHitMatching filter => matchesPublicCombatCard before filter dagger false true
    | .onControlledHitMarkedHero => target != controller && isPlayerMarked before target
    | _ => false).map fun (trigger, once) => (trigger.bindDefendingHero target, once)
  let delayed := before.delayedTriggers.filterMap fun trigger => do
    let .attackHitThisTurn _ watch := trigger.watch | none
    if !watch.once && trigger.matchesFlickedDaggerHit before controller target dagger then
      some ({
        id := trigger.id
        source := trigger.source
        controller := trigger.controller
        sourceLki := trigger.sourceLki.getD (captureLki before trigger.source trigger.controller)
        effect := (trigger.effect.bindTriggerAttackSource dagger).bindHeroHitDamage target dealt : PendingTrigger }, false)
    else none
  own ++ consecutive ++ mentorArsenalTriggers after controller false (· == .onWeaponAttackHit) ++
    observed ++ arena ++ delayed

/-- Collect abilities triggered by life loss during the affected hero's turn (CR 8.5.3, 8.5.12). -/
def ownTurnLifeLossTriggers (s : GameState) (p : PlayerId) (amount : Nat) :
    List (PendingTrigger × Bool) :=
  if 0 < amount && s.active == some p && s.result.isNone then
    installedCardTriggers s p (· == .onControllerLosesLifeDuringOwnTurn) (includeAttackingAuras := true)
  else []

/-- Repeated delayed effects observing damage from any attack to a hero this turn. -/
def heroDamagedByAttackTriggers (s : GameState) (hero : PlayerId) : List (PendingTrigger × Bool) :=
  s.delayedTriggers.filterMap fun trigger =>
    if trigger.watch != .heroDamageThisTurn .eachAttack s.turn then none else
    some ({
      id := trigger.id
      source := trigger.source
      controller := trigger.controller
      sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
      effect := trigger.effect.bindDefendingHero hero }, false)

/-- Collect one reveal trigger per revealer in this event batch (CR 1.9.3, 6.6.5a). -/
def compoundRevealTriggers (s : GameState) (events : List Event) : List (PendingTrigger × Bool) :=
  let players := (events.filterMap fun
    | .revealed player _ _ => some player
    | _ => none).eraseDups
  if players.isEmpty then [] else
    let triggers := s.turnOrder.flatMap fun controller => installedCardTriggers s controller (· == .onHeroReveals)
    players.flatMap fun player =>
      triggers.map fun (trigger, once) => ({ trigger with modalBeneficiary := some player }, once)

/-- Observe successful weapon attack declarations, after costs and stack resolution. -/
def declaredWeaponAttackTriggers (s : GameState) : List (PendingTrigger × Bool) × List Nat := Id.run do
  let some link := s.combat.bind CombatChain.activeLink? | return ([], [])
  let some weapon := link.attackSource | return ([], [])
  if !(s.characteristics weapon).any (·.types.contains .weapon) then return ([], [])
  let delayed := s.delayedTriggers.filterMap fun trigger =>
    match trigger.watch with
    | .weaponAttackThisTurn turn filter once =>
      if trigger.controller == link.attacker && turn == s.turn &&
          (filter == .any || matchesDamageCard s weapon filter) then
        let effect := match trigger.effect with
          | .prim (.destroyCards player (.permanentsForAttack kind amount defeat _)) =>
            Effect.prim (.destroyCards player (.permanentsForAttack kind amount defeat (some link.linkId)))
          | body => body.bindTriggerAttackSource weapon
        let pending : PendingTrigger := {
          id := trigger.id, source := trigger.source, controller := trigger.controller
          sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller), effect }
        some (pending, if once then some trigger.id else none)
      else none
    | _ => none
  let printed := installedCardTriggers s link.attacker (includeAttackingAuras := true) fun
    | .onWeaponAttack filter => matchesDamageCard s weapon filter
    | _ => false
  let bound := printed.map fun (trigger, once) =>
    ({ trigger with effect := trigger.effect.bindTriggerAttackSource weapon }, once)
  return (delayed.map (fun (trigger, _) => (trigger, false)) ++ bound, delayed.filterMap Prod.snd)

/-- Queue delayed attack effects when the hero was marked as the attack was declared (CR 6.6.5b). -/
def markedHeroAttackTriggers (s : GameState) : List (PendingTrigger × Bool) × List Nat := Id.run do
  let some link := s.combat.bind CombatChain.activeLink? | return ([], [])
  let some attack := link.attack | return ([], [])
  if !link.targetsHero || !isPlayerMarked s link.defender then return ([], [])
  let triggered := s.delayedTriggers.filterMap fun trigger =>
    match trigger.watch with
    | .attackMarkedHeroThisTurn turn once =>
      if turn == s.turn && trigger.controller == link.attacker then some (trigger, once) else none
    | _ => none
  let pending := triggered.map fun (trigger, _) =>
    ({ id := trigger.id
       source := trigger.source
       controller := trigger.controller
       sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
       effect := trigger.effect.bindPlayedAttack attack : PendingTrigger }, false)
  let spent := triggered.filterMap fun (trigger, once) => if once then some trigger.id else none
  return (pending, spent)

/-- Observe a live weapon attack gaining a keyword, including as it first becomes attacking. -/
def weaponAttackKeywordGainTriggers (before after : GameState) : List (PendingTrigger × Bool) := Id.run do
  let some chain := after.combat | return []
  let some link := chain.activeLink? | return []
  if chain.step == .close || !linkAttackExists after link || after.result.isSome then return []
  let some weapon := link.attackSource | return []
  if !(after.characteristics weapon).any (·.types.contains .weapon) then return []
  let previous := (before.combat.bind CombatChain.activeLink?).filter fun prior => prior.attack == link.attack
  let triggers := installedCardTriggers after link.attacker fun
    | .onWeaponAttackGainsKeyword filter keyword =>
      matchesPublicCombatCard after filter weapon && linkHasKeyword after link keyword &&
        !previous.any (fun prior => linkHasKeyword before prior keyword)
    | _ => false
  return triggers.map fun (trigger, once) =>
    ({ trigger with effect := trigger.effect.bindTriggerAttackSource weapon }, once)

/-- Collect one trigger per affected player in a compound draw, using the number actually drawn. -/
def compoundDrawTriggers (s : GameState) (events : List Event) (fromActionCard : Bool) :
    List (PendingTrigger × Bool) :=
  let drawn := events.filterMap fun
    | .drawn p _ => some p
    | _ => none
  let singleDraws := if s.phase == .actionPhase then drawn.flatMap fun player =>
      if s.active == some player then installedCardTriggers s player (· == .onDrawDuringOwnActionPhase)
      else []
    else []
  let gainedDraws := if s.phase == .actionPhase then drawn.flatMap fun player =>
    (s.heroTargetObject? player).toList.flatMap fun hero =>
      let abilities := grantedContinuousAbilities s hero
      matchingCardTriggers s hero player false abilities fun kind condition =>
        kind == .onDrawDuringActionPhase && condition.all (evalCondition s player hero false)
    else []
  let anyHeroDraws := if s.phase == .actionPhase then drawn.flatMap fun player =>
    s.turnOrder.flatMap fun controller =>
      (installedCardTriggers s controller (· == .onAnyHeroDrawDuringActionPhase)).map fun (trigger, once) =>
        ({ trigger with effect := (trigger.effect.bindHeroTarget player).getD trigger.effect }, once)
    else []
  singleDraws ++ gainedDraws ++ anyHeroDraws ++ (drawn.eraseDups.flatMap fun player =>
    let count := drawn.count player
    let self := if fromActionCard then installedCardTriggers s player (· == .onDrawFromActionCard) else []
    let others := if s.phase == .actionPhase then
      (s.turnOrder.filter (· != player)).flatMap fun controller =>
        installedCardTriggers s controller (· == .onOpponentDrawsInActionPhase)
      else []
    (self ++ others).map fun (trigger, once) =>
      let effect := match trigger.effect with
        | .prim (.createToken recipient token _ counters) => .prim (.createToken recipient token count counters)
        | other => other
      ({ trigger with effect }, once))

/-- Collect the functional abilities of an object that has just been equipped (CR 8.5.41). -/
def equippedObjectTriggers (s : GameState) (player : PlayerId) (id : ObjId)
    (fromGraveyard : Bool := false) : List (PendingTrigger × Bool) :=
  if (s.obj? id).any (!·.faceDown) &&
      (s.characteristics id).any (fun chars => chars.controller == player && !chars.abilitiesLost) then
    let abilities := ((s.objectFace? id).map (·.abilities)).getD []
    matchingCardTriggers s id player false abilities fun trigger condition =>
      (trigger == .onEquipped || (trigger == .onEquippedOutsideGraveyard && !fromGraveyard)) &&
        condition.all (evalCondition s player id false)
  else []

/-- Consume delayed effects on the applicable positive hero or living-card damage. -/
def nextDamageEventTriggers (s : GameState) (events : List Event)
    (source : Option (PlayerId × ObjId)) : List DelayedTrigger × List (PendingTrigger × Bool) :=
  if s.result.isSome then (s.delayedTriggers, []) else
  let heroDamage := events.findSome? fun
    | .damageDealt hero .arcane (amount + 1) => some (hero, amount + 1)
    | _ => none
  let dealtArcane := heroDamage.isSome || events.any fun
    | .damageDealtToLivingCard _ .arcane amount => decide (0 < amount)
    | _ => false
  let triggeredEffect (trigger : DelayedTrigger) : Option Effect :=
    if !source.any (fun (player, _) => trigger.controller == player) then none else
    match trigger.watch with
    | .nextHeroArcaneDamageThisTurn turn token =>
      if turn != s.turn then none else
        heroDamage.map fun (hero, amount) => .prim (.createToken (.seated hero) token amount)
    | .nextArcaneDamageThisTurn turn =>
      if turn == s.turn && dealtArcane then some trigger.effect else none
    | .nextHeroPhysicalDamageAtLeastThisTurn turn minimum =>
      let qualified := events.any fun
        | .damageDealt _ .physical (amount + 1) => decide (minimum ≤ amount + 1)
        | _ => false
      if turn == s.turn && qualified then some trigger.effect else none
    | _ => none
  let (ready, waiting) := s.delayedTriggers.partition fun trigger => (triggeredEffect trigger).isSome
  let triggered := ready.filterMap fun trigger =>
    (triggeredEffect trigger).map fun effect =>
      ({
        id := trigger.id, source := trigger.source, controller := trigger.controller
        sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
        effect : PendingTrigger
      }, false)
  (waiting, triggered)

/-- Make a triggered layer for the shared macro with the triggering player in control. -/
def treasureIslandTrigger (s : GameState) (player : PlayerId) (instruction : TreasureIslandEffect) :
    List (PendingTrigger × Bool) :=
  s.treasureIsland.toList.map fun island =>
    ({
      id := 0, source := island.source, controller := player
      sourceLki := {
        cardId := none, name := "Treasure Island", owner := player, controller := player
        types := [.macro], subtypes := [.highSeas, .landmark], extraCounters := [("gold", island.gold)] }
      effect := .prim (.treasureIsland instruction) }, false)

/-- A player and their source receive credit for positive damage to a different hero (CR 8.5.3a). -/
def treasureIslandDamageTrigger (s : GameState) (controller recipient : PlayerId) (amount : Nat) :
    List (PendingTrigger × Bool) :=
  if controller != recipient && amount > 0 then treasureIslandTrigger s controller (.claimDamage amount)
  else []

/-- Observe a matching card becoming a sub-card of a live permanent. -/
def subcardAttachmentTriggers (s : GameState) (host : ObjId) (face : CardFace) : List (PendingTrigger × Bool) :=
  match s.characteristics host with
  | some chars =>
    if chars.abilitiesLost || !(s.obj? host).any (!·.faceDown) ||
        !(s.locate host).any Zone.isArena then [] else
    let abilities := ((s.objectFace? host).map (·.abilities)).getD []
    matchingCardTriggers s host chars.controller false abilities fun trigger condition =>
      (match trigger with | .onMatchingSubcardAttached filter => cardFaceMatches filter face | _ => false) &&
        condition.all (evalCondition s chars.controller host false)
  | none => []

/-- Collect triggers on both sides of a transformation, using their respective live states. -/
def differentEvoTransformationTriggers (before after : GameState) (material host : ObjId) :
    List (PendingTrigger × Bool) :=
  let collect (state : GameState) (source : ObjId) (other : DerivedChars) :=
    match state.characteristics source with
    | some card =>
      if card.abilitiesLost || !(state.obj? source).any (!·.faceDown) ||
          !other.subtypes.contains .evo ||
          (card.name :: card.names).any ((other.name :: other.names).contains ·) then [] else
      let abilities := ((state.objectFace? source).map (·.abilities)).getD []
      let triggers := matchingCardTriggers state source card.controller false abilities fun trigger condition =>
        trigger == .onTransformDifferentEvo && condition.all (evalCondition state card.controller source false)
      if other.types.contains .hero || other.types.contains .demiHero then
        triggers.flatMap fun trigger => [trigger, trigger]
      else triggers
    | none => []
  (after.characteristics host).toList.flatMap (collect before material) ++
    (before.characteristics material).toList.flatMap (collect after host)

/-- The first matching hero in an atomic draw batch consumes each independent delayed watcher. -/
def opposingActionPhaseDrawTriggers (s : GameState) (events : List Event) :
    List (Nat × PendingTrigger) :=
  if s.phase != .actionPhase then [] else
  s.delayedTriggers.filterMap fun trigger => do
    let .nextOpposingActionPhaseDraw turn := trigger.watch | none
    if turn != s.turn then none else
    let player ← events.findSome? fun
      | .drawn recipient _ => if recipient != trigger.controller then some recipient else none
      | _ => none
    let effect ← trigger.effect.bindHeroTarget player
    some (trigger.id, {
      id := 0, source := trigger.source, controller := trigger.controller,
      sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
      effect })

/-- Return effects from the first qualifying damage dealt by the exact chosen weapon. -/
def consumeWeaponDamageReflections (s : GameState) (remaining : List DelayedTrigger)
    (source : Option (PlayerId × ObjId)) (events : List Event) :
    List DelayedTrigger × List (PendingTrigger × Bool) :=
  events.foldl (fun (watches, collected) event =>
    match event with
    | .damageDealt target _ amount =>
      let flick := events.findSome? fun
        | .flickedDaggerHit controller recipient dagger dealt =>
          if recipient == target && amount == dealt then some (controller, dagger) else none
        | _ => none
      match flick.or source with
      | none => (watches, collected)
      | some (controller, attack) =>
        let weapon := ((s.obj? attack).map (·.kind)).elim attack fun
          | .attackProxy physical _ => physical
          | _ => attack
        let owner := ((s.characteristics weapon).map (·.controller)).getD controller
        let matchesWatch (trigger : DelayedTrigger) : Bool :=
          match trigger.watch with
          | .heroDamageThisTurn (.reflectFromWeapon (.declared selected) (.const limit)) turn =>
            trigger.controller == target && turn == s.turn && selected == weapon &&
              0 < amount && Int.ofNat amount ≤ limit
          | _ => false
        let (fired, kept) := watches.partition matchesWatch
        let triggers := fired.map fun trigger =>
          let effect := Effect.prim (.dealDamage .physical (.seated owner) (.const (Int.ofNat amount)) false)
          ({ id := trigger.id, source := trigger.source, sourceLki := trigger.sourceLki.getD
              (captureLki s trigger.source trigger.controller), controller := trigger.controller,
              effect : PendingTrigger }, false)
        (kept, collected ++ triggers)
    | _ => (watches, collected)) (remaining, [])
/-- A shared event can generate delayed triggered effects after it was returned face down. -/
def palaceEventTrigger (s : GameState) (effect : ContinuousEffect) (card : CardId)
    (body : Effect) : PendingTrigger :=
  { id := 0
    source := effect.source
    controller := effect.controller
    sourceLki := {
      cardId := some card
      name := ((s.cards.find? card).map (·.front.name)).getD "Event"
      owner := effect.controller
      controller := effect.controller
      types := [.event] }
    effect := body }

/-- Observe the final clash winners and any positive damage that killed a previously living hero. -/
def palaceEventTriggers (prior s : GameState) (events : List Event)
    (source : Option (PlayerId × ObjId)) : List (PendingTrigger × Bool) :=
  let winners := events.filterMap fun
    | .clashed _ _ winner => winner
    | _ => none
  let lethal := (events.filterMap fun
    | .damageDealt victim _ amount =>
      if amount > 0 && prior.lifeOf victim > 0 && s.lifeOf victim ≤ 0 then some victim else none
    | _ => none).eraseDups
  s.activeEffects.flatMap fun effect =>
    if effect.waitsForNextTurn then [] else
    match effect.op with
    | .drawOnEachClashWin card => winners.map fun winner =>
      (palaceEventTrigger s effect card (.prim (.draw (.seated winner) (.const 1))), false)
    | .extraTurnOnLethalDamage card =>
      if source.any (fun origin => origin.1 == effect.controller) && s.result.isNone then
        (lethal.filter (· != effect.controller)).map fun _ =>
          (palaceEventTrigger s effect card (.prim (.heroGroup .scheduleExtraTurn)), false)
      else []
    | _ => []

/-- Record just the shared event's observers when ordinary combat already handles other damage triggers. -/
def queuePalaceCombatEvents (before after : GameState) (events : List Event)
    (source : Option (PlayerId × ObjId)) : GameState :=
  queueCardTriggers after (palaceEventTriggers before after events source)

/-- Queue supported rule-event triggers in event order (CR 6.6). -/
def queueRuleEventTriggers (s : GameState) (events : List Event)
    (fromActionOrActivation : Bool := false) (before : Option GameState := none)
    (source : Option (PlayerId × ObjId) := none) (drawFromActionCard : Bool := false)
    (destroyer : Option PlayerId := none) : GameState :=
  let history := events.foldl (fun players event =>
    match event with
    | .discarded p id =>
      if !players.contains p && ((s.characteristics id).bind (·.power)).any
          (fun power => decide (6 ≤ power)) then p :: players else players
    | _ => players) s.discardedSixPowerThisTurn
  let creations := creationHistory s events
  let clashes := events.filterMap fun
    | .clashed _ _ winner => winner
    | _ => none
  let crankPayments := events.foldl (fun cranked event =>
    match event with
    | .cranked player _ => insertUnique player cranked
    | _ => cranked) s.crankedThisTurn
  let crankProgress := events.foldl (fun (history, triggers) event =>
    match event with
    | .cranked player _ =>
      let ordinal := history.count player + 1
      (player :: history, triggers ++ installedCardTriggers s player (· == .onCranked ordinal))
    | _ => (history, triggers)) (s.crankEventsThisTurn, [])
  let goldProgress := events.foldl (fun (history, triggers) event =>
    match event with
    | .tokenCreated creator recipient token =>
      if s.phase != .setup && creator == recipient && source.any (fun effect => effect.1 == recipient) &&
          !history.contains recipient && (s.cards.find? token).any (·.front.name == "Gold") then
        (recipient :: history, triggers ++ installedCardTriggers s recipient (· == .onFirstGoldFromOwnEffect))
      else (history, triggers)
    | _ => (history, triggers)) (s.ownEffectGoldThisTurn, [])
  let prior := before.getD s
  let tokenEntries := if events.any (fun | .tokenCreated .. => true | _ => false) then
    let priorIds := (installedArenaZones prior).flatMap prior.zone
    let alreadyObserved := events.filterMap fun
      | .tokenCopyEnteredArena id => some id
      | _ => none
    ((installedArenaZones s).flatMap s.zone).flatMap fun id =>
      let token := (s.obj? id).any fun object => match object.kind with
        | .token _ => true
        | _ => false
      if token && !priorIds.contains id && !alreadyObserved.contains id then controlledPermanentEntryTriggers s id
      else []
    else []
  let itemDestructions := itemDestructionControllers prior events s.itemsDestroyedThisTurn
  let adjustedCombat := combatWithDepartingAttackLki prior s events
  let historyCombat := match source with
    | some (_, origin) => recordAttackBanishments s adjustedCombat origin events
    | none => adjustedCombat
  let soulBanishments := events.filterMap fun event => do
    let .moved _ card (.player owner .soul) (.player recipient .banished) := event | none
    if owner != recipient then none else
    let banisher ← events.findSome? fun
      | .banished _ current _ credit => if current == card then credit else none
      | _ => none
    if banisher == owner then some (owner, card) else none
  let historyCombat := historyCombat.map fun chain =>
    { chain with soulBanishments := soulBanishments.foldr insertUnique chain.soulBanishments }
  let observed := { (rememberDepartedAttackPower prior s events) with
    combat := historyCombat
    banishedSixPowerThisTurn := recordBanishedEntryPowers prior s events
    itemsDestroyedThisTurn := itemDestructions
    destroyedCardsThisTurn := destructionHistory prior s events
    destroyedCardsByPlayerThisTurn := playerDestructionHistory prior s events destroyer
    clashesWonThisTurn := clashes ++ s.clashesWonThisTurn
    tokensLeftArenaThisTurn := (before.map (fun old => tokenDepartureHistory old s events)).getD
      s.tokensLeftArenaThisTurn
    discardedSixPowerThisTurn := history
    auraActivityThisTurn := creations.1
    crankedThisTurn := crankPayments
    crankEventsThisTurn := crankProgress.1
    objectsCreatedThisTurn := creations.2.1
    auraCreationsThisTurn := creations.2.2
    tokensControlledThisTurn := tokenControlHistory s events }
  let (names, copied) := firstDiseaseDestructionTriggers prior s events
  let copyPhantasm : Option PendingTrigger := do
    let link ← s.combat.bind CombatChain.activeLink?
    let attack ← link.attack
    let newCopy := s.activeEffects.any fun effect =>
      effect.target == .obj attack && !(prior.activeEffects.contains effect) &&
        match effect.op with | .copyFace _ => true | _ => false
    if !newCopy || !phantasmTriggered s link ||
        (prior.combat.bind CombatChain.activeLink?).any (phantasmTriggered prior) then none
    else some {
      id := 0, source := attack, sourceLki := captureLki s attack link.attacker
      controller := link.attacker, effect := .prim (.reactionPhantasm attack) }

  let suppressed := (s.combat.bind CombatChain.activeLink?).any (·.hitTriggersSuppressed)
  let completions := events.flatMap fun
    | .flickedDaggerHit controller target _ _ =>
      if s.result.isSome || suppressed then [] else contractHeroHitTriggers prior controller target
    | event => contractBanishTriggers prior s event ++ contractCreationTriggers prior event
  let deaths := if events.isEmpty then []
    else (before.map (fun prior => allyDeathTriggers prior s events)).getD []
  let hitTriggers : Event → List (PendingTrigger × Bool)
    | .flickedDaggerHit controller target dagger dealt =>
      flickedDaggerHitTriggers prior observed controller target dagger dealt
    | .heroHitOnLink attacker target attack =>
      match (s.combat.bind CombatChain.activeLink?).filter (·.attack == some attack) with
      | some link => heroHitOnSourceLinkTriggers s link attacker target
      | none => []
    | _ => []
  let observed := consumeSuppressedTriggerUses observed suppressed (events.flatMap hitTriggers)
  let reveals := compoundRevealTriggers prior events
  let delayedDraws := opposingActionPhaseDrawTriggers prior events
  let consumed := delayedDraws.map Prod.fst
  let observed := { observed with
    delayedTriggers := observed.delayedTriggers.filter (fun trigger => !consumed.contains trigger.id) }
  let draws := compoundDrawTriggers prior events drawFromActionCard ++
    delayedDraws.map (fun (_, trigger) => (trigger, false))
  let firstDamage := source.toList.flatMap fun (player, _) => firstDamageDealtTriggers prior s player events
  let arsenalFaceUp (owner : PlayerId) (id : ObjId) (placed : Bool) :=
    if (s.obj? id).any (!·.faceDown) && (s.characteristics id).any (!·.abilitiesLost) then
      let abilities := ((s.objectFace? id).map (·.abilities)).getD []
      matchingCardTriggers s id owner false abilities fun trigger cond =>
        (trigger == .onArsenalFaceUp || (placed && trigger == .onPlacedFaceUpIntoArsenal)) &&
          cond.all (evalCondition s owner id false)
    else []
  let arcane := nextDamageEventTriggers observed events source
  let flicks := if s.result.isSome then (arcane.1, []) else firstDelayedFlickedDaggerHits prior events arcane.1
  let reflected := consumeWeaponDamageReflections prior flicks.1 source events
  let observed := { observed with delayedTriggers := reflected.1 }
  let delayedHits := if suppressed then [] else flicks.2
  let queued := queueCardTriggers (queueContractCompletions observed completions)
    (deaths ++ copied ++ copyPhantasm.toList.map (·, false) ++ reveals ++ draws ++ crankProgress.2 ++ goldProgress.2 ++ firstDamage ++ arcane.2 ++ delayedHits ++ reflected.2 ++
      palaceEventTriggers prior s events source ++
      delayedAuraDepartureTriggers prior s events ++ (events.flatMap fun event =>
    let standard := match event with
    | .moved _ _ _ (.player _ .banished) => heroBanishmentEntryTriggers observed event
    | .discarded p id => discardEventTriggers observed p id (events.contains (.discardedAtRandom p id))
    | .becameDemiHero player hero _ =>
      let abilities := ((observed.objectFace? hero).map (·.abilities)).getD []
      matchingCardTriggers observed hero player false abilities fun trigger cond =>
        trigger == .onBecomeDemiHero && cond.all (evalCondition observed player hero false)
    | .crowdResponded player response =>
      installedCardTriggers observed player (· == .onCrowdResponse response) (includeDefendingEquipment := true)
    | .pitched p id _ _ =>
      if events.any (fun
        | .moved _ newId (.player _ origin) (.player owner .pitch) =>
          owner == p && newId == id && (origin == .deck || source.isSome)
        | _ => false) then pitchEventTriggers observed p id else []
    | .dieRolled p result => installedCardTriggers s p fun
      | .onDieResult minimum maximum => decide (minimum ≤ result ∧ result ≤ maximum)
      | _ => false
    | .charged p id =>
      let abilities := ((s.objectFace? id).map (·.abilities)).getD []
      let charge := matchingCardTriggers s id p false abilities fun trigger cond =>
        trigger == .onChargedToSoul && cond.all (evalCondition s p id false)
      installedCardTriggers s p (· == .onCharge) ++ charge
    | .transcended player =>
      installedCardTriggers observed player (· == .onControllerTranscends) (includeDefendingEquipment := true)
    | .attackActionDestroyedByPhantasm controller _ =>
      installedCardTriggers prior controller (· == .onControlledAttackActionDestroyedByPhantasm)
    | .illusionistAttackDestroyedByPhantasm controller _ =>
      installedCardTriggers prior controller (· == .onControlledIllusionistAttackDestroyedByPhantasm)
    | .fragmented attack attacker defender => fragmentEventTriggers s attack attacker defender
    | .arcaneDamagePrevented source amount =>
      if amount > 0 then
        match prior.characteristics source with
        | some chars =>
          if chars.abilitiesLost then [] else
            let abilities := ((prior.objectFace? source).map (·.abilities)).getD []
            matchingCardTriggers prior source chars.controller false abilities fun trigger condition =>
              trigger == .onPreventArcaneDamage &&
                condition.all (evalCondition prior chars.controller source false)
        | none => []
      else []
    | .clashWonWith winner opponent source =>
      let abilities := ((s.objectFace? source).map (·.abilities)).getD []
      let triggered := matchingCardTriggers s source winner false abilities fun trigger condition =>
        trigger == .onWinClashRevealing && condition.all (evalCondition s winner source false)
      triggered.map fun (trigger, once) =>
        (trigger.bindDefendingHero opponent, once)
    | .damageDealt p kind amount =>
      if amount > 0 && s.result.isNone then
        installedCardTriggers s p (· == .onControllerDamaged) ++
          damageParticipantTriggers s (source.map Prod.fst) (some p) ++ ownTurnLifeLossTriggers s p amount ++
          source.toList.flatMap (fun (controller, id) =>
            let abilitySource := match (prior.obj? id).map Object.kind with
              | some (.attackProxy weapon _) => weapon
              | _ => id
            sourceDamageTriggers prior (some p) amount abilitySource kind ++
              controlledDamageTriggers s controller p amount (some id) ++
              treasureIslandDamageTrigger s controller p amount ++
              (if prior.isAttackDamageSource id then heroDamagedByAttackTriggers prior p else []))
      else []
    | .damageDealtToLivingCard target _ amount =>
      if amount > 0 && s.result.isNone then
        let origin := source.map fun (_, id) =>
          match (prior.obj? id).map Object.kind with
          | some (.attackProxy permanent _) => permanent
          | _ => id
        let received := if origin == some target then [] else livingDamageReceiverTriggers prior target
        received ++ origin.toList.flatMap (sourceDamageTriggers prior none amount) ++
          damageParticipantTriggers s (source.map Prod.fst) none
      else []
    | .lifeLost p amount => ownTurnLifeLossTriggers s p amount
    | .bloodDebtLifeLost p => inventoryBloodDebtTriggers s p
    | .lifeGained p amount =>
      if amount > 0 && s.active == some p && s.result.isNone then
        installedCardTriggers s p (· == .onControllerGainsLifeDuringOwnTurn)
      else []
    | .moved _ id _ (.player _ .subcards) =>
      ((s.obj? id).bind (·.subCardOf)).toList.flatMap fun host =>
        (s.objectFace? id).toList.flatMap (subcardAttachmentTriggers s host)
    | .transformedToken id host =>
      (prior.objectFace? id).toList.flatMap (subcardAttachmentTriggers s host) ++
        differentEvoTransformationTriggers prior s id host
    | .transformedCard id host =>
      differentEvoTransformationTriggers prior s id host
    | .tokenCopyEnteredArena id =>
      let observed := controlledPermanentEntryTriggers s id
      observed ++ (s.characteristics id).toList.flatMap fun chars =>
        if chars.abilitiesLost || !(s.obj? id).any (!·.faceDown) then [] else
          let abilities := ((s.objectFace? id).map (·.abilities)).getD []
          matchingCardTriggers s id chars.controller false abilities fun trigger condition =>
            trigger == .onEnterArena && condition.all (evalCondition s chars.controller id false)
    | .moved _ id origin (.player _ .permanent) =>
      match if origin.isArena then none else s.characteristics id with
      | some chars =>
        let observed := controlledPermanentEntryTriggers s id
        if chars.abilitiesLost || !(s.obj? id).any (fun obj => !obj.faceDown) then observed else
          let abilities := ((s.objectFace? id).map (·.abilities)).getD []
          observed ++ initialEmptyCounterTriggers s id ++
            matchingCardTriggers s id chars.controller false abilities (fun trigger condition =>
              trigger == .onEnterArena && condition.all (evalCondition s chars.controller id false))
      | none => []
    | .moved _ id _ (.player owner .soul) =>
      if (s.obj? id).any (·.kind.isCard) then
        installedCardTriggers s owner fun
          | .onCardEnteredSoul => true
          | .onMatchingCardEnteredSoul filter actionPhaseOnly =>
            (!actionPhaseOnly || s.phase == .actionPhase) &&
              (s.characteristics id).any fun card =>
                (s.objectFace? id).any fun face =>
                  cardFaceMatches filter { face with name := card.name, splitNames := card.names }
          | _ => false
      else []
    | .moved _ id origin (.player owner .arsenal) =>
      let loaded := if origin == .player owner .deck &&
          matchesPublicArsenalFilter s { subtypes := [.arrow] } id then
        (installedCardTriggers s owner (· == .onArrowLoadedFromDeck)).map fun (trigger, once) =>
          let effect := match trigger.effect with
            | .prim (.arsenalEffect (.addAim none)) =>
              .prim (.arsenalEffect (.addAim (some id)))
            | .mayPayResources payer amount (.prim (.arsenalEffect (.addAim none))) =>
              .mayPayResources payer amount (.prim (.arsenalEffect (.addAim (some id))))
            | other => other
          ({ trigger with effect }, once)
        else []
      arsenalFaceUp owner id true ++ loaded
    | .madePublic owner id _ =>
      if prior.locate id == some (.player owner .arsenal) && (prior.obj? id).any (·.faceDown) then
        arsenalFaceUp owner id false
      else if (prior.obj? id).any (·.faceDown) && (s.obj? id).any (!·.faceDown) then
        let controller := (s.characteristics id).map (·.controller) |>.getD owner
        if (s.equippedCardIds controller).contains id then
          (installedCardTriggers s controller (· == .onEquippedTurnedFaceUp)).filter fun (trigger, _) =>
            trigger.source == id
        else []
      else []
    | .moved _ id origin (.player controller slot) =>
      if origin != .combatChain && ZoneKind.equipmentSlots.contains slot then
        let fromGraveyard := match origin with
          | .player _ .graveyard => true
          | _ => false
        equippedObjectTriggers s controller id fromGraveyard
      else []
    | .equippedOnChain id player => equippedObjectTriggers s player id
    | .countersEmptied source kind => emptiedCounterTriggers s (.countersEmptied source kind)
    | .tokenCreated creator _ card => mentorArsenalTriggers s creator false (· == .onCreateToken card)
    | .attackWonFirstWager player _ => installedCardTriggers s player (· == .onControlledAttackFirstWagerWin)
    | .wagerWon winner _ => installedCardTriggers s winner (· == .onWagerWin)
    | .beatChest player => installedCardTriggers s player (· == .onBeatChest)
    | .stoleGold player => installedCardTriggers s player (· == .onStealGold)
    | .wagered player attack =>
      let controller := ((s.combat.bind CombatChain.activeLink?).bind fun link =>
        (link.attackSource.or link.attack).bind s.characteristics).map (·.controller) |>.getD player
      (installedCardTriggers s controller (· == .onControlledAttackWagers)).map fun (trigger, once) =>
        ({ trigger with effect := trigger.effect.bindPlayedAttack attack }, once)
    | other => if suppressed then [] else hitTriggers other
    (before.map (fun prior => leavingArenaTriggers prior event ++ destructionEventTriggers prior event ++
      controlledDestructionTriggers prior s events event)).getD [] ++
      standard ++ graveyardEntryTriggers s (source.map Prod.fst) event ++ graveyardAuraDepartureTriggers prior event ++
      wateryGraveTriggers prior s event ++
      banishedCardTriggers s events event ++ deckBanishTriggers s event ++ chosenNameBanishTriggers s event ++
      banishedEntryPowerTriggers prior observed event ++
      (source.map (fun (_, origin) => sourceBanishTriggers prior observed origin event)).getD [] ++
      (if fromActionOrActivation then faceUpDeckMoveTriggers s event else [])))
  let queued := queueCombatStateTriggers (queueCardTriggers queued
    (tokenEntries ++ installedTokenCreationTriggers s events ++ weaponAttackKeywordGainTriggers prior queued))
  { s with
    combat := queued.combat
    layerMeta := observed.layerMeta
    banishedSixPowerThisTurn := observed.banishedSixPowerThisTurn
    itemsDestroyedThisTurn := itemDestructions
    destroyedCardsThisTurn := observed.destroyedCardsThisTurn
    destroyedCardsByPlayerThisTurn := observed.destroyedCardsByPlayerThisTurn
    clashesWonThisTurn := observed.clashesWonThisTurn
    ownEffectGoldThisTurn := goldProgress.1
    tokensLeftArenaThisTurn := observed.tokensLeftArenaThisTurn
    discardedSixPowerThisTurn := history
    destroyedDiseaseNamesThisTurn := names
    auraActivityThisTurn := creations.1
    crankedThisTurn := crankPayments
    crankEventsThisTurn := crankProgress.1
    objectsCreatedThisTurn := creations.2.1
    auraCreationsThisTurn := creations.2.2
    tokensControlledThisTurn := observed.tokensControlledThisTurn
    delayedTriggers := queued.delayedTriggers
    pendingTriggers := queued.pendingTriggers
    triggeredThisTurn := queued.triggeredThisTurn
    completedContractsThisTurn := queued.completedContractsThisTurn
    nextTimestamp := queued.nextTimestamp }

/-- Queue triggers for events returned by discard effects (CR 6.6). -/
abbrev queueDiscardTriggers := queueRuleEventTriggers

/-- The controller credited with an attack action card's hit (CR 7.5.3). -/
def attackActionHitController? (s : GameState) (link : ChainLink) : Option PlayerId := do
  if !link.hit || link.attackSource.isSome then none else
    let attack ← link.attack.bind s.characteristics
    if attack.types.contains .action && attack.subtypes.contains .attack then
      some attack.controller else none

/-- Find installed arena abilities triggered by a successful attack (CR 7.5.3). -/
def installedHitTriggers (s : GameState) (link : ChainLink) : List (PendingTrigger × Bool) :=
  let source := link.attackSource.or link.attack
  match source.bind s.characteristics with
  | some attack =>
    let isAction := link.attackSource.isNone && attack.types.contains .action && attack.subtypes.contains .attack
    let isWeapon := link.attackSource.isSome && attack.types.contains .weapon
    let streak := consecutiveChainHits s
    let count := s.attackActionHitsThisTurn.count attack.controller
    let arena := installedCardTriggers s attack.controller (matchesOrdinal := fun ordinal => ordinal.all (· == count)) fun
      | .onConsecutiveHitLink minLink => isAction && link.flickedDaggerHits.isEmpty && minLink ≤ streak
      | .onWeaponAttackHit => isWeapon
      | .onControlledWeaponHitMatching filter | .onControlledWeaponAttackHitMatching filter =>
        isWeapon && source.any (fun id => matchesPublicCombatCard s filter id false true)
      | .onAttackActionHit => isAction
      | .onAttackActionHitWithSupertype kind => isAction && attack.supertypes.contains kind
      | .onAttackHitWithSubtype subtype => attack.subtypes.contains subtype
      | _ => false
    let mentors := mentorArsenalTriggers s attack.controller false fun
      | .onWeaponAttackHit => isWeapon
      | .onAttackHitWithSubtype subtype => attack.subtypes.contains subtype
      | _ => false
    let heroHits := if link.targetsHero then
      (installedCardTriggers s attack.controller fun
        | .onControlledAttackHitsHero => true
        | .onControlledHitMarkedHero => link.attacker != link.defender && isPlayerMarked s link.defender
        | .onAttackActionHitHeroWithSupertype kind => isAction && attack.supertypes.contains kind
        | _ => false).map fun (trigger, once) => (trigger.bindDefendingHero link.defender, once)
      else []
    let boundArena := arena.map fun (trigger, once) =>
      let effect := (link.attackSource.map (trigger.effect.bindTriggerAttackSource ·)).getD trigger.effect
      ({ trigger with effect }, once)
    boundArena ++ heroHits ++ mentors.map fun (trigger, once) =>
      let effect := (link.attack.map (trigger.effect.bindPlayedAttack ·)).getD trigger.effect
      ({ trigger with effect }, once)
  | none => []

/-- Identify the live weapon that sourced the link's attack (CR 1.4.3, 7.5.3). -/
def hitWeapon? (s : GameState) (link : ChainLink) : Option ObjId := do
  let source ← link.attackSource
  if (s.characteristics source).any (·.types.contains .weapon) then some source else none

/-- Collect abilities on the combat chain that observe an attack action card hitting a hero. -/
def chainAttackActionHitTriggers (s : GameState) (link : ChainLink) : List (PendingTrigger × Bool) :=
  match attackActionHitController? s link with
  | none => []
  | some controller =>
    (s.zone .combatChain).flatMap fun source =>
      if (s.obj? source).any (fun obj => !obj.faceDown) &&
          (s.characteristics source).any (fun chars => chars.controller == controller && !chars.abilitiesLost) then
        let abilities := ((s.objectFace? source).map (·.abilities)).getD []
        (matchingCardTriggers s source controller false abilities
          (damageRecipient := some link.defender) fun trigger condition =>
            trigger == .onAttackActionHit && condition.all (evalCondition s controller source false)).map
          fun (trigger, once) => (trigger.bindDefendingHero link.defender, once)
      else []

/-- Capture the recipient and actual damage of the hit at trigger time (CR 6.6.5, 7.5.3). -/
def bindHitRecipient (link : ChainLink) (trigger : PendingTrigger) : PendingTrigger :=
  match trigger.effect with
  | .prim (.attackHitReward (.damageAnotherAlly none)) =>
    let hit := (link.defender, link.attackRecipient.bind AttackTarget.permanent?, link.damageDealt)
    { trigger with effect := .prim (.attackHitReward (.damageAnotherAlly (some hit))) }
  | .prim (.attackHitReward (.destroyEquipmentWithDefenseCounter .defendingHero all)) =>
    { trigger with effect := .prim (.attackHitReward (.destroyEquipmentWithDefenseCounter (.seated link.defender) all)) }
  | .prim (.attackHitReward .discardUnlessRevealStronger) =>
    let follow := HandRevealFollowUp.discardUnlessPowerAbove link.damageDealt
    { trigger with effect := .prim (.revealHandSubset (.seated link.defender) 1 false follow) }
  | _ => trigger.bindDefendingHero link.defender

/-- Collect hit triggers on the attacking permanent, including weapon hit ordinals (CR 6.6.5d). -/
def permanentAttackSourceHitTriggers (s : GameState) (link : ChainLink) : List (PendingTrigger × Bool) :=
  if link.attack.any (attackAbilitiesLost s) then [] else
  match link.attackSource with
  | some source =>
    let eligible := (s.zone .combatChain).contains source &&
      (s.characteristics source).any (!·.abilitiesLost)
    if !eligible || (s.obj? source).any (·.faceDown) then [] else
      let printed := ((s.objectFace? source).map (·.abilities)).getD []
      let abilities := printed ++ grantedAttackAbilities s source ++ boundPermanentAbilities s source
      let count := if (hitWeapon? s link).isSome then s.weaponHitsThisTurn.count source else 0
      (matchingCardTriggers s source link.attacker false abilities
        (fun trigger cond =>
          (trigger == .onHit || (trigger == .onHitHero && link.targetsHero)) &&
            (cond.map (evalCondition s link.attacker source false)).getD true)
        (fun ordinal => ordinal.all (· == count))).map fun (trigger, once) =>
          (bindHitRecipient link trigger, once)
  | none => []

/-- Triggered abilities granted to an attacking card by currently functional arena abilities. -/
def installedAttackTriggerGrants (s : GameState) (attack : ObjId) (controller : PlayerId) : List Ability :=
  if !(s.characteristics attack).any (fun chars => !chars.abilitiesLost) then [] else
    ((installedArenaZones s).flatMap s.zone).flatMap fun source =>
      if !(s.obj? source).any (fun object => !object.faceDown) ||
          !(s.characteristics source).any (fun chars => chars.controller == controller && !chars.abilitiesLost) then []
      else ((s.objectFace? source).map (·.abilities) |>.getD []).filterMap fun
        | .static_ none (.allMatching .controller filter) (.grantTrigger trigger condition body targets) =>
          if matchesPublicCombatCard s filter attack then some (.triggered trigger false none condition { body, targets })
          else none
        | .static_ (some .attackingMarkedHero) (.allAttacks filter) (.grantTrigger trigger condition body targets) =>
          let link := s.combat.bind fun chain => chain.links.find? (·.attack == some attack)
          if link.any (fun current => current.targetsHero && isPlayerMarked s current.defender &&
              liveAttackMatchesFilter s current filter) then
            some (.triggered trigger false none condition { body, targets })
          else none
        | .static_ none .self_ (.firstMatchingAttackGetsTrigger tags event body) =>
          let earliest := s.cardPlaysThisTurn.reverse.find? fun play =>
            play.player == controller && play.types.contains .action && play.subtypes.contains .attack &&
              tags.any play.supertypes.contains
          if earliest.any (·.object == attack) then some (.triggered event false none none { body })
          else none
        | _ => none

/-- Collect printed and granted hit and Crush triggers (CR 6.6, 7.5.5, 8.4.2). -/
def attackDamageTriggers (s : GameState) (link : ChainLink) : List PendingTrigger :=
  match link.attack with
  | none => []
  | some source =>
    if attackAbilitiesLost s source then [] else
    let printed := activeAttackPrintedAbilities s source
    let abilities := printed ++ linkActiveGrantedAbilities s link ++ grantedAttackAbilities s source ++
      installedAttackTriggerGrants s source link.attacker
    let triggers := collectCardTriggers s source link.attacker false abilities
      (damageRecipient := some link.defender) fun trigger cond =>
        let matchesEvent := match trigger with
          | .onHit => link.hit
          | .onHitAlly => link.hit && link.attackRecipient.any (fun | .ally _ => true | _ => false)
          | .onHitHero | .onHitHeroCheckPower => link.hit && link.targetsHero
          | .onHitHeroAtPower minimum => link.hit && link.targetsHero && minimum ≤ linkAttackPower s link
          | .onHitAboveBasePower heroOnly =>
            link.hit && (!heroOnly || link.targetsHero) && linkPowerExceedsBase s link
          | .onConsecutiveHitLink minimum => link.hit && minimum ≤ consecutiveChainHits s
          | .onCrush => crushTriggered link
          | _ => false
        matchesEvent && (cond.map (evalCondition s link.attacker source false)).getD true
    triggers.map fun trigger =>
      let checkPowerAtResolution := abilities[trigger.abilityIdx]?.any fun
        | .triggered .onHitHeroCheckPower .. => true
        | _ => false
      let trigger := if checkPowerAtResolution then
        { trigger with attackPowerCheck := some (source, linkPowerExceedsBase s link) } else trigger
      match trigger.effect with
      | .prim (.attackHitReward (.createToken player token)) =>
        { trigger with effect := .prim (.createToken player token link.damageDealt) }
      | .prim (.attackHitReward (.gainLife player)) =>
        let recipient := if player == .defendingHero then .seated link.defender else player
        { trigger with effect := .prim (.gainLife recipient (.const link.damageDealt)) }
      | .prim (.attackHitReward .restrictNextTurnAttacks) =>
        let restriction := Effect.grant (.player (.seated link.defender))
          (.prohibitAttacksBasePowerLE link.damageDealt) .untilEndOfNextTurn
        { trigger with effect := restriction }
      | .prim (.attackHitReward .destroyHitAlly) =>
        let effect := match link.attackRecipient with
          | some (.ally id) => .prim (.destroy (.declared id))
          | _ => .nop
        { trigger with effect }
      | .prim (.attackHitReward (.damageAllAllies ..)) =>
        { trigger with effect := .prim (.attackHitReward (.damageAllAllies (some (link.defender, link.damageDealt)))) }
      | .prim (.attackHitReward .banishTopDeck) =>
        { trigger with effect := .prim (.banishTopDeck (.seated link.defender) link.damageDealt false) }
      | .prim (.banishAttackAndDefendingCards none) =>
        { trigger with effect := .prim (.banishAttackAndDefendingCards (some link.linkId)) }
      | .prim (.destroyHitLinkDefenders none) =>
        { trigger with effect := .prim (.destroyHitLinkDefenders (some link.linkId)) }
      | .prim (.banishTopAndLinkDefender none none none) =>
        { trigger with effect := .prim (.banishTopAndLinkDefender (some link.defender) (some link.linkId)) }
      | .prim (.sharpen .currentAttack) =>
        { trigger with effect := (link.attackSource.map fun weapon =>
            .prim (.sharpen (.declared weapon))).getD .nop }
      | .prim (.removeWeaponCounter .triggerAttackSource kind token optional reward) =>
        let effect := (link.attackSource.map fun weapon =>
          Effect.prim (.removeWeaponCounter (.declared weapon) kind token optional reward)).getD .nop
        bindHitRecipient link { trigger with effect }
      | _ => bindHitRecipient link trigger

/-- Collect all delayed observers of this hit and retain observers that can fire again (CR 6.6.3). -/
def delayedAttackHitTriggers (s : GameState) (link : ChainLink) :
    List DelayedTrigger × List DelayedTrigger :=
  let source := link.attackSource.or link.attack
  let matchesAttack (filter : CardFilter) :=
    (!filter.isWeaponAttack || link.attackSource.isSome) && (source.bind s.objectFace?).any fun card =>
      let face := match source.bind s.characteristics with
        | none => card
        | some chars => { card with
            name := chars.name, splitNames := chars.names, supertypes := chars.supertypes, types := chars.types,
            subtypes := chars.subtypes, keywords := chars.keywords, power := chars.power }
      cardFaceMatches filter face
  s.delayedTriggers.foldr (fun trigger (fired, pending) =>
    let consumption := if !link.hit || !s.result.isNone then none else
      match trigger.watch with
      | .nextAttackActionHitThisTurn turn =>
        if turn == s.turn && attackActionHitController? s link == some trigger.controller then some true else none
      | .attackActionHitsThisChain => (attackActionHitController? s link).map (fun _ => false)
      | .suppressNextAttackActionHitThisTurn turn =>
        if turn == s.turn && (attackActionHitController? s link).isSome then some true else none
      | .attackHitThisTurn turn watch =>
        let weaponMatches := match watch.weapon with
          | .any => true
          | .playTarget | .targetSlot _ => false
          | .exact weapon => link.attackSource == some weapon
        if turn == s.turn && weaponMatches && (!watch.hitsHero || link.targetsHero) &&
            watch.defenderTalent.all (fun talent => link.targetsHero && s.heroHasTalent link.defender talent) &&
            (!watch.markedHeroOnly || (link.targetsHero && isPlayerMarked s link.defender)) &&
            (!watch.controllerOnly || trigger.controller == link.attacker) && matchesAttack watch.filter
        then some watch.once else none
      | _ => none
    match consumption with
    | none => (fired, trigger :: pending)
    | some once => (trigger :: fired, if once then pending else trigger :: pending)) ([], [])

/-- A functional arena ability can suppress hit effects according to their source's type (CR 7.5.3). -/
def attackActionHitEffectsSuppressed (s : GameState) : Bool :=
  ((activationArenaZones s).flatMap s.zone).any fun source =>
    (s.obj? source).any (fun obj => !obj.faceDown) &&
    (s.characteristics source).any (fun chars => !chars.abilitiesLost) &&
    (s.objectFace? source).any fun face =>
      face.abilities.contains (.static_ none .self_ .suppressAttackActionHitTriggers)

/-- Read a hit ability's source as it exists now, or use its saved identity after departure. -/
def hitEffectFromAttackAction (s : GameState) (trigger : PendingTrigger) : Bool :=
  match s.characteristics trigger.source with
  | some chars => chars.types.contains .action && chars.subtypes.contains .attack
  | none => trigger.sourceLki.types.contains .action && trigger.sourceLki.subtypes.contains .attack

/-- An effect may suppress hit and damage triggers when this link deals combat damage to its hero target. -/
def combatHitTriggersSuppressedOnHero (s : GameState) (link : ChainLink) : Bool :=
  link.targetsHero && s.activeEffects.any fun effect =>
    effect.target == .player link.defender && effect.op == .suppressAttackHitsOnHero &&
      !effect.waitsForNextTurn

/-- Record first-damage triggers, preserving their usage when a hero suppresses the combat hit. -/
def queueFirstCombatDamageTriggers (before after : GameState)
    (triggers : List (PendingTrigger × Bool)) : GameState :=
  if (before.combat.bind CombatChain.activeLink?).any (combatHitTriggersSuppressedOnHero before) then
    consumeSuppressedTriggerUses after true triggers
  else queueCardTriggers after triggers

/-- Record a resolved damage event on the current combat link and queue its hit triggers (CR 7.5). -/
def finishCombatDamage (s : GameState) (attack : ObjId) (amount : Nat)
    (rest : List Frame) (processDeaths : Bool := true) : GameState :=
  match s.combat with
  | none => { s with pending := rest }
  | some cc =>
    let tp := s.active.getD ⟨0⟩
    let next := if processDeaths then [.priority tp 0, .combatStep .resolution attack] ++ rest
      else rest
    match cc.activeLink? with
    | none => { s with combat := some { cc with step := .damage }, pending := next }
    | some link =>
      let hit := didCombatHit amount
      let hitWeaponSubtypes := if !hit || link.attackSource.isNone then [] else
        match link.attackSource.bind s.characteristics with
        | some chars => if chars.types.contains .weapon then chars.subtypes else []
        | none => if link.attackLki.types.contains .weapon then link.attackLki.subtypes else []
      let damagedLink := { link with hit, damageDealt := amount, hitWeaponSubtypes, pendingWagers := [] }
      let cc' := { cc with step := .damage }.updateActiveLink fun _ => damagedLink
      let weaponHit := if hit then hitWeapon? s damagedLink else none
      let cardHit := attackActionHitController? s damagedLink
      let eventAttack := link.isPalaceEventAttack
      let selected := if eventAttack then ([], []) else delayedAttackHitTriggers s damagedLink
      let reflected := consumeWeaponDamageReflections s selected.2
        (link.attackSource.map (link.attacker, ·))
        (if hit && link.targetsHero then [.damageDealt link.defender .physical amount] else [])
      let isSuppression (trigger : DelayedTrigger) := match trigger.watch with
        | .suppressNextAttackActionHitThisTurn _ => true
        | _ => false
      let suppressedByTrap := selected.1.any isSuppression
      let withDamage := { s with
        combat := some cc'
        combatDamageDealersThisTurn := if hit && !eventAttack then
          insertUnique link.attacker s.combatDamageDealersThisTurn else s.combatDamageDealersThisTurn
        heroesHitByPlayerThisTurn := if hit && link.targetsHero && !eventAttack then
          insertUnique link.attacker s.heroesHitByPlayerThisTurn else s.heroesHitByPlayerThisTurn
        weaponHitsThisTurn := weaponHit.toList ++ s.weaponHitsThisTurn
        weaponHitSubtypesThisTurn := hitWeaponSubtypes ++ s.weaponHitSubtypesThisTurn
        weaponAttackHitsThisTurn := if weaponHit.isSome then
          link.attacker :: s.weaponAttackHitsThisTurn else s.weaponAttackHitsThisTurn
        attackActionHitsThisTurn := cardHit.toList ++ s.attackActionHitsThisTurn
        delayedTriggers := reflected.1 }
      let delayedTriggers := (selected.1.filter (!isSuppression ·)).map fun trigger =>
        let (damageOrigin, attackPowerCheck) := match trigger.watch with
          | .attackHitThisTurn _ watch =>
            let origin := if watch.damageFromAttack then damagedLink.attack.map (damagedLink.attacker, ·) else none
            let power := if watch.requirePowerAboveBase then
              damagedLink.attack.map (·, linkPowerExceedsBase withDamage damagedLink) else none
            (origin, power)
          | _ => (none, none)
        let effect := match trigger.effect with
          | .prim (.addCounter .triggerAttackSource kind amount) =>
            ((damagedLink.attackSource.or damagedLink.attack).map
              (fun id => Effect.prim (.addCounter (.declared id) kind amount))).getD .nop
          | .prim (.removeWeaponCounter .triggerAttackSource ..) =>
            let effect := (damagedLink.attackSource.map (trigger.effect.bindTriggerAttackSource ·)).getD .nop
            effect.bindDefendingHero damagedLink.defender
          | other => other.bindHeroHitDamage damagedLink.defender amount
        ({ id := trigger.id, source := trigger.source,
           sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller),
           controller := trigger.controller,
           damageOrigin, attackPowerCheck,
           effect : PendingTrigger }, false)
      let hitTriggers := if hit && withDamage.result.isNone then
        (attackDamageTriggers withDamage damagedLink).map (fun trigger => (trigger, false)) ++
          (if eventAttack then [] else installedHitTriggers withDamage damagedLink) ++
          permanentAttackSourceHitTriggers withDamage damagedLink ++
          chainAttackActionHitTriggers withDamage damagedLink ++
          delayedTriggers ++
          (if link.attack.any (attackAbilitiesLost s) then [] else
            (link.attackSource.or link.attack).toList.flatMap
              (sourceDamageTriggers s (if damagedLink.targetsHero then some link.defender else none) amount)) ++
          (if damagedLink.targetsHero then
            let source := damagedLink.attackSource.or damagedLink.attack
            let owner := ((source.bind s.obj?).map (·.owner)).getD damagedLink.attackLki.owner
            let subtypes := ((source.bind s.characteristics).map (·.subtypes)).getD damagedLink.attackLki.subtypes
            (if eventAttack then [] else
              heroHitOnSourceLinkTriggers withDamage damagedLink damagedLink.attacker damagedLink.defender) ++
              heroDamagedByAttackTriggers s damagedLink.defender ++
              (if eventAttack then [] else
                ownedSubtypeHitTriggers withDamage owner damagedLink.defender subtypes)
            else [])
        else []
      let damageTriggers := if hit && withDamage.result.isNone then
        let controller := ((link.attackSource.or link.attack).bind s.characteristics).map (·.controller)
          |>.getD link.attacker
        let recipient := if damagedLink.targetsHero then some damagedLink.defender else none
        damageParticipantTriggers withDamage (if eventAttack then none else some controller) recipient ++
          (if damagedLink.targetsHero then
            installedCardTriggers withDamage damagedLink.defender (· == .onControllerDamaged) ++
            ownTurnLifeLossTriggers withDamage damagedLink.defender amount ++
            (if eventAttack then [] else
              controlledDamageTriggers withDamage controller damagedLink.defender amount (link.attackSource.or link.attack))
          else [])
        else []
      let cleared : GameState := { withDamage with markedPlayers := withDamage.markedPlayers.filter fun p =>
        !(hit && link.targetsHero && link.attacker != link.defender && p == link.defender) }
      let wagerTriggers := if s.result.isNone then link.pendingWagers.map fun wager =>
        let attackWon := hit && link.attack == some wager.attack
        let attackController := ((link.attackSource.or link.attack).bind s.characteristics).map
          (·.controller) |>.getD link.attacker
        let (winner, other) := if attackWon then (wager.controller, wager.opposing)
          else (wager.opposing, wager.controller)
        ({ id := 0, source := wager.source, sourceLki := wager.sourceLki,
           controller := wager.controller,
           effect := .prim (.awardWager wager.attack winner other wager.prize
             (if attackWon then some attackController else none)) : PendingTrigger }, false)
        else []
      let suppressedOnHero := hit && combatHitTriggersSuppressedOnHero withDamage damagedLink
      let suppressed := damagedLink.hitTriggersSuppressed || suppressedByTrap || suppressedOnHero
      let auraSuppression := hit && attackActionHitEffectsSuppressed withDamage
      let suppressSource := fun (candidate : PendingTrigger × Bool) =>
        let owner := candidate.1.controller
        (auraSuppression && hitEffectFromAttackAction withDamage candidate.1) ||
          (hit && owner == damagedLink.attacker && s.activeEffects.any fun effect =>
            effect.op == .suppressOpponentsAttackHitTriggers && !effect.waitsForNextTurn &&
              owner != effect.controller)
      let (stopped, active) := hitTriggers.partition (fun candidate => suppressed || suppressSource candidate)
      let active := active.flatMap fun candidate =>
        let trigger := candidate.1
        let copies := match trigger.effect with
          | .prim (.revealHandSubset _ 1 false (.discardMatchingAfterCannon _ _)) =>
            2 ^ s.activeEffects.countP (fun effect =>
              effect.target == .player trigger.controller && effect.op == .doubleGoFishTriggers &&
                !effect.waitsForNextTurn)
          | _ => 1
        List.replicate copies candidate
      let (stoppedDamage, activeDamage) := damageTriggers.partition fun candidate =>
        suppressedByTrap || suppressedOnHero || suppressSource candidate
      let observed := consumeSuppressedTriggerUses cleared true (stopped ++ stoppedDamage)
      let completed := if hit && !eventAttack && s.result.isNone && !suppressed then
        contractHitTriggers withDamage damagedLink else []
      let treasure := if !eventAttack && damagedLink.targetsHero && s.result.isNone && !suppressedOnHero then
          let controller := ((link.attackSource.or link.attack).bind s.characteristics).map (·.controller)
            |>.getD link.attacker
          treasureIslandDamageTrigger s controller damagedLink.defender amount
        else []
      let damageSource := (link.attackSource.or link.attack).map fun id =>
        (((s.characteristics id).map (·.controller)).getD link.attacker, id)
      let physical := if damagedLink.targetsHero then
        nextDamageEventTriggers observed [.damageDealt damagedLink.defender .physical amount] damageSource
        else (observed.delayedTriggers, [])
      let observed := { observed with delayedTriggers := physical.1 }
      let queued := queueCardTriggers (queueContractCompletions observed (completed.filter (!suppressSource ·)))
        (active ++ activeDamage ++ wagerTriggers ++ treasure.filter (!suppressSource ·) ++ reflected.2 ++ physical.2)
      let settled := if processDeaths then processGameStateWithDeaths queued else queued
      let offers := if suppressedOnHero then [] else cloakedHitOffers settled damagedLink
      let triggers := if processDeaths && (!settled.pendingTriggers.isEmpty || !offers.isEmpty)
        then [.flushTriggers] else []
      { settled with pending := offers ++ triggers ++ next }

/-- Selecting a recipient preserves the attack and focuses recipient-specific effects. -/
def focusCombatDamage (s : GameState) (target : AttackTarget) (amount : Nat)
    (awardWager : Bool) : GameState :=
  { s with combat := s.combat.map fun combat => combat.updateActiveLink fun link =>
    let controller := (target.defendingHero s).getD link.defender
    let forTarget := link.focusAttackRecipient target controller
    { forTarget with
      defending := link.defendersAgainst target
      damageDealt := amount
      pendingWagers := link.pendingWagers.filter fun wager =>
        if wager.recipientSpecific then target == .hero wager.opposing else awardWager } }

/-- Record a target's damage and hit triggers without processing deaths yet. -/
def recordCombatDamagePacket (combat : Option CombatChain) (attack : ObjId)
    (wager : Option (AttackTarget × Nat)) (s : GameState) (packet : AttackTarget × Nat) : GameState :=
  let focused := focusCombatDamage { s with combat } packet.1 packet.2 (wager == some packet)
  let recorded := finishCombatDamage focused attack packet.2 [] (processDeaths := false)
  { recorded with pending := s.pending ++ recorded.pending }

/-- Record each hit with its own recipient and restore the common link before processing deaths. -/
def finishCombatDamageSequence (s : GameState) (attack : ObjId)
    (dealt : List (AttackTarget × Nat)) (rest : List Frame) : GameState :=
  let firstHit := dealt.find? (fun entry => entry.2 > 0)
  let wager := firstHit.orElse fun _ => dealt.head?
  let observed := dealt.foldl (recordCombatDamagePacket s.combat attack wager) { s with pending := [] }
  { observed with
    combat := s.combat.map fun combat => { (combat.updateActiveLink fun link =>
      { link with
        hit := firstHit.isSome
        damageDealt := (dealt.map Prod.snd).sum
        targetDamage := dealt
        pendingWagers := [] }) with step := .damage }
    pending := .gameStateProcess :: observed.pending ++
      (if observed.pendingTriggers.isEmpty && observed.pending.isEmpty then [] else [.flushTriggers]) ++
      [.priority (palaceCombatPriorityPlayer s) 0, .combatStep .resolution attack] ++ rest }

/-- Finish one attacking card's ordered packets without a GSP between the attack targets. -/
def continueCombatDamageSequence (s : GameState) (controller : PlayerId) (attack : ObjId)
    (preventable : Bool) (dealt : List (AttackTarget × Nat)) (rest : List Frame) :
    List (AttackTarget × Nat) → GameState × List Event
  | [] => (finishCombatDamageSequence s attack dealt rest, [])
  | (target, amount) :: remaining =>
    let remains := match target with
      | .hero hero => s.turnOrder.contains hero
      | .ally id => (livingPermanent? s id).isSome
      | .spectra id => (livingPermanent? s id).isSome || attackableWithSpectra s id
    if amount == 0 || !remains then
      continueCombatDamageSequence s controller attack preventable (dealt ++ [(target, 0)]) rest remaining
    else
      match target with
      | .hero hero =>
        let batch : DamageBatch := {
          controller, source := attack, kind := .physical, remaining := [(hero, amount)]
          combatSequence := some { remaining, dealt, preventable } }
        match damagePreventionFrame? s hero .physical amount none (some (controller, attack)) (some batch)
            (preventable := preventable) with
        | some prevention => ({ s with pending := prevention :: rest }, [])
        | none =>
          continueCombatDamageSequence s controller attack preventable (dealt ++ [(target, 0)]) rest remaining
      | .ally id | .spectra id =>
        let batch : DamageBatch := {
          controller, source := attack, kind := .physical, remaining := []
          combatSequence := some { remaining, dealt, preventable } }
        match livingDamagePreventionFrame? s controller attack id .physical amount preventable (batch := some batch) with
        | some prevention => ({ s with pending := prevention :: rest }, [])
        | none =>
          let primitive := Prim.dealDamageToLiving .physical (.declared id) (.const (Int.ofNat amount)) preventable
          let (damaged, events, _) := execPrim s controller attack [] primitive
          let queued := queueRuleEventTriggers damaged events (before := some s)
          let actual := (events.findSome? fun
            | .damageDealtToLivingCard _ .physical value => some value
            | _ => none).getD 0
          let later := continueCombatDamageSequence queued controller attack preventable
            (dealt ++ [(target, actual)]) rest remaining
          (later.1, events ++ later.2)

/-- Group surviving attack targets by their controllers in clockwise order. -/
def combatDamageTargetGroups (s : GameState) (link : ChainLink) : List (List AttackTarget) :=
  let order := if link.isPalaceEventAttack then rotateTurnOrderFrom s.turnOrder link.attacker
    else (s.turnOrder.dropWhile (· != link.attacker)).drop 1 ++ s.turnOrder.takeWhile (· != link.attacker)
  let targets := link.attackRecipients.filter fun target =>
    if link.isPalaceEventAttack then validPalaceAttackRecipient s target
    else validAttackRecipient s link.attacker target (link.attackSource.or link.attack) link.attack
  order.map fun player => targets.filter fun target => target.defendingHero s == some player

/-- Compute identical attack power for all recipients and apply individual defense values. -/
def startCombatDamageSequence (s : GameState) (link : ChainLink) (attack : ObjId)
    (rest : List Frame) : GameState × List Event :=
  let groups := combatDamageTargetGroups s link
  let chosen := (s.combat.map (·.damageTargetOrder)).getD []
  let unchosen (group : List AttackTarget) := group.filter (!chosen.contains ·)
  let prompt := groups.findSome? fun group =>
    let remaining := unchosen group
    if remaining.length > 1 then some remaining else none
  match prompt with
  | some candidates =>
    let next : List Frame := .chooseCombatDamageOrder link.attacker candidates :: .combatStep .damage attack :: rest
    ({ s with pending := next }, [])
  | none =>
    let ordered := groups.flatMap fun group => chosen.filter group.contains ++ unchosen group
    let power := linkAttackPower s link
    let packets := ordered.map fun target =>
      let defender := (target.defendingHero s).getD link.defender
      let focused := link.focusAttackRecipient target defender
      let group := { focused with defending := link.defendersAgainst target }
      let defense := linkTotalDefense s group
      (target, calcCombatDamage power defense * link.damageMultiplier)
    let pending := if packets.isEmpty then [(link.primaryAttackRecipient, 0)] else packets
    continueCombatDamageSequence s link.attacker attack (linkDamagePreventable s link) [] rest pending

/-- The damage kind carried by a damage-prevention continuation. -/
def preventionDamageKind (damage : ReplacementState) : DamageKind :=
  match damage.event with
  | .damage _ kind _ _ => kind
  | _ => .arcane

/-- Read the actual recipient of a damage event after replacement effects. -/
def combatPacketDamagedHero (result : ReplacementState) (original : PlayerId) : PlayerId :=
  match result.event with
  | .damage hero _ _ _ => hero
  | _ => original

/-- Record damage redirected away from an attack target, or the authentic hit of that target. -/
def observeCombatDamagePacket (before prepared damaged : GameState) (batch : DamageBatch)
    (original recipient : PlayerId) (events : List Event) : GameState :=
  let eventAttack := isPalaceAttackEvent before batch.source
  if original != recipient then
    queueRuleEventTriggers damaged events (before := some prepared)
      (source := if eventAttack then none else some (batch.controller, batch.source))
  else
    let departed := queueArenaDepartures prepared damaged events
    let focused := focusCombatDamage before (.hero original) 0 false
    if eventAttack then departed else
      queueFirstCombatDamageTriggers focused departed
        (firstDamageDealtTriggers prepared damaged batch.controller events)

/-- Continue ordering damage replacements, or commit the simultaneous life changes. -/
def advanceOrCommitDamageBatch (s : GameState) (batch : DamageBatch)
    (rest : List Frame) : GameState × List Event :=
  let next := nextDamageBatchFrame s batch
  if next.isEmpty then
    let (losses, events) := applyDamageBatch s batch
    let damaged := checkHeroDefeat losses
    let queued := queueRuleEventTriggers damaged events (before := some s)
      (source := some (batch.controller, batch.source))
    ({ queued with pending := if damaged.result.isSome then [] else rest }, events)
  else
    ({ s with pending := next ++ rest }, [])

/-- Apply the effects used for prevention before proceeding to the next recipient. -/
def settleObservedDamagePrevention (s : GameState) (result : ReplacementState) : GameState × List Event :=
  let (prepared, preventionEvents) := settleDamagePrevention s result
  (queueRuleEventTriggers prepared preventionEvents (before := some s), preventionEvents)

/-- Complete one target's prevention, committing all life changes after the last choice. -/
def finishDamageBatch (s : GameState) (p : PlayerId) (result : ReplacementState)
    (batch : DamageBatch) (rest : List Frame) : GameState × List Event :=
  let (prepared, preventionEvents) := settleObservedDamagePrevention s result
  let actual := remainingDamage result.event
  if let some sequence := batch.combatSequence then
    let original := (batch.remaining.head?.map Prod.fst).getD p
    let recipient := combatPacketDamagedHero result p
    let losses := applyDamageBatchLosses prepared { batch with settled := [(recipient, actual)] }
    let events := if actual == 0 then [] else [Event.damageDealt recipient .physical actual]
    let observed := observeCombatDamagePacket s prepared losses batch original recipient events
    let hit := if original == recipient && result.damageSource == some (batch.controller, batch.source)
      then actual else 0
    let continued := continueCombatDamageSequence observed batch.controller batch.source sequence.preventable
      (sequence.dealt ++ [(.hero original, hit)]) rest sequence.remaining
    (continued.1, preventionEvents ++ events ++ continued.2)
  else
    let recipient := combatPacketDamagedHero result p
    let batch := { batch with settled := (recipient, actual) :: batch.settled }
    let (after, later) := advanceOrCommitDamageBatch prepared batch rest
    (after, preventionEvents ++ later)

/-- A replacement may deal physical damage without hitting the original attack target (CR 7.5.5b). -/
def redirectedCombatDamage (s prior : GameState) (events : List Event)
    (damage : ReplacementState) : GameState :=
  let queued := queueRuleEventTriggers s events (before := some prior) (source := damage.damageSource)
  let dealers := if remainingDamage damage.event == 0 then s.combatDamageDealersThisTurn else
    damage.damageSource.toList.foldr (fun (dealer, _) players => insertUnique dealer players)
      s.combatDamageDealersThisTurn
  { queued with combatDamageDealersThisTurn := dealers }

/-- Settle the selected living-card replacement if the exact recipient is still present. -/
def settleChosenLivingDamage (s : GameState) (target : ObjId) (result : ReplacementState) :
    GameState × List Event × Nat :=
  match livingPermanent? s target, result.damageSource with
  | some (controller, life), some (sourceController, src) =>
    let (after, events) := commitLivingDamage s sourceController src target (preventionDamageKind result)
      controller life result
    (after, events, remainingDamage result.event)
  | _, _ => (s, [], 0)

/-- Complete a living-card replacement under that card's controller, without applying hero shields. -/
def finishLivingDamagePrevention (s : GameState) (p : PlayerId) (target : ObjId)
    (result : ReplacementState) (rest : List Frame) (attack : Option ObjId) : GameState × List Event :=
  match result.batch with
  | some { combatSequence := some sequence, .. } =>
    let (settled, events, amount) := settleChosenLivingDamage s target result
    let queued := queueRuleEventTriggers settled events (before := some s)
    let original := (s.combat.bind CombatChain.activeLink?).bind fun link =>
      link.attackRecipients.find? (fun candidate => candidate.permanent? == some target)
    let continued := continueCombatDamageSequence queued
      (result.damageSource.map Prod.fst |>.getD p) (result.damageSource.map Prod.snd |>.getD target)
      sequence.preventable (sequence.dealt ++ [(original.getD (.ally target), amount)]) rest sequence.remaining
    (continued.1, events ++ continued.2)
  | some batch =>
    let (prepared, preventionEvents) := settleObservedDamagePrevention s result
    let damage : PreparedLivingDamage := { target, controller := p, amount := remainingDamage result.event }
    let (after, later) := advanceOrCommitDamageBatch prepared
      { batch with livingSettled := batch.livingSettled ++ [damage] } rest
    (after, preventionEvents ++ later)
  | none =>
    let (settled, events, amount) := settleChosenLivingDamage s target result
    let attributed := if attack.isNone then result.damageSource else none
    let queued := queueRuleEventTriggers settled events (before := some s) (source := attributed)
    let finished := attack.elim { queued with pending := rest } fun id =>
      finishCombatDamage queued id amount rest
    (finished, events)

/-- Expire one-event shields if the remaining hero damage is lethal after prevention choices. -/
def expireLethalDamageShields (damage : ReplacementState)
    (effects : List ReplacementEffect) : ReplacementState :=
  if damage.livingTarget.isSome then damage else
  match damage.event with
  | .damage target _ amount _ =>
    let expired := effects.filterMap fun effect => match effect.action with
      | .lethalDamageHeldCardShield _ life _ =>
        if effect.controller == target && decide (0 < life ∧ life ≤ Int.ofNat amount) then
          some effect.id else none
      | _ => none
    { damage with usedIds := expired ++ damage.usedIds }
  | _ => damage

/-- Finish a damage event's outcome stage, including its combat link when applicable (CR 6.4.10, 7.5). -/
def finishArcaneDamage (s : GameState) (p : PlayerId) (effects : List ReplacementEffect)
    (damage : ReplacementState) (rest : List Frame) (attack : Option ObjId := none) : GameState × List Event :=
  let result := applyReplacementStage .outcome [] effects damage
  if let some target := result.livingTarget then
    finishLivingDamagePrevention s p target result rest attack
  else
  match result.batch with
  | some batch => finishDamageBatch s p result batch rest
  | none =>
    let (settled, events) := settleDamage s p (preventionDamageKind damage) result
    let finished := match attack with
      | some id =>
        if (s.combat.bind CombatChain.activeLink?).any (·.defender != p) then
          finishCombatDamage (redirectedCombatDamage settled s events result) id 0 rest
        else
          let afterDepartures := queueArenaDepartures s settled events
          let firstDamage := result.damageSource.toList.flatMap fun (player, _) =>
            firstDamageDealtTriggers s settled player events
          let observed := queueFirstCombatDamageTriggers s afterDepartures firstDamage
          let palace := queuePalaceCombatEvents s observed events result.damageSource
          finishCombatDamage palace id (remainingDamage result.event) rest
      | none =>
        let queued := queueRuleEventTriggers settled events (before := some s) (source := result.damageSource)
        { settled with
          turnOrder := queued.turnOrder
          pendingTriggers := queued.pendingTriggers
          delayedTriggers := queued.delayedTriggers
          nextTimestamp := queued.nextTimestamp
          triggeredThisTurn := queued.triggeredThisTurn
          itemsDestroyedThisTurn := queued.itemsDestroyedThisTurn
          destroyedCardsThisTurn := queued.destroyedCardsThisTurn
          tokensLeftArenaThisTurn := queued.tokensLeftArenaThisTurn
          destroyedDiseaseNamesThisTurn := queued.destroyedDiseaseNamesThisTurn
          auraActivityThisTurn := queued.auraActivityThisTurn
          auraCreationsThisTurn := queued.auraCreationsThisTurn
          objectsCreatedThisTurn := queued.objectsCreatedThisTurn
          tokensControlledThisTurn := queued.tokensControlledThisTurn
          pending := if settled.result.isSome then [] else flickDrawRewardFrames settled result.daggerFlick events ++ rest }
    (finished, events)

/-- Choose the exact permanents a prevention effect destroys, then account for successful destruction. -/
def continueDamagePrevention (s : GameState) (p : PlayerId) (effects : List ReplacementEffect)
    (damage : ReplacementState) (effect : ReplacementEffect) (attack : Option ObjId)
    (selected : List ObjId := []) : List Frame :=
  let resume (result : ReplacementState) := Frame.arcaneDamage p effects result .offer attack
  match effect.action, damage.event with
  | .redirectDamageToHero hero _, .damage _ kind _ _ =>
    let maximumId := effects.foldl (fun next current => max next (current.id + 1)) s.nextTimestamp
    let fresh := if damage.preventionRecipients.contains hero then [] else
      (damagePreventionEffects s hero kind damage.damageSource attack maximumId).filter fun candidate =>
        !effects.any (·.id == candidate.id)
    let ready := { damage with
      damagePreventable := damage.inherentlyPreventable && !deniesArcanePrevention s hero kind damage.damageSource
      preventionRecipients := insertUnique hero damage.preventionRecipients
      availResources := (s.poolOf hero).totalEnergy }
    [.arcaneDamage hero (effects ++ fresh) (applyOneReplacement ready effect) .offer attack]
  | .lethalDamageHeldCardShield name life candidates, .damage .. =>
    let available := damage.availablePreventionPermanents candidates
    match selected.head?, available with
    | none, _ :: _ :: _ =>
      [.chooseReplacement p .prevention (available.map (·.n)) false,
        .arcaneDamage p effects damage (.selectPermanent effect []) attack]
    | chosen, _ =>
      let paid := (chosen.toList ++ available).find? available.contains
      [resume (applyOneReplacement damage { effect with
        action := .lethalDamageHeldCardShield name life paid.toList })]
  | .discardInstantPrevent amount candidates, .damage .. =>
    let available := damage.availablePreventionPermanents candidates
    [resume (applyOneReplacement damage { effect with
      action := .discardInstantPrevent amount (available.take 1) })]
  | .permanentPrevent candidates, .damage target kind amount tag =>
    let available := (damage.availablePreventionPermanents candidates).filter (!selected.contains ·)
    let needed := amount - selected.length
    if 0 < needed && needed < available.length then
      [.chooseReplacement p .prevention (available.map (·.n)) false,
        .arcaneDamage p effects damage (.selectPermanent effect selected) attack]
    else
      let chosen := selected ++ available.take needed
      let result := applyOneReplacement damage { effect with action := .permanentPrevent chosen }
      let events := (settleDamagePrevention s result).2
      let prevented := if damage.damagePreventable then
        chosen.countP (fun id => events.contains (.destroyed id)) else 0
      let actual := (if kind == .arcane && prevented > 0 then [(effect.source, prevented)] else [])
      let updated := { result with
        event := .damage target kind (amount - prevented) tag
        arcanePreventions := damage.arcanePreventions ++ actual }
      [resume updated]
  | .spellvoidByEquipmentNamePrevent words, _ =>
    let board := (settleDamagePrevention s damage).1
    let amount := board.controlledEquipmentWithName effect.controller words
    [resume (applyOneReplacement damage { effect with action := .spellvoidPrevent amount })]
  | _, _ => [resume (applyOneReplacement damage effect)]

/-- Equipment on the affected hero's link with modified defense less than the proposed damage. -/
def shatterEquipmentChoices (s : GameState) (p : PlayerId) (attack : Option ObjId)
    (damage : ReplacementState) : List ObjId :=
  let amount := remainingDamage damage.event
  let link := s.combat.bind CombatChain.activeLink?
  let target := AttackTarget.hero p
  (link.filter fun link => 0 < amount && damage.livingTarget.isNone &&
    attack.all (fun source => link.attack == some source) && link.attackRecipients.contains target).toList.flatMap fun link =>
      let group := { (link.focusAttackRecipient target p) with defending := link.defendersAgainst target }
      group.defending.filter fun id =>
        (s.zone .combatChain).contains id &&
          (s.characteristics id).any (fun card => card.types.contains .equipment && card.defense.isSome) &&
          decide (cardDefenseOnLink s group id < Int.ofNat amount)

/-- Use the initially chosen seat for each pass over standard replacements. -/
def standardDamageSeating (s : GameState) (first : PlayerId) (effects : List ReplacementEffect) : List PlayerId :=
  let controllers := (effects.filter (·.stage == .standard)).map (·.controller)
  (first :: rotateTurnOrderFrom s.turnOrder first ++ controllers).eraseDups

/-- Run the standard stage without changing the board until the event is ready for prevention. -/
def standardDamageFrames (s : GameState) (receiver : PlayerId) (effects : List ReplacementEffect)
    (damage : ReplacementState) (attack : Option ObjId) (stage : ArcaneDamageStep) : List Frame :=
  let equipment := shatterEquipmentChoices s receiver attack damage
  let eligible (effect : ReplacementEffect) :=
    match effect.action with
    | .shatterEquipment _ => equipment.head?.any fun id =>
      ({ effect with action := .shatterEquipment (some id) }).eligible .standard damage
    | _ => effect.eligible .standard damage
  match stage with
  | .startStandard =>
    let controllers := ((effects.filter eligible).map (·.controller)).eraseDups
    let begin (first : PlayerId) :=
      Frame.arcaneDamage receiver effects damage (.standardGroup first (standardDamageSeating s first effects)) attack
    match controllers with
    | [] => [begin (s.active.getD receiver)]
    | [only] => [begin only]
    | _ => [Frame.chooseReplacement (s.active.getD receiver) .standard (controllers.map (·.n)) false,
        .arcaneDamage receiver effects damage .readStandardStarter attack]
  | .readStandardStarter =>
    let first := (s.chosenReplacements.getLast?.join.map PlayerId.mk).getD (s.active.getD receiver)
    [.arcaneDamage receiver effects damage (.standardGroup first (standardDamageSeating s first effects)) attack]
  | .standardGroup first remaining choosing declined =>
    let ready := effects.filter fun effect => !declined.contains effect.id && eligible effect
    let resume (damage : ReplacementState) (players : List PlayerId) (declined : List Nat) :=
      Frame.arcaneDamage receiver effects damage (.standardGroup first players false declined) attack
    let selectEquipment (effect : ReplacementEffect) (canDecline : Bool) :=
      [Frame.chooseReplacement effect.controller .standard (equipment.map (·.n)) canDecline,
        .arcaneDamage receiver effects damage (.chooseShatter effect first remaining declined equipment) attack]
    if ready.isEmpty then
      let prevention := match damage.livingTarget, damage.damageSource with
        | some target, some (_, source) => livingPreventionEffects s source target receiver damage effects
        | _, _ => []
      [.arcaneDamage receiver (effects ++ prevention) damage .offer attack]
    else match remaining with
      | [] => [resume damage (standardDamageSeating s first effects) declined]
      | player :: later =>
        let available := ready.filter (·.controller == player)
        if choosing then
          let selected := s.chosenReplacements.getLast?.join.bind fun id => available.find? (·.id == id)
          match selected with
          | some effect =>
            match effect.action with
            | .shatterEquipment _ => selectEquipment effect false
            | _ => [resume (applyOneReplacement damage effect) remaining declined]
          | none => [resume damage later ((available.map (·.id)) ++ declined)]
        else match available with
          | [] => [resume damage later declined]
          | [only] =>
            match only.action with
            | .shatterEquipment _ => selectEquipment only true
            | _ =>
              if only.isMandatory then [resume (applyOneReplacement damage only) remaining declined]
              else [Frame.chooseReplacement player .standard [only.id] true,
                .arcaneDamage receiver effects damage (.standardGroup first remaining true declined) attack]
          | _ =>
            [Frame.chooseReplacement player .standard (available.map (·.id)) (!available.any (·.isMandatory)),
              .arcaneDamage receiver effects damage (.standardGroup first remaining true declined) attack]
  | .chooseShatter effect first remaining declined candidates =>
    let selected := (s.chosenReplacements.getLast?.join.map ObjId.mk).filter candidates.contains
    let (damage, declined) := match selected with
      | some id => (applyOneReplacement damage { effect with action := .shatterEquipment (some id) }, declined)
      | none => (damage, effect.id :: declined)
    [.arcaneDamage receiver effects damage (.standardGroup first remaining false declined) attack]
  | _ => []

/-- Order each applicable reward separately, using the state after prevention costs. -/
def preventionRewardOrderFrames (s : GameState) (p : PlayerId) (effects : List ReplacementEffect)
    (damage : ReplacementState) (attack : Option ObjId) : Option (List Frame) := do
  if damage.preventionRewards.isEmpty then none else
  let paid := (settleDamagePrevention s { damage with preventionRewards := [] }).1
  let (index, base, groups) ← damage.preventionRewards.zipIdx.findSome? fun ((player, token, actionCard), index) =>
    if (damage.preventionRewardCounts.lookup index).isSome then none else
      (preventionRewardGroups paid player token actionCard).map fun (base, groups) => (index, base, groups)
  let controllers := groups.map Prod.fst
  if controllers.length ≤ 1 then
    some [.arcaneDamage p effects damage (.rewardGroup index groups base) attack]
  else some [
    .chooseReplacement (s.active.getD p) .standard (controllers.map (·.n)) false,
    .arcaneDamage p effects damage (.readRewardStarter index groups base) attack ]

/-- Continue the current damage event after all token reward replacement amounts are known. -/
def finishOrOrderDamageRewards (s : GameState) (p : PlayerId) (effects : List ReplacementEffect)
    (damage : ReplacementState) (rest : List Frame) (attack : Option ObjId) : GameState × List Event :=
  let damage := expireLethalDamageShields damage effects
  match preventionRewardOrderFrames s p effects damage attack with
  | none => finishArcaneDamage s p effects damage rest attack
  | some choices => ({ s with pending := choices ++ rest }, [])

/-- Process one player's token rewards before moving to the next replacement controller. -/
def continueRewardOrderFrames (s : GameState) (p : PlayerId) (effects : List ReplacementEffect)
    (damage : ReplacementState) (attack : Option ObjId) : ArcaneDamageStep → List Frame
  | .readRewardStarter index groups count =>
    let first := (s.chosenReplacements.getLast?.join.map PlayerId.mk).getD (s.active.getD p)
    let seats := (first :: rotateTurnOrderFrom s.turnOrder first ++ groups.map Prod.fst).eraseDups
    let ordered := seats.filterMap fun player => groups.find? (·.1 == player)
    [.arcaneDamage p effects damage (.rewardGroup index ordered count) attack]
  | .rewardGroup index groups count =>
    let finish := Frame.arcaneDamage p effects
      { damage with preventionRewardCounts := (index, count) :: damage.preventionRewardCounts }
      .finishRewardOrdering attack
    if count == 0 then [finish] else
    match groups with
    | [] => [finish]
    | (player, bonus, reduce) :: remaining =>
      let amounts := ((List.range (reduce + 1)).map (fun early =>
        applyTokenCountReplacements count bonus early reduce)).eraseDups
      match amounts with
      | [] => [finish]
      | [only] => [.arcaneDamage p effects damage (.rewardGroup index remaining only) attack]
      | _ => [
        .chooseReplacement player .standard amounts false,
        .arcaneDamage p effects damage (.readRewardAmount index remaining amounts) attack ]
  | .readRewardAmount index remaining choices =>
    let count := s.chosenReplacements.getLast?.join.getD (choices.head?.getD 0)
    [.arcaneDamage p effects damage (.rewardGroup index remaining count) attack]
  | _ => []

/-- Apply one prevention choice at a time so the affected player can choose its order and pitch
to pay a barrier without gaining priority during resolution (CR 1.14.3, 6.5.1, 8.3.8). -/
def advanceArcaneDamage (s : GameState) (p : PlayerId) (effects : List ReplacementEffect)
    (damage : ReplacementState) (stage : ArcaneDamageStep) (rest : List Frame)
    (attack : Option ObjId := none) :
    GameState × List Event :=
  match stage with
  | .startStandard | .readStandardStarter | .standardGroup .. | .chooseShatter .. =>
    ({ s with pending := standardDamageFrames s p effects damage attack stage ++ rest }, [])
  | .readRewardStarter .. | .rewardGroup .. | .readRewardAmount .. =>
    ({ s with pending := continueRewardOrderFrames s p effects damage attack stage ++ rest }, [])
  | .finishRewardOrdering => finishOrOrderDamageRewards s p effects damage rest attack
  | .offer =>
    let effects := effects.map fun effect => match effect.wardPitchCount with
      | none => effect
      | some (filter, factor) =>
        { effect with action := .wardPrevent (factor * s.pitchedMatchingCountThisTurn effect.controller filter) }
    let publicChoices := effects.filter fun effect =>
      let energy := max (preventionResourceCost effect) (s.poolOf p).totalEnergy
      effect.eligible .prevention { damage with availResources := energy }
    let energy := potentialResourceEnergy s p
    let available := publicChoices.filter fun e => decide (preventionResourceCost e ≤ energy)
    let prompt := Frame.chooseReplacement p .prevention (available.map (·.id)) (!available.any (·.isMandatory))
    let waiting := { s with pending := prompt :: .arcaneDamage p effects damage .readChoice attack :: rest }
    match publicChoices with
    | [] => finishOrOrderDamageRewards s p effects damage rest attack
    | [e] =>
      if e.isMandatory && preventionResourceCost e == 0 then
        ({ s with pending := continueDamagePrevention s p effects damage e attack ++ rest }, [])
      else (waiting, [])
    | _ => (waiting, [])
  | .readChoice =>
    match (s.chosenReplacements.getLast?.join).bind (fun id => effects.find? (·.id == id)) with
    | none => finishOrOrderDamageRewards s p effects damage rest attack
    | some choice =>
      let next := if choice.action == .variableArcaneBarrierPrevent then
        let amounts := List.range (potentialResourceEnergy s p + 1)
        [Frame.chooseReplacement p .prevention amounts false,
          .arcaneDamage p effects damage (.chooseBarrierAmount choice) attack]
        else [.arcaneDamage p effects damage (.pay choice) attack]
      ({ s with pending := next ++ rest }, [])
  | .chooseBarrierAmount effect =>
    let amount := s.chosenReplacements.getLast?.join.getD 0
    let declared := { effect with action := .arcaneBarrierPrevent amount }
    ({ s with pending := .arcaneDamage p effects damage (.pay declared) attack :: rest }, [])
  | .pay effect =>
    let cost := { resources := preventionResourceCost effect : AssetCost }
    let resume := Frame.arcaneDamage p effects damage (.pay effect) attack
    match spendAssetCost s p cost with
    | some board =>
      let funded := { damage with availResources := (s.poolOf p).totalEnergy }
      ({ board with pending := continueDamagePrevention board p effects funded effect attack ++ rest }, [])
    | none =>
      if canPitchForCost s p cost then
        ({ s with pending := .choosePreventionPitch p :: resume :: rest }, [])
      else
        ({ s with pending := .arcaneDamage p (effects.eraseP (·.id == effect.id)) damage .offer attack :: rest }, [])
  | .selectPermanent effect selected =>
    let chosen := (s.chosenReplacements.getLast?.join.map ObjId.mk).toList
    ({ s with pending := continueDamagePrevention s p effects damage effect attack (selected ++ chosen) ++ rest }, [])

/-- Collect the card's own on-play triggers once its costs have been paid (CR 5.1, 6.6.5). -/
def playedCardTriggers (s : GameState) (source : ObjId) (controller : PlayerId)
    (fromArsenal : Bool) : List PendingTrigger :=
  match s.objectFace? source with
  | none => []
  | some face =>
    let triggers := collectCardTriggers s source controller fromArsenal face.abilities fun trigger cond =>
      trigger == .onPlay && (cond.map (evalCondition s controller source fromArsenal)).getD true
    triggers.map fun trigger =>
      match trigger.effect with
      | .prim (.gainResource recipient (.banishedForPlayCount filter base)) =>
        let count := (s.effectCostBanishedForCard source).countP (cardFaceMatches filter)
        { trigger with effect := .prim (.gainResource recipient (.const (base + Int.ofNat count))) }
      | _ => trigger

/-- Observe this attack from installed cards, attributing subtype-triggered damage to the attack. -/
def installedAttackStepTriggers (s : GameState) : List (PendingTrigger × Bool) := Id.run do
  let some link := s.combat.bind CombatChain.activeLink? | return []
  let source := link.attackSource.or link.attack
  let some source := source | return []
  let characters := s.characteristics source
  let subtypeTriggers := installedCardTriggers s link.attacker fun
    | .onControlledAttackWithSubtype subtype => characters.any (·.subtypes.contains subtype)
    | _ => false
  let attributed := subtypeTriggers.map fun (trigger, once) =>
    ({ trigger with damageOrigin := some (link.attacker, source) }, once)
  let allAttacks := (installedCardTriggers s link.attacker (· == .onControlledAttack)).map
    fun (trigger, once) =>
      let bound := trigger.bindDefendingHero link.defender
      let effect := (link.attack.map (bound.effect.bindPlayedAttack ·)).getD bound.effect
      ({ bound with effect }, once)
  let eachHero := link.attackedHeroes.flatMap fun player =>
    let focused := s.combat.map fun chain => chain.updateActiveLink fun attack =>
      { attack with defender := player, attackRecipient := some (.hero player), additionalAttackRecipients := [] }
    let triggers := installedCardTriggers { s with combat := focused } link.attacker (· == .onControlledAttackAgainstHero)
    triggers.map fun (trigger, once) => (trigger.bindDefendingHero player, once)
  let wagers := link.attack.toList.flatMap fun attack =>
    s.activeEffects.flatMap fun effect =>
      match effect.op with
      | .wagerOnHeroAttacks card prize createGold =>
        if effect.target != .player link.attacker || effect.waitsForNextTurn then [] else
        let lki : LkiSnapshot := {
          cardId := some card, name := ((s.cards.find? card).map (·.front.name)).getD "Event",
          owner := effect.controller, controller := effect.controller, types := [.event] }
        link.attackedHeroes.map fun hero =>
          let wager := Effect.prim (.wager (.declared attack) prize (some hero))
          let body := if createGold then .seqL [
            .prim (.createTokensForHeroes ⟨"DYN_243"⟩ (.eachCreates [link.attacker, hero])), wager ] else wager
          ({ id := 0, source := effect.source, controller := effect.controller,
             sourceLki := lki, effect := body : PendingTrigger }, false)
      | _ => []
  return attributed ++ allAttacks ++ eachHero ++ wagers ++
    installedCardTriggers s link.attacker (· == .onControlledAttackOrdinal link.turnAttackOrdinal)

/-- Collect an attack's own triggered abilities when it becomes attacking (CR 7.2.3). -/
def attackingCardTriggers (s : GameState) (source : ObjId) (controller : PlayerId)
    (fromArsenal : Bool) (granted : List Ability := []) : List (PendingTrigger × Bool) :=
  let onAttack (origin : ObjId) (trigger : Trigger) (condition : Option Condition) :=
    let link := s.combat.bind CombatChain.activeLink?
    let qualifying := match trigger with
      | .onAttack | .onAttackOrLeaveArena => true
      | .onAttackHero => link.any ChainLink.targetsHero
      | .onAttackWithKeyword keyword heroOnly => link.any fun attack =>
        (!heroOnly || attack.targetsHero) && linkHasKeyword s attack keyword
      | _ => false
    qualifying && condition.all (evalCondition s controller origin fromArsenal)
  let bindDefender (trigger : PendingTrigger) :=
    match s.combat.bind CombatChain.activeLink? with
    | some link => trigger.bindDefendingHero link.defender
    | none => trigger
  match (s.obj? source).map Object.kind with
  | some (.attackProxy origin _) =>
    let printed :=
      if (s.obj? origin).any (fun obj => !obj.faceDown) &&
          (s.characteristics origin).any (fun chars => !chars.abilitiesLost) then
        ((s.objectFace? origin).map (·.abilities)).getD []
      else []
    let fromSource := matchingCardTriggers s origin controller false printed (onAttack origin)
    let fromProxy := matchingCardTriggers s source controller false granted (onAttack source)
    (fromSource ++ fromProxy).map fun (trigger, once) => (bindDefender trigger, once)
  | _ =>
    let printed := ((s.objectFace? source).map (·.abilities)).getD []
    let fromArena := installedAttackTriggerGrants s source controller
    (matchingCardTriggers s source controller fromArsenal (printed ++ granted ++ fromArena) (onAttack source)).map
      fun (trigger, once) => (bindDefender trigger, once)

/-- Read a single unconditional, mandatory random-discard cost (CR 5.1.8, 5.1.9). -/
def cardPlayRandomDiscardCost (s : GameState) (layerId : ObjId) : Nat :=
  match (s.cardDefOf? layerId).bind (·.front.playEffect) with
  | some { extraCosts := [{ cost := .discardRandom count, optional := false, cond := none }], .. } =>
    count
  | _ => 0

/-- Collect an active permanent's triggered abilities matching the given event (CR 6.6). -/
def permanentTriggers (s : GameState) (source : ObjId) (p : PlayerId) (fromArsenal : Bool)
    (event : Trigger) (paidBeforeEntry : Bool := false) : List PendingTrigger :=
  if (s.characteristics source).any (fun c => c.controller == p && !c.abilitiesLost) &&
      (s.obj? source).any (fun obj => !obj.faceDown) then
    let abilities := ((s.objectFace? source).map (·.abilities)).getD []
    collectCardTriggers s source p fromArsenal abilities fun trigger cond =>
      trigger == event && cond.all fun condition =>
        (paidBeforeEntry && condition == .additionalCostPaid) ||
          evalCondition s p source fromArsenal condition
  else []

/-- Collect triggered abilities of face-up permanents controlled by the player (CR 6.6). -/
def controlledPermanentTriggers (s : GameState) (p : PlayerId) (event : Trigger) :
    List PendingTrigger :=
  let permanents := (allPlayers s.playerCount).flatMap fun owner => s.zone (.player owner .permanent)
  permanents.flatMap fun source => permanentTriggers s source p false event

/-- Collect arena triggers caused by paying for a card or weapon attack (CR 5.1.10, 6.6.5). -/
def arenaAttackPlayTriggers (s : GameState) (layerId : ObjId) (p : PlayerId) :
    List PendingTrigger :=
  match attackLayerFace? s layerId with
  | none => []
  | some (face, isProxy) =>
    let attack := controlledPermanentTriggers s p .onPlayAttackOrWeapon
    let weapon := if isProxy then controlledPermanentTriggers s p .onActivateWeaponAttack else []
    let card := if !isProxy && face.hasType .action then controlledPermanentTriggers s p .onPlayAttackAction else []
    (attack ++ weapon ++ card).map fun trigger =>
      { trigger with effect := trigger.effect.bindPlayedAttack layerId }

/-- Collect play observers that are attacking or defending on an open combat chain. -/
def combatCardPlayTriggers (s : GameState) (player : PlayerId) (played : ObjId) :
    List (PendingTrigger × Bool) :=
  (s.zone .combatChain).flatMap fun id =>
    let defending := s.isSourceDefending id
    let attacking := s.isSourceAttacking id
    if !(defending || attacking) || !(s.obj? id).any (fun obj => !obj.faceDown) ||
        !(s.characteristics id).any (fun card => card.controller == player && !card.abilitiesLost) then []
    else
      let abilities := ((s.objectFace? id).map (·.abilities)).getD []
      let triggers := matchingCardTriggers s id player false abilities fun trigger condition =>
        let eligible := match trigger with
          | .onPlayCardWhileDefending filter => defending && matchesPublicCombatCard s filter played true
          | .onPlayCardWhileAttacking filter => attacking && matchesPublicCombatCard s filter played true
          | .onPlayInstantOnActiveAttackLink =>
            (s.characteristics played).any (·.types.contains .instant) &&
              s.combat.any fun chain =>
                chain.step != .layer && chain.step != .resolution && chain.step != .close &&
                  chain.activeLink?.any (·.attack == some id)
          | _ => false
        eligible && condition.all (evalCondition s player id false)
      triggers.map fun (trigger, once) => ({ trigger with effect := trigger.effect.bindPlayedAttack played false }, once)

/-- Collect card-play triggers from installed objects after a successful card payment. -/
def installedCardPlayTriggers (s : GameState) (layerId : ObjId) (p : PlayerId)
    (dealsArcane : Bool) (priorSupertypes : List (PlayerId × Supertype))
    (playedPower : Unit → Option Int := fun _ => none) :
    List (PendingTrigger × Bool) :=
  match (s.obj? layerId).map Object.kind with
  | some (.attackProxy _ _) => paidActivationTriggers s p (currentRecorded := false)
  | _ =>
    match s.objectFace? layerId with
    | none => []
    | some face =>
      let triggers := installedCardTriggers s p fun
        | .onPlayCard filter => cardFaceMatches filter face
        | .onFirstOffTurnPlayWithSupertype supertype =>
          s.active.any (· != p) && !priorSupertypes.contains (p, supertype) &&
            (s.characteristics layerId).any (·.supertypes.contains supertype)
        | .onPlayNthBoostCard ordinal =>
          (s.characteristics layerId).any (·.keywords.contains .boost) &&
            s.boostCardsPlayedThisTurn.count p + 1 == ordinal
        | .onPlayNthNonAttackAction ordinal =>
          face.hasType .action && !face.hasSubtype .attack &&
            s.nonAttackActionsThisTurn.count p + 1 == ordinal
        | .onPlayArcaneCard => dealsArcane
        | .onPlayCardFromBanished => (s.layerMeta.get? layerId.n).any (·.fromBanished)
        | .onPlayCardFromHand =>
          (s.obj? layerId).any (·.kind.isCard) && (s.layerMeta.get? layerId.n).any (·.fromHand)
        | .onPlayContractCard =>
          face.hasContract && (s.obj? layerId).any (·.kind.isCard) &&
            (s.characteristics layerId).any (!·.abilitiesLost)
        | .onFirstActionOfKindPlayedFromBanishment =>
          (s.obj? layerId).any (·.kind.isCard) && face.hasType .action &&
            (s.layerMeta.get? layerId.n).any (·.fromBanished) &&
            !(if face.hasSubtype .attack then s.attackActionCardsPlayedThisTurn
              else s.nonAttackActionsThisTurn).contains p
        | .onPlayAttackWithBasePower minimum =>
          (s.obj? layerId).any (·.kind.isCard) && (s.characteristics layerId).any fun chars =>
            chars.types.contains .action && chars.subtypes.contains .attack &&
              chars.basePower.any (fun power => decide (minimum ≤ power))
        | _ => false
      let arena := triggers.map fun (trigger, once) =>
        let body := match trigger.effect with
          | .prim (.offerArcaneDamageIncrease none cost amount) =>
            .prim (.offerArcaneDamageIncrease (some layerId) cost amount)
          | other => other.bindPlayedAttack layerId false
        ({ trigger with effect := body }, once)
      let mentors := mentorArsenalTriggers s p false fun
        | .onPlayAttackAction => face.hasType .action && face.hasSubtype .attack
        | .onPlayCard filter => cardFaceMatches filter face
        | .onPlayCardWithPowerAtLeast minimum => (playedPower ()).any (fun value => decide (minimum ≤ value))
        | _ => false
      arena ++ combatCardPlayTriggers s p layerId ++
        mentors.map (fun (trigger, once) => ({ trigger with effect := trigger.effect.bindPlayedAttack layerId }, once)) ++
        opponentFirstOffTurnTriggers s p .onOpponentFirstOffTurnPlay
          (priorSupertypes.any (·.1 == p)) (s.abilityActivationsThisTurn.any (· == p))

/-- Create the Fragment layer for each qualifying card that defends the attack (CR 8.3.43). -/
def fragmentDefendTriggers (s : GameState) (defendingCard : ObjId) :
    List (PendingTrigger × Bool) := Id.run do
  let some link := s.combat.bind CombatChain.activeLink? | return []
  let some attack := link.attack | return []
  let qualifies := (s.obj? defendingCard).any (fun card => !card.faceDown) &&
    (objEffectiveDefense s defendingCard).any (fun defense => decide (2 ≤ defense))
  if !link.defending.contains defendingCard || !qualifies || !(s.zone .combatChain).contains attack ||
      !linkHasKeyword s link .fragment then return []
  return [({ id := s.nextTimestamp, source := attack, controller := link.attacker
             sourceLki := captureLki s attack link.attacker
             effect := .prim (.resolveFragment link.defender) }, false)]

/-- Read start-of-turn abilities of public cards in the turn player's graveyard. -/
def graveyardStartOfTurnTriggers (s : GameState) (p : PlayerId) : List (PendingTrigger × Bool) :=
  (s.zone (.player p .graveyard)).flatMap fun source =>
    if (s.obj? source).any (fun item => item.kind.isCard && !item.faceDown) then
      let abilities := ((s.objectFace? source).map (·.abilities)).getD []
      matchingCardTriggers s source p false abilities fun trigger cond =>
        trigger == .onStartOfTurnInGraveyard && cond.all (evalCondition s p source false)
    else []

mutual

/-- Capture the attacking hero for a defense effect that can resolve after its link disappears. -/
def Effect.bindAttackingHero (p : PlayerId) : Effect → Effect
  | .prim (.draw .attackingHero count origin) => .prim (.draw (.seated p) count origin)
  | .prim (.createTokenAmount .attackingHero token count counter goAgain) =>
    .prim (.createTokenAmount (.seated p) token count counter goAgain)
  | .prim (.inspectAndDiscardFromHand .attackingHero filter draw) =>
    .prim (.inspectAndDiscardFromHand (.seated p) filter draw)
  | .prim (.freezeHero .attackingHero scope) => .prim (.freezeHero (.seated p) scope)
  | .destroyPermanentChoice chooser filter optional yes no (some .attackingHero) =>
    .destroyPermanentChoice chooser filter optional yes no (some (.seated p))
  | .seq effects => .seq (effects.bindAttackingHero p)
  | effect => effect

/-- Capture the attacker throughout a sequence of defense effects. -/
def EffectList.bindAttackingHero (p : PlayerId) : EffectList → EffectList
  | .nil => .nil
  | .cons first rest => .cons (first.bindAttackingHero p) (rest.bindAttackingHero p)

end

/-- Abilities granted to this defender by public permanents controlled by the defender. -/
def arenaGrantedDefendAbilities (s : GameState) (defender : PlayerId) (source : ObjId) : List Ability :=
  ((installedArenaZones s).flatMap s.zone).flatMap fun provider =>
    if (s.obj? provider).any (!·.faceDown) &&
        (s.characteristics provider).any (fun face => face.controller == defender && !face.abilitiesLost) then
      ((s.objectFace? provider).map (·.abilities)).getD [] |>.filterMap fun
        | .static_ none (.allMatching .controller filter) (.grantTrigger .onDefend cond body targets) =>
          if matchesPublicCombatCard s filter source then
            some (.triggered .onDefend false none cond { body, targets })
          else none
        | _ => none
    else []

/-- Collect a card's abilities after it becomes a defender on the active link (CR 7.0.5a). -/
def defendingCardTriggers (s : GameState) (defender : PlayerId) (source : ObjId)
    (fromArsenal : Bool := false) (together : List ObjId := []) : List (PendingTrigger × Bool) :=
  let fragment := fragmentDefendTriggers s source
  if (s.obj? source).any (·.faceDown) || (s.characteristics source).any (·.abilitiesLost) then fragment
  else
    let abilities := ((s.objectFace? source).map (·.abilities)).getD [] ++ arenaGrantedDefendAbilities s defender source
    let link := s.combat.bind CombatChain.activeLink?
    let matchesDefense : Trigger → Bool
      | .onDefend => true
      | .onDefendAlone => together.isEmpty || together == [source]
      | .onDefendTogether requirements => link.any fun attack =>
        together.contains source && !requirements.isEmpty && requirements.all fun requirement =>
          let matching := together.countP fun id =>
            id != source && (s.zone .combatChain).contains id &&
              (!requirement.fromHand || attack.defendingFromHand.contains id) &&
              (requirement.filter == .any || (s.characteristics id).any (fun chars =>
                (EffectTarget.matchingCard chars.controller requirement.filter).matches chars id))
          decide (requirement.count ≤ matching)
      | .onDefendAttack criterion => link.any fun attack =>
        match criterion with
        | .attackerUsedReaction => attack.attackReactionUsed && !attack.attackLki.subtypes.contains .ally
        | .attackerDealtArcane => s.hasDealtArcaneDamage attack.attacker false
        | .attackerAuraActivityGe minimum => minimum ≤ s.auraActivityCount attack.attacker
        | .attackKeyword keyword => linkHasKeyword s attack keyword
        | .attackSupertype supertype => s.linkHasSupertype attack supertype
        | .attackWeaponSubtype subtype => attack.attackSource.isSome &&
          attack.attackLki.types.contains .weapon && attack.attackLki.subtypes.contains subtype
        | .attackColor color => attack.attack.any fun id => (s.characteristics id).any (·.hasColor color)
        | .attackAboveBasePower => linkPowerExceedsBase s attack
        | .attackAboveBasePowerWithKeywords keywords =>
          linkPowerExceedsBase s attack && keywords.all (linkHasKeyword s attack)
        | .attackerControlsBoostedAttacks minimum =>
          let player := attack.attacker
          let count := (s.combat.toList.flatMap (·.links)).countP fun link =>
            linkAttackExists s link && liveAttackController s link == player && linkPowerExceedsBase s link
          minimum ≤ count
        | .attackBelowBasePower => Int.ofNat (linkAttackPower s attack) < linkBasePower s attack
        | .attackByHero => !attack.attackLki.subtypes.contains .ally
      | _ => false
    let triggers := matchingCardTriggers s source defender fromArsenal abilities fun trigger condition =>
      matchesDefense trigger && condition.all (evalCondition s defender source fromArsenal)
    let triggers := triggers.filter fun (trigger, _) =>
      match trigger.effect with
      | .prim (.equipmentOperation (.destroyEvoMaterial (.gainLowCostItem .attackingHero _) _)) =>
        link.any (!·.attackLki.subtypes.contains .ally)
      | _ => true
    fragment ++ triggers.map fun (trigger, once) =>
      match trigger.effect, link with
      | .unlessPayResources .attackingHero cost effect, some attack =>
        let reward := match effect with
          | .prim (.dealDamage kind .attackingHero amount preventable) =>
            Effect.prim (.dealDamage kind (.seated attack.attacker) amount preventable)
          | _ => effect
        ({ trigger with effect := .unlessPayResources (.seated attack.attacker) cost reward }, once)
      | .prim (.revealDeckTop (.defendMatchingAndDiscard filter none)), some attack =>
        let effect := Effect.prim (.revealDeckTop (.defendMatchingAndDiscard filter (some attack.linkId)))
        ({ trigger with effect }, once)
      | .prim (.revealDeckTop (.grantCombatStats .attackingHero filter power defense)), some attack =>
        let effect := Effect.prim (.revealDeckTop (.grantCombatStats (.seated attack.attacker) filter power defense))
        ({ trigger with effect }, once)
      | .prim (.markHero .attackingHero), some attack =>
        let effect := if attack.attackLki.subtypes.contains .ally then .nop
          else Effect.prim (.markHero (.seated attack.attacker))
        ({ trigger with effect }, once)
      | .prim (.loseLife .attackingHero amount), some attack =>
        ({ trigger with effect := .prim (.loseLife (.seated attack.attacker) amount) }, once)
      | .prim (.discardChoice .attackingHero filter count), some attack =>
        ({ trigger with effect := .prim (.discardChoice (.seated attack.attacker) filter count) }, once)
      | .ifThen condition (.prim (.dealDamage kind .attackingHero amount preventable)) .nop, some attack =>
        let effect := Effect.ifThen condition
          (.prim (.dealDamage kind (.seated attack.attacker) amount preventable)) .nop
        ({ trigger with effect }, once)
      | .prim (.removeWeaponCounter .triggerAttackSource kind reward optional follow), some attack =>
        let effect := attack.attackSource.map fun id =>
          Effect.prim (.removeWeaponCounter (.declared id) kind reward optional follow)
        ({ trigger with effect := effect.getD .nop }, once)
      | .grant (.obj .currentAttack) .cantGainPower duration, some attack =>
        let effect := attack.attack.map fun id => Effect.grant (.paidAttack id) .cantGainPower duration
        ({ trigger with effect := effect.getD .nop }, once)
      | .grant (.player .attackingHero) .cantGainPower duration, some attack =>
        let effect := Effect.grant (.player (.seated attack.attacker)) .cantGainPower duration
        ({ trigger with effect }, once)
      | .seq effects@(.cons (.grant (.obj .currentAttack) (.addPower _) _)
          (.cons (.grant (.obj .currentAttack) .loseAllAbilities _) .nil)), some attack =>
        let effect := (attack.attack.map fun id => (Effect.seq effects).bindPlayedAttack id).getD .nop
        ({ trigger with effect }, once)
      | .grant .triggerAttackSource modifier duration, some attack =>
        let effect := attack.attackSource.map fun weapon => Effect.grant (.obj (.declared weapon)) modifier duration
        ({ trigger with effect := effect.getD .nop }, once)
      | .prim (.removeAllCounters .triggerAttackSource kind), some attack =>
        let effect := (attack.attackSource.or attack.attack).map fun card =>
          Effect.prim (.removeAllCounters (.declared card) kind)
        ({ trigger with effect := effect.getD .nop }, once)
      | .prim (.permanentControl (.transfer .attackingHero next filter draw chosen)), some attack =>
        ({ trigger with effect := .prim (.transferPermanent (.seated attack.attacker) next filter draw chosen) }, once)
      | .prim (.permanentControl (.stealGold .attackingHero fallback chosen damage)), some attack =>
        ({ trigger with effect := .prim (.permanentControl
            (.stealGold (.seated attack.attacker) fallback chosen damage)) }, once)
      | .prim (.equipmentOperation (.destroyEvoMaterial (.gainLowCostItem .attackingHero target) material)), some attack =>
        let effect := Effect.prim (.equipmentOperation (.destroyEvoMaterial
          (.gainLowCostItem (.seated attack.attacker) target) material))
        ({ trigger with effect, itemTarget := some attack.attacker }, once)
      | .prim (.clash .attackingHero award mayBottom comparison switchEffect), some attack =>
        ({ trigger with effect := .prim (.clash (.seated attack.attacker) award mayBottom comparison switchEffect) },
          once)
      | .prim (.addCounterToControlledPermanent filter kind amount stack optional .attackingHero every maximum), some attack =>
        ({ trigger with effect := .prim (.addCounterToControlledPermanent filter kind amount stack optional
            (.seated attack.attacker) every maximum) }, once)
      | .prim (.discardHand .attackingHero drawFewer), some attack =>
        ({ trigger with effect := .prim (.discardHand (.seated attack.attacker) drawFewer) }, once)
      | .prim (.deckTopToGraveyard .attackingHero count losesLife), some attack =>
        ({ trigger with effect := .prim (.deckTopToGraveyard (.seated attack.attacker) count losesLife) }, once)
      | .prim (.createToken .attackingHero token count counters), some attack =>
        ({ trigger with effect := .prim (.createToken (.seated attack.attacker) token count counters) }, once)
      | .prim (.banishNamedDeckTop .attackingHero token name), some attack =>
        ({ trigger with effect := .prim (.banishNamedDeckTop (.seated attack.attacker) token name) }, once)
      | _, some attack => ({ trigger with effect := trigger.effect.bindAttackingHero attack.attacker }, once)
      | _, none => (trigger, once)

/-- Bind the equipment being sacrificed independently of the attack dealing damage (CR 8.5.3a). -/
def controlledAttackDefenseTriggers (s : GameState) (link : ChainLink) (attack source : ObjId)
    (defending : List ObjId) : List (PendingTrigger × Bool) :=
  if !defending.any link.defendingFromHand.contains then [] else
  let observed := installedCardTriggers s link.attacker fun
    | .onControlledAttackDefendedFromHand filter => matchesDamageCard s source filter
    | _ => false
  observed.filterMap fun (trigger, once) => match trigger.effect with
    | .ifThen (.sourceInArena none) (.may (.destroyThen .self_ damage) .nop) .nop =>
      let gear := trigger.source
      let reward := Effect.destroyThen (.declared gear) (damage.bindDefendingHero link.defender)
      let effect := Effect.ifThen (.sourceInArena (some gear)) (.may reward .nop) .nop
      some ({ trigger with effect, damageOrigin := some (link.attacker, attack) }, once)
    | _ => none

/-- Collect an attack's abilities for one group of newly defending cards (CR 7.0.5e). -/
def attackDefendedTriggers (s : GameState) (defending : List ObjId) : List (PendingTrigger × Bool) := Id.run do
  let some link := s.combat.bind CombatChain.activeLink? | return []
  let some attack := link.attack | return []
  if defending.isEmpty || !linkAttackExists s link || attackAbilitiesLost s attack then return []
  let source := link.attackSource.getD attack
  let printed := ((s.objectFace? source).map (·.abilities)).getD []
  let collect := fun id abilities (matchesEvent : Trigger → Bool) =>
    let available := (s.obj? id).any fun obj =>
      !obj.faceDown && match obj.kind with
      | .attackProxy _ _ => (s.characteristics id).all (fun chars => !chars.abilitiesLost)
      | _ => (s.characteristics id).any (fun chars => !chars.abilitiesLost)
    if available then
      matchingCardTriggers s id link.attacker link.playedFromArsenal abilities fun event condition =>
        matchesEvent event && condition.all (evalCondition s link.attacker id link.playedFromArsenal)
    else []
  let gather := fun matchesEvent =>
    if source == attack then collect source (printed ++ linkActiveGrantedAbilities s link) matchesEvent
    else collect source printed matchesEvent ++ collect attack (linkActiveGrantedAbilities s link) matchesEvent
  let triggers := gather fun
    | .onDefendedBy filter => linkDefendedByMatching s { link with defending } filter
    | .onDefendedFromHand => defending.any link.defendingFromHand.contains
    | _ => false
  let individually := defending.flatMap fun defender =>
    let matching := gather fun
      | .onEachDefendingCard filter => filter == .any || matchesPublicCombatCard s filter defender false true
      | _ => false
    matching.map fun (trigger, once) =>
      let bound := trigger.bindDefendingHero link.defender
      let captured := match trigger.effect with
        | .prim (.transform (.copyDefendingFace none)) => s.copiableObjectFace? defender
        | _ => none
      ({ bound with
        sourceAttackPower := some (attack, linkAttackPower s link)
        capturedDefenderFace := captured }, once)
  let printed := triggers.map fun (trigger, once) =>
    match trigger.effect with
    | .grant .triggerAttackSource modifier duration =>
      let effect := link.attackSource.map fun weapon => Effect.grant (.obj (.declared weapon)) modifier duration
      ({ trigger with effect := effect.getD .nop }, once)
    | _ => (trigger.bindDefendingHero link.defender, once)
  return printed ++ individually ++ controlledAttackDefenseTriggers s link attack source defending

/-- Collect defense triggers for a reaction that joined the active link (CR 7.4.2d). -/
def defenseReactionTriggers (s : GameState) (info : LayerInfo) (events : List Event) :
    List (PendingTrigger × Bool) :=
  events.flatMap fun
    | .moved _ source .stack .combatChain =>
      defendingCardTriggers s info.controller source info.fromArsenal ++ attackDefendedTriggers s [source]
    | _ => []

/-- Collect an entering permanent's abilities using the new object in the arena (CR 3.0.5, 6.6.5). -/
def permanentEntryTriggers (s : GameState) (fromArsenal : Bool) (events : List Event) :
    List PendingTrigger :=
  events.flatMap fun
    | .moved layer source .stack (.player controller .permanent) =>
      permanentTriggers s source controller fromArsenal .onEnterArena (s.additionalCostPaidForCard layer) ++
        ((initialEmptyCounterTriggers s source fromArsenal).filterMap fun (pending, once) =>
          if once then none else some pending)
    | _ => []

/-- Put pending triggers ahead of the next priority window after a layer resolves (CR 6.6.6). -/
def afterPermanentEntry (s : GameState) (triggers : List PendingTrigger) (rest : List Frame) : GameState :=
  let queued := triggers.zipIdx.map fun (trigger, index) => { trigger with id := s.nextTimestamp + index }
  let flush := if (s.pendingTriggers ++ queued).isEmpty then [] else [.flushTriggers]
  { s with
    pendingTriggers := s.pendingTriggers ++ queued
    nextTimestamp := s.nextTimestamp + queued.length
    pending := flush ++ (afterLayerResolution s :: rest) }

/-- Finish only the right side of a melded layer, then resume priority with that layer still on the stack. -/
def finishMeldRight (s : GameState) (layer : ObjId) (info : LayerInfo) (rest : List Frame) : GameState :=
  let marked := { s with layerMeta := s.layerMeta.insert layer.n { info with meldRightResolved := true } }
  afterPermanentEntry (processGameStateWithDeaths marked) [] rest

/-- Keep a graveyard replacement attached as a resolving card becomes a permanent (CR 3.0.9). -/
def followRebanishingPermanent (effects : List ContinuousEffect) (layer : ObjId) (events : List Event) :
    List ContinuousEffect :=
  let entered := events.findSome? fun
    | .moved old current .stack (.player _ .permanent) => if old == layer then some current else none
    | _ => none
  match entered with
  | none => effects
  | some permanent => effects.map fun effect =>
    if effect.op == .rebanishOnGraveyard then effect.followPlayedCard layer permanent else effect

/-- Remove any remaining steps of an active chain link that lost its attack to Phantasm. -/
def afterPhantasmCloseFrames (attack : ObjId) (rest : List Frame) : List Frame :=
  .combatStep .close attack :: rest.filter (fun frame =>
    frame != Frame.combatStep .damage attack && frame != Frame.combatStep .reaction attack)

/-- Phantasm closes its current link if the attack is destroyed before damage (CR 8.3.13b). -/
def resolvedLayerContinuation (s : GameState) (info : LayerInfo) (rest pending : List Frame) : List Frame :=
  let close : Option ObjId := do
    let .prim (.phantasmOperation (.resolve attack _)) ← info.triggerEffect | none
    let chain ← s.combat
    let link ← chain.activeLink?
    if link.attack == some attack && (chain.step == .defend || chain.step == .reaction) &&
        !linkAttackExists s link then some attack else none
  match close with
  | none => pending
  | some attack => afterPhantasmCloseFrames attack rest

/-- Collect the public triggers caused by a resolving card moving to its destination. -/
def resolvedLayerEventTriggers (s : GameState) (info : LayerInfo) (events : List Event) :
    List (PendingTrigger × Bool) :=
  let arenaObservers := events.flatMap fun
    | .moved _ entering .stack (.player _ .permanent) =>
      let generated := s.graveyardOrBanishedAllyEntryAttacks entering info
      let abilities := List.replicate generated (.triggered .onEnterArena false none none { body := .prim .allyAttack })
      let entryAttacks := if (s.characteristics entering).any (!·.abilitiesLost) then
        matchingCardTriggers s entering info.controller false abilities (fun trigger _ => trigger == .onEnterArena)
      else []
      entryAttacks ++ controlledPermanentEntryTriggers s entering
    | _ => []
  defenseReactionTriggers s info events ++ events.flatMap (graveyardEntryTriggers s none) ++ arenaObservers

/-- Queue abilities from a resolving card's new zone before returning priority (CR 5.3.2, 6.6.6). -/
def finishResolvedLayer (s : GameState) (layerId : ObjId) (info : LayerInfo)
    (events : List Event) (rest : List Frame) : GameState :=
  let triggers := permanentEntryTriggers s info.fromArsenal events
  let queued := queueCardTriggers s (resolvedLayerEventTriggers s info events)
  let cleared := { queued with
    layerMeta := queued.layerMeta.erase layerId.n
    activeEffects := followRebanishingPermanent queued.activeEffects layerId events }
  let finished := afterPermanentEntry (processGameStateWithDeaths cleared) triggers rest
  { finished with pending := resolvedLayerContinuation s info rest finished.pending }

/-- Read the supported single, required hand-card cost (CR 5.1.9). -/
def cardPlayHandCost? (s : GameState) (layerId : ObjId) : Option HandCardCost :=
  if let some filter := s.optionalRevealForPlay layerId then some (.reveal filter)
  else if let some filter := s.optionalDiscardForPlay layerId then some (.discard filter)
  else if let some filter := s.optionalBanishForPlay layerId then some (.banish filter)
  else if (s.layerMeta.get? layerId.n).any (·.chargeChosen) then some .charge
  else if s.topDeckAdditionalCostForPlay layerId || (s.layerMeta.get? layerId.n).any (·.payHandCardInsteadOfResources) then
    some (.putOnDeck .top)
  else if let some position := (s.cardDefOf? layerId).bind singleHandDeckPlayCost? then
    some (.putOnDeck position)
  else
    match (s.cardDefOf? layerId).bind (·.front.playEffect) with
    | some { extraCosts := [{ cost := .putArsenalCardOnDeckBottom false, optional := false, cond := none }], .. } =>
      some (.putOnDeck .bottom true)
    | some { extraCosts := [{ cost := .revealHandCard f, optional := false, cond := none }], .. } =>
      some (.reveal f)
    | _ =>
      let card := s.cardDefOf? layerId
      ((card.bind requiredHandBanishPlayCost?).map HandCardCost.banish).or
        ((card.bind singleDiscardPlayCost?).map HandCardCost.discard)

/-- Read the public identity of a card that meets a reveal cost. -/
def revealCostCard? (s : GameState) (id : ObjId) (filter : CardFilter) : Option CardId := do
  let face ← s.objectFace? id
  if cardFaceMatches filter face then (s.cardDefOf? id).map (·.id) else none

/-- Test the characteristics required by a reserved activation hand cost. -/
def matchesActivationHandFilter (s : GameState) (filter : CardFilter) (id : ObjId) : Bool :=
  filter == .any || (s.objectFace? id).any (cardFaceMatches filter)

/-- Check for a matching hand payment that leaves a card available to pitch. -/
def canPitchForActivationHandCost (s : GameState) (p : PlayerId) (cost : AssetCost)
    (filter : CardFilter) : Bool :=
  (s.zone (.player p .hand)).any fun chosen =>
    matchesActivationHandFilter s filter chosen && canPitchForCost s p cost (some chosen)

/-- A cost card must be in the payer's corresponding private zone (CR 5.1.9). -/
def canPickHandCostCard (s : GameState) (p : PlayerId) (cost : HandCardCost) (id : ObjId) : Bool :=
  (s.zone (.player p cost.zoneKind)).contains id &&
    match cost with
    | .putOnDeck _ _ | .charge => true
    | .reserveForActivation assets filter =>
      matchesActivationHandFilter s filter id &&
        ((s.poolOf p).canPay assets || canPitchForCost s p assets (some id))
    | .reveal filter | .discard filter | .banish filter => (revealCostCard? s id filter).isSome

/-- Find the source and index of a limited weapon attack when its payment completes (CR 5.2.2). -/
def paidWeaponActivation? (s : GameState) (layerId : ObjId) : Option (ObjId × Nat) := do
  let layer ← s.obj? layerId
  match layer.kind with
  | .attackProxy source _ =>
    let card ← weaponAttackCardDef? s source
    let index ← limitedWeaponAttackIndex? card
    return (source, index)
  | _ => none

/-- Create the on-play trigger after the variable additional cost has been paid (CR 5.1.10, 6.6.5). -/
def variablePaymentTrigger (s : GameState) (p : PlayerId) (source : ObjId) (fromArsenal : Bool) :
    Option PendingTrigger := do
  let info ← s.layerMeta.get? source.n
  let amount ← info.variableResources
  let defn ← (s.objectFace? source).bind (·.playEffect)
  let (filter, body) ← defn.onPayX
  if amount ≤ (graveyardTargetChoices s p filter).length then
    some
      { id := 0
        source := source
        sourceLki := captureLki s source p
        controller := p
        fromArsenal := fromArsenal
        effect := body.bindPlayedAttack source
        graveyardTargets := some (amount, filter) }
  else none

/-- Grant each trigger whose pitch requirement was met by this payment. -/
def attackAbilitiesFromPitch (abilities : List Ability) (pitched : List CardFace) : List Ability :=
  let rec satisfies : Condition → Bool
    | .pitchedForCurrentPlay filter => pitched.any (cardFaceMatches filter)
    | .and_ first second => satisfies first && satisfies second
    | _ => false
  abilities.filterMap fun
    | .static_ (some requirement) .self_ (.grantTrigger kind condition body targets) =>
      if satisfies requirement then
        some (.triggered kind (kind == .onFirstDamageToDefendingHero) none condition { body, targets })
      else none
    | _ => none

/-- Grant additional abilities to this weapon attack when its own payment matches the printed condition. -/
def paidWeaponAttackAbilities (s : GameState) (attack : ObjId) : List Ability :=
  match (s.obj? attack).map Object.kind with
  | some (ObjectKind.attackProxy weapon _) =>
    let pitched := attackAbilitiesFromPitch (((s.objectFace? weapon).map (·.abilities)).getD []) (s.pitchedForCard attack)
    let bonus := ((weaponAttackCardDef? s weapon).bind weaponAttackEffectDef?).map (·.weaponAttackPowerIfWagered)
    pitched ++ (bonus.filter (· != 0)).toList.map (fun amount => .static_ none .self_ (.addPowerIfWagered amount))
  | _ => []

/-- Read the announced card's chosen resolution effect and any immediate on-play ability. -/
def cardAnnouncedArcaneDamage (card : CardDef) (modeIdx : Option Nat) : Bool :=
  let body := card.front.playEffect.bind fun effect =>
    match modeIdx with
    | none => some effect.body
    | some index => (effect.modes[index]?).map (·.body)
  body.any (·.hasArcaneDamage) || card.front.abilities.any fun
    | .triggered .onPlay _ _ _ effect => effect.body.hasArcaneDamage
    | _ => false

/-- Apply each eligible next-card arcane bonus or consume it on a non-arcane play if required. -/
def settleNextArcaneCardEffects (effects : List ContinuousEffect) (p : PlayerId)
    (source : ObjId) (face : CardFace) (dealsArcane : Bool) : List ContinuousEffect :=
  effects.filterMap fun effect =>
    match effect.target, effect.op with
    | .player player, .addToNextArcaneCard amount filter consumeWithoutArcane =>
      if effect.controller == p && player == p && !effect.waitsForNextTurn && cardFaceMatches filter face then
        if dealsArcane then some { effect with target := .obj source, op := .addArcaneDamageFromSource amount }
        else if consumeWithoutArcane then none else some effect
      else some effect
    | .player player, .nextArcaneCardDestroysFrozenArsenal =>
      if effect.controller == p && player == p && !effect.waitsForNextTurn && dealsArcane then
        some { effect with target := .playTrackedCard source, op := .destroyFrozenArsenalOnArcaneDamage }
      else some effect
    | _, _ => some effect

/-- Bind each first-damage bonus to the exact card whose play was paid. -/
def firstDamageBonusesForPlay (effects : List ContinuousEffect) (p : PlayerId) (source : ObjId)
    (face : CardFace) : List ReplacementEffect :=
  effects.filterMap fun effect => do
    let .addToFirstDamageOfNextCard filter amount := effect.op | none
    if effect.target == .player p && effect.controller == p &&
        !effect.waitsForNextTurn && cardFaceMatches filter face then
      some {
        id := effect.id, source := effect.source, controller := p, stage := .standard
        action := .modifyDamage (Int.ofNat amount), onlyDamageSource := some source }
    else none

/-- Whether this Go Again effect is consumed by the paid non-attack action. -/
def ContinuousEffect.appliesNextNonAttackGoAgain (effect : ContinuousEffect) (p : PlayerId)
    (face : CardFace) : Bool :=
  !effect.waitsForNextTurn &&
    match effect.target, effect.op with
    | .player player, .nextNonAttackActionGoAgain => player == p
    | .nextAttackCard filter, .grantKeyword .goAgain =>
      effect.controller == p && !filter.isWeaponAttack && cardFaceMatches filter face
    | _, _ => false

/-- Check a paid action against a grant of Go Again, including grants to any action. -/
def ContinuousEffect.appliesMatchingActionGoAgain (effect : ContinuousEffect) (p : PlayerId)
    (supertypes : List Supertype) : Bool :=
  !effect.waitsForNextTurn &&
    match effect.target, effect.op with
    | .player player, .nextActionGoAgain => player == p
    | .player player, .nextMatchingActionGoAgain matching => player == p && matching.any supertypes.contains
    | _, _ => false

/-- A reaction card triggers each link observer only for that player's first paid card (CR 5.1.10). -/
def firstReactionCardPlayTriggers (s : GameState) (player : PlayerId) : List (PendingTrigger × Bool) :=
  match s.combat.bind CombatChain.activeLink? with
  | none => []
  | some link =>
    if link.reactionCardPlayers.contains player then []
    else match link.attack with
      | none => []
      | some source =>
        matchingCardTriggers s source link.attacker link.playedFromArsenal
          (activeAttackPrintedAbilities s source) fun trigger cond =>
            trigger == .onFirstReactionCardPlay &&
              cond.all (evalCondition s link.attacker source link.playedFromArsenal)

/-- Collect opposing arena abilities once an attack reaction has been paid (CR 7.4.2a). -/
def opposingAttackReactionTriggers (s : GameState) (p : PlayerId) (isAttackReaction : Bool) :
    List (PendingTrigger × Bool) :=
  if !isAttackReaction then [] else
  (s.turnOrder.filter (· != p)).flatMap fun opponent =>
    installedCardTriggers s opponent (· == .onOpposingAttackReaction) (includeDefendingEquipment := true)

/-- Collect link-local reactions as soon as a card or ability finishes payment (CR 7.4). -/
def linkReactionPaymentTriggers (s : GameState) (player : PlayerId)
    (attackReaction defenseReaction : Bool) : List (PendingTrigger × Bool) :=
  if !attackReaction && !defenseReaction then [] else
  match s.combat.bind CombatChain.activeLink? with
  | none => []
  | some link =>
    let defending := if link.attacker != player then [] else
      link.defending.flatMap fun id =>
        if !(s.zone .combatChain).contains id || !(s.obj? id).any (!·.faceDown) then [] else
        match s.characteristics id, s.objectFace? id with
        | some chars, some face =>
          if chars.abilitiesLost then [] else
            matchingCardTriggers s id chars.controller false face.abilities fun trigger cond =>
              trigger == .onAttackerReactionWhileDefending &&
                cond.all (evalCondition s chars.controller id false)
        | _, _ => []
    let attacking := if !defenseReaction then [] else
      link.attack.toList.flatMap fun id =>
        if !(s.zone .combatChain).contains id || (s.characteristics id).any (·.abilitiesLost) then [] else
        let abilities := activeAttackPrintedAbilities s id ++ linkActiveGrantedAbilities s link ++ grantedAttackAbilities s id
        matchingCardTriggers s id link.attacker link.playedFromArsenal abilities fun trigger cond =>
          trigger == .onDefenseReactionOnAttackLink &&
            cond.all (evalCondition s link.attacker id link.playedFromArsenal)
    defending ++ attacking

/-- Record a completed attack reaction payment only on its own active attack link (CR 7.4). -/
def combatAfterPayment (s : GameState) (p : PlayerId) (isAttackReaction : Bool)
    (isReactionCard : Bool := false) (isInstantCard : Bool := false)
    (playedOrActivated : Bool := false) : Option CombatChain :=
  let reacts := playedOrActivated && s.combat.any (·.step == .reaction)
  if !isAttackReaction && !isReactionCard && !isInstantCard && !reacts then s.combat else
    s.combat.map fun chain => chain.updateActiveLink fun link =>
      let paid := if isAttackReaction && link.attacker == p then
        { link with attackReactionUsed := true, attackReactionCount := link.attackReactionCount + 1 }
        else link
      let paid := if isReactionCard then
        { paid with reactionCardPlayers := insertUnique p paid.reactionCardPlayers }
      else paid
      let paid := if reacts then
        { paid with reactionStepAnnouncements := insertUnique p paid.reactionStepAnnouncements }
      else paid
      if isInstantCard then { paid with instantCardPlayers := insertUnique p paid.instantCardPlayers }
      else paid

/-- Record cards played while an attack is queued or on the current chain link. -/
def recordChainLinkCardSupertypes (s : GameState) (p : PlayerId) (tags : List Supertype)
    (recordCard : Bool) : GameState :=
  let recordCard := recordCard && !tags.isEmpty
  let add := fun earlier => tags.foldl (fun seen tag => insertUnique (p, tag) seen) earlier
  let attack := if recordCard then (s.zone .stack).find? (isAttackLayer s) else none
  let updatedLayer := attack.bind fun id =>
    (s.layerMeta.get? id.n).map fun info =>
      let updated := { info with attackLayerCardSupertypes := add info.attackLayerCardSupertypes }
      s.layerMeta.insert id.n updated
  { s with
    layerMeta := updatedLayer.getD s.layerMeta
    combat := if recordCard && attack.isNone then
        s.combat.map fun chain => chain.updateActiveLink fun link =>
          { link with playedCardSupertypes := add link.playedCardSupertypes }
      else s.combat }

/-- Bind prepared supertypes and base power to the exact layer that consumes them (CR 5.1.10). -/
def bindNextPlayedCardCharacteristics (s : GameState) (p : PlayerId) (layer : ObjId) :
    List ContinuousEffect :=
  let played := s.objectFace? layer
  s.activeEffects.map fun effect =>
    if effect.allowsAdditionalAttackHero s p layer then { effect with target := .playTrackedCard layer }
    else if effect.waitsForNextTurn then effect else
    match effect.target, effect.op with
    | .player player, .nextPlayedCardSupertype tag =>
      if player == p then { effect with target := .playTrackedCard layer, op := .addSupertype tag }
      else effect
    | .nextAttackCard filter, .nextPlayedCardSupertype tag =>
      if effect.controller == p && played.any (cardFaceMatches filter) then
        { effect with target := .playTrackedCard layer, op := .addSupertype tag }
      else effect
    | .nextAttackCard filter, .setBasePower _
    | .nextAttackCard filter, .playedCardEntryCounter _
    | .nextAttackCard filter, .addNames _ =>
      if effect.controller == p && played.any (cardFaceMatches filter) then
        { effect with target := .playTrackedCard layer }
      else effect
    | _, _ => effect

/-- The current controller of a functional arena ability tracking a chosen opponent. -/
def arenaOpponentWatcherController (s : GameState) (source : ObjId) : Option PlayerId := do
  if !(s.locate source).any Zone.isArena || !(s.obj? source).any (!·.faceDown) then none else
  let chars ← s.characteristics source
  if chars.abilitiesLost then none else some chars.controller

/-- Queue observers of the attack's declared target before the attack resolves (CR 6.6.6). -/
def arenaOpponentAttackTriggers (s : GameState) (attacker : PlayerId) (target : AttackTarget) :
    List (PendingTrigger × Bool) :=
  s.delayedTriggers.filterMap fun trigger => do
    let .arenaOpponent opponent onTargeted := trigger.watch | none
    if attacker != opponent then none else
    let controller ← arenaOpponentWatcherController s trigger.source
    if target.defendingHero s != some controller then none else
    some ({
      id := trigger.id, source := trigger.source, controller
      sourceLki := captureLki s trigger.source controller, effect := onTargeted : PendingTrigger
    }, false)

/-- Finalize a paid layer, then stack triggers queued during play and return priority (CR 5.1.10, 6.6.6). -/
def finishPaidPlay (announced : GameState) (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
    (modeIdx : Option Nat) (rest : List Frame) (discarded : Option CardFace := none)
    (boostPaid : Option Bool := none) (boostBanished : List CardFace := [])
    (revealedHandCost : Bool := false) (discardEvents : List Event := []) : GameState :=
  let isCard := (announced.obj? layerId).any (·.kind.isCard)
  let activeEffects := if isCard then bindNextPlayedCardCharacteristics announced p layerId
    else announced.activeEffects
  let current := { announced with activeEffects }
  let face := if isCard then current.characteristics layerId else none
  let playedAura := face.any (·.subtypes.contains .aura)
  let tags := (face.map (·.supertypes)).getD []
  let nonAttackTags :=
    if face.any (fun chars => chars.types.contains .action && !chars.subtypes.contains .attack) then
      tags.map (fun tag => (p, tag, layerId))
    else []
  let s := { current with
    auraActivityThisTurn := if playedAura then insertUnique p current.auraActivityThisTurn else current.auraActivityThisTurn
    supertypesPlayedThisTurn := tags.foldl (fun seen tag => insertUnique (p, tag) seen) current.supertypesPlayedThisTurn
    nonAttackActionSupertypesThisTurn := nonAttackTags ++ current.nonAttackActionSupertypesThisTurn }
  let card := s.cardDefOf? layerId
  let proxySource := (s.obj? layerId).bind fun obj =>
    match obj.kind with
    | .attackProxy source _ => some source
    | _ => none
  let isAction := proxySource.isSome || card.any (fun c => c.front.hasType .action)
  let isAttack := proxySource.isSome || card.any (fun c => c.front.hasSubtype .attack)
  let firstAttacks := if !isAttack then s.firstAttacksTargetingThisTurn else
    (attackRecipientsForPayment s p layerId).foldl (fun history target =>
      match target with
      | .hero hero => { s with firstAttacksTargetingThisTurn := history }.firstAttackTargetsIncluding hero layerId
      | _ => history) s.firstAttacksTargetingThisTurn
  let s := { s with firstAttacksTargetingThisTurn := firstAttacks }
  let s := recordChainLinkCardSupertypes s p tags (isCard && !isAttack)
  let hasBoostGoAgain := boostPaid.getD false && layerCanGainGoAgain s layerId p
  let nonAttack := card.any (fun c => c.front.hasType .action && !c.front.hasSubtype .attack)
  let actionTags := (proxySource.bind s.characteristics).map (·.supertypes) |>.getD tags
  let matchesAction (effect : ContinuousEffect) : Bool :=
    isAction && effect.appliesMatchingActionGoAgain p actionTags
  let consumesGoAgain (effect : ContinuousEffect) : Bool :=
    matchesAction effect ||
      (nonAttack && card.any (fun c => effect.appliesNextNonAttackGoAgain p (announcedFace s layerId c.front)))
  let grantedGoAgain := s.activeEffects.any consumesGoAgain
  let typeGoAgain := s.activeEffects.any fun effect =>
    effect.target == .player p && !effect.waitsForNextTurn &&
      match effect.op with
      | .cardTypePlayGoAgain kind => face.any (·.types.contains kind)
      | _ => false
  let fromGraveyard := (s.layerMeta.get? layerId.n).any (·.fromGraveyard)
  let wateryGravePlay := fromGraveyard && (s.characteristics layerId).any (·.keywords.contains .wateryGrave)
  let firstWateryGravePlay := wateryGravePlay && !s.playedWateryGraveFromGraveyardThisTurn.contains p
  let hasGoAgain :=
    (card.any (fun c => c.front.keywords.contains .goAgain) || hasBoostGoAgain || grantedGoAgain || typeGoAgain) &&
    !isAttack && s.active == some p && layerCanGainGoAgain s layerId p
  let modeOnAttack : Option Effect := do
    let effect ← card.bind (·.front.playEffect)
    let index ← modeIdx
    let mode ← effect.modes[index]?
    mode.onAttack
  let singleFusion := if revealedHandCost then
      match card.bind (·.front.playEffect) with
      | some { extraCosts := [{ cost := .singleFusion talent, optional := true, cond := none }], .. } =>
        some talent
      | _ => none
    else none
  let info : LayerInfo :=
    { controller := p
      fromArsenal := fromArsenal
      fromHand := (s.layerMeta.get? layerId.n).any (·.fromHand)
      playedAsInstant := (s.layerMeta.get? layerId.n).any (·.playedAsInstant)
      instantTimingGrant := (s.layerMeta.get? layerId.n).bind (·.instantTimingGrant)
      deckTopPlayGrant := (s.layerMeta.get? layerId.n).bind (·.deckTopPlayGrant)
      faceUpFromArsenal := (s.layerMeta.get? layerId.n).any (·.faceUpFromArsenal)
      fromBanished := (s.layerMeta.get? layerId.n).any (·.fromBanished)
      fromGraveyard
      firstWateryGravePlay
      paidChainLink := ((s.combat.bind CombatChain.activeLink?).map (·.linkId.n)).getD 0
      modeIdx := modeIdx
      countedModeCount := (s.layerMeta.get? layerId.n).bind (·.countedModeCount)
      countedModeIndices := ((s.layerMeta.get? layerId.n).map (·.countedModeIndices)).getD []
      countedModeTargets := ((s.layerMeta.get? layerId.n).map (·.countedModeTargets)).getD []
      orderedPlayModes := ((s.layerMeta.get? layerId.n).map (·.orderedPlayModes)).getD []
      banishedPlayGroup := (s.layerMeta.get? layerId.n).bind (·.banishedPlayGroup)
      heroTarget := (s.layerMeta.get? layerId.n).bind (·.heroTarget)
      secondHeroTarget := (s.layerMeta.get? layerId.n).bind (·.secondHeroTarget)
      attackRecipient := (s.layerMeta.get? layerId.n).bind (·.attackRecipient)
      additionalAttackRecipients := ((s.layerMeta.get? layerId.n).map (·.additionalAttackRecipients)).getD []
      attackTargetsExplicit := (s.layerMeta.get? layerId.n).any (·.attackTargetsExplicit)
      attackTarget := (s.layerMeta.get? layerId.n).bind (·.attackTarget)
      weaponTarget := (s.layerMeta.get? layerId.n).bind (·.weaponTarget)
      playObjectTarget := (s.layerMeta.get? layerId.n).bind (·.playObjectTarget)
      secondPlayObjectTarget := (s.layerMeta.get? layerId.n).bind (·.secondPlayObjectTarget)
      playStackTargetController := (s.layerMeta.get? layerId.n).bind (·.playStackTargetController)
      declaredPublicPlayTargets := ((s.layerMeta.get? layerId.n).map (·.declaredPublicPlayTargets)).getD []
      playGraveyardTargets := ((s.layerMeta.get? layerId.n).map (·.playGraveyardTargets)).getD []
      playLivingTargets := ((s.layerMeta.get? layerId.n).map (·.playLivingTargets)).getD []
      playControlledTargets := ((s.layerMeta.get? layerId.n).map (·.playControlledTargets)).getD []
      runeGated := (s.layerMeta.get? layerId.n).any (·.runeGated)
      variableResources := (s.layerMeta.get? layerId.n).bind (·.variableResources)
      additionalCostPaid := boostPaid.isSome || (s.layerMeta.get? layerId.n).any
        (fun info => info.payAdditionalResources || info.additionalCostPaid ||
          info.variableResources.isSome || (revealedHandCost && info.optionalRevealCost.isSome))
      resourceAlternativePaid := (s.layerMeta.get? layerId.n).any fun info =>
        info.permanentResourceAlternative.isSome || info.counterResourceAlternative.isSome ||
          ((card.bind (·.front.playEffect)).bind (·.discardInsteadOfResources)).any
            (fun filter => info.optionalDiscardCost == some filter)
      permanentsDestroyedForPlay := ((s.layerMeta.get? layerId.n).map (·.permanentsDestroyedForPlay)).getD []
      cardsScrapped := ((s.layerMeta.get? layerId.n).map (·.cardsScrapped)).getD 0
      fusedTalents := singleFusion.map (· :: []) |>.getD
        (((s.layerMeta.get? layerId.n).map (·.fusedTalents)).getD [])
      chargedColor := (s.layerMeta.get? layerId.n).bind (·.chargedColor)
      chargedForPlay := (s.layerMeta.get? layerId.n).any (·.chargedForPlay)
      chargedCards := ((s.layerMeta.get? layerId.n).map (·.chargedCards)).getD []
      discardedForPlay := discarded
      boostBanishedForPlay := boostBanished
      pitchedForPlay := ((s.layerMeta.get? layerId.n).map (·.pitchedForPlay)).getD []
      effectCostBanished := ((s.layerMeta.get? layerId.n).map (·.effectCostBanished)).getD []
      effectCostBanishedIds := ((s.layerMeta.get? layerId.n).map (·.effectCostBanishedIds)).getD []
      attackPowerBonus := ((s.layerMeta.get? layerId.n).map (·.attackPowerBonus)).getD 0
      attackPowerGains := ((s.layerMeta.get? layerId.n).map (·.attackPowerGains)).getD 0
      attackOwnOrReactionPowerGains := ((s.layerMeta.get? layerId.n).map (·.attackOwnOrReactionPowerGains)).getD 0
      attackKeywords := if isAttack &&
          (hasBoostGoAgain || ((grantedGoAgain || typeGoAgain) && layerCanGainGoAgain s layerId p)) then [.goAgain] else []
      attackAbilities :=
        (modeOnAttack.map fun body => Ability.triggered .onAttack false none none { body := body }).toList ++
          (if isCard then
            attackAbilitiesFromPitch ((card.map (·.front.abilities)).getD []) (s.pitchedForCard layerId)
          else paidWeaponAttackAbilities s layerId)
      attackPowerAbilities := ((s.layerMeta.get? layerId.n).map (·.attackPowerAbilities)).getD []
      attackPowerAbilityOrigins := ((s.layerMeta.get? layerId.n).map (·.attackPowerAbilityOrigins)).getD []
      goAgain := hasGoAgain }
  let (updatedInfo, remainingEffects) := consumeNextAttackEffects s layerId { info with nextAttackEffectsConsumed := true }
  let usedNamedDiscounts := (namedHeroAttackDiscounts s p layerId).map Prod.fst
  let remainingEffects := remainingEffects.filter fun effect =>
    !usedNamedDiscounts.contains effect.id &&
      (s.combat.isNone || effect.cardPlayOrActivationDiscount p actionTags == 0) &&
      (proxySource.isNone || effect.nextActivationDiscount p
        ((proxySource.bind s.characteristics).map (·.subtypes) |>.getD []) == 0)
  -- An origin permission is spent only if it authorized this play.
  let remainingEffects := if isCard then remainingEffects.filterMap fun effect =>
    match effect.target with
    | .cardPlaysBy _ _ true | .nextDefendingHeroPlay _ =>
      if effect.op != .allowOneBanishedPlay && card.any (fun played => effect.appliesCardPlayCost s p played.front) then
        effect.afterUse?
      else some effect
    | _ => some effect
    else remainingEffects
  let firstDamageBonuses :=
    if isCard then card.toList.flatMap fun played =>
      firstDamageBonusesForPlay remainingEffects p layerId (announcedFace s layerId played.front)
    else []
  let remainingEffects := remainingEffects.filter fun effect =>
    !(firstDamageBonuses.any (·.id == effect.id))
  let dealsArcane := card.any (cardAnnouncedArcaneDamage · modeIdx)
  let remainingEffects := if isCard then
      (card.map fun played => settleNextArcaneCardEffects remainingEffects p layerId
        (announcedFace s layerId played.front) dealsArcane).getD remainingEffects
    else remainingEffects
  let instantTimingLink := if updatedInfo.playedAsInstant then
    (s.combat.bind CombatChain.activeLink?).map (·.linkId) else none
  let remainingEffects := remainingEffects.filterMap fun effect =>
    if card.any (fun c => effect.appliesInstantTiming p c.front
        (if fromArsenal then some layerId else none) instantTimingLink (consume := true)) then
      match effect.op with
      | .nextCardAsInstant _ (bonus + 1) _ _ =>
        if dealsArcane then
          some { effect with target := .obj layerId, op := .addArcaneDamageFromSource (bonus + 1) }
        else none
      | .nextCardAsInstantWithEntryCounter _ counter =>
        if updatedInfo.instantTimingGrant == some effect.id then
          some { effect with target := .playTrackedCard layerId, op := .playedCardEntryCounter counter }
        else none
      | _ => none
    else some effect
  let remainingEffects := if grantedGoAgain then
    remainingEffects.filter (fun effect => !consumesGoAgain effect)
    else remainingEffects
  let remainingEffects := if isAction then effectsAfterPayingAction remainingEffects p
    else remainingEffects
  let waived := (s.layerMeta.get? layerId.n).any (·.waivesBaseResources)
  let groupUsed := if waived || updatedInfo.runeGated then none else updatedInfo.banishedPlayGroup
  let remainingEffects := remainingEffects.filter fun effect =>
    effect.op != .allowOneBanishedPlay || groupUsed != some effect.source || effect.controller != p
  let graveyardGrant := if !fromGraveyard || wateryGravePlay then none else
    (s.objectFace? layerId).bind fun played =>
      (remainingEffects.find? (fun effect => effect.matchesGraveyardPlay p played)).map (·.id)
  let remainingEffects := graveyardGrant.map (fun id => remainingEffects.filter (·.id != id)) |>.getD remainingEffects
  let activation := paidWeaponActivation? s layerId
  let effects := match activation with
    | some (weapon, index) =>
      let uses := s.activatedThisTurn.count (weapon, index)
      let permitted := weaponAttackLimit s remainingEffects p weapon
      if permitted ≤ uses then
        remainingEffects.eraseP (fun (effect : ContinuousEffect) => effect.allowsWeaponAttack p weapon)
      else remainingEffects
    | none => remainingEffects
  let fusedTalentsThisTurn := updatedInfo.fusedTalents.foldl
    (fun seen talent => insertUnique (p, talent) seen) s.fusedTalentsThisTurn
  let s := { s with
    layerMeta := s.layerMeta.insert layerId.n updatedInfo, fusedTalentsThisTurn
    usedBanishedPlaySources := groupUsed.elim s.usedBanishedPlaySources (insertUnique · s.usedBanishedPlaySources) }
  let paidActionCost := card.bind fun definition =>
    if definition.front.hasType .action then
      definition.front.cost.map fun asset =>
        asset.resources + definition.front.xCostFactor * updatedInfo.variableResources.getD 0
    else none
  let activeLink := (s.combat.bind CombatChain.activeLink?).map (·.linkId)
  let (firing, waiting) := s.delayedTriggers.partition fun trigger =>
    trigger.controller == p &&
      match trigger.watch with
      | .nextActionCardThisTurn turn minCost =>
        turn == s.turn && paidActionCost.any (fun cost => decide (minCost ≤ cost))
      | .nextInstantCardThisLink turn link _ =>
        turn == s.turn && activeLink == some link && face.any (·.types.contains .instant)
      | .nextTalentFusionThisTurn turn talent =>
        turn == s.turn && updatedInfo.fusedTalents.contains talent
      | .nextBanishedCardThisTurn turn filter =>
        turn == s.turn && updatedInfo.fromBanished &&
          card.any (fun definition => cardFaceMatches filter (announcedFace s layerId definition.front))
      | _ => false
  let recurring := waiting.filter fun trigger =>
    match trigger.watch with
    | .actionCardThroughNextTurn hero _ => hero == p && face.any (·.types.contains .action)
    | .matchingCardThisTurn turn filter =>
      turn == s.turn && trigger.controller == p && isCard &&
        card.any (fun definition => cardFaceMatches filter (announcedFace s layerId definition.front))
    | _ => false
  let delayed := (firing ++ recurring).map fun trigger =>
    let effect := match trigger.watch with
      | .matchingCardThisTurn .. => trigger.effect.bindPlayedAttack layerId
      | _ => trigger.effect
    let auraTarget : Option (Option PlayerId × TargetSpec) := match trigger.watch with
      | .nextInstantCardThisLink _ _ (some filter) =>
        some (none, { kind := .anyAura, filter := filter })
      | _ => none
    ({ id := trigger.id, source := trigger.source
       sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
       controller := trigger.controller, effect, auraTarget : PendingTrigger }, false)
  let newTriggers := playedCardTriggers s layerId p fromArsenal ++
    (variablePaymentTrigger s p layerId fromArsenal).toList ++ arenaAttackPlayTriggers s layerId p
  let attackReaction := card.any (fun definition => definition.front.hasType .attackReaction)
  let defenseReaction := card.any (fun definition => definition.front.hasType .defenseReaction)
  let reaction := attackReaction || defenseReaction
  let instant := (s.obj? layerId).any (·.kind.isCard) &&
    (s.characteristics layerId).any (·.types.contains .instant)
  let reactionTriggers := if reaction then firstReactionCardPlayTriggers s p else []
  let fusionTriggers := if updatedInfo.fusedTalents.isEmpty then [] else
    installedCardTriggers s p fun
      | .onTalentFusion talent => updatedInfo.fusedTalents.contains talent
      | _ => false
  let costTriggers := if discardEvents.isEmpty then [] else
    (s.objectFace? layerId).toList.flatMap fun printed =>
      let paid := face.elim printed fun live =>
        { printed with types := live.types, subtypes := live.subtypes, supertypes := live.supertypes }
      cardPaymentDiscardTriggers s p paid discardEvents
  let playedPower (_ : Unit) : Option Int :=
    if !isCard then none else
      let withEffects := { s with activeEffects := effects }
      (withEffects.characteristics layerId).bind fun live =>
        live.power.map (· + if live.fixedCombatValues then 0 else updatedInfo.attackPowerBonus)
  let attackTargetTriggers := if isAttack then
    (attackRecipientsForPayment s p layerId).flatMap (arenaOpponentAttackTriggers s p) else []
  let timingDraw := updatedInfo.instantTimingGrant.toList.flatMap fun grantId =>
    (s.activeEffects.find? (·.id == grantId)).toList.filterMap fun effect =>
      match effect.op with
      | .nextCardAsInstant _ _ _ true =>
        some ({
          id := 0, source := effect.source, controller := p
          sourceLki := captureLki s effect.source p
          effect := .prim (.draw .controller (.const 1)) : PendingTrigger }, false)
      | _ => none
  let queued := queueCardTriggers s
    (newTriggers.map (·, false) ++ attackTargetTriggers ++
      installedCardPlayTriggers s layerId p dealsArcane current.supertypesPlayedThisTurn playedPower ++ delayed ++
      reactionTriggers ++ opposingAttackReactionTriggers s p attackReaction ++
      linkReactionPaymentTriggers s p attackReaction defenseReaction ++ costTriggers ++ fusionTriggers ++ timingDraw)
  let permissions := (card.bind (·.front.playEffect)).toList.flatMap fun definition =>
    definition.playOnePaidBanishment.toList.flatMap fun (filter, minimum) =>
      if (s.characteristics layerId).any (·.abilitiesLost) ||
          (updatedInfo.effectCostBanished.countP (cardFaceMatches filter)) < minimum then []
      else
        let eligible := updatedInfo.effectCostBanishedIds.filter (s.faceUpBanishedContents p).contains
        eligible.zipIdx.map fun (id, index) =>
          let timestamp := queued.nextTimestamp + index
          { id := timestamp, source := layerId, controller := p, target := .obj id,
            op := .allowOneBanishedPlay, duration := .thisTurn, timestamp := ⟨timestamp⟩ : ContinuousEffect }
  let flush := if queued.pendingTriggers.isEmpty then [] else [.flushTriggers]
  let colors := face.toList.flatMap fun chars => (chars.color.toList ++ chars.extraColors).eraseDups
  { s with
    combat := combatAfterPayment s p attackReaction reaction instant isCard
    layerMeta := recordReplicatedChainFaces s s.layerMeta layerId
    activeEffects := effects ++ permissions
    activeReplacements := s.activeReplacements ++ firstDamageBonuses
    pendingTriggers := queued.pendingTriggers
    delayedTriggers := waiting
    nextTimestamp := queued.nextTimestamp + permissions.length
    triggeredThisTurn := queued.triggeredThisTurn
    playRollback := none
    activatedThisTurn := s.activatedThisTurn ++ activation.toList ++
      updatedInfo.deckTopPlayGrant.toList.map (fun grant => (grant.source, grant.abilityIndex))
    paidAbilityActivationsThisTurn := if proxySource.isSome then insertUnique p s.paidAbilityActivationsThisTurn
      else s.paidAbilityActivationsThisTurn
    abilityActivationsThisTurn := if proxySource.isSome then p :: s.abilityActivationsThisTurn
      else s.abilityActivationsThisTurn
    paidWeaponAttackNamesThisTurn := (proxySource.toList.flatMap fun id =>
      ((attackActivationFace? s id).filter (·.hasType .weapon)).toList.flatMap fun weapon =>
        weapon.names.filterMap fun name => if name.isEmpty then none else some (p, name)) ++
      s.paidWeaponAttackNamesThisTurn
    nonAttackActionsThisTurn := if nonAttack then p :: s.nonAttackActionsThisTurn else s.nonAttackActionsThisTurn
    tookActionThisTurn := if isAction && !updatedInfo.playedAsInstant then
        insertUnique p s.tookActionThisTurn else s.tookActionThisTurn
    playedWateryGraveFromGraveyardThisTurn := if wateryGravePlay then
      insertUnique p s.playedWateryGraveFromGraveyardThisTurn else s.playedWateryGraveFromGraveyardThisTurn
    playedFromBanishmentThisTurn := if isCard && updatedInfo.fromBanished then
      insertUnique p s.playedFromBanishmentThisTurn else s.playedFromBanishmentThisTurn
    attackActionCardsPlayedThisTurn := if isAttack && card.any (fun c => c.front.hasType .action) then
      p :: s.attackActionCardsPlayedThisTurn else s.attackActionCardsPlayedThisTurn
    boostCardsPlayedThisTurn := if isCard && face.any (·.keywords.contains .boost) then
      p :: s.boostCardsPlayedThisTurn else s.boostCardsPlayedThisTurn
    bloodDebtCardsPlayedThisTurn := if face.any (·.keywords.contains .bloodDebt) then
      p :: s.bloodDebtCardsPlayedThisTurn else s.bloodDebtCardsPlayedThisTurn
    cardNamesPlayedThisTurn := (s.objectFace? layerId).toList.flatMap
      (fun face => face.names.map (p, ·)) ++ s.cardNamesPlayedThisTurn
    cardColorsPlayedThisTurn := colors.map (fun c => (p, c, layerId)) ++ s.cardColorsPlayedThisTurn
    cardPlaysThisTurn := (face.toList.map (fun chars =>
      let printed := (chars.baseCost.map (·.resources)).getD 0
      let x := updatedInfo.variableResources.getD 0 * ((card.map (·.front.xCostFactor)).getD 0)
      {
        player := p, object := layerId, names := chars.allNames, types := chars.types, subtypes := chars.subtypes
        supertypes := chars.supertypes, baseResourceCost := printed + x
        basePower := chars.basePower
        keywords := if chars.abilitiesLost then [] else chars.keywords
        arcaneEffect := dealsArcane })) ++
      s.cardPlaysThisTurn
    pending := flush ++ (.priority p 0 :: rest) }

/-- Pay a declared life cost as the last payment step, before the layer can receive priority. -/
def finishPaidPlayWithLife (announced poolPaid : GameState) (p : PlayerId) (layerId : ObjId)
    (fromArsenal : Bool) (modeIdx : Option Nat) (amount : Nat) (rest : List Frame) :
    GameState × List Event :=
  if amount == 0 then (finishPaidPlay poolPaid p layerId fromArsenal modeIdx rest, [])
  else if Int.ofNat amount > poolPaid.lifeOf p then (rollbackPlay announced rest, [])
  else
    let paid := poolPaid.loseLife p amount
    let queued := queueCardTriggers paid (ownTurnLifeLossTriggers paid p amount)
    let finished := finishPaidPlay queued p layerId fromArsenal modeIdx rest
    ({ finished with pending := .gameStateProcess :: finished.pending }, [.lifeLost p amount])

/-- The actual outcome of one or more declared Boost costs. -/
structure BoostOutcome where
  /-- State after making the banishments and recording all triggers. -/
  state : GameState
  /-- Whether a Boost was paid, and if any such cost granted Go Again. -/
  paid : Option Bool := none
  /-- The faces of cards banished by this specific play. -/
  faces : List CardFace := []
  /-- Events from the paid costs in order. -/
  events : List Event := []

/-- Settle one Boost cost and record its triggers in the state at that event (CR 8.3.9). -/
def paySingleBoost (s : GameState) (p : PlayerId) (layerId : ObjId) : BoostOutcome :=
  let (boosted, goAgain, events) := applyBoost s p false
  let paid := if events.isEmpty then none else some goAgain
  let banishedId := events.findSome? fun
    | .banished _ id false _ => some id
    | _ => none
  let boostBanished := (banishedId.bind boosted.objectFace?).toList
  let banishedTriggers := banishedId.toList.flatMap fun id =>
    let abilities := ((boosted.objectFace? id).map (·.abilities)).getD []
    if (boosted.characteristics id).any (fun chars => !chars.abilitiesLost) then
      matchingCardTriggers boosted id p false abilities fun trigger condition =>
        trigger == .onBanishedForBoost && condition.all (evalCondition boosted p id false)
    else []
  let (install, waiting) := boosted.delayedTriggers.partition fun trigger =>
    trigger.controller == p && match trigger.watch with
    | .nextBoostBanishThisTurn turn filter => turn == boosted.turn && boostBanished.any (cardFaceMatches filter)
    | _ => false
  let installedBanish := banishedId.toList.flatMap fun id => install.map fun trigger =>
    ({ id := trigger.id, source := trigger.source, controller := trigger.controller
       sourceLki := trigger.sourceLki.getD (captureLki boosted trigger.source p)
       effect := .prim (.installBanishedEventCard (some id)) : PendingTrigger }, false)
  let delayed := waiting.filterMap fun trigger =>
    if paid.isSome && trigger.controller == p && trigger.watch == .boostThisTurn boosted.turn then
      let pending : PendingTrigger :=
        { id := trigger.id
          source := trigger.source
          sourceLki := trigger.sourceLki.getD (captureLki boosted trigger.source p)
          controller := p
          effect := trigger.effect }
      some (pending, false)
    else none
  let installed := if paid.isSome then
    let all := installedCardTriggers boosted p (· == .onBoost)
    let fromBanish := banishedId.toList.flatMap fun id =>
      (installedCardTriggers boosted p (fun
        | .onBoostBanishMatching filter => boostBanished.any (cardFaceMatches filter)
        | _ => false) (includeDefendingEquipment := true)).map fun (trigger, once) =>
          let effect := match trigger.effect with
            | .prim (.equipmentOperation (.attachBoostBanishedCard none)) =>
              .prim (.equipmentOperation (.attachBoostBanishedCard (some id)))
            | other => other
          ({ trigger with effect }, once)
    let forAttack := if matchesPublicCombatCard boosted .attackAction layerId true then
      (installedCardTriggers boosted p (· == .onBoostAttack)).map fun (trigger, once) =>
        ({ trigger with effect := trigger.effect.bindPlayedAttack layerId }, once)
      else []
    all ++ fromBanish ++ forAttack
    else []
  let banishment := events.flatMap fun event =>
    banishedCardTriggers boosted events event ++ deckBanishTriggers boosted event ++ chosenNameBanishTriggers boosted event
  let queued := queueCardTriggers { boosted with delayedTriggers := waiting }
    (delayed ++ installedBanish ++ installed ++ banishedTriggers ++ banishment)
  { state := queued, paid, faces := boostBanished, events }

/-- Settle each independently declared Boost before the card is considered played. -/
def payDeclaredBoosts (p : PlayerId) (layerId : ObjId) : Nat → GameState → BoostOutcome
  | 0, s => { state := s }
  | n + 1, s =>
    let first := paySingleBoost s p layerId
    let later := payDeclaredBoosts p layerId n first.state
    let paid := if first.paid.isNone && later.paid.isNone then none
      else some (first.paid.getD false || later.paid.getD false)
    { state := later.state, paid, faces := first.faces ++ later.faces,
      events := first.events ++ later.events }

/-- Paying one Boost preserves board invariants and the physical card pool. -/
theorem paySingleBoost_inv {s : GameState} (p : PlayerId) (layerId : ObjId) (hwf : s.WF) (hok : s.OwnerOk) :
    let next := (paySingleBoost s p layerId).state
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧
      next.config = s.config ∧ next.playRollback = s.playRollback := by
  obtain ⟨hw, ho, hp, hc, hr⟩ := applyBoost_inv hwf hok p false
  exact ⟨GameState.WF.congr hw rfl rfl rfl rfl, GameState.OwnerOk.congr ho rfl rfl, hp, hc, hr⟩

/-- Paying several Boost costs preserves the same board invariants. -/
theorem payDeclaredBoosts_inv {s : GameState} (p : PlayerId) (layerId : ObjId) (count : Nat)
    (hwf : s.WF) (hok : s.OwnerOk) :
    let next := (payDeclaredBoosts p layerId count s).state
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧
      next.config = s.config ∧ next.playRollback = s.playRollback := by
  induction count generalizing s with
  | zero => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hw, ho, hp, hc, hr⟩ := paySingleBoost_inv p layerId hwf hok
    obtain ⟨hwn, hon, hpn, hcn, hrn⟩ := ih hw ho
    exact ⟨hwn, hon, hpn.trans hp, hcn.trans hc, hrn.trans hr⟩

/-- Paying several Boost costs preserves tournament and outcome metadata. -/
theorem payDeclaredBoosts_ttr (p : PlayerId) (layerId : ObjId) (count : Nat) (s : GameState) :
    let next := (payDeclaredBoosts p layerId count s).state
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  induction count generalizing s with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    let first := (paySingleBoost s p layerId).state
    have singleTurn : first.turn = s.turn := (applyBoost_ttr s p false).1
    have singleTournament : first.tournament = s.tournament := (applyBoost_ttr s p false).2.1
    have singleResult : first.result = s.result := (applyBoost_ttr s p false).2.2
    obtain ⟨turn, tournament, result⟩ := ih first
    exact ⟨turn.trans singleTurn, tournament.trans singleTournament, result.trans singleResult⟩

/-- Boost banishments do not change players' asset pools. -/
theorem payDeclaredBoosts_pools (p : PlayerId) (layerId : ObjId) (count : Nat) (s : GameState) :
    (payDeclaredBoosts p layerId count s).state.pools = s.pools := by
  induction count generalizing s with
  | zero => rfl
  | succ n ih =>
    let first := (paySingleBoost s p layerId).state
    have single : first.pools = s.pools := applyBoost_pools s p false
    exact (ih first).trans single

/-- Pay the declared Boost costs before returning priority (CR 5.1.9, 8.3.9). -/
def finishBoostedPlay (s : GameState) (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
    (modeIdx : Option Nat) (rest : List Frame) : GameState × List Event :=
  let count := ((s.layerMeta.get? layerId.n).map (·.boostsChosen)).getD 0
  let paid := payDeclaredBoosts p layerId count s
  (finishPaidPlay paid.state p layerId fromArsenal modeIdx rest none paid.paid paid.faces, paid.events)

/-- The declarations and payment for a supported activated ability (CR 5.2.2). -/
structure ActivationPlan where
  /-- Source and additional costs fixed at declaration. -/
  payment : ActivationPayment
  /-- Assets the controller must pay before activating. -/
  cost : AssetCost
  /-- Whether its layer grants Go Again on resolution. -/
  goAgain : Bool
  /-- Resolution effect stored on the activated layer. -/
  body : Effect
  /-- Required target and its resolution-time eligibility filter. -/
  target : Option (TargetSpec × ObjId)
  /-- Declared graveyard targets and their independent eligibility filters. -/
  graveyardTargets : List (TargetSpec × ObjId)
  /-- Number of differently named banished actions to declare before paying assets. -/
  banishedActionTargetCount : Option Nat
  /-- Independent instructions left after losing the declared target. -/
  invalidTargetEffect : Option Effect

/-- Public zones that can contain an action card targeted by an activation (CR 1.8.5a). -/
def activationTargetZones (s : GameState) : List Zone :=
  .stack :: activationArenaZones s

/-- Public hero objects eligible as targets for an activated ability. -/
def activationHeroTargetIds (s : GameState) : List ObjId :=
  s.turnOrder.flatMap (fun hero => s.zone (.player hero .hero))

/-- The living hero represented by a declared activation target. -/
def activationHeroTarget? (s : GameState) (id : ObjId) : Option PlayerId :=
  s.turnOrder.find? (fun hero => (s.zone (.player hero .hero)).contains id)

/-- Check a card on the link of a specific attack, including links that are no longer active. -/
def matchingDefenderOnAttack (s : GameState) (source id : ObjId) (filter : CardFilter) : Bool :=
  let chainCards := s.zone .combatChain
  chainCards.contains source && chainCards.contains id &&
    s.combat.any (fun chain => chain.links.any fun link =>
      link.attack == some source && link.defending.contains id) &&
    (s.obj? id).any (fun card => !card.faceDown && card.kind.cardId?.isSome) &&
    match s.objectFace? id, s.characteristics id with
    | some face, some live => cardFaceMatches filter { face with
        name := live.name, splitNames := live.names, types := live.types, subtypes := live.subtypes, supertypes := live.supertypes
        keywords := live.keywords, cost := live.baseCost, power := live.power, defense := live.defense }
    | _, _ => false

/-- A defender still on a link whose live attack is controlled by the activating player. -/
def matchesControlledAttackDefender (s : GameState) (p : PlayerId) (minimum : Int)
    (id : ObjId) : Bool :=
  (s.zone .combatChain).contains id &&
    s.combat.any fun chain => chain.links.any fun link =>
      liveAttackController s link == p && link.defending.contains id && linkAttackExists s link &&
        decide (minimum ≤ linkBasePower s link)

/-- Check a declared graveyard target against its public location and card filter (CR 1.8). -/
def matchesActivationGraveyardTarget (s : GameState) (p : PlayerId) (spec : TargetSpec)
    (id : ObjId) : Bool :=
  (s.zone (.player p .graveyard)).contains id &&
    (s.obj? id).any (fun object => object.kind.isCard && !object.faceDown) &&
    (s.objectFace? id).any (cardFaceMatches spec.filter)

/-- Check whether a hero has completed at least two card plays with the same name this turn. -/
def heroRepeatedCardName (s : GameState) (hero : PlayerId) : Bool :=
  s.cardNamesPlayedThisTurn.any fun (player, name) =>
    player == hero && 2 ≤ s.cardNamesPlayedThisTurn.count (hero, name)

/-- Check an activation's public target (CR 1.8.5, 5.2.2b). -/
def matchesActivationTarget (s : GameState) (p : PlayerId) (spec : TargetSpec) (id : ObjId) : Bool :=
  let matchesFace (types : CardType) (subtypes : Option Subtype)
      (controller : Option PlayerId := none) : Bool :=
    (s.obj? id).any (fun object => !object.faceDown && object.kind.cardId?.isSome) &&
      match s.objectFace? id, s.characteristics id with
      | some face, some chars =>
        controller.all (· == chars.controller) && chars.types.contains types &&
          subtypes.all chars.subtypes.contains &&
          cardFaceMatches spec.filter { face with
            types := chars.types, subtypes := chars.subtypes, keywords := chars.keywords,
            supertypes := chars.supertypes, cost := chars.baseCost, power := chars.basePower }
      | _, _ => false
  if spec.controlledByDeclarer && !(s.characteristics id).any (·.controller == p) then false else
  match spec.kind with
  | .publicDamageSource => (publicDamageSources s).contains id
  | .activeAttackingCard => matchingActiveAttackingCard? s spec.filter == some id
  | .attackTargetingYou => (attackCardsTargetingHero s p spec.filter).contains id
  | .activeControlledAttackAction =>
    (s.zone .combatChain).contains id && matchesFace .action (some .attack) (some p) &&
      (unresolvedActiveLink? s).any fun link => link.attack == some id || link.defending.contains id
  | .attackTargetingHeroName name =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.targetsHero && heroNamed s link.defender name &&
        matchingActiveAttack s link { spec with kind := .anyAttack } == some id
  | .weaponAttack | .anyAttack =>
    (s.combat.bind CombatChain.activeLink?).any fun link => matchingActiveAttack s link spec == some id
  | .wageringAttack =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.pendingWagers.any (·.attack == id) &&
        matchingActiveAttack s link { spec with kind := .anyAttack } == some id
  | .attackAboveBasePower =>
    (attacksAboveBasePower s).contains id && (spec.filter == .any || matchesAttackOnChainOrQueue s id spec.filter)
  | .attackMatching filters sourceFilters =>
    let sourceMatches := (s.obj? id).any fun object =>
      match object.kind with
      | .attackProxy origin _ =>
        sourceFilters.any (fun filter => matchesPublicCombatCard s filter origin (includeTokens := true))
      | _ => false
    filters.any (matchesAttackOnChainOrQueue s id) ||
      (matchesAttackOnChainOrQueue s id .any && sourceMatches)
  | .attackAction => ((activationTargetZones s).flatMap s.zone).contains id && matchesFace .action (some .attack)
  | .actionCard => ((activationTargetZones s).flatMap s.zone).contains id && matchesFace .action none
  | .ownEquippedFaceDown => spec.filter == .any && s.isEquippedFaceDownEquipment p id
  | .weapon holder =>
    ((activationArenaZones s).flatMap s.zone).contains id &&
      matchesFace .weapon none (some (evalPlayerRef s p holder))
  | .anyWeapon => ((activationArenaZones s).flatMap s.zone).contains id && matchesFace .weapon none
  | .anyPermanent => (destructionCandidates s spec.filter).contains id
  | .opposingPermanent =>
    (destructionCandidates s spec.filter).contains id &&
      (s.characteristics id).any (fun chars => !chars.types.contains .hero && chars.controller != p)
  | .permanent holder => (permanentDestructionChoices s (evalPlayerRef s p holder) spec.filter).contains id
  | .dagger who offLink =>
    spec.filter == .any && controlsDagger s (evalPlayerRef s p who) id offLink
  | .hero => spec.filter == .any && (activationHeroTarget? s id).isSome
  | .heroWithName name => spec.filter == .any && (activationHeroTarget? s id).any (heroNamed s · name)
  | .livingCard _ => (livingTargetChoices s p spec).contains id
  | .frozenAlly => isFrozenAlly s id && matchesPublicCombatCard s spec.filter id (includeTokens := true)
  | .opposingHero => spec.filter == .any && (activationHeroTarget? s id).any (· != p)
  | .heroWithRepeatedCardPlay =>
    spec.filter == .any && (activationHeroTarget? s id).any (heroRepeatedCardName s)
  | .defendingHero attackedByHero =>
    spec.filter == .any && (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.attacker == p && link.targetsHero && activationHeroTarget? s id == some link.defender &&
        (!attackedByHero || !link.attackLki.subtypes.contains .ally)
  | .cardInZone .controller .banished => matchesBanishedAction s p spec.filter id
  | .cardInZone (.seated owner) .banished => matchesBanishedAction s owner spec.filter id
  | .cardInZone .controller .graveyard => matchesActivationGraveyardTarget s p spec id
  | .cardDefendingSource source => source.any (fun attack => matchingDefenderOnAttack s attack id spec.filter)
  | .cardDefendingAttack filter =>
    (combatDefenderChoices s filter).contains id &&
      matchesPublicCombatCard s spec.filter id (includeTokens := true)
  | .cardDefendingControlledAttack minimum =>
    matchesControlledAttackDefender s p minimum id &&
      matchesPublicCombatCard s spec.filter id (includeTokens := true)
  | .otherAttackOnChainOrQueue source =>
    source.all (· != id) && matchesAttackOnChainOrQueue s id spec.filter
  | .attackOnChainOrQueue => matchesAttackOnChainOrQueue s id spec.filter
  | _ => false

/-- Identify the two required public targets of a dagger-flicking activation (CR 5.2.2b). -/
def activationFlickTargets? (effect : EffectDef) : Option (TargetSpec × TargetSpec) :=
  match effect.targets with
  | [weapon, hero] =>
    if weapon.kind == .dagger .controller true && weapon.minCount == 1 && weapon.maxCount == some 1 &&
       hero.kind == .hero && hero.minCount == 1 && hero.maxCount == some 1 &&
       effect.body == .prim (.flickDagger (.slot 0) (.ownerOfSlot 1)) then some (weapon, hero)
    else none
  | _ => none

/-- Bind the dagger object and living hero independently while declaring the ability. -/
def activationFlickResolution? (s : GameState) (p : PlayerId) (specs : TargetSpec × TargetSpec)
    (target secondTarget : Option ObjId) : Option (Effect × Option (TargetSpec × ObjId)) := do
  let dagger ← target
  let heroId ← secondTarget
  if !canFlickDagger s p dagger || !matchesActivationTarget s p specs.1 dagger ||
      !matchesActivationTarget s p specs.2 heroId then none else
  let hero ← activationHeroTarget? s heroId
  some (.prim (.flickDagger (.declared dagger) (.seated hero)), some (specs.1, dagger))

/-- Two independently targeted cards that the controller orders on top of their deck. -/
def activationGraveyardTargetSpecs? (effect : EffectDef) : Option (TargetSpec × TargetSpec) :=
  match effect.targets with
  | [first, second] =>
    let supported (spec : TargetSpec) :=
      spec.kind == .cardInZone .controller .graveyard && spec.minCount == 1 && spec.maxCount == some 1
    let move (slot : Nat) := Effect.prim (.moveCard (.slot slot) .deck .top false)
    if supported first && supported second && effect.body == .seqL [move 0, move 1] then
      some (first, second)
    else none
  | _ => none

/-- Recheck each target independently and let its controller choose how to order valid cards. -/
def activationGraveyardResolution (s : GameState) (p : PlayerId)
    (targets : List (TargetSpec × ObjId)) : Effect :=
  let move (id : ObjId) := Effect.prim (.moveCard (.declared id) .deck .top false)
  match (targets.filter (fun (spec, id) => matchesActivationGraveyardTarget s p spec id)).map Prod.snd with
  | [first, second] =>
    .chooseOne (.ofList [.seqL [move second, move first], .seqL [move first, move second]])
  | [only] => move only
  | _ => .nop

/-- Bind the attack or weapon referenced in a supported activated modifier. -/
def bindActivationObjectTarget (spec : TargetSpec) (id : ObjId) : Effect → Option Effect
  | .onHeroDamageThisTurn (.reflectFromWeapon (.slot 0) limit) body =>
    if spec.kind == .anyWeapon then
      some (.onHeroDamageThisTurn (.reflectFromWeapon (.declared id) limit) body)
    else none
  | .prim (.equipmentOperation (.face (.turnTargetFaceUpWithWardReward (.slot 0) token count))) =>
    if spec.kind == .ownEquippedFaceDown then
      some (.prim (.equipmentFace (.turnTargetFaceUpWithWardReward (.declared id) token count)))
    else none
  | .prim (.flickDagger (.slot 0) target offLink outcome) =>
    if spec.kind == .dagger .controller offLink then some (.prim (.flickDagger (.declared id) target offLink outcome))
    else none
  | .seq (.cons (.grant (.obj (.slot 0)) modifier@(.addPower _) .thisChainLink)
        (.cons independent@(.prim (.createCard ..)) .nil)) =>
    if spec.kind == .anyAttack then
      some (.seqL [.grant (.paidAttack id) modifier .thisChainLink, independent])
    else none
  | .seq (.cons (.grant (.obj (.slot 0)) modifier@(.addPower _) .thisChainLink)
        (.cons delayed@(.prim (.equipmentOperation .destroySourceIfAttackMissed)) .nil)) =>
    if spec.kind == .activeAttackingCard then
      some (.seqL [.grant (.paidAttack id) modifier .thisChainLink, delayed])
    else none
  | .prim (.wager (.slot 0) prize opponent) =>
    if spec.kind == .weaponAttack then some (.prim (.wager (.declared id) prize opponent)) else none
  | .grant (.obj (.slot 0)) modifier@(.grantTrigger .onHitHero _ _ _) .thisTurn =>
    match spec.kind with
    | .weapon _ | .anyWeapon => some (.grant (.obj (.declared id)) modifier .thisTurn)
    | _ => none
  | .grant .defendingCards (.addDefense amount) .thisChainLink =>
    match spec.kind with
    | .attackAction | .weaponAttack | .anyAttack =>
      some (.grant .defendingCards (.addDefense amount) .thisChainLink)
    | _ => none
  | .seq (.cons (.grant (.obj (.slot 0)) modifier@(.addPower _) .thisCombatChain)
          (.cons (.prim .destroySelfAtEndPhase) .nil)) =>
    match spec.kind with
    | .otherAttackOnChainOrQueue _ =>
      some (.seqL [.grant (.obj (.declared id)) modifier .thisCombatChain, .prim .destroySelfAtEndPhase])
    | _ => none
  | .seq (.cons (.grant (.obj (.slot 0)) modifier@(.addPower _) .thisChainLink)
      (.cons (.grant (.obj (.slot 0)) denial@(.denyAttackKeyword _) .thisCombatChain) .nil)) =>
    if spec.kind == .attackOnChainOrQueue then some (.seqL [
      .grant (.paidAttack id) modifier .thisChainLink, .grant (.paidAttack id) denial .thisCombatChain ])
    else none
  | .seq (.cons (.grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink)
      (.cons (.grant (.obj (.slot 0)) .additionalWeaponAttack .thisTurn) .nil)) =>
    if spec.kind == .attackOnChainOrQueue then some (.seqL [
      .grant (.paidAttack id) (.grantKeyword .goAgain) .thisChainLink,
      .grant (.paidAttack id) .additionalWeaponAttack .thisTurn ])
    else none
  | .grant (.obj (.slot 0)) denial@(.denyAttackKeyword _) .thisCombatChain =>
    if spec.kind == .attackOnChainOrQueue then some (.grant (.paidAttack id) denial .thisCombatChain)
    else none
  | .grant (.obj (.slot 0)) modifier@(.addPower _) .thisCombatChain =>
    match spec.kind with
    | .otherAttackOnChainOrQueue _ => some (.grant (.obj (.declared id)) modifier .thisCombatChain)
    | _ => none
  | .grant (.obj (.slot 0)) modifier@(.addDefense _) .thisCombatChain =>
    match spec.kind with
    | .cardDefendingSource _ | .cardDefendingAttack _ =>
      some (.grant (.obj (.declared id)) modifier .thisCombatChain)
    | _ => none
  | .grant (.obj (.slot 0)) modifier@(.addDefense _) (duration@.thisTurn)
  | .grant (.obj (.slot 0)) modifier@(.addDefense _) (duration@.thisChainLink) =>
    match spec.kind with
    | .cardDefendingAttack _ => some (.grant (.obj (.declared id)) modifier duration)
    | _ => none
  | .prim (.destroyCards player (.replaceFromHand (.slot 0) filter)) =>
    match spec.kind with
    | .permanent _ | .anyPermanent => some (.prim (.destroyCards player (.replaceFromHand (.declared id) filter)))
    | _ => none
  | .prim (.destroy (.slot 0)) =>
    match spec.kind with
    | .cardDefendingControlledAttack _ | .attackTargetingYou => some (.prim (.destroy (.declared id)))
    | _ => none
  | .prim (.destroyFrozenAlly (.slot 0)) =>
    if spec.kind == .frozenAlly then some (.prim (.destroyFrozenAlly (.declared id))) else none
  | .prim (.addCounter (.slot 0) kind amount) =>
    match spec.kind with
    | .livingCard _ => some (.prim (.addCounter (.declared id) kind amount))
    | _ => none
  | .grant (.obj (.slot 0)) .putOnDeckBottomInsteadOfGraveyard .thisTurn =>
    if spec.kind == .attackAction then some (.grant (.obj (.declared id)) .putOnDeckBottomInsteadOfGraveyard .thisTurn)
    else none
  | .grant (.obj (.slot 0)) .additionalWeaponAttack .thisTurn =>
    match spec.kind with
    | .weapon _ | .anyWeapon => some (.grant (.obj (.declared id)) .additionalWeaponAttack .thisTurn)
    | _ => none
  | .grant (.obj (.slot 0)) (.setBasePower value) .thisTurn =>
    if spec.kind == .attackAction then some (.grant (.obj (.declared id)) (.setBasePower value) .thisTurn) else none
  | .grant (.obj (.slot 0)) mod duration =>
    let supported : Bool := match mod with
      | .addPower _ | .grantKeyword _ => duration == .thisTurn || duration == .thisChainLink
      | .grantTrigger .onHit _ _ _ =>
        (spec.kind == .attackAction && duration == .thisCombatChain) ||
          ((spec.kind == .anyAttack || spec.kind == .weaponAttack) && duration == .thisChainLink)
      | .grantTrigger .onHitHero _ _ _ => spec.kind == .attackAction && duration == .thisChainLink
      | .modifyMatchingDefendersDefense _ _ => spec.kind == .weaponAttack && duration == .thisChainLink
      | _ => false
    if supported then some (.grant (.paidAttack id) mod duration) else none
  | .prim (.arcaneDamageToMany (.fromActiveAttackAction (.slot 0) amount)) =>
    if spec.kind == .activeControlledAttackAction then
      some (.prim (.arcaneDamageToMany (.fromActiveAttackAction (.declared id) amount)))
    else none
  | .prim (.shieldDamageFromChosenSource recipient amount life none kind (some (.slot 0))) =>
    if spec.kind == .publicDamageSource then
      some (.prim (.shieldDamageFromChosenSource recipient amount life (some id) kind)) else none
  | .prim (.substituteAttack (.slot 0) none) =>
    if spec.kind == .activeAttackingCard then some (.prim (.substituteAttack (.declared id))) else none
  | .prim (.sharpen (.slot 0)) =>
    match spec.kind with
    | .weapon _ | .anyWeapon => some (.prim (.sharpen (.declared id)))
    | _ => none
  | .prim (.tapCards (.selected (.slot 0) tapped)) =>
    some (.prim (.tapCards (.selected (.declared id) tapped)))
  | .prim (.tapCards (.untapThenDestroyAtEnd (.slot 0))) =>
    some (.prim (.tapCards (.untapThenDestroyAtEnd (.declared id))))
  | .prim (.transform (.awaken (.slot 0))) =>
    match spec.kind with
    | .permanent _ => some (.prim (.transform (.awaken (.declared id))))
    | _ => none
  | .prim (.transform (.targetedToken filter card (.slot 0) power)) =>
    match spec.kind with
    | .permanent _ => some (.prim (.transform (.targetedToken filter card (.declared id) power)))
    | _ => none
  | .prim (.permitBanishedAction (.slot 0) duration rebanish suppressed) =>
    match spec.kind with
    | .cardInZone .controller .banished | .cardInZone (.seated _) .banished =>
      some (.prim (.permitBanishedAction (.declared id) duration rebanish suppressed))
    | _ => none
  | .prim (.prepareGraveyardPlay (.allowTarget (.slot 0))) =>
    if spec.kind == .cardInZone .controller .graveyard then
      some (.prim (.prepareGraveyardPlay (.allowTarget (.declared id))))
    else none
  | .prim (.banishCardToPlay (.slot 0) duration rebanish suppressed) =>
    if spec.kind == .cardInZone .controller .graveyard then
      some (.prim (.banishCardToPlay (.declared id) duration rebanish suppressed))
    else none
  | .prim (.moveCard (.slot 0) .hand .top false) =>
    if spec.kind == .cardInZone .controller .graveyard then
      some (.prim (.moveCard (.declared id) .hand .top false))
    else none
  | .prim (.moveCard (.slot 0) .deck .top faceDown) =>
    if spec.kind == .cardInZone .controller .graveyard then
      some (.prim (.moveCard (.declared id) .deck .top faceDown))
    else none
  | .prim (.equipFromGraveyard (.slot 0)) =>
    if spec.kind == .cardInZone .controller .graveyard then
      some (.prim (.equipFromGraveyard (.declared id)))
    else none
  | _ => none

/-- Bind the required declared hero, attack, or weapon of an activated effect (CR 5.2.2b). -/
def activationResolution? (s : GameState) (p : PlayerId) (effect : EffectDef) (target : Option ObjId) :
    Option (Effect × Option (TargetSpec × ObjId)) :=
  match effect.targets, target with
  | [], none => some (effect.body, none)
  | [spec], some id =>
    if spec.minCount != 1 || spec.maxCount != some 1 || !matchesActivationTarget s p spec id then none else
    let bound := match spec.kind with
      | .hero | .opposingHero | .heroWithName _ | .heroWithRepeatedCardPlay | .defendingHero _ =>
        (activationHeroTarget? s id).bind effect.body.bindHeroTarget
      | .livingCard _ =>
        (bindLivingCardTarget (some id) (activationHeroTarget? s id) effect.body).orElse
          (fun _ => bindActivationObjectTarget spec id effect.body)
      | .attackOnChainOrQueue => some (bindCombatCardTarget (some id) true effect.body)
      | _ => bindActivationObjectTarget spec id effect.body
    bound.map (fun resolved => (resolved, some (spec, id)))
  | _, _ => none

/-- Determine the public candidates in each disjoint color group of an activation payment. -/
def activationGraveyardColorGroups (s : GameState) (p : PlayerId) (colors : List (ColorStrip × Nat)) :
    List (List ObjId × Nat) :=
  colors.map fun (color, count) =>
    ((s.faceUpGraveyardContents p).filter fun id =>
      (s.characteristics id).any (·.hasColor color), count)

/-- Compare the active weapon attack's effective power with twice its live base power. -/
def controlsWeaponAttackAboveDoubleBase (s : GameState) (player : PlayerId) : Bool :=
  (s.combat.bind CombatChain.activeLink?).any fun link =>
    link.attacker == player && link.attack.any (s.zone .combatChain).contains &&
      (link.attackSource.bind s.characteristics).any fun source =>
        source.controller == player && source.types.contains .weapon &&
          (activeAttackPower? s).any (fun power => Int.ofNat power > 2 * source.basePower.getD 0)

/-- Recheck each declared graveyard target and shuffle only if some remain (CR 1.8.9, 5.3.4b). -/
def withGraveyardTargetShuffle (s : GameState) (info : LayerInfo) (effect : Effect) : Effect :=
  match info.triggerGraveyard with
  | none => effect
  | some (filter, targets) =>
    let eligible := graveyardTargetChoices s info.controller filter
    let remaining := targets.filter eligible.contains
    if remaining.isEmpty then effect
    else .seqL (remaining.map (fun id => .prim (.moveCard (.declared id) .deck .bottom false)) ++
      [.prim (.shuffleZone .controller .deck), effect])

/-- Identify a triggered layer with a conditional instruction to attack with the sharpened weapon. -/
def generatedArenaAttackTrigger? : Effect → Option Subtype
  | .prim .allyAttack => some .ally
  | .seq (.cons (.prim (.sharpen (.slot 0)))
      (.cons (.ifThen (.targetWeaponCounterGe .plusOnePower _) (.prim (.arenaAttack subtype)) .nop) .nil)) =>
    some subtype
  | _ => none

/-- Face-up Action cards in this player's banishment and their distinct-name restrictions. -/
def activationBanishedActionGroups (s : GameState) (p : PlayerId) :
    List ObjId × List (List ObjId) :=
  let cards := (s.faceUpBanishedContents p).filter fun id =>
    (s.characteristics id).any (·.types.contains .action)
  let names := cards.map fun id =>
    let current := ((s.characteristics id).map DerivedChars.allNames).getD []
    (id, (current.filter (!·.isEmpty)).map String.toLower)
  let groups := (names.flatMap Prod.snd).eraseDups.map fun name =>
    names.filterMap fun (id, ownNames) => if ownNames.contains name then some id else none
  (cards, groups)

/-- Randomly choose among the targeted cards still eligible to be played from banishment. -/
def permitRandomBanishedAction (s : GameState) (p : PlayerId) (targets : List ObjId) : Effect :=
  let valid := (activationBanishedActionGroups s p).1
  let effects : List Effect := targets.filterMap fun id =>
    if valid.contains id then
      some (.prim (.permitBanishedAction (.declared id) .thisTurn false none))
    else none
  if effects.isEmpty then .nop else .randomOne (.ofList effects)

/-- Bind and revalidate a non-attack stack layer's effect before it resolves. -/
def nonAttackLayerEffect (s : GameState) (topId : ObjId) (info : LayerInfo)
    (invalidMeld : Bool) : Effect :=
  let activationTargetValid := info.activationTargetConditional ||
    info.activationTarget.all fun (spec, target) => match spec.kind with
      | .heroWithName name => info.heroTarget.any (fun p => s.turnOrder.contains p && heroNamed s p name)
      | _ => matchesActivationTarget s info.controller spec target
  if invalidMeld || (isDefenseReactionLayer s topId && !canResolveDefenseReaction s topId info) ||
      (info.isDefenseReactionActivation && !canActivateDefenseReaction s info.controller) ||
      !(info.triggerAura.all fun (player, filter, target) => (triggerAuraChoices s player filter).contains target) ||
      !(info.triggerPermanent.all fun (filter, target) => (triggerPermanentChoices s filter).contains target) ||
      !(info.triggerModeTarget.all fun (spec, target) =>
        (publicCardTargetChoices s info.controller spec).any (·.contains target)) ||
      !(info.triggerItem.all fun (player, target) => (controlledLowCostItems s player).contains target) ||
      !(info.triggerEquipment.all fun (player, target, counter) =>
        matchesTriggerEquipment s player target counter) ||
      !(info.triggerDagger.all fun (target, offLink) =>
        controlsDagger s info.controller target offLink) ||
      !(info.triggerAttackTarget.all fun (spec, target) =>
        if spec.kind == .attackOnChainOrQueue then matchesAttackOnChainOrQueue s target spec.filter
        else (s.combat.bind CombatChain.activeLink?).any
          (fun link => matchingActiveAttack s link spec == some target)) ||
      !(info.triggerDefenseTarget.all fun (filter, target) =>
        (defendingTargetChoices s filter).contains target) ||
      (info.triggerEffect.isSome && info.triggerDaggerHero.isNone && !info.heroTarget.all s.turnOrder.contains) ||
      !(info.triggerAttackPowerCheck.all fun (attack, known) =>
        let hit := if s.locate attack != some .combatChain then none else
          s.combat.bind fun chain => chain.links.find? (·.attack == some attack)
        (hit.map (linkPowerExceedsBase s)).getD known) ||
      !(info.triggerOpposingHero.all fun target =>
        target != info.controller && s.turnOrder.contains target) then
    .nop
  else if !(info.triggerDaggerHero.all fun target => info.heroTarget.any (s.isHeroTarget · target)) then
    (info.triggerDagger.map fun (dagger, _) => Effect.prim (.destroy (.declared dagger))).getD .nop
  else if !activationTargetValid || !(info.triggerLivingTarget.all fun (target, spec) =>
      (livingTargetChoices s info.controller spec).contains target) then
    info.invalidTargetEffect.getD .nop
  else if let some (spec, chosen) := info.triggerLivingTargets then
    match info.triggerEffect with
    | some (.prim (.arcaneDamageToMany (.livingObjects amount _ _))) =>
      let valid := livingTargetChoices s info.controller spec
      .prim (.arcaneDamageToMany (.livingObjects amount (chosen.filter valid.contains)))
    | _ => .nop
  else if !info.activationBanishedActions.isEmpty then
    permitRandomBanishedAction s info.controller info.activationBanishedActions
  else if !info.activationGraveyardTargets.isEmpty then
    activationGraveyardResolution s info.controller info.activationGraveyardTargets
  else
    match info.triggerEffect with
    | some (.prim (.transform (.copyDefendingFace none))) =>
      .prim (.transform (.copyDefendingFace (some topId)))
    | some (.prim (.reactionPhantasm attack)) =>
      if (s.combat.bind CombatChain.activeLink?).any (fun link =>
          link.attack == some attack && phantasmTriggered s link) then
        .prim (.reactionPhantasm attack)
      else .nop
    | some (.prim (.equipmentOperation (.wardForDeclaredX none))) =>
      .prim (.equipmentOperation (.wardForDeclaredX info.variableResources))
    | some (.prim (.substituteAttack attack none)) =>
      .prim (.substituteAttack attack info.activationBanishedCard)
    | some (.prim (.phantasmOperation (.resolve attack defender))) =>
      if s.combat.any (fun chain => chain.step != .close && chain.links.any (fun link =>
          link.attack == some attack && linkAttackExists s link && link.defending.contains defender &&
            (s.zone .combatChain).contains defender && triggersPhantasmDef s defender)) then
        .prim (.phantasmOperation (.resolve attack defender))
      else .nop
    | some (.prim (.putGraveyardCardOnDeck player filter bottom optional bonus (some .sourceAttackPower) reveal)) =>
      let power := (info.triggerSourceAttackPower.map fun (attack, lastPower) =>
        let link := if s.locate attack != some .combatChain then none else
          s.combat.bind fun chain => chain.links.find? (·.attack == some attack)
        (link.map (linkAttackPower s)).getD lastPower).getD 0
      .prim (.putGraveyardCardOnDeck player filter bottom optional bonus (some (.resolvedPower power)) reveal)
    | some teff =>
      if searchesDeckForAttack teff &&
          !info.attackRecipient.any (fun target => validAttackRecipient s info.controller target none) then .nop
      else withGraveyardTargetShuffle s info teff
    | none => cardLayerEffect s topId info

/-- Determine the controller and source used to resolve the layer's instructions. -/
def layerEffectOrigin (s : GameState) (topId : ObjId) (info : LayerInfo) : PlayerId × ObjId :=
  let (controller, origin) := info.triggerDamageOrigin.getD
    (info.triggerModalBeneficiary.getD info.controller, resolvingSource s topId)
  let source := if (info.triggerEffect.bind generatedArenaAttackTrigger?).isSome ||
      info.triggerEffect.any searchesDeckForAttack then topId else origin
  (controller, source)

/-- Preview arcane damage with source modifiers, before damage replacement effects. -/
def announcedArcaneDamage (s : GameState) (controller : PlayerId) (source : ObjId)
    (hero : PlayerId) : ArcaneDamageInstruction → Nat
  | .runechant recipient =>
    if evalPlayerRef s controller recipient == hero then modifiedDamageAmount s source .arcane 1 else 0
  | .fromHero recipient amount =>
    if evalPlayerRef s controller recipient == hero && (s.heroTargetObject? hero).isSome then
      (s.heroTargetObject? controller).elim 0 (fun origin => modifiedDamageAmount s origin .arcane amount)
    else 0
  | .fromHeroToLiving recipient amount =>
    if (evalObjRef source recipient).any (s.isHeroTarget hero) then
      (s.heroTargetObject? controller).elim 0 (fun origin => modifiedDamageAmount s origin .arcane amount)
    else 0
  | .fromActiveAttackAction attack amount =>
    let origin := (evalObjRef source attack).filter fun card =>
      (s.zone .combatChain).contains card && (unresolvedActiveLink? s).any fun link =>
        link.defender == hero && (link.attack == some card || link.defending.contains card)
    origin.elim 0 (fun card => modifiedDamageAmount s card .arcane amount)
  | .pair first second amount =>
    let hits := [first, second].countP (fun ref => evalPlayerRef s controller ref == hero)
    modifiedDamageAmount s source .arcane (hits * amount)
  | .opponents amount includeController =>
    if (heroEffectOrder s controller includeController).contains hero then
      modifiedDamageAmount s source .arcane amount
    else 0
  | .chosenOpponent amount =>
    if heroEffectOrder s controller false == [hero] then
      modifiedDamageAmount s source .arcane amount
    else 0
  | .declaredHeroAndAllies amount _ =>
    if (s.layerMeta.get? source.n).any (fun info => info.heroTarget == some hero) then
      modifiedDamageAmount s source .arcane amount
    else 0
  | .livingObjects amount objects _ =>
    objects.countP (s.isHeroTarget hero) * modifiedDamageAmount s source .arcane amount
  | .afterDestroyingDeclaredAuras =>
    match s.layerMeta.get? source.n with
    | some info =>
      if info.heroTarget == some hero then
        let targets := info.playControlledTargets.filter (zeroCostAuraTargets s hero).contains
        let (after, events) := destroyManyObjsByEffect s controller targets
        let destroyed := events.countP (fun | .destroyed _ => true | _ => false)
        modifiedDamageAmount after source .arcane destroyed
      else 0
    | none => 0

mutual

/-- Damage that this deterministic layer would deal to an already-declared target. -/
def announcedLayerDamage (s : GameState) (controller : PlayerId) (source : ObjId) (hero : PlayerId)
    (fromArsenal : Bool) (env : List (VarId × Int)) : Effect → Nat
  | .prim (.dealDamage kind player amount) =>
    if evalPlayerRef s controller player == hero then
      modifiedDamageAmount s source kind (clampNonNeg (evalNumExpr s controller env amount (some source)))
    else 0
  | .prim (.dealDamageToLiving kind target amount _) =>
    if (evalObjRef source target).any (s.isHeroTarget hero) then
      modifiedDamageAmount s source kind (clampNonNeg (evalNumExpr s controller env amount (some source)))
    else 0
  | .prim (.arcaneDamageToMany instruction) => announcedArcaneDamage s controller source hero instruction
  | .prim (.flickDagger _ player _ _) => if evalPlayerRef s controller player == hero then 1 else 0
  | .bindNumber key number body =>
    let value := evalNumExpr s controller env number (some source)
    announcedLayerDamage s controller source hero fromArsenal ((key, value) :: env) body
  | .ifThen condition yes no =>
    if evalCondition s controller source fromArsenal condition then announcedLayerDamage s controller source hero fromArsenal env yes
    else announcedLayerDamage s controller source hero fromArsenal env no
  | .seq effects => announcedLayerDamageList s controller source hero fromArsenal env effects
  | _ => 0

/-- Count damage across the instructions of one deterministic layer. -/
def announcedLayerDamageList (s : GameState) (controller : PlayerId) (source : ObjId) (hero : PlayerId)
    (fromArsenal : Bool) (env : List (VarId × Int)) : EffectList → Nat
  | .nil => 0
  | .cons effect remaining =>
    announcedLayerDamage s controller source hero fromArsenal env effect + announcedLayerDamageList s controller source hero fromArsenal env remaining

end

/-- Whether the target was declared for this card or ability when it was put on the stack. -/
def declaredDamageHero (s : GameState) (hero : PlayerId) (info : LayerInfo) : Bool :=
  info.heroTarget == some hero || info.secondHeroTarget == some hero ||
    (info.playLivingTargets ++ info.playObjectTarget.toList ++ info.secondPlayObjectTarget.toList ++
      (info.triggerLivingTarget.map Prod.fst).toList ++ ((info.triggerLivingTargets.map Prod.snd).getD []) ++
      (info.activationTarget.map Prod.snd).toList).any (s.isHeroTarget hero)

/-- Compute actual attack power and the defense assigned to this recipient, before damage replacements. -/
def declaredAttackDamageToHero (s : GameState) (link : ChainLink) (hero : PlayerId) : Nat :=
  let target := AttackTarget.hero hero
  let valid := if link.isPalaceEventAttack then validPalaceAttackRecipient s target
    else validAttackRecipient s link.attacker target (link.attackSource.or link.attack) link.attack
  if link.attackedHeroes.contains hero && linkAttackExists s link && valid then
    let focused := { (link.focusAttackRecipient target hero) with defending := link.defendersAgainst target }
    calcCombatDamage (linkAttackPower s link) (linkTotalDefense s focused) * link.damageMultiplier
  else 0

/-- A declared attack on the stack has no defenders; preview its normal combat entry. -/
def attackLayerDamageToHero (s : GameState) (layer : ObjId) (hero : PlayerId) (info : LayerInfo) : Nat :=
  if !(attackRecipientsForPayment s info.controller layer).contains (.hero hero) ||
      !canEnterAttackLayer s layer info then 0 else
  let normalized := normalizeLayerAttackRecipients s layer info
  let (preview, _, _) := enterAttackStep normalized layer info.controller
  (preview.combat.bind CombatChain.activeLink?).elim 0
    (fun link => declaredAttackDamageToHero preview link hero)

/-- Predict damage to a publicly declared hero from one stack layer, before replacements. -/
def stackLayerDamageToHero (s : GameState) (layer : ObjId) (hero : PlayerId) : Nat :=
  match s.layerMeta.get? layer.n with
  | some info =>
    if isAttackLayer s layer then attackLayerDamageToHero s layer hero info
    else if !declaredDamageHero s hero info then 0 else
    let effect := nonAttackLayerEffect s layer info (meldedTargetsInvalid s layer info)
    let (controller, source) := layerEffectOrigin s layer info
    announcedLayerDamage s controller source hero info.fromArsenal [] effect
  | none => 0

/-- A single declared layer or the currently targeted attack must threaten lethal damage. -/
def heroThreatenedWithLethalDamage (s : GameState) (hero : PlayerId) : Bool :=
  let lethal (amount : Nat) := 0 < amount && decide (s.lifeOf hero ≤ Int.ofNat amount)
  let attack := s.combat.any fun chain => chain.activeLink?.any fun link =>
    let damagePending := match chain.step with
      | .attack | .defend | .reaction => true
      | .damage => link.attack.any (fun source => s.pending.contains (.combatStep .damage source))
      | _ => false
    damagePending && lethal (declaredAttackDamageToHero s link hero)
  s.lifeOf hero > 0 && (attack || (s.zone .stack).any (fun layer => lethal (stackLayerDamageToHero s layer hero)))

/-- Check supported activation requirements using the acting player’s hand and turn state (CR 5.2.2). -/
def activationConditionMet (s : GameState) (p : PlayerId) (source : ObjId) : Option Condition → Bool
  | some .sourceEquippedFaceDown =>
    (s.equippedCardIds p).contains source && (s.obj? source).any (·.faceDown)
  | none => true
  | some (.and_ left right) =>
    activationConditionMet s p source (some left) && activationConditionMet s p source (some right)
  | some .weaponHitThisTurn => hasWeaponHitThisTurn s p
  | some condition@(.chainHitsAtLeast _) => evalCondition s p source false condition
  | some .announcedInCurrentReactionStep => evalCondition s p source false .announcedInCurrentReactionStep
  | some .tookDamageThisTurn => s.tookDamage p
  | some .involvedInPhysicalDamageThisTurn => s.physicalDamageParticipantsThisTurn.contains p
  | some .sourceAttacking =>
    s.isSourceAttacking source || (s.combat.bind CombatChain.activeLink?).any (·.attackSource == some source)
  | some .controllerThreatenedWithLethalDamage => heroThreatenedWithLethalDamage s p
  | some .weaponAttackAboveDoubleBase => controlsWeaponAttackAboveDoubleBase s p
  | some .sourceDefending => s.isSourceDefending source
  | some .noCardPlayOrActivationThisTurn => evalCondition s p source false .noCardPlayOrActivationThisTurn
  | some condition@(.playedCardTypeThisTurn _) => evalCondition s p source false condition
  | some .sourceInFaceDownArsenal => evalCondition s p source false .sourceInFaceDownArsenal
  | some .sourceInBanished => (s.zone (.player p .banished)).contains source
  | some .sourceInFaceUpArsenal => (s.faceUpArsenalContents p).contains source
  | some .sourceInGraveyard => (s.zone (.player p .graveyard)).contains source
  | some .attackedWithWeaponThisTurn => s.weaponAttackersThisTurn.contains p
  | some condition@(.attackedWithNameThisTurn _) => evalCondition s p source false condition
  | some (.rolledDieResult minimum maximum) => s.rolledDieResult p minimum maximum
  | some .attackedOrDefendedWithAttackActionThisTurn =>
    evalCondition s p source false .attackedOrDefendedWithAttackActionThisTurn
  | some .anyWeaponAttackedThisTurn => !s.weaponAttackersThisTurn.isEmpty
  | some .anyAttackFragmentedThisTurn => !s.attacksFragmentedThisTurn.isEmpty
  | some .holoAuraEnteredThisTurn => s.holoAuraEnteredThisTurn.contains p
  | some (.controlsAttackWithSupertype supertype) => s.controlsAttackWithSupertype p supertype
  | some (.heroNamed moniker) => heroNamed s p moniker
  | some .controllerSharpenedSword => s.hasSharpenedSword p
  | some .instantEnteredGraveyardThisTurn => s.instantsEnteredGraveyardThisTurn.contains p
  | some .cardEnteredGraveyardThisTurn => s.cardEnteredGraveyardThisTurn
  | some .allyEnteredGraveyardThisTurn => s.alliesEnteredGraveyardThisTurn.contains p
  | some .drewCardThisTurn => s.drewCardThisTurn.contains p
  | some condition@(.opponentDrewCards _) => evalCondition s p source false condition
  | some .defenseReactionPlayedOnLink => s.defenseReactionPlayedOnLink
  | some .activeDefenderInfected =>
    (s.combat.bind CombatChain.activeLink?).any (fun link => link.targetsHero && s.isInfected link.defender)
  | some (.controlledPermanentCountGe filter minimum) =>
    decide (minimum ≤ s.visibleControlledPermanentCount p filter)
  | some condition@(.controlledCardsGe _ _) => evalCondition s p source false condition
  | some (.publicBanishedSupertypeCountGe supertype minimum) =>
    decide (minimum ≤ s.publicBanishedSupertypeCount p supertype)
  | some (.equippedCountGe filter minimum) =>
    decide (minimum ≤ s.countMatchingEquippedCards p filter)
  | some (.cardNamedPlayedThisTurn name) => s.cardNamesPlayedThisTurn.contains (p, name)
  | some (.playedColorThisTurn color) => evalCondition s p source false (.playedColorThisTurn color)
  | some (.playedSupertypeThisTurn supertype) => s.supertypesPlayedThisTurn.contains (p, supertype)
  | some .opposingTurn => evalCondition s p source false .opposingTurn
  | some .controllerActionPhase => evalCondition s p source false .controllerActionPhase
  | some condition@(.compareLifeToOtherHeroes _) | some condition@.lessLifeThanEachOpponent =>
    evalCondition s p source false condition
  | some condition@(.crowdResponseThisTurn _) => evalCondition s p source false condition
  | some .nonAttackActionPlayedThisTurn => s.nonAttackActionsThisTurn.contains p
  | some (.fusedThisTurn talent) => s.hasFusedThisTurn p talent
  | some .attackAndNonAttackActionPlayedThisTurn =>
    s.attackActionCardsPlayedThisTurn.contains p && s.nonAttackActionsThisTurn.contains p
  | some (.boostedThisTurn n) => decide (n ≤ s.boostsThisTurn.count p)
  | some .crankedThisTurn => s.crankedThisTurn.contains p
  | some (.zoneCountGe .controller .pitch filter count) =>
    decide (count ≤ countMatchingInZone s p .pitch filter)
  | some (.zoneEmpty .controller .hand) => (s.zone (.player p .hand)).isEmpty
  | some (.handCountEq count) => (s.zone (.player p .hand)).length == count
  | some (.handCountAtLeast count) => count ≤ (s.zone (.player p .hand)).length
  | some _ => false

/-- A player can pay a face-up cost with a face-down card in their arsenal (CR 3.3, 5.2.2b). -/
def canTurnArsenalCardFaceUp (s : GameState) (p : PlayerId) (card : ObjId) : Bool :=
  (s.zone (.player p .arsenal)).contains card &&
    (s.obj? card).any (·.faceDown) && (s.cardDefOf? card).isSome

/-- Revalidate an arsenal card selected to pay for an activation. -/
def canBottomArsenalActivation (s : GameState) (p : PlayerId) (id : ObjId) (faceDownOnly : Bool) : Bool :=
  if faceDownOnly then canTurnArsenalCardFaceUp s p id else
  (s.zone (.player p .arsenal)).contains id && (s.cardDefOf? id).isSome

/-- Physical cards in either private zone that can be paid to the bottom of their owner's deck. -/
def activationHeldCardChoices (s : GameState) (p : PlayerId) : List ObjId :=
  (s.zone (.player p .hand) ++ s.zone (.player p .arsenal)).filter fun id =>
    (s.obj? id).any (fun obj => obj.owner == p && obj.kind.isCard)

/-- Read an activation surcharge determined by the arena when the cost is locked in. -/
def activationPermanentSurcharge (s : GameState) (p : PlayerId) : List ExtraCostSpec → Option Nat
  | [{ cost := .resourcePerControlledPermanent card, optional := false, cond := none }] =>
    some (controlledPermanentCount s p card)
  | [{ cost := .resourcePerRunechant, optional := false, cond := none }] =>
    some (controlledRunechants s p).length
  | _ => none

/-- Linked and printed activations available on this card, including hand-discard shields. -/
def printedAndGrantedActivations (s : GameState) (target : ObjId) : List Ability :=
  let printed := ((s.objectFace? target).map (·.abilities)).getD []
  let shields : List Ability := if !(s.printedObjectFace? target).any (·.hasType .instant) then [] else
    s.activeEffects.filterMap fun effect => match effect.target, effect.op with
      | .player owner, .grantInstantDiscardShield amount =>
        if (s.obj? target).any (·.owner == owner) && !effect.waitsForNextTurn then
          some (.activated .instant false {} [{ cost := .discardSelf }] none false {
            body := .prim (.preventNextDamage .controller (.const (Int.ofNat amount)) .thisTurn) })
        else none
      | _, _ => none
  let printed := printed ++ shields
  let arena := (activationArenaZones s).flatMap s.zone
  match s.objectFace? target, s.characteristics target with
  | some face, some ally =>
    if !arena.contains target || !ally.subtypes.contains .ally then printed else
    let effective := { face with
      types := ally.types, subtypes := ally.subtypes, supertypes := ally.supertypes
      name := ally.name, keywords := ally.keywords, power := ally.power }
    let granted : List Ability := s.activeEffects.filterMap fun effect =>
      if effect.target != .player ally.controller || effect.waitsForNextTurn then none else
      match effect.op with
      | .grantTappedAllyAttack filter cost goAgain =>
        if cardFaceMatches filter effective then
          some (.activated .action false { actionPoints := 1, resources := cost }
            [{ cost := .tapSource }] none goAgain { body := .prim .allyAttack })
        else none
      | _ => none
    let installed : List Ability := arena.eraseDups.flatMap fun source =>
      if !(s.obj? source).any (fun object => !object.faceDown) ||
          !(s.characteristics source).any (fun chars => chars.controller == ally.controller && !chars.abilitiesLost)
      then []
      else (((s.objectFace? source).map (·.abilities)).getD []).filterMap fun
        | .static_ none .self_ (.grantTappedAllyAttack filter cost goAgain) =>
          if cardFaceMatches filter effective then
            some (.activated .action false { actionPoints := 1, resources := cost }
              [{ cost := .tapSource }] none goAgain { body := .prim .allyAttack })
          else none
        | .static_ none .self_ (.grantAllyAttack filter cost) =>
          if cardFaceMatches filter effective then
            some (.activated .action true { actionPoints := 1, resources := cost } [] none false { body := .prim .allyAttack })
          else none
        | _ => none
    printed ++ installed ++ granted
  | _, _ => printed

/-- One offered ability indexed against either an individual-use or a shared-use bow grant. -/
structure BowActivationGrant where
  /-- Effect identifier for usage accounting. -/
  id : Nat
  /-- Index used by the original ability's native activation limit. -/
  abilityIndex : Nat
  /-- Player permitted to use this grant. -/
  controller : PlayerId
  /-- Shared uses at original timing, or none for an individual instant-speed use. -/
  sharedLimit : Option Nat := none

/-- Index printed abilities followed by separate uses granted by each live bow effect (CR 5.2.3). -/
def activationOptions (s : GameState) (source : ObjId) :
    List (Ability × Option BowActivationGrant) :=
  let base := printedAndGrantedActivations s source
  let copies (grant : ContinuousEffect) (controller : PlayerId) (sharedLimit : Option Nat) :=
    base.zipIdx.filterMap fun (ability, index) =>
      match ability with
      | .activated .. => some (ability, some { id := grant.id, abilityIndex := index, controller, sharedLimit })
      | _ => none
  let added := if (s.characteristics source).any (·.subtypes.contains .bow) then
    s.activeEffects.flatMap fun grant =>
      if grant.waitsForNextTurn then [] else
      match grant.target, grant.op with
      | .player player, .extraBowInstantActivation => copies grant player none
      | .obj id, .extraBowActivations count =>
        if id == source then copies grant grant.controller (some count) else []
      | _, _ => []
    else []
  base.map (·, none) ++ added

/-- Materials under the activating permanent that can pay its sub-card cost. -/
def activationSubcardChoices (s : GameState) (source : ObjId) : List ObjId :=
  (physicalSubcards s).filter fun id => (s.obj? id).any fun card =>
    (card.kind.isCard || card.kind.isTokenMaterial) && card.subCardOf == some source

/-- A controlled permanent that can be reserved for banishment as an activation cost. -/
def activationBanishPermanentChoices (s : GameState) (p : PlayerId) (source : ObjId)
    (filter : CardFilter) (withoutCounter : CounterKind) : List ObjId :=
  (permanentDestructionChoices s p filter).filter fun id =>
    id != source && !(s.zone .combatChain).contains id &&
      (s.obj? id).any (fun object => object.counterCount withoutCounter == 0)

/-- Read the first printed permanent banishment cost, if the player must pay it. -/
def activationBanishPermanentCost (costs : List ExtraCostSpec) : Option (CardFilter × CounterKind) :=
  costs.findSome? fun
    | { cost := .banishControlledPermanent filter withoutCounter, optional := false, cond := none } =>
      some (filter, withoutCounter)
    | _ => none

/-- A tap or untap cost must change a public permanent's current state (CR 8.5.55-56). -/
def canPayActivationTapCost (s : GameState) (p : PlayerId) (tapped : Bool) (id : ObjId) : Bool :=
  if tapped then canPayTapCost s p id else
    ((activationArenaZones s).flatMap s.zone).contains id &&
      (s.obj? id).any (fun object => object.controller == p && object.tapped && !object.faceDown) &&
      !s.untapForbidden id

/-- Read a cost that requires the player to declare which permanent changes tap state. -/
def activationPermanentTapCost (costs : List ExtraCostSpec) : Option (CardFilter × Bool) :=
  costs.findSome? fun
    | { cost := .setPermanentTapped filter tapped, optional := false, cond := none } => some (filter, tapped)
    | _ => none

/-- Eligible controlled permanents for one card's tap or untap cost. -/
def activationPermanentTapChoices (s : GameState) (p : PlayerId) (filter : CardFilter)
    (tapped : Bool) : List ObjId :=
  (permanentDestructionChoices s p filter).filter (canPayActivationTapCost s p tapped)

/-- Collect discounts on a player's first paid hero activation of their turn. -/
def firstHeroActivationDiscount (s : GameState) (p : PlayerId) (source : ObjId) : Nat :=
  if s.active != some p || s.heroAbilityActivatedThisTurn.contains p ||
      !(s.characteristics source).any (·.types.contains .hero) then 0 else
  ((activationArenaZones s).flatMap s.zone).foldl (fun total provider =>
    if !(s.obj? provider).any (!·.faceDown) ||
        !(s.characteristics provider).any (fun card => card.controller == p && !card.abilitiesLost) then total else
    let abilities := ((s.objectFace? provider).map (·.abilities)).getD []
    total + (abilities.filterMap fun
      | .static_ none .self_ (.discountFirstHeroActivationAfterSoulEntry phrase amount) =>
        if s.soulEntryNamesThisTurn.any (fun (player, name) =>
            player == p && (CardFace.containsNameWords { name } phrase)) then some amount else none
      | _ => none).sum) 0

/-- Read a cost that reserves a controlled object from which to remove counters. -/
def activationCounterCost (extra : List ExtraCostSpec) : Option (CardFilter × CounterKind × Nat × Bool) :=
  extra.findSome? fun
    | { cost := .removeCountersFrom filter kind amount attacking, optional := false, cond := none } =>
      some (filter, kind, amount, attacking)
    | _ => none

/-- Public objects whose counters the activating player can spend. -/
def activationCounterChoices (s : GameState) (p : PlayerId) (filter : CardFilter)
    (kind : CounterKind) (amount : Nat) (attacking : Bool) : List ObjId :=
  let candidates := if attacking then (matchingActiveAttackingCard? s filter).toList
    else permanentDestructionChoices s p filter
  candidates.filter fun id => (s.characteristics id).any (·.controller == p) &&
    (s.obj? id).any (fun obj => decide (amount ≤ obj.counterCount kind))

/-- The subtype required to initiate an attack with an activated arena source. -/
def arenaAttackSubtype? : Effect → Option Subtype
  | .prim (.arenaAttack subtype) => some subtype
  | _ => none

/-- The face-up cost and its filter, if it is the only non-tap activation cost. -/
def turnArsenalActivationFilter : List ExtraCostSpec → Option CardFilter
  | [{ cost := .turnArsenalFaceUp, optional := false, cond := none }] => some .any
  | [{ cost := .turnMatchingArsenalFaceUp filter, optional := false, cond := none }] => some filter
  | _ => none

/-- The mandatory one-material choice shared by a discard and destruction activation. -/
def mixedActivationFilter? : List ExtraCostSpec → Option CardFilter
  | [{ cost := .destroyOrDiscard filter 1 0, optional := false, cond := none }] => some filter
  | _ => none

/-- Eligible private hand cards and public controlled permanents for this activation choice. -/
def mixedActivationMaterials (s : GameState) (p : PlayerId) (filter : CardFilter) : List ObjId :=
  ((s.zone (.player p .hand)).filter fun id =>
    (s.objectFace? id).any (cardFaceMatches filter)) ++ permanentDestructionChoices s p filter

/-- This continuous effect expands the banished target of the exact named activation. -/
def activationBanishTargetGrant (s : GameState) (p : PlayerId) (source : ObjId) (effect : ContinuousEffect) : Bool :=
  effect.target == .player p && !effect.waitsForNextTurn &&
    match effect.op with
    | .nextActivationMayTargetAnyBanished card =>
      (s.obj? source).any (fun object => object.kind == .token card)
    | _ => false

/-- Public banished cards available as activation targets for this source. -/
def activationBanishedCandidates (s : GameState) (p : PlayerId) (source : ObjId) : List ObjId :=
  if s.activeEffects.any (activationBanishTargetGrant s p source) then
    (allPlayers s.playerCount).flatMap s.faceUpBanishedContents
  else s.zone (.player p .banished)

/-- Preserve the precise public target zone in the announced layer. -/
def expandedActivationTarget (s : GameState) (p : PlayerId) (source : ObjId)
    (target : Option ObjId) (spec : TargetSpec) : TargetSpec :=
  if spec.kind != .cardInZone .controller .banished ||
      !s.activeEffects.any (activationBanishTargetGrant s p source) then spec else
    let owner := (allPlayers s.playerCount).find? fun owner =>
      target.any (s.faceUpBanishedContents owner).contains
    owner.elim spec (fun who => { spec with kind := .cardInZone (.seated who) .banished })

/-- Find a source-zone requirement among the conditions that all must hold to activate. -/
def activationRequiresCondition (required : Condition) : Condition → Bool
  | .and_ left right => activationRequiresCondition required left || activationRequiresCondition required right
  | condition => condition == required

/-- Read the announced ability and its payable costs from a supported activation zone (CR 1.7.4, 5.2.2). -/
def activationPlan? (s : GameState) (p : PlayerId) (source : ObjId) (index : Nat)
    (target : Option ObjId) (secondTarget : Option ObjId := none) : Option ActivationPlan := do
  if opposingAnnouncementsProhibited s p || ownedCardAnnouncementDenied s p source then none else
  let origin ← ((.player p .hand :: .player p .banished :: .player p .graveyard :: .player p .arsenal ::
    .player p .inventory :: .player p .hero :: activationArenaZones s).find?
    (fun z => (s.zone z).contains source))
  let fromHand := origin == .player p .hand
  let obj ← s.obj? source
  if obj.owner.n ≥ s.playerCount || s.isFrozen source then none else
  let terms ← (do
    let chars ← s.characteristics source
    let (ability, extraUse) ← (activationOptions s source)[index]?
    let .activated nativeSpeed once assets printedCosts condition goAgain effect := ability | none
    let inventory := origin == .player p .inventory
    if inventory != effect.activationInventoryBanishmentCost.isSome ||
        !effect.activationInventoryBanishmentCost.all (fun minimum => minimum ≤ bloodDebtCount s p) then none else
    let mixed := mixedActivationFilter? printedCosts
    let mixedMaterial ← match mixed with
      | none => some none
      | some filter => (target.filter (mixedActivationMaterials s p filter).contains).map some
    let allCosts := match mixed, mixedMaterial with
      | some filter, some id =>
        let cost : ExtraCost := if (s.zone (.player p .hand)).contains id then
            .discardChoice filter 1 else .destroyPermanent filter 1
        [{ cost }]
      | _, _ => printedCosts
    let instant := extraUse.any (·.sharedLimit.isNone)
    let speed := if instant then ActivationSpeed.instant else nativeSpeed
    let cost := if instant then { assets with actionPoints := 0 } else assets
    let nativeIndex := (extraUse.map (·.abilityIndex)).getD index
    let stated := (s.objectFace? source).bind fun face =>
      (face.activationLimits.find? (·.1 == nativeIndex)).map Prod.snd
    let nativeLimit := stated.or (if once then some 1 else none)
    let nativeExhausted := nativeLimit.any fun maximum => maximum ≤ s.activatedThisTurn.count (source, nativeIndex)
    let availableGrant := extraUse.all fun grant =>
      grant.controller == p && chars.controller == p &&
      match grant.sharedLimit with
      | none => !(s.extraBowActivationsUsed.contains (source, grant.id, grant.abilityIndex))
      | some maximum =>
        nativeExhausted && s.extraBowActivationsUsed.countP (fun (id, recorded, _) =>
          id == source && recorded == grant.id) < maximum
    let limit := if extraUse.isSome then none else nativeLimit
    let fromFaceDownArsenal := condition.any (activationRequiresCondition .sourceInFaceDownArsenal)
    if (origin == .player p .banished) != condition.any (activationRequiresCondition .sourceInBanished) ||
        (origin == .player p .graveyard) != condition.any (activationRequiresCondition .sourceInGraveyard) ||
        (origin == .player p .arsenal) != (condition.any (activationRequiresCondition .sourceInFaceUpArsenal) ||
          fromFaceDownArsenal) then none else
    let isTap (entry : ExtraCostSpec) : Bool := match entry.cost with
      | .tapSource | .tapHero | .setPermanentTapped .. => true
      | _ => false
    let delayedDestroy : ExtraCostSpec := { cost := .destroySelfOnCombatClose }
    let attackLinkDestroy : ExtraCostSpec := { cost := .destroySelfOnAttackLinkResolution }
    let destroyOnLink := allCosts.contains attackLinkDestroy
    let scheduleDestruction := allCosts.contains delayedDestroy
    let variableCost : ExtraCostSpec := { cost := .payX }
    let paysX := allCosts.contains variableCost
    let extra := allCosts.filter (fun entry => !isTap entry && entry != delayedDestroy && entry != variableCost && entry != attackLinkDestroy)
    let turnEquipmentFaceUp := extra == [{ cost := .turnSelfFaceUp }]
    let hiddenDestroy := condition == some .sourceEquippedFaceDown &&
      extra == [{ cost := .destroySelf }]
    if (obj.faceDown && !(turnEquipmentFaceUp || hiddenDestroy || fromFaceDownArsenal)) ||
        (turnEquipmentFaceUp && !activationConditionMet s p source (some .sourceEquippedFaceDown)) then none else
    let discardsSource : ExtraCostSpec := { cost := .discardSelf }
    let variableSoul : ExtraCostSpec := { cost := .banishVariableFromSoul }
    let variableSoulCost : Option VariableSoulActivation :=
      if allCosts.contains discardsSource && allCosts.erase discardsSource == [variableSoul] then
        some (if effect.concealBanishedTargetsForSoulX then .banishedCards else .fixedTargets)
      else none
    let discard := variableSoulCost.isSome || (match allCosts.erase discardsSource with
      | [] | [{ cost := .discardChoice _ 1, optional := false, cond := none }] => allCosts.contains discardsSource
      | _ => false)
    let discardDefenseVar := match allCosts with
      | [{ cost := .discardSelfAndAnyHandCards total, optional := false, cond := none }] => some total
      | _ => none
    let banishHand := allCosts == [{ cost := .banishSelfFromHand }]
    let handCost := discard || discardDefenseVar.isSome || banishHand
    let handSpeed := speed == .instant || speed == .attackReaction
    if fromHand != handCost || (fromHand && (!handSpeed || obj.owner != p)) then none else
    let taps ← (allCosts.filter isTap).mapM fun
      | { cost := .tapSource, optional := false, cond := none } => some (source, true)
      | { cost := .tapHero, optional := false, cond := none } =>
        ((s.zone (.player p .hero)).head?).map (·, true)
      | { cost := .setPermanentTapped filter tapped, optional := false, cond := none } =>
        (target.filter (activationPermanentTapChoices s p filter tapped).contains).map (·, tapped)
      | _ => none
    if !(decide (taps.map Prod.fst).Nodup) then none else
    let usesTapChoice := (activationPermanentTapCost allCosts).isSome
    let counterPayment := (activationCounterCost extra).bind fun (filter, kind, amount, attacking) =>
      if extra == [{ cost := .removeCountersFrom filter kind amount attacking }] && !usesTapChoice then
        (target.filter (activationCounterChoices s p filter kind amount attacking).contains).map
          fun id => (p, id, filter, kind, amount, attacking)
      else none
    let arenaAttack := arenaAttackSubtype? effect.body
    let attackLayer := searchesDeckForAttack effect.body
    let canContinue := s.combat.any fun chain => chain.step == .resolution
    let timely := match speed with
      | .action =>
        s.phase == .actionPhase && s.active == some p &&
          (s.combat.isNone || ((arenaAttack.isSome || attackLayer) && canContinue)) &&
          (!attackLayer || !(attackRecipientChoices s p).isEmpty) &&
          (s.zone .stack).isEmpty && s.canTakeAction p
      | .instant => !combatResponseRestricted s p &&
          (nativeSpeed != .instant || !opposingInstantsProhibited s p)
      | .attackReaction =>
        s.combat.any fun cc => cc.step == .reaction &&
          cc.activeLink?.any (fun link => link.attacker == p && !link.isPalaceEventAttack)
      | .defenseReaction => canActivateDefenseReaction s p && !combatResponseRestricted s p
    let bottomHeld := extra == [{ cost := .putHeldCardOnDeckBottom }, { cost := .destroySelf }]
    let bottomHand := extra == [{ cost := .putHandCardOnDeckBottom }, { cost := .destroySelf }] ||
      (bottomHeld && target.isNone)
    let banishOtherDown := extra == [{ cost := .banishHandCardFaceDown }]
    let banishFilter := match extra with
      | [{ cost := .banishHandCard filter, optional := false, cond := none }] => some filter
      | _ => none
    let banishOther := banishOtherDown || banishFilter.isSome
    let discardOther := extra == [{ cost := .discardChoice .any 1 }]
    let destroySelf : ExtraCostSpec := { cost := .destroySelf }
    let sacrificesSource := extra.contains destroySelf
    let banishCost := activationBanishPermanentCost extra
    let otherCosts := match banishCost with
      | none => (extra.erase destroySelf).erase discardsSource
      | some (filter, withoutCounter) =>
        extra.erase { cost := .banishControlledPermanent filter withoutCounter }
    let banishPermanent := banishCost.bind fun (filter, withoutCounter) =>
      (target.filter (activationBanishPermanentChoices s p source filter withoutCounter).contains).map fun object =>
        ({ object, filter, withoutCounter } : ActivationPermanentBanishment)
    let chargeOther := otherCosts == [{ cost := .chargeHandCard }]
    let graveyardColorCost := match otherCosts with
      | [{ cost := .banishGraveyardColors colors, optional := false, cond := none }] =>
        if !colors.isEmpty && colors.map Prod.fst == (colors.map Prod.fst).eraseDups &&
            colors.all (fun (_, count) => decide (0 < count)) &&
            (activationGraveyardColorGroups s p colors).all (fun (choices, count) => count ≤ choices.length)
        then some colors else none
      | _ => none
    let bottomHeldCardCost := match otherCosts with
      | [{ cost := .putHeldCardsOnDeckBottom (count + 1), optional := false, cond := none }] =>
        if count + 1 ≤ (activationHeldCardChoices s p).length then some (count + 1) else none
      | _ => none
    let discardHandCost := if discardDefenseVar.isSome then some (CardFilter.any, 0) else match otherCosts with
      | [{ cost := .discardChoice filter (n + 1), optional := false, cond := none }] =>
        let eligible := ((s.zone (.player p .hand)).erase source).countP fun id =>
          (s.objectFace? id).any (cardFaceMatches filter)
        if !discardOther && n + 1 ≤ eligible then some (filter, n + 1) else none
      | _ => none
    let banishSelf : ExtraCostSpec := { cost := .banishSelf }
    let banishesSource := extra.contains banishSelf
    let soulCosts := extra.erase banishSelf
    let banishSoulCost := match soulCosts with
      | [{ cost := .banishCardsFromSoul (n + 1), optional := false, cond := none }] =>
        if n + 1 ≤ (s.zone (.player p .soul)).length then some (n + 1) else none
      | _ => none
    let banishArenaSource :=
      if banishesSource && origin.isArena && obj.kind.isCard && (soulCosts.isEmpty || banishSoulCost.isSome)
      then some p else none
    let handDestination := if banishOtherDown then some ActivationHandDestination.banishedFaceDown
      else if banishFilter.isSome then some .banishedFaceUp
      else if discardOther then some .discard
    else if chargeOther then some .charge
      else if bottomHand then some .deckBottom else none
    let sourceAttacks := s.combat.any (fun chain => chain.links.any (·.attack == some source))
    let handFilter := banishFilter.getD .any
    let canReserveHand := handDestination.isNone ||
      ((s.zone (.player p .hand)).any (matchesActivationHandFilter s handFilter) &&
        (!bottomHand || speed == .action || (origin == .combatChain && sourceAttacks)))
    let banishSubcard := extra == [{ cost := .banishSubcard }]
    let usesSubcardCost := banishSubcard || extra == [{ cost := .destroySubcard }]
    let subcard := if usesSubcardCost && origin.isArena then
      target.filter (activationSubcardChoices s source).contains else none
    let shuffleSource := extra == [{ cost := .putSelfOnDeckBottom true }]
    let bottomSource := (extra == [{ cost := .putSelfOnDeckBottom }] || shuffleSource) &&
      (origin.isArena || (origin == .player p .graveyard && !shuffleSource)) &&
      obj.kind.isCard && (s.baseCardDefOf? source).any CardDef.isDeckCard
    let removeCounters := match extra with
      | [{ cost := .removeCounters kind n, optional := false, cond := none }] => some (kind, n)
      | _ => none
    let removeCountersX := match extra with
      | [{ cost := .removeCountersX kind, optional := false, cond := none }] => some kind
      | _ => none
    let addCounters := match extra with
      | [{ cost := .addCounters kind n, optional := false, cond := none }] => some (kind, n)
      | _ => none
    let createToken := match extra with
      | [{ cost := .createToken token, optional := false, cond := none }] =>
        if (s.cards.find? token).any (·.front.hasType .token) && !tokenCanCrank s p token &&
            0 < tokenCreationCount s p token 1 (some p) then some token else none
      | _ => none
    let turnArsenalFilter := turnArsenalActivationFilter extra
    let turnArsenalFaceUp := turnArsenalFilter.isSome
    let arsenalCard := turnArsenalFilter.bind fun filter =>
      target.filter fun id => canTurnArsenalCardFaceUp s p id &&
        (filter == .any || (s.objectFace? id).any (cardFaceMatches filter))
    let bottomFaceDownArsenal := extra == [{ cost := .putArsenalCardOnDeckBottom true }]
    let bottomArsenal := bottomFaceDownArsenal || (bottomHeld && target.isSome)
    let bottomCard := if bottomArsenal then
      (target.filter fun id => canBottomArsenalActivation s p id bottomFaceDownArsenal).map (·, bottomFaceDownArsenal)
      else none
    let usesArsenalCost := turnArsenalFaceUp || bottomArsenal
    let canRemove := removeCounters.any fun (kind, n) => decide (n ≤ obj.counterCount kind)
    let surcharge := activationPermanentSurcharge s p extra
    let disease : CardFilter := { subtypes := [.disease] }
    let cureController :=
      if extra == [{ cost := .cureOpposingDisease }] then
        (target.bind (declaredAttackController? s)).filter fun opponent =>
          opponent != p && (cureCandidates s p .opposing).any (fun (_, chars) => chars.controller == opponent)
      else none
    let destroyPermanents := match otherCosts with
      | [{ cost := .destroyPermanent filter (n + 1), optional := false, cond := none }] =>
        let candidates := (permanentDestructionChoices s p filter).filter fun id =>
          (!sacrificesSource || id != source) && banishPermanent.all (·.object != id)
        if n + 1 ≤ candidates.length then some (filter, n + 1) else none
      | _ => cureController.map (fun _ => (disease, 1))
    let destroy := bottomHand || (bottomHeld && bottomCard.isSome) || extra == [destroySelf] ||
      (sacrificesSource && (chargeOther || discardHandCost.isSome || destroyPermanents.isSome ||
        bottomHeldCardCost.isSome || graveyardColorCost.isSome))
    let exhausted := limit.any (fun maximum => maximum ≤ s.activatedThisTurn.count (source, index))
    let spendsAdditionalAttack := exhausted && arenaAttack.isSome &&
      s.activeEffects.any (fun granted => granted.allowsWeaponAttack p source)
    if !timely || !canReserveHand || !availableGrant || chars.abilitiesLost || s.equipmentActivationsDisabled source chars ||
        (!fromHand && chars.controller != p && !effect.anyHeroMayActivate) ||
        !activationConditionMet s p source condition ||
        (banishesSource && banishArenaSource.isNone) ||
        (banishCost.isSome && (banishPermanent.isNone || usesTapChoice ||
          (!otherCosts.isEmpty && destroyPermanents.isNone))) ||
        (exhausted && !spendsAdditionalAttack) ||
        !taps.all (fun (id, tapped) => canPayActivationTapCost s p tapped id) ||
        !(extra.isEmpty || handCost || banishOther || discardOther || discardHandCost.isSome || banishSoulCost.isSome ||
          graveyardColorCost.isSome ||
          chargeOther || destroy || bottomSource || banishArenaSource.isSome || canRemove ||
          removeCountersX.isSome ||
          bottomHeldCardCost.isSome ||
          addCounters.isSome || arsenalCard.isSome || bottomCard.isSome ||
          surcharge.isSome || destroyPermanents.isSome || banishPermanent.isSome || subcard.isSome || createToken.isSome ||
          turnEquipmentFaceUp || counterPayment.isSome) ||
        !(effect.modes.isEmpty && effect.extraCosts.isEmpty) ||
        (nativeSpeed == .action && s.prohibitsActionCategory p
          (arenaAttack.isSome || chars.types.contains .weapon)) ||
        effect.body == .prim .weaponAttack ||
        (arenaAttack.any (fun subtype => !origin.isArena || speed != .action || !chars.subtypes.contains subtype ||
          s.prohibitsAttacksAtPower p chars.basePower || !hasPermittedAttackRecipient s p source)) ||
        ((scheduleDestruction || destroyOnLink) && arenaAttack.isNone) then none else
    let effect := { effect with targets := effect.targets.map fun spec =>
      match spec.kind with
      | .cardDefendingSource _ => { spec with kind := .cardDefendingSource (some source) }
      | .otherAttackOnChainOrQueue _ => { spec with kind := .otherAttackOnChainOrQueue (some source) }
      | _ => expandedActivationTarget s p source target spec }
    let usesCostTarget := usesArsenalCost || usesSubcardCost || usesTapChoice || counterPayment.isSome ||
      banishPermanent.isSome || mixedMaterial.isSome
    let (body, declared, graveyard) ←
      match activationFlickTargets? effect with
      | some specs => do
        if usesCostTarget then none else
        let (body, declared) ← activationFlickResolution? s p specs target secondTarget
        some (body, declared, [])
      | none =>
        match activationGraveyardTargetSpecs? effect with
        | some (first, second) => do
          let a ← target
          let b ← secondTarget
          if !usesCostTarget && a != b && matchesActivationGraveyardTarget s p first a &&
              matchesActivationGraveyardTarget s p second b then
            some (.nop, none, [(first, a), (second, b)])
          else none
        | none => do
          let usesSecondTarget := (turnArsenalFaceUp && effect.targets == [{ kind := .hero }]) ||
            ((usesSubcardCost || usesTapChoice || counterPayment.isSome || banishPermanent.isSome) &&
              !effect.targets.isEmpty)
          if !usesSecondTarget && secondTarget.isSome then none else
          let object := if usesSecondTarget then secondTarget
            else if usesCostTarget then none else target
          let (body, declared) ← activationResolution? s p effect object
          some (body, declared, [])
    if !effect.activationDistinctBanishedActions.all (fun count =>
        let (available, groups) := activationBanishedActionGroups s p
        hasDistinctSelection groups count available) then none else
    let surchargeFromTarget ←
      if effect.activationResourcesPerTargetCost == 0 then some 0 else do
        let (_, target) ← declared
        let cost ← (s.characteristics target).bind (·.baseCost.map AssetCost.resources)
        some (cost * effect.activationResourcesPerTargetCost)
    let resources := cost.resources + surcharge.getD 0 + surchargeFromTarget
    let resources := if arenaAttack.isSome then
        preparedAttackActivationResources s p source (attackActivationFace? s source) (Int.ofNat resources)
      else resources
    let cost := { cost with resources }
    let linkDiscount := (effect.activationDiscountPerChainLink.map fun (tag, amount) =>
      s.controlledChainLinkCount p tag * amount).getD 0
    let permanentDiscount := (effect.activationDiscountForPermanent.map fun (filter, amount) =>
      if (controlledPermanentsMatching s p filter).isEmpty then 0 else amount).getD 0
    some (speed, limit.isSome, extraUse.map (fun grant => (grant.id, grant.abilityIndex)),
      cost, destroy, bottomSource, shuffleSource, banishArenaSource, removeCounters, removeCountersX, arsenalCard,
      bottomCard, goAgain, body, declared, graveyard,
      taps, banishHand, destroyPermanents, cureController, handDestination, handFilter, addCounters, createToken,
      discardHandCost, banishSoulCost, bottomHeldCardCost, subcard, turnEquipmentFaceUp, counterPayment, scheduleDestruction, destroyOnLink,
      effect.invalidActivationTargetEffect, linkDiscount + permanentDiscount, spendsAdditionalAttack,
      graveyardColorCost, banishPermanent, mixedMaterial, discardDefenseVar, paysX, variableSoulCost, effect.activationDistinctBanishedActions, inventory))
  let (speed, tracksUsage, extraBowUse, cost, destroy, bottomSource, shuffleSource, banishArenaSource, removeCounters, removeCountersX, arsenalCard,
    bottomCard, goAgain, body, declared, graveyard,
    taps, banishHand, destroyPermanents, cureController, handDestination, handFilter, addCounters, createToken,
    discardHandCost, banishSoulCost, bottomHeldCardCost, subcard, turnEquipmentFaceUp, counterPayment, scheduleDestruction, destroyOnLink,
    invalidTargetEffect, announcedDiscount, spendsAdditionalAttack, graveyardColorCost, banishPermanent, mixedMaterial, discardDefenseVar, paysX, variableSoulCost, banishedActionTargetCount, concealBanishment) := terms
  let isAction := speed == .action
  let cost := { cost with resources := cost.resources + paymentResourceSurcharge s p }
  let cost := if isAction then
      { cost with actionPoints := max cost.actionPoints 1, resources := cost.resources + nextActionSurcharge s p }
    else cost
  let discount := cardPlayOrActivationDiscount s p
    (((s.characteristics source).map (·.supertypes)).getD [])
  let discounts := firstHeroActivationDiscount s p source + discount + announcedDiscount +
    nextActivationDiscount s p (((s.characteristics source).map (·.subtypes)).getD []) + activationSourceDiscount s p source
  let resourceX := if paysX then some (cost.resources, discounts) else none
  let cost := { cost with resources := cost.resources - discounts }
  let pool := s.poolOf p
  let reserved := if fromHand then some source else mixedMaterial.filter ((s.zone (.player p .hand)).contains)
  let canPitch := if handDestination.isSome then canPitchForActivationHandCost s p cost handFilter
    else if let some count := bottomHeldCardCost then
      canPitchForCost s p cost reserved && count < (activationHeldCardChoices s p).length
    else canPitchForCost s p cost reserved
  if cost.actionPoints ≤ pool.actionPoints && (pool.canPay cost || canPitch) then
    let payment : ActivationPayment :=
      { source, index, origin, owner := obj.owner, destroySource := destroy, resourceX, bottomSource, shuffleSource, banishArenaSource, concealBanishment,
        tracksTurnUsage := tracksUsage, extraBowUse, destroySourceOnCombatClose := scheduleDestruction, destroySourceOnAttackLinkResolution := destroyOnLink,
        spendsAdditionalAttack
        removeCounters, removeCountersX, removeDeclaredCounters := counterPayment, isAction, turnArsenalFaceUp := arsenalCard.map (p, ·)
        bottomArsenalCard := bottomCard.map fun (id, faceDownOnly) => (p, id, faceDownOnly)
        turnEquipmentFaceUp
        isAttackReaction := speed == .attackReaction
        isDefenseReaction := speed == .defenseReaction
        tapTargets := taps.map (fun (id, tapped) => (p, id, tapped)), banishHandSource := banishHand, destroyPermanents
        cureController, handDestination, handFilter, addCounters, createToken, discardHandCost, banishSoulCost,
        banishGraveyardColorCost := graveyardColorCost, bottomHeldCardCost, destroySubcard := subcard, banishPermanent, mixedMaterial, discardDefenseVar, variableSoulCost
        subcardPaymentBanishes := ((activationOptions s source)[index]?).any fun (ability, _) =>
          match ability with
          | .activated _ _ _ extra _ _ _ => extra.any (·.cost == .banishSubcard)
          | _ => false }
    some {
      payment, cost, goAgain, body, target := declared, graveyardTargets := graveyard
      banishedActionTargetCount, invalidTargetEffect }
  else none

/-- The indexed abilities currently available to a player holding priority. -/
def availableActivations (s : GameState) (p : PlayerId) : List (ObjId × Nat × Option ObjId × Option ObjId) :=
  let sources := s.zone (.player p .hand) ++ s.zone (.player p .banished) ++
    s.zone (.player p .graveyard) ++ s.zone (.player p .arsenal) ++ s.zone (.player p .inventory) ++
    s.zone (.player p .hero) ++ (activationArenaZones s).flatMap s.zone
  let candidates := sources.flatMap fun source =>
    (activationOptions s source).zipIdx.flatMap fun ((ability, _), index) =>
      match ability with
      | .activated _ _ _ extra _ _ effect =>
        if let some filter := mixedActivationFilter? extra then
          (mixedActivationMaterials s p filter).map fun id => (source, index, some id, none)
        else if extra.any (·.cost == .putHeldCardOnDeckBottom) then
          (source, index, none, none) :: (s.zone (.player p .arsenal)).map (fun id => (source, index, some id, none))
        else if extra.any (fun entry => (turnArsenalActivationFilter [entry]).isSome ||
            entry.cost == .putArsenalCardOnDeckBottom true) then
          let choices := s.zone (.player p .arsenal)
          if effect.targets == [{ kind := .hero }] &&
              extra.any (fun entry => (turnArsenalActivationFilter [entry]).isSome) then
            choices.flatMap fun id =>
              (activationHeroTargetIds s).map fun hero => (source, index, some id, some hero)
          else choices.map fun id => (source, index, some id, none)
        else if extra.any (fun entry => entry.cost == .destroySubcard || entry.cost == .banishSubcard) then
          (activationSubcardChoices s source).flatMap fun id =>
            if effect.targets.isEmpty then [(source, index, some id, none)]
            else ((activationTargetZones s).flatMap s.zone).map fun target =>
              (source, index, some id, some target)
        else if let some (filter, withoutCounter) := activationBanishPermanentCost extra then
          (activationBanishPermanentChoices s p source filter withoutCounter).flatMap fun id =>
            if effect.targets.isEmpty then [(source, index, some id, none)]
            else ((activationTargetZones s).flatMap s.zone).map fun target =>
              (source, index, some id, some target)
        else if let some (filter, tapped) := activationPermanentTapCost extra then
          (activationPermanentTapChoices s p filter tapped).flatMap fun id =>
            if effect.targets.isEmpty then [(source, index, some id, none)]
            else ((activationTargetZones s).flatMap s.zone).map fun target =>
              (source, index, some id, some target)
        else if let some (filter, kind, amount, attacking) := activationCounterCost extra then
          (activationCounterChoices s p filter kind amount attacking).flatMap fun id =>
            if effect.targets.isEmpty then [(source, index, some id, none)]
            else ((activationTargetZones s).flatMap s.zone).map fun target =>
              (source, index, some id, some target)
        else if effect.targets.isEmpty then [(source, index, none, none)]
        else if (activationFlickTargets? effect).isSome then
          let weapons := ((activationArenaZones s).flatMap s.zone).filter (canFlickDagger s p)
          weapons.flatMap fun weapon =>
            (activationHeroTargetIds s).map (fun hero => (source, index, some weapon, some hero))
        else match activationGraveyardTargetSpecs? effect with
          | some (first, second) =>
            let cards := s.zone (.player p .graveyard)
            let firstChoices := cards.filter (matchesActivationGraveyardTarget s p first)
            let secondChoices := cards.filter (matchesActivationGraveyardTarget s p second)
            firstChoices.flatMap fun a => secondChoices.map fun b => (source, index, some a, some b)
          | none =>
            let ids := match effect.targets with
              | [{ kind := .hero, .. }] | [{ kind := .opposingHero, .. }]
              | [{ kind := .heroWithName _, .. }] | [{ kind := .heroWithRepeatedCardPlay, .. }] =>
                activationHeroTargetIds s
              | [{ kind := .cardInZone .controller .banished, .. }] => activationBanishedCandidates s p source
              | [{ kind := .cardInZone .controller .graveyard, .. }] => s.zone (.player p .graveyard)
              | [{ kind := .cardDefendingSource _, .. }]
              | [{ kind := .cardDefendingControlledAttack _, .. }] => s.zone .combatChain
              | [{ kind := .attackAboveBasePower, .. }] => attacksAboveBasePower s
              | [{ kind := .anyAttack, .. }] | [{ kind := .attackTargetingHeroName _, .. }] =>
                ((s.combat.bind CombatChain.activeLink?).bind (·.attack)).toList
              | [{ kind := .activeAttackingCard, .. }] =>
                ((s.combat.bind CombatChain.activeLink?).bind ChainLink.attackingCard?).toList
              | [{ kind := .attackTargetingYou, filter, .. }] => attackCardsTargetingHero s p filter
              | _ => (activationTargetZones s).flatMap s.zone
            ids.map fun id => (source, index, some id, none)
      | _ => []
  candidates.filter fun (source, index, target, secondTarget) =>
    (activationPlan? s p source index target secondTarget).isSome

/-- Move the reserved hand source to the required destination when paying its effect-cost. -/
def payHandSource (s : GameState) (p : PlayerId) (source : ObjId) (banishSource : Bool) :
    GameState × List Event :=
  let selected := (s.zone (.player p .hand)).filter (· == source)
  if banishSource then banishManyObjs s p false selected else discardManyObjs s p selected

/-- Determine the counters paid from a declared card or the ability source. -/
def ActivationPayment.counterRemoval (payment : ActivationPayment) : Option (ObjId × CounterKind × Nat) :=
  let declared := payment.removeDeclaredCounters.map (fun (_, id, _, kind, amount, _) => (id, kind, amount))
  let own := payment.removeCounters.map (fun (kind, amount) => (payment.source, kind, amount))
  declared.or own

/-- Find the destination for a card paid by placing it on the bottom or destroying it. -/
def activationSourcePlacement (s : GameState) (payment : ActivationPayment) : Zone × Pos × Bool :=
  if payment.bottomSource then (.player payment.owner .deck, .bottom, true)
  else destroyedCardPlacement s payment.source payment.owner

/-- Pay the cost taken from an activation's source before returning priority (CR 5.2.2b). -/
def payActivationCostsAfterArsenal (s : GameState) (payment : ActivationPayment) :
    Option (GameState × List Event) := do
  if let some token := payment.createToken then
    let controller ← (s.characteristics payment.source).map (·.controller)
    let count := tokenCreationCount s controller token 1 (some controller)
    let paid := createTokens s controller token count
    let created := paid.nextId - s.nextId
    if created == 0 then none else
      let events := List.replicate created (.tokenCreated controller controller token)
      some (queueRuleEventTriggers paid events (before := some s), events)
  else
  match payment.turnArsenalFaceUp with
  | some (p, id) =>
    if canTurnArsenalCardFaceUp s p id then
      let card ← s.cardDefOf? id
      let paid := updateSingleObject s id (fun obj => { obj with faceDown := false })
      some (paid, [.madePublic p id card.id])
    else none
  | none =>
    if payment.turnEquipmentFaceUp then
      let object ← s.obj? payment.source
      if !object.faceDown then none else
        let card ← s.cardDefOf? payment.source
        let paid := updateSingleObject s payment.source (fun obj => { obj with faceDown := false })
        some (paid, [.madePublic object.owner payment.source card.id])
    else if let some player := payment.banishArenaSource then
      let (paid, events) := banishManyObjs s player false [payment.source]
      if events.isEmpty then none else some (queueRuleEventTriggers paid events (before := some s), events)
    else
    match payment.origin with
    | .player p .hand =>
      let (paid, events) := payHandSource s p payment.source payment.banishHandSource
      if events.isEmpty then none else some (queueRuleEventTriggers paid events (before := some s), events)
    | _ =>
      if !payment.destroySource && !payment.bottomSource then
        match payment.counterRemoval with
        | none =>
          match payment.addCounters with
          | none => some (s, [])
          | some (kind, n) =>
            let paid := updateSingleObject s payment.source (·.addCounterVal kind n)
            some (paid, [])
        | some (id, kind, amount) =>
          if (s.obj? id).any (fun obj => decide (amount ≤ obj.counterCount kind)) &&
              payment.removeDeclaredCounters.all (fun (player, chosen, filter, k, n, attacking) =>
                (activationCounterChoices s player filter k n attacking).contains chosen) then
            let events := counterRemovalEvents s id kind amount
            let paid := updateSingleObject s id (fun obj => obj.removeCounterVal kind amount)
            some (queueRuleEventTriggers paid events, events)
          else none
      else
        let placement := activationSourcePlacement s payment
        let destination := placement.1
        let (paid, spent) ← moveRuleObj s payment.source destination placement.2.1 placement.2.2
        let destroyed := if !payment.bottomSource && paid.locate spent == some destination then
          [Event.destroyed payment.source] else []
        let shown := if (s.obj? payment.source).any (·.faceDown) then
          (s.cardDefOf? payment.source).toList.map (fun card => Event.madePublic payment.owner payment.source card.id)
          else []
        let events := shown ++ ruleMoveEvents s payment.source spent payment.origin destination ++ destroyed
        some (queueArenaDepartures s paid events, events)

/-- Pay any reserved arsenal card and then the other costs taken from the activation's source. -/
def payActivationSourceCosts (s : GameState) (payment : ActivationPayment) :
    Option (GameState × List Event) := do
  let some (p, id, faceDownOnly) := payment.bottomArsenalCard
    | payActivationCostsAfterArsenal s payment
  if !canBottomArsenalActivation s p id faceDownOnly then none else
  let deck := Zone.player p .deck
  let (withBottomCard, moved) ← moveObj s id deck .bottom true
  let (paid, events) ← payActivationCostsAfterArsenal withBottomCard payment
  return (paid, .moved id moved (.player p .arsenal) deck :: events)

/-- Perform the declared tap state change only while it is still a valid cost. -/
def payActivationTapCost (s : GameState) (p : PlayerId) (id : ObjId) (tapped : Bool) :
    Option GameState :=
  if canPayActivationTapCost s p tapped id then
    some (updateSingleObject s id fun object => { object with tapped })
  else none

/-- Apply the declared tap changes together, failing the payment if any change cannot be made. -/
def payActivationTaps (s : GameState) : List (PlayerId × ObjId × Bool) →
    Option (GameState × List Event)
  | [] => some (s, [])
  | (player, id, tapped) :: remaining => do
    let changed ← payActivationTapCost s player id tapped
    let (paid, events) ← payActivationTaps changed remaining
    let event := if tapped then Event.tapped player id else Event.untapped player id
    some (paid, event :: events)

/-- Pay the declared effect costs atomically, including taps and untaps (CR 5.2.2b). -/
def payActivationSource (s : GameState) (payment : ActivationPayment) :
    Option (GameState × List Event) := do
  let (changed, tapEvents) ← payActivationTaps s payment.tapTargets
  let (paid, events) ← payActivationSourceCosts changed payment
  some (paid, tapEvents ++ events)

/-- Collect the Runechant used for Usurp before finishing card payment (CR 8.3.49). -/
def usurpPaymentFrame? (s : GameState) (p : PlayerId) (layerId : ObjId) : Option Frame :=
  match usurpChoices s p layerId with
  | [] => none
  | [only] => some (.run p layerId false [] [.prim (.payUsurp only)])
  | choices => some (.chooseModal p layerId false [] (choices.map fun id => .prim (.payUsurp id)))

/-- Check that the subcard actually changed zones as required by its activation cost. -/
def paidActivationSubcardCost (p : PlayerId) (id : ObjId) (banish : Bool) (events : List Event) : Bool :=
  if banish then events.any (fun event =>
    match event with | .banished _ _ false (some banisher) => banisher == p | _ => false)
  else events.contains (.destroyed id)

/-- Pay a declared activation's destruction cost and observe its resulting events. -/
def payActivationPermanents (s : GameState) (p : PlayerId) (layerId : ObjId)
    (payment : ActivationPayment) : Option (GameState × List Event) :=
  match payment.destroySubcard with
  | some id =>
    if !(activationSubcardChoices s payment.source).contains id then none else
      let paid := if payment.subcardPaymentBanishes then banishManyObjs s p false [id] else destroyManyObjs s [id]
      if !(paidActivationSubcardCost p id payment.subcardPaymentBanishes paid.2) then none
      else some (queueRuleEventTriggers paid.1 paid.2 (before := some s) (destroyer := some p), paid.2)
  | none =>
    match payment.destroyPermanents with
    | none => some (s, [])
    | some (filter, count) => do
      let selected ← (s.layerMeta.get? layerId.n).bind (·.permanentCost)
      let controller := payment.cureController.getD p
      let (destroyed, events) ← destroySelectedCostPermanents s controller filter count selected
        (allowReplaced := payment.mixedMaterial.isSome)
      let cures := if payment.cureController.isSome then curedEvents s destroyed selected else []
      let recorded := events ++ cures
      some (queueRuleEventTriggers destroyed recorded (before := some s) (destroyer := some p), recorded)

/-- Pay a reserved hand card as part of the same activation transaction. -/
def payActivationSingleHand (s : GameState) (p : PlayerId) (layerId : ObjId)
    (payment : ActivationPayment) : Option (GameState × List Event) := do
  let some destination := payment.handDestination | return (s, [])
  let info ← s.layerMeta.get? layerId.n
  let selected ← info.activationHandCard
  let hand := Zone.player p .hand
  if !(s.zone hand).contains selected || !matchesActivationHandFilter s payment.handFilter selected then none else
  if destination == .discard then
    let paid := discardManyObjs s p [selected]
    let updated := { info with activationHandCard := none }
    let recorded := { paid.1 with layerMeta := paid.1.layerMeta.insert layerId.n updated }
    some (queueRuleEventTriggers recorded paid.2 (before := some s), paid.2)
  else if destination == .charge then
    let actual := soulEntryDestination s selected p
    let (charged, current) ← moveObj s selected actual .bottom false
    let events := [Event.moved selected current hand actual, .charged p current]
    let paid := { charged with
      layerMeta := charged.layerMeta.insert layerId.n { info with activationHandCard := none }
      chargedThisTurn := p :: charged.chargedThisTurn }
    some (queueRuleEventTriggers paid events (before := some s), events)
  else
    let faceDown := destination == .banishedFaceDown
    let banished := faceDown || destination == .banishedFaceUp
    let zone := Zone.player p (if banished then .banished else .deck)
    let (paid, current) ← moveObj s selected zone (if banished then .top else .bottom) faceDown
    let events := [Event.moved selected current hand zone] ++
      (if banished then [.banished p current faceDown (some p)] else [])
    let updated := { info with
      activationHandCard := none
      activationBanishedCard := if banished then some current else none }
    some ({ paid with layerMeta := paid.layerMeta.insert layerId.n updated }, events)

/-- Pay the selected hand discard together with the activation's other costs. -/
def payActivationHand (s : GameState) (p : PlayerId) (layerId : ObjId)
    (payment : ActivationPayment) : Option (GameState × List Event) := do
  let some (filter, count) := payment.discardHandCost | payActivationSingleHand s p layerId payment
  let selected := selectedActivationCostCards s p layerId
  if (payment.discardDefenseVar.isNone && selected.length != count) || selected != selected.eraseDups ||
      selected.contains payment.source || !selected.all (fun id =>
        (s.zone (.player p .hand)).contains id && (s.objectFace? id).any (cardFaceMatches filter)) then none
  else
    let (paid, events) := discardManyObjs s p selected
    some (queueRuleEventTriggers paid events (before := some s), events)

/-- Settle a reserved group of hand and arsenal cards in their declared order (CR 5.2.2b). -/
def payActivationHeldCards (s : GameState) (p : PlayerId) (layerId : ObjId)
    (payment : ActivationPayment) : Option (GameState × List Event) := do
  let some count := payment.bottomHeldCardCost | payActivationHand s p layerId payment
  let selected := selectedActivationCostCards s p layerId
  if selected.length != count || selected != selected.eraseDups ||
      !selected.all (activationHeldCardChoices s p).contains then none
  else
    let deck := Zone.player p .deck
    let (paid, events) := moveManyObjs s selected deck .bottom true
    let bottomed := events.countP fun
      | .moved _ _ _ destination => destination == deck
      | _ => false
    if bottomed != count then none else
      some (queueRuleEventTriggers paid events (before := some s), events)

/-- The exact group or groups to banish as this activation's non-asset cost. -/
def activationBanishGroups (s : GameState) (p : PlayerId) (payment : ActivationPayment) :
    Option (List (List ObjId × Nat)) :=
  (payment.banishSoulCost.map (fun count => [(s.zone (.player p .soul), count)])).or
    (payment.banishGraveyardColorCost.map (activationGraveyardColorGroups s p))

/-- Pay the reserved cards after asset payment, before the activation receives priority. -/
def payActivationCards (s : GameState) (p : PlayerId) (layerId : ObjId)
    (payment : ActivationPayment) : Option (GameState × List Event) := do
  let some groups := activationBanishGroups s p payment | payActivationHeldCards s p layerId payment
  let count := (groups.map Prod.snd).sum
  let selected := selectedActivationCostCards s p layerId
  if selected.length != count || selected != selected.eraseDups ||
      !groups.all (fun (ids, required) => selected.countP ids.contains == required) then none
  else
    let (paid, events) := banishManyObjs s p false selected
    let banished := events.countP fun | .banished _ _ _ _ => true | _ => false
    if banished != count then none else
      some (queueRuleEventTriggers paid events (before := some s), events)

mutual

/-- Bind conditional instructions to the card turned face up to pay for the activation. -/
def Effect.bindArsenalCostFace (face : Option CardFace) : Effect → Effect
  | .ifThen (.turnedArsenalCardMatches filter) yes no =>
    if face.any (cardFaceMatches filter) then yes.bindArsenalCostFace face else no.bindArsenalCostFace face
  | .ifThen condition yes no =>
    .ifThen condition (yes.bindArsenalCostFace face) (no.bindArsenalCostFace face)
  | .seq effects => .seq (effects.bindArsenalCostFace face)
  | other => other

/-- Bind conditional instructions throughout a sequence. -/
def EffectList.bindArsenalCostFace (face : Option CardFace) : EffectList → EffectList
  | .nil => .nil
  | .cons first rest => .cons (first.bindArsenalCostFace face) (rest.bindArsenalCostFace face)

end

/-- Record the activation in the turn histories once its costs have been paid. -/
def recordPaidActivationUse (s committed : GameState) (p : PlayerId) (payment : ActivationPayment)
    (sourceEvents : List Event) : GameState :=
  let newUses := payment.extraBowUse.toList.map fun (grant, index) => (payment.source, grant, index)
  let characteristics := s.characteristics payment.source
  let cannon := characteristics.any (·.subtypes.contains .cannon)
  let weapon := characteristics.any (·.types.contains .weapon)
  let paid := registerDelayedEffect committed p payment.source .combatClose (.prim (.destroy .self_))
    (if payment.destroySourceOnCombatClose then 1 else 0)
  let paid := registerDelayedEffect paid p payment.source .sourceAttackLinkResolves (.prim (.destroy .self_))
    (if payment.destroySourceOnAttackLinkResolution then 1 else 0)
  let effects := if !payment.spendsAdditionalAttack then paid.activeEffects else
    paid.activeEffects.eraseP (fun effect => effect.allowsWeaponAttack p payment.source)
  {
    paid with
    objectAbilitiesActivatedThisTurn :=
      ((s.obj? payment.source).bind (·.kind.cardId?)).toList.map (p, ·) ++ paid.objectAbilitiesActivatedThisTurn
    activeEffects := effects.filter fun effect =>
      effect.nextActivationDiscount p ((characteristics.map (·.subtypes)).getD []) == 0 && !activationBanishTargetGrant s p payment.source effect &&
        (s.combat.isNone ||
          effect.cardPlayOrActivationDiscount p ((characteristics.map (·.supertypes)).getD []) == 0)
    paidAbilityActivationsThisTurn := insertUnique p committed.paidAbilityActivationsThisTurn
    abilityActivationsThisTurn := p :: paid.abilityActivationsThisTurn
    destroyedCardsByPlayerThisTurn := playerDestructionHistory s committed sourceEvents (some p)
    heroAbilityActivatedThisTurn := if (s.characteristics payment.source).any (·.types.contains .hero) then
      insertUnique p committed.heroAbilityActivatedThisTurn else committed.heroAbilityActivatedThisTurn
    extraBowActivationsUsed := newUses ++ committed.extraBowActivationsUsed
    cannonActivatedThisTurn := if cannon then insertUnique p committed.cannonActivatedThisTurn
      else committed.cannonActivatedThisTurn
    weaponActivatedThisTurn := if weapon then insertUnique p committed.weaponActivatedThisTurn
      else committed.weaponActivatedThisTurn }

/-- Complete payment bookkeeping and put the ability or attack on the stack. -/
def finalizePaidActivation (s paidSource paid : GameState) (p : PlayerId) (layerId : ObjId)
    (payment : ActivationPayment) (rest : List Frame) : GameState :=
  let info := paid.layerMeta.getD layerId.n { controller := p }
  let uses := if payment.tracksTurnUsage then (payment.source, payment.index) :: paid.activatedThisTurn
    else paid.activatedThisTurn
  let isAttackProxy := (paid.obj? layerId).any fun layer =>
    match layer.kind with
    | .attackProxy _ _ => true
    | _ => false
  if isAttackProxy && (info.triggerEffect.bind arenaAttackSubtype?).isSome then
      let attack := finishPaidPlay { paid with activatedThisTurn := uses } p layerId false none
        (dropPendingClose rest)
      if info.goAgain then
        let announced := attack.layerMeta.getD layerId.n { controller := p }
        let metadata := { announced with attackKeywords := insertUnique .goAgain announced.attackKeywords }
        { attack with layerMeta := attack.layerMeta.insert layerId.n metadata }
      else attack
    else if isAttackProxy then
      finishPaidPlay paid p layerId false none rest
    else
      let sourceFace := s.objectFace? payment.source
      let pitch := some (payment.index, info.pitchedForPlay)
      let queued := queueCardTriggers paid (paidActivationTriggers paid p (some payment.source) sourceFace pitch ++
        opposingAttackReactionTriggers paid p payment.isAttackReaction ++
        linkReactionPaymentTriggers paid p payment.isAttackReaction payment.isDefenseReaction)
      let resolvedEffect := match payment.turnArsenalFaceUp with
        | some (_, card) => info.triggerEffect.map fun effect =>
          match effect with
          | .prim (.arsenalEffect (.paidFaceUpGoAgain none)) => .prim (.arsenalEffect (.paidFaceUpGoAgain (some card)))
          | _ => effect.bindArsenalCostFace (paidSource.objectFace? card)
        | none =>
          match info.triggerEffect, payment.banishArenaSource with
          | some (.prim (.banishedCardEffect (.returnTappedWithCounter counter none none))), some _ =>
            let banished := (s.obj? payment.source).bind fun original =>
              (paidSource.zone (.player original.owner .banished)).find? fun id =>
                (paidSource.obj? id).any (·.kind == original.kind)
            some (.prim (.banishedCardEffect (.returnTappedWithCounter counter banished)))
          | _, _ => info.triggerEffect
      let resolvedEffect := payment.discardDefenseVar.elim resolvedEffect fun total =>
        let selected := payment.source :: selectedActivationCostCards s p layerId
        let amount := (selected.filterMap (fun id => (s.characteristics id).bind (·.baseDefense))).sum
        resolvedEffect.map (.bindNumber total (.const amount))
      let flush := if queued.pendingTriggers.isEmpty then [] else [.flushTriggers]
      let shuffle := if payment.shuffleSource then [Frame.chanceShuffle (.player payment.owner .deck)] else []
      let tags := (s.characteristics payment.source).map (·.supertypes) |>.getD []
      let consumesGoAgain (effect : ContinuousEffect) : Bool :=
        payment.isAction && effect.appliesMatchingActionGoAgain p tags
      let fromNextAction := queued.activeEffects.any consumesGoAgain && layerCanGainGoAgain queued layerId p
      let remaining := queued.activeEffects.filter (fun effect => !consumesGoAgain effect)
      let attackLayer := resolvedEffect.any searchesDeckForAttack
      let combat := if attackLayer then some { queued.combat.getD { step := .layer } with step := .layer }
        else combatAfterPayment queued p payment.isAttackReaction (playedOrActivated := true)
      { queued with
        combat
        activatedThisTurn := uses
        tookActionThisTurn := if payment.isAction then insertUnique p queued.tookActionThisTurn
          else queued.tookActionThisTurn
        activeEffects := if payment.isAction then effectsAfterPayingAction remaining p else remaining
        layerMeta := queued.layerMeta.insert layerId.n {
          info with activationPayment := none, activationCostCards := [], triggerEffect := resolvedEffect,
                    activationUseOrdinal := if payment.tracksTurnUsage then
                      some (uses.count (payment.source, payment.index)) else none,
                    goAgain := info.goAgain || fromNextAction }
        playRollback := none
        pending := shuffle ++ flush ++ (.priority p 0 :: if attackLayer then dropPendingClose rest else rest) }

/-- Pay permanent banishment and bind the resolution effect to the new public object. -/
def payActivationPermanentBanishment (s : GameState) (p : PlayerId) (layerId : ObjId)
    (payment : ActivationPayment) : Option (GameState × List Event) := do
  let some selected := payment.banishPermanent | return (s, [])
  let candidates := activationBanishPermanentChoices s p payment.source selected.filter selected.withoutCounter
  if !candidates.contains selected.object then none else
  let retained := (s.obj? selected.object).any (·.kind.isCard)
  let (banished, paidEvents) := banishManyObjs s p false [selected.object]
  let current ← paidEvents.findSome? fun
    | .moved old current _ (.player _ .banished) => if old == selected.object then some current else none
    | _ => none
  let state := if retained then banished else removeNonPhysObj banished current
  let events := if retained then paidEvents else paidEvents.filter fun
    | .banished .. => false
    | _ => true
  let metadata := state.layerMeta.getD layerId.n { controller := p }
  let body := match metadata.triggerEffect with
    | some (.prim (.transform (.returnActivationBanishedPermanent counter))) =>
      some (if retained then .prim (.putCrankPermanent current p (some counter)) else .nop)
    | other => other
  let bound := { state with layerMeta := state.layerMeta.insert layerId.n { metadata with triggerEffect := body } }
  some (queueRuleEventTriggers bound events (before := some s), events)

/-- Pay an inventory activation's public-banishment concealment at commitment. -/
def concealActivationBanishment (s : GameState) (p : PlayerId) (payment : ActivationPayment) : GameState :=
  if payment.concealBanishment then concealCards s (s.faceUpBanishedContents p) else s

/-- Finish an activation after paying its assets and effect-costs (CR 5.2.2b). -/
def finishPaidActivation (s : GameState) (p : PlayerId) (layerId : ObjId)
    (payment : ActivationPayment) (rest : List Frame) : Option (GameState × List Event) := do
  let (cardsPaid, cardEvents) ← payActivationCards s p layerId payment
  let (paidSource, sourceEvents) ← payActivationSource cardsPaid payment
  let (destroyed, destroyedEvents) ← payActivationPermanents paidSource p layerId payment
  let (committed, banishmentEvents) ← payActivationPermanentBanishment destroyed p layerId payment
  let paid := recordPaidActivationUse s (concealActivationBanishment committed p payment) p payment sourceEvents
  let finished := finalizePaidActivation s paidSource paid p layerId payment rest
  return (finished, cardEvents ++ sourceEvents ++ destroyedEvents ++ banishmentEvents)

/-- Offer the declared non-asset costs before paying for the activation. -/
def activationPaymentFrame (s : GameState) (p : PlayerId) (layerId : ObjId) (cost : AssetCost)
    (payment : ActivationPayment) : Frame :=
  let banishGroups := activationBanishGroups s p payment
  let cardCost : Option (ZoneKind × List ObjId × Nat) :=
    if let some groups := banishGroups then
      some (.banished, (groups.flatMap Prod.fst).eraseDups, (groups.map Prod.snd).sum)
    else if let some count := payment.bottomHeldCardCost then
      some (.deck, activationHeldCardChoices s p, count)
    else payment.discardHandCost.map fun (filter, count) =>
      (.graveyard, (s.zone (.player p .hand)).filter fun id =>
        id != payment.source && (s.objectFace? id).any (cardFaceMatches filter), count)
  if let some (destination, candidates, count) := cardCost then
      let selection : DeckSearchChoice :=
        { destination := .player p destination, reveal := false, mayFail := false
          shuffleAfter := false, searchesDeck := false, activationCardCost := some (layerId, cost, count)
          cappedSelectionGroups := banishGroups.getD [] }
      .chooseShuffleCards p count candidates [] false (some selection)
    else if payment.handDestination.isSome then
      Frame.chooseHandCardCost p layerId false none (.reserveForActivation cost payment.handFilter)
    else match payment.destroyPermanents with
      | none => Frame.playPayCost p layerId false none cost
      | some (filter, count) =>
        let controller := payment.cureController.getD p
        let candidates := (permanentDestructionChoices s controller filter).filter fun id =>
          !payment.destroySource || id != payment.source
        .choosePermanentCost p layerId false none cost count candidates []

/-- Announce an activation and enter the normal asset payment procedure (CR 5.2.2). -/
def startActivation (s : GameState) (p : PlayerId) (source : ObjId) (index : Nat)
    (target : Option ObjId) (rest : List Frame) (secondTarget : Option ObjId := none) :
    Option (GameState × List Event) := do
  let plan ← activationPlan? s p source index target secondTarget
  let attacks := (arenaAttackSubtype? plan.body).isSome
  let lki := if (s.obj? source).any (·.faceDown) then
    { cardId := none, name := "", owner := plan.payment.owner, controller := p }
    else captureLki s source p
  let lki := if attacks && plan.goAgain then { lki with keywords := insertUnique .goAgain lki.keywords } else lki
  let kind := if attacks then ObjectKind.attackProxy source (some lki)
    else .layer source (some lki) index false
  let layer : Object :=
    { kind
      owner := p, controller := p, timestamp := ⟨s.nextTimestamp⟩ }
  let (stacked, layerId) ← addObject s .stack layer .top
  let info : LayerInfo := {
    controller := p, goAgain := plan.goAgain && layerCanGainGoAgain stacked layerId p,
    triggerEffect := some plan.body,
    isAttackReactionActivation := plan.payment.isAttackReaction,
    isDefenseReactionActivation := plan.payment.isDefenseReaction,
    activationTarget := plan.target, activationGraveyardTargets := plan.graveyardTargets
    invalidTargetEffect := plan.invalidTargetEffect
    heroTarget := plan.target.bind fun (spec, target) => match spec.kind with
      | .heroWithName _ => activationHeroTarget? s target
      | _ => none
    activationTargetConditional := plan.payment.turnArsenalFaceUp.isSome && plan.target.isSome,
    activationPayment := some plan.payment
    activationCostCards := if plan.payment.discardHandCost.isSome then plan.payment.mixedMaterial.toList else []
    permanentCost := if plan.payment.destroyPermanents.isSome then plan.payment.mixedMaterial.map (· :: []) else none }
  let pay := if plan.payment.discardDefenseVar.isSome then
      let others := (s.zone (.player p .hand)).erase source
      if others.isEmpty then Frame.playPayCost p layerId false none plan.cost
      else
        let selection : DeckSearchChoice := {
          destination := .player p .graveyard, reveal := false, mayFail := true,
          shuffleAfter := false, searchesDeck := false,
          activationCardCost := some (layerId, plan.cost, others.length) }
        .chooseShuffleCards p others.length others [] false (some selection)
    else if plan.payment.mixedMaterial.isSome then
      Frame.playPayCost p layerId false none plan.cost
    else if let some (base, reductions) := plan.payment.resourceX then
      let reserved := if plan.payment.origin == .player p .hand then some source else none
      let available := potentialResourceEnergy s p reserved
      let limit := available + reductions - (base + plan.cost.chi)
      Frame.chooseVariableResources p layerId false none plan.cost limit false
    else if let some kind := plan.payment.removeCountersX then
      let available := (s.obj? source).map (·.counterCount kind) |>.getD 0
      Frame.chooseVariableResources p layerId false none plan.cost available false
    else if let some mode := plan.payment.variableSoulCost then
      let available := (s.zone (.player p .soul)).length
      let limit := if mode == .banishedCards then
          min available (publicConcealCandidates s p { scope := .anyBanished }).length
        else available
      .chooseVariableResources p layerId false none plan.cost limit false none
    else activationPaymentFrame s p layerId plan.cost plan.payment
  let revealed := if plan.payment.origin == .player p .hand then
      (s.cardDefOf? source).toList.map (fun card => Event.madePublic p source card.id)
    else []
  let additionalTargets := match plan.body with
    | .prim (.flickDagger _ (.seated target) _ _) => [Event.targetedHero layerId target]
    | _ => []
  some ({ stacked with
    layerMeta := stacked.layerMeta.insert layerId.n info
    playRollback := some s.snapshot
    pending := if attacks then attackRecipientFrames stacked p layerId pay rest
      else if let some count := plan.banishedActionTargetCount then
        let (available, groups) := activationBanishedActionGroups s p
        let candidates := available.filter fun id =>
          hasDistinctSelection groups (count - 1) (removeSelectionGroupPeers groups id available)
        let declaration : DeckSearchChoice := {
          destination := .player p .banished, reveal := false, mayFail := false
          shuffleAfter := false, searchesDeck := false, exactSelectionCount := some count
          exclusiveGroups := groups
          declarePlayTargets := some {
            zone := .activationBanishedActions, layer := layerId
            fromArsenal := false, modeIndex := none, cost := plan.cost } }
        .chooseShuffleCards p count candidates [] false (some declaration) :: rest
      else if searchesDeckForAttack plan.body then
        .chooseAttackRecipient p layerId (attackRecipientChoices s p) :: pay :: rest
      else pay :: rest },
    revealed ++ additionalTargets ++ plan.target.toList.flatMap (fun (spec, id) =>
      match spec.kind with
      | .weapon _ | .anyWeapon => [.targetedWeapon layerId id]
      | .permanent _ => [.targetedPermanent layerId id]
      | .dagger .. =>
        if (s.characteristics id).any (·.types.contains .weapon) then [.targetedWeapon layerId id]
        else [.targetedAttack layerId id]
      | .hero | .opposingHero | .heroWithName _ => (activationHeroTarget? s id).toList.map (.targetedHero layerId)
      | .cardInZone .controller .banished | .cardInZone (.seated _) .banished => [.targetedBanishedAction layerId id]
      | .cardInZone .controller .graveyard => [.targetedGraveyardCard layerId id]
      | .cardDefendingSource _ | .cardDefendingAttack _ | .cardDefendingControlledAttack _ =>
        [.targetedDefendingCard layerId id]
      | .activeAttackingCard | .activeControlledAttackAction => [.targetedCombatCard layerId id]
      | _ => [.targetedAttack layerId id]))

/-- The scope of a deck-search play permission (CR 5.1.1a). -/
def searchPlayOp (s : GameState) (asInstant : Bool) (discount : Nat) : Duration → Option EffectOp
  | .thisTurn =>
    if asInstant then some (.allowBanishedPlayAsInstant discount)
    else if discount > 0 then some (.allowDiscountedBanishedPlay discount)
    else some (.allowBanishedPlay none)
  | .thisCombatChain | .untilEndOfNextTurn => some (.allowBanishedPlay none)
  | .thisChainLink =>
    ((s.combat.bind CombatChain.activeLink?).bind (·.attack)).map
      (fun attack => EffectOp.allowBanishedPlay (some attack))
  | .nextActionPhase => some .allowBanishedPlayInActionPhase
  | _ => none

/-- Apply a selection's entry counter before its arena movement is observed by rule events. -/
def applySelectionEntryCounter (s : GameState) (events : List Event)
    (selection : Option DeckSearchChoice) : GameState :=
  match selection.bind (·.entryCounter) with
  | none => s
  | some kind =>
    let entered := events.findSome? fun
      | .moved _ id _ dst => if dst.isArena then some id else none
      | _ => none
    match entered with
    | none => s
    | some id => updateSingleObject s id (fun obj => obj.addCounterVal kind 1)

/-- Ask for a valid set of hand cards after assets for a Fusion play were paid (CR 5.1.9, 8.3.17). -/
def fusionPaymentFrame? (s : GameState) (p : PlayerId) (layer : ObjId) (fromArsenal : Bool)
    (modeIndex : Option Nat) (requirement : FusionRequirement) : Option Frame :=
  let materials := fusionMaterials s p requirement
  let fuse : FusionSelection := { layer, fromArsenal, modeIndex, requirement, materials }
  let candidates := fuse.continuations [] (materials.map Prod.fst)
  if candidates.isEmpty then none else
    let selection : DeckSearchChoice :=
      { destination := .player p .hand, reveal := true, mayFail := false,
        shuffleAfter := false, searchesDeck := false, fusion := some fuse }
    some (.chooseShuffleCards p requirement.talents.eraseDups.length candidates [] false (some selection))

/-- Open the player's combined-power reveal once the asset costs have been paid. -/
def powerRevealPaymentFrame? (s : GameState) (p : PlayerId) (layer : ObjId) (fromArsenal : Bool)
    (modeIndex : Option Nat) (filter : CardFilter) (minimum : Nat) : Option Frame :=
  let materials := powerRevealMaterials s p filter
  let payment : PowerRevealSelection := { layer, fromArsenal, modeIndex, minimum, materials }
  let candidates := materials.map Prod.fst
  if availableRevealPower materials < minimum then none else
    let selection : DeckSearchChoice :=
      { destination := .player p .hand, reveal := true, mayFail := false,
        shuffleAfter := false, searchesDeck := false, powerReveal := some payment }
    some (.chooseShuffleCards p candidates.length candidates [] false (some selection))

/-- An announced card may pay by banishing any number of matching hand cards. -/
def matchingHandBanishPlayCost? (card : CardDef) : Option (CardFilter × Bool) :=
  match card.front.playEffect with
  | some { extraCosts := [{ cost := .banishMatchingHand filter returns, optional := false, cond := none }], .. } =>
    some (filter, returns)
  | _ => none

/-- Evaluate each card's live power before any of the selected cards move to banishment. -/
def matchingHandBanishChoices (s : GameState) (p : PlayerId) (filter : CardFilter) : List ObjId :=
  (s.zone (.player p .hand)).filter fun id => (s.objectFaceWithLivePower? id).any (cardFaceMatches filter)

/-- Available cards for this banishment payment, with the printed Scrap restriction when applicable. -/
def banishPaymentCandidates (s : GameState) (p : PlayerId) (payment : BanishPlaySelection) : List ObjId :=
  let cards := if payment.source == .graveyard then
      match (s.cardDefOf? payment.layer).bind variableGraveyardBanishCost? with
      | some filter => variableGraveyardBanishChoices s p filter
      | none => s.faceUpGraveyardContents p
    else if payment.source == .hand then
      match (s.cardDefOf? payment.layer).bind matchingHandBanishPlayCost? with
      | some (filter, _) => matchingHandBanishChoices s p filter
      | none => s.zone (.player p .hand)
    else s.zone (.player p payment.source)
  if !payment.scrap then cards else cards.filter fun id =>
    (s.obj? id).any (fun card => !card.faceDown && card.kind.isCard) &&
      (s.characteristics id).any (fun chars => chars.types.contains .equipment || chars.subtypes.contains .item)

/-- Open a banishment selection after paying the asset portion of the cost. -/
def banishPaymentFrame? (s : GameState) (p : PlayerId) (payment : BanishPlaySelection) : Option Frame :=
  let candidates := banishPaymentCandidates s p payment
  if payment.minimum ≤ candidates.length then
    let selection : DeckSearchChoice :=
      { destination := .player p .banished, reveal := false, mayFail := false,
        shuffleAfter := false, searchesDeck := false, banishPayment := some payment }
    some (.chooseShuffleCards p payment.maximum candidates [] false (some selection))
  else none

/-- A required card selection after assets are paid, with an empty inner option if it cannot be paid. -/
def cardSelectionPayment? (s : GameState) (p : PlayerId) (layer : ObjId) (fromArsenal : Bool)
    (modeIndex : Option Nat) : Option (Option Frame) :=
  if let some requirement := s.fusionRequirementForPlay layer then
    some (fusionPaymentFrame? s p layer fromArsenal modeIndex requirement)
  else if let some (filter, minimum) := s.optionalPowerRevealForPlay layer then
    some (powerRevealPaymentFrame? s p layer fromArsenal modeIndex filter minimum)
  else if s.handBanishAlternativeForPlay layer then
    some (banishPaymentFrame? s p ⟨layer, fromArsenal, modeIndex, 1, (s.zone (.player p .hand)).length, .hand, false⟩)
  else if (s.cardDefOf? layer).any (fun card => card.front.playEffect.any fun effect =>
      effect.extraCosts == [{ cost := .banishEntireHand }]) then
    let count := (s.zone (.player p .hand)).length
    if count == 0 then none else
      some (banishPaymentFrame? s p ⟨layer, fromArsenal, modeIndex, count, count, .hand, false⟩)
  else if let some (filter, _) := (s.cardDefOf? layer).bind matchingHandBanishPlayCost? then
    let count := (matchingHandBanishChoices s p filter).length
    if count == 0 then none else
      some (banishPaymentFrame? s p ⟨layer, fromArsenal, modeIndex, 0, count, .hand, false⟩)
  else if ((s.cardDefOf? layer).bind variableGraveyardBanishCost?).isSome && 0 < s.declaredCardX layer then
    let count := s.declaredCardX layer
    some (banishPaymentFrame? s p ⟨layer, fromArsenal, modeIndex, count, count, .graveyard, false⟩)
  else if let some (fromSoul, minimum, maximum) := (s.cardDefOf? layer).bind selectedBanishPlayCost? then
    let source := if fromSoul then ZoneKind.soul else .graveyard
    let maximum := maximum.getD (s.zone (.player p source)).length
    some (banishPaymentFrame? s p ⟨layer, fromArsenal, modeIndex, minimum, maximum, source, false⟩)
  else if (s.cardDefOf? layer).any hasRepeatableChargeCost && !(s.zone (.player p .hand)).isEmpty then
    let hand := s.zone (.player p .hand)
    let choice : DeckSearchChoice :=
      { destination := .player p .soul, reveal := false, mayFail := true
        shuffleAfter := false, searchesDeck := false, chargePayment := some (layer, fromArsenal, modeIndex) }
    some (some (.chooseShuffleCards p hand.length hand [] false (some choice)))
  else
    let count := ((s.objectFace? layer).map (·.keywords.count .scrap)).getD 0
    let payment : BanishPlaySelection := {
      layer, fromArsenal, modeIndex, minimum := 0, maximum := count, source := .graveyard, scrap := true }
    let candidates := banishPaymentCandidates s p payment
    if count == 0 || candidates.isEmpty then none else
      some (banishPaymentFrame? s p { payment with maximum := min count candidates.length })

/-- Reveal the selected cards and finish the paid layer without moving those cards (CR 8.3.17a). -/
def finishFusionPayment (s : GameState) (p : PlayerId) (fusion : FusionSelection)
    (selected : List ObjId) (rest : List Frame) : GameState × List Event :=
  let info := s.layerMeta.getD fusion.layer.n { controller := p }
  let tags := ((fusion.selectedMaterials selected).flatMap Prod.snd).eraseDups
  let paid := { info with additionalCostPaid := true, fusedTalents := tags, fusionRequirement := none }
  let records := { s with layerMeta := s.layerMeta.insert fusion.layer.n paid }
  let events := selected.reverse.filterMap fun id =>
    (s.cardDefOf? id).map (fun card => Event.revealed p id card.id)
  let queued := queueCardTriggers records (compoundRevealTriggers s events)
  (finishPaidPlay queued p fusion.layer fusion.fromArsenal fusion.modeIndex rest, events)

/-- Reveal the paid cards publicly without moving them, and announce the paid layer. -/
def finishPowerRevealPayment (s : GameState) (p : PlayerId) (payment : PowerRevealSelection)
    (selected : List ObjId) (rest : List Frame) : GameState × List Event :=
  let info := s.layerMeta.getD payment.layer.n { controller := p }
  let paid := { info with additionalCostPaid := true, optionalPowerRevealCost := none }
  let records := { s with layerMeta := s.layerMeta.insert payment.layer.n paid }
  let events := selected.reverse.filterMap fun id =>
    (s.cardDefOf? id).map (fun card => Event.revealed p id card.id)
  let queued := queueCardTriggers records (compoundRevealTriggers s events)
  (finishPaidPlay queued p payment.layer payment.fromArsenal payment.modeIndex rest, events)

/-- Keep the chosen cost cards in their original zone until the activating hero pays the assets. -/
def reserveActivationCostCards (s : GameState) (p : PlayerId) (layer : ObjId) (cost : AssetCost)
    (selected : List ObjId) (rest : List Frame) : GameState :=
  let info := s.layerMeta.getD layer.n { controller := p }
  { s with
    layerMeta := s.layerMeta.insert layer.n { info with activationCostCards := selected.reverse }
    pending := .playPayCost p layer false none cost :: rest }

/-- Observe a batch in payment order so a later card can see earlier banishments. -/
def handBanishPaymentFaces (s : GameState) (p : PlayerId) : List ObjId → List (ObjId × CardFace)
  | [] => []
  | id :: rest =>
    match banishOne s id false (some p) with
    | none => handBanishPaymentFaces s p rest
    | some (moved, banishedId, _) =>
      ((s.objectFaceWithLivePower? id).map (banishedId, ·)).toList ++ handBanishPaymentFaces moved p rest

/-- Record the public face of each card actually banished to pay this layer's cost. -/
def recordBanishPayment (s : GameState) (p : PlayerId) (layerId : ObjId) (events : List Event)
    (additional : Bool := true) (scrap : Bool := false) (handOrder : Option (GameState × List ObjId) := none) : GameState :=
  let banished : List (ObjId × CardFace) := match handOrder with
    | some (before, order) => handBanishPaymentFaces before p order
    | none =>
      events.filterMap fun
        | Event.banished _ id false _ => (s.objectFace? id).map (id, ·)
        | _ => none
  let info := s.layerMeta.getD layerId.n { controller := p }
  let paidExtra := additional && (!scrap || !banished.isEmpty)
  let recorded := { info with
    effectCostBanished := banished.map Prod.snd
    effectCostBanishedIds := banished.map Prod.fst
    additionalCostPaid := info.additionalCostPaid || paidExtra
    cardsScrapped := if scrap then banished.length else info.cardsScrapped }
  let returns := ((s.cardDefOf? layerId).bind matchingHandBanishPlayCost?).any Prod.snd
  let returnBody := Effect.seqL (banished.map fun (id, _) => .prim (.moveCard (.declared id) .hand .top false))
  let scheduled := registerDelayedEffect s p layerId (.phase .endPhase) returnBody
    (if returns && !banished.isEmpty then 1 else 0)
  { s with
    layerMeta := s.layerMeta.insert layerId.n recorded
    delayedTriggers := scheduled.delayedTriggers
    nextTimestamp := scheduled.nextTimestamp }

/-- Add one Scrap event for each card actually banished to pay that keyword. -/
def markScrapPayments (scrap : Bool) (player : PlayerId) (events : List Event) : List Event :=
  if !scrap then events else
    events ++ events.filterMap fun
      | .banished _ card _ _ => some (.scrapped player card)
      | _ => none

/-- Banish the selected cards before announcing the play and queuing its triggers. -/
def finishBanishPlayPayment (s : GameState) (p : PlayerId) (payment : BanishPlaySelection)
    (selected : List ObjId) (rest : List Frame) : GameState × List Event :=
  if !selected.all (banishPaymentCandidates s p payment).contains then (rollbackPlay s rest, []) else
    let (paid, events) := banishManyObjs s p false selected.reverse
    let count := events.countP fun | .banished _ _ _ _ => true | _ => false
    if count != selected.length || !payment.accepts count then (rollbackPlay s rest, []) else
      let handOrder := if payment.source == .hand then some (s, selected.reverse) else none
      let recorded := recordBanishPayment paid p payment.layer events
        (!s.handBanishAlternativeForPlay payment.layer) payment.scrap handOrder
      let marked := markScrapPayments payment.scrap p events
      let queued := queueRuleEventTriggers recorded marked (before := some s)
      (finishPaidPlay queued p payment.layer payment.fromArsenal payment.modeIndex rest, marked)

/-- Record each completed Charge and its public card face on the paid layer. -/
def recordRepeatedCharge (s : GameState) (p : PlayerId) (layer : ObjId) (charged : List ObjId) : GameState :=
  let info := s.layerMeta.getD layer.n { controller := p }
  let faces := charged.filterMap s.objectFace?
  let updated := { info with
    additionalCostPaid := info.additionalCostPaid || !charged.isEmpty
    chargedForPlay := !charged.isEmpty
    chargedColor := faces.getLast?.bind (·.color)
    chargedCards := faces }
  { s with
    layerMeta := s.layerMeta.insert layer.n updated
    chargedThisTurn := List.replicate charged.length p ++ s.chargedThisTurn }

/-- Cards moved from hand by an instruction to put them into soul, including the
replacement that puts them into the arena. -/
def cardsMovedForSoul (p : PlayerId) (moves : List Event) : List ObjId :=
  moves.filterMap fun
    | .moved _ id (.player owner .hand) destination =>
      if owner == p && (destination == .player p .soul || destination == .player p .permanent)
      then some id else none
    | _ => none

/-- Keep each Charge event next to its corresponding move. -/
def chargeEventsForMoves (p : PlayerId) (moves : List Event) : List Event :=
  moves.flatMap fun
    | event@(.moved _ id (.player owner .hand) destination) =>
      if owner == p && (destination == .player p .soul || destination == .player p .permanent)
      then [event, .charged p id] else [event]
    | event => [event]

/-- Charge selected hand cards before announcing the paid attack. -/
def finishRepeatedChargePayment (s : GameState) (p : PlayerId) (layer : ObjId) (fromArsenal : Bool)
    (modeIndex : Option Nat) (selected : List ObjId) (rest : List Frame) : GameState × List Event :=
  if selected != selected.eraseDups || !selected.all (s.zone (.player p .hand)).contains then
    (rollbackPlay s rest, [])
  else
    let (moved, moves) := moveManyObjs s selected.reverse (.player p .soul) .bottom false
    let charged := cardsMovedForSoul p moves
    if charged.length != selected.length then (rollbackPlay s rest, []) else
      let events := chargeEventsForMoves p moves
      let paid := queueRuleEventTriggers (recordRepeatedCharge moved p layer charged) events
      (finishPaidPlay paid p layer fromArsenal modeIndex rest, events)

mutual

/-- Resolve comparisons against the card this choice actually banished. -/
def Effect.bindChosenBanishFace (face : Option CardFace) (banished : Option ObjId) : Effect → Effect
  | .ifThen (.chosenBanishMatches filter) yes no =>
    if face.any (cardFaceMatches filter) then yes.bindChosenBanishFace face banished
    else no.bindChosenBanishFace face banished
  | .ifThen condition yes no =>
    .ifThen condition (yes.bindChosenBanishFace face banished) (no.bindChosenBanishFace face banished)
  | .prim (.banishedCardEffect (.searchDeckForSameName duration none)) =>
    .prim (.banishedCardEffect (.searchDeckForSameName duration (face.map CardFace.names)))
  | .prim (.banishedCardEffect (.chooseExactAttackBonus power none)) =>
    .prim (.banishedCardEffect (.chooseExactAttackBonus power banished))
  | .prim (.transform (.copyAttackFace target none)) =>
    .prim (.transform (.copyAttackFace target banished))
  | .seq effects => .seq (effects.bindChosenBanishFace face banished)
  | other => other

/-- Resolve the comparisons independently in each instruction of the sequence. -/
def EffectList.bindChosenBanishFace (face : Option CardFace) (banished : Option ObjId) : EffectList → EffectList
  | .nil => .nil
  | .cons body rest => .cons (body.bindChosenBanishFace face banished) (rest.bindChosenBanishFace face banished)

end

/-- Read the cost printed on a hand card's hidden Heave ability (CR 8.3.18). -/
def heaveCost? (s : GameState) (id : ObjId) : Option Nat :=
  (s.objectFace? id).bind fun face =>
    face.keywords.findSome? fun
      | .heave amount => some amount
      | _ => none

/-- A chosen card that must offer Crank before a face-up arena entrance. -/
def chosenCrankPermanent? (s : GameState) (search : Option DeckSearchChoice) (selected : List ObjId) :
    Option (PlayerId × ObjId × Option CounterKind) := do
  let [id] := selected | none
  let choice ← search
  let .player recipient .permanent := choice.destination | none
  if !choice.moveFaceDown && physicalCardCanCrank s id recipient choice.entryCounter then
    some (recipient, id, choice.entryCounter)
  else none

/-- Selections made while an effect resolves are immediately followed by that effect's
remaining instructions (including an empty continuation). -/
def selectionEffectSource? (rest : List Frame) : Option (PlayerId × ObjId) :=
  match rest with
  | .run controller source _ _ _ :: _ => some (controller, source)
  | _ => none

/-- Finish a deck selection after moving its objects and applying any entry counter. -/
def finishShuffleSelection (s entered : GameState) (events : List Event) (p : PlayerId)
    (selected : List ObjId) (drawSame : Bool) (search : Option DeckSearchChoice)
    (rest : List Frame) : GameState × List Event :=
  let attack := (search.bind (·.attackingDeckCard)).bind fun target =>
      events.findSome? fun
        | .moved _ id (.player owner .deck) .stack =>
          if owner == p && isAttackLayer entered id then some (id, target) else none
        | _ => none
  let metadata := match attack with
    | some (id, target) =>
      let (info, effects) := consumeNextAttackEffects entered id {
         controller := p, attackRecipient := some target, generatedAttack := true, nextAttackEffectsConsumed := true
       } (paidPlay := false)
      (entered.layerMeta.insert id.n info, effects)
    | none => (entered.layerMeta, entered.activeEffects)
  let entered := { entered with layerMeta := metadata.1, activeEffects := metadata.2 }
  let deck := Zone.player p .deck
  let revealed := if search.any (·.reveal) then (cardsForReveal s selected.reverse).filterMap (fun id =>
    (s.cardDefOf? id).map (fun card => Event.revealed p id card.id)) else []
  let heaves := if search.any (·.declareHeave) then selected.reverse.filterMap fun id => do
      let amount ← heaveCost? s id
      let card ← s.cardDefOf? id
      let trigger : PendingTrigger :=
        { id := 0, source := id, sourceLki := captureLki s id p, controller := p
          effect := .heave amount ⟨"WTR_075"⟩ }
      some ((trigger, false), Event.madePublic p id card.id)
    else []
  let putOnTop := search.any (·.putOnTopAfterShuffle)
  let placeOnTop := if putOnTop then selected.head?.toList.map (fun id =>
      Frame.run p id false [] [.prim (.putChosenDeckCardOnTop (.seated p) id)])
    else []
  let drawCount := if search.any (·.drawForBottomedHeldCards) then
      events.countP fun
        | .moved _ _ (.player owner origin) (.player next .deck) =>
          owner == p && next == p && (origin == .hand || origin == .arsenal)
        | _ => false
    else if drawSame then events.length else (search.map (·.drawOnSelection)).getD 0
  let drawRecipient := (search.bind (·.drawRecipient)).getD p
  let (drawController, drawSource) := (search.bind (·.drawSource)).getD (p, ⟨0⟩)
  let draw := if !events.isEmpty && drawCount != 0 then
    [effectDrawFrame drawController drawSource drawRecipient drawCount] else []
  let arsenalReward := if events.any (fun
      | .moved _ _ (.player previousOwner .arsenal) (.player nextOwner .deck) => p == previousOwner && p == nextOwner
      | _ => false) then
    (search.bind (·.arsenalBottomReward)).toList.map fun (source, reward) =>
      Frame.run p source false [] [reward]
    else []
  let token := search.toList.flatMap fun instruction =>
    let moved := events.any fun
      | .moved id _ _ (.player _ .deck) => selected.contains id
      | _ => false
    if !moved then [] else
      instruction.tokenOnSelection.toList.map fun (creator, source, recipient, card) =>
        Frame.run creator source false [] [.prim (.createToken (.seated recipient) card 1)]
  let borrowAura := (search.bind (·.borrowAuraFrom)).toList.flatMap fun (source, previous) =>
    selected.head?.toList.map fun id =>
      Frame.run p source false [] [.prim (.permanentControl (.takeAuraTokenUntilEnd (.seated previous) (some id)))]
  let daggerFlicks := (search.bind (·.flickDaggerOrder)).toList.map fun (source, target) =>
    Frame.run p source false [] (orderedDaggerFlickEffects target selected.reverse)
  let revealHand := (search.bind (·.revealHandChoice)).toList.map fun choice =>
    Frame.run choice.controller choice.source false [] [
      .prim (.finishHandReveal choice.owner selected.reverse choice.followUp) ]
  let pitch := search.toList.flatMap fun choice => choice.pitchDeckPrefix.toList.map fun instruction =>
    Frame.run p instruction.source false [] [
      .prim (.lookAtDeckTop (.seated instruction.owner)
        (.finishPrefixPitch (choice.viewedCards.getD []) selected.head? instruction.filter instruction.reward)) ]
  let graveyardPitch := (search.bind (·.graveyardPitch)).toList.flatMap fun (source, filter) =>
    selected.head?.toList.map fun id => Frame.run p source false [] [.pitchGraveyardCard filter (some id)]
  let delayedArsenal := (search.bind (·.delayedArsenalEntry)).toList.flatMap fun (source, bonus) =>
    events.filterMap fun
      | .moved _ id (.player fromOwner .hand) (.player toOwner .banished) =>
        if fromOwner == p && toOwner == p then
          some (.run p source false [] [.prim (.arsenalEffect (.scheduleBanishmentLoad id bonus))])
        else none
      | _ => none
  let nextHeldChoice := (search.bind (·.heldCardBatch)).toList.flatMap fun batch =>
    heldCardBatchFrames entered { batch with selected := selected ++ batch.selected }
  let sourceShield := (search.bind (·.sourceShield)).toList.flatMap fun (source, recipient, amount, life, kind) =>
    selected.head?.toList.map fun id =>
      Frame.run p source false [] [.prim (.shieldDamageFromChosenSource (.seated recipient) amount life (some id) kind)]
  let arrowBonus := (search.bind (·.loadedArrowKeyword)).toList.flatMap fun keyword =>
    events.filterMap fun
      | .moved _ arrow _ (.player owner .arsenal) =>
        if owner != p then none else
          let modes : List Effect :=
            [.grant .self_ (.addPower (.const 1)) .thisTurn,
             .grant .self_ (.grantKeyword keyword) .thisTurn]
          some (.chooseModal p arrow false [] modes none)
      | _ => none
  let soulInstruction := search.bind (·.soulEntryReward)
  let selectedForSoul := if soulInstruction.isSome then cardsMovedForSoul p events else []
  let charged := if soulInstruction.any (·.2.countsAsCharge) then selectedForSoul else []
  let soulPlacementFace := events.findSome? fun
    | .moved original id _ _ =>
      if selectedForSoul.contains id then s.objectFace? original else none
    | _ => none
  let soulReward := soulInstruction.toList.flatMap fun (source, reward) =>
    soulPlacementFace.toList.flatMap fun face =>
      let token := reward.tokenIf.toList.filterMap fun (filter, token) =>
        if cardFaceMatches filter face then some (Effect.prim (.createToken .controller token 1)) else none
      let draw := if reward.drawIf.any (fun filter => cardFaceMatches filter face) then
        [Effect.prim (.draw .controller (.const 1))] else []
      let arrivedInSoul := events.any fun
        | .moved _ _ (.player fromOwner .hand) (.player toOwner .soul) => fromOwner == p && toOwner == p
        | _ => false
      let damage := if !arrivedInSoul then [] else reward.arcaneDamage.toList.map fun (target, amount) =>
        let value := NumExpr.const (Int.ofNat amount)
        match target with
        | .inl object => Effect.prim (.dealDamageToLiving .arcane object value)
        | .inr player => Effect.prim (.dealDamage .arcane player value)
      let effects := token ++ draw ++ damage
      if effects.isEmpty then [] else [.run p source false [] effects]
  let arcaneReward := (search.bind (·.arcaneDamageOnHandSelection)).toList.flatMap fun (source, target) =>
    let count := events.countP fun
      | .moved _ _ _ (.player recipient .hand) => recipient == p
      | _ => false
    if count == 0 then [] else
      [.run p source false [] [.prim (.dealDamage .arcane (.seated target) (.const (Int.ofNat count)))]]
  let shuffle := if search.all (fun choice => choice.shuffleAfter &&
      (!choice.requireMoveForShuffle || !events.isEmpty)) then
    [.chanceShuffle (.player ((search.bind (·.shuffleDeckOwner)).getD p) .deck)] else []
  let searchNames := (search.bind (·.banishNameChoice)).toList.map fun (source, owner, count) =>
    let names := (selected.head?.bind entered.characteristics).map DerivedChars.allNames |>.getD []
    Frame.run p source false [] [.prim (.privateCardMove (.searchForChosenBanishNames owner count names))]
  let topOrder : List Frame := match search with
    | some choice =>
      if choice.reorderTop then
        let owner := match choice.destination with
          | .player owner .deck => owner
          | _ => p
        let effects := if choice.destination == .eventDeck then
          [Effect.prim (.heroGroup (.reorderPalaceDeck selected.reverse))]
        else if choice.reorderSelectedOnTop then
          let order := if deckTopMovesToBottom entered then selected.reverse else selected
          order.map fun id => Effect.prim (.putChosenDeckCardOnTop (.seated owner) id)
        else [.prim (.reorderDeckPrefix (.seated owner) selected.reverse)]
        [.run p ⟨0⟩ false [] effects]
      else match choice.sameNameDeck with
        | none => []
        | some (owner, _) =>
          let deck := Zone.player owner .deck
          let remaining := (choice.viewedCards.getD []).filter (entered.zone deck).contains
          if remaining.length < 2 then [] else
            let order : DeckSearchChoice :=
              { destination := deck, reveal := false, mayFail := false, shuffleAfter := false,
                searchesDeck := false, topSelection := some remaining.length, reorderTop := true }
            [.chooseShuffleCards p remaining.length remaining [] false (some order)]
    | none => []
  let inspectedOrder := search.toList.flatMap fun choice =>
    match choice.defenderInspection, choice.defendingPlayer with
    | some (source, .deckTop ..), some owner =>
      let deck := Zone.player owner .deck
      let remaining := (choice.viewedCards.getD []).filter fun id =>
        !(selected.contains id) && (entered.zone deck).contains id
      match remaining with
      | [] => []
      | [only] => [.run p source false [] [.prim (.putChosenDeckCardOnTop (.seated owner) only)]]
      | _ =>
        let order : DeckSearchChoice := {
          destination := deck, reveal := false, mayFail := false, shuffleAfter := false, searchesDeck := false
          viewedCards := some remaining, topSelection := some remaining.length
          reorderTop := true, reorderSelectedOnTop := true }
        [.chooseShuffleCards p remaining.length remaining [] false (some order)]
    | _, _ => []
  let bottomSelection := match search.bind (·.bottomSelection) with
    | some (.lookedAt viewed) =>
      let remaining := viewed.filter fun id =>
        (entered.zone deck).contains id && (!putOnTop || !(selected.contains id))
      if remaining.isEmpty then [] else
        let choice : DeckSearchChoice :=
          { destination := deck, reveal := false, mayFail := false, shuffleAfter := false,
            searchesDeck := false, bottomSelection := some (.order remaining.length) }
        [.chooseShuffleCards p remaining.length remaining [] false (some choice)]
    | some (.order _) =>
      [.run p ⟨0⟩ false [] [.prim (.putChosenDeckCardsOnBottom (.seated p) selected.reverse)]]
    | some (.viewedTop owner) =>
      if selected.isEmpty then [] else
        [.run p ⟨0⟩ false [] [.prim (.putChosenDeckCardsOnBottom (.seated owner) selected)]]
    | some (.moveToBottom _) | some (.moveUpToBottom _) | none => []
  let graveyardPower : List Frame := (search.bind (·.graveyardRecoveryPower)).toList.filterMap fun (source, amount) =>
    let recovered := events.any fun
      | .moved _ id (.player owner .graveyard) (.player recipient .deck) =>
        owner == p && recipient == p && (entered.zone deck).contains id
      | _ => false
    if recovered && (entered.combat.bind CombatChain.activeLink?).any (·.attack == some source) then
      some (.run p source false [] [.grant .self_ (.addPower (.const amount)) .thisChainLink])
    else none
  let movedToBanished := events.filterMap fun
    | .moved _ id _ (.player owner .banished) => some (owner, id)
    | _ => none
  let banished := movedToBanished.map Prod.snd
  let banishedDefense := if banished.isEmpty then [] else
    (search.bind (·.defendAfterBanishment)).toList.map fun source =>
      Frame.run p source false [] [.prim (.chooseDefendingCardMove (.joinBanishedCards banished) .any)]
  let randomArsenal := (search.bind (·.randomArsenalAfterBanish)).toList.flatMap fun (source, count) =>
    let zone := Zone.player p .banished
    let cards := movedToBanished.filterMap fun (owner, id) =>
      if owner == p && (entered.obj? id).any (·.faceDown) then some id else none
    if cards.length != count || count == 0 then []
    else
      let random := if count > 1 then [Frame.chanceShufflePrefix zone count] else []
      random ++ [.run p source false [] [.prim (.privateCardMove (.arsenalRandomBanishment cards))]]
  let faceDownPermission := search.bind (·.faceDownPlayableFilter)
  let playable := banished.filter fun id =>
    faceDownPermission.isSome ||
      search.all (fun choice => (entered.objectFace? id).any (cardFaceMatches choice.playableFilter))
  let rebanishing := search.any (·.rebanishOnGraveyard)
  let permissions : List ContinuousEffect := ((search.bind (·.playableDuration)).bind fun duration =>
    let opcode := (faceDownPermission.map EffectOp.allowFaceDownBanishedPlay).orElse fun _ =>
      searchPlayOp s (search.any (·.playAsInstant)) ((search.map (·.resourceDiscount)).getD 0) duration
    opcode.map fun op =>
      playable.zipIdx.flatMap fun (id, index) =>
        let timestamp := entered.nextTimestamp + (if rebanishing then 2 * index else index)
        let permission : ContinuousEffect :=
          { id := timestamp
            source := id
            controller := if duration == .untilEndOfNextTurn then
              ((entered.obj? id).map (·.owner)).getD p else p
            target := .obj id
            op := op
            duration := if duration == .nextActionPhase then .untilEndOfNextTurn else duration
            endAfterTurnOf := if duration == .untilEndOfNextTurn || duration == .nextActionPhase then
              (entered.obj? id).map (fun object => (object.owner, s.turn)) else none
            waitsForNextTurn := duration == .nextActionPhase
            timestamp := ⟨timestamp⟩ }
        if rebanishing then
          [permission, { permission with
            id := timestamp + 1, timestamp := ⟨timestamp + 1⟩
            target := .playTrackedCard id, op := .rebanishOnGraveyard }]
        else [permission]).getD []
  let bonuses : List ContinuousEffect := match search.bind (·.arsenalEntryBonus) with
    | none => []
    | some (source, bonus) =>
      let loaded := events.filterMap fun
        | .moved _ id _ (.player owner .arsenal) => if owner == p then some id else none
        | _ => none
      loaded.foldl (fun modifiers id =>
        let first := entered.nextTimestamp + permissions.length + modifiers.length
        modifiers ++ arsenalEntryBonuses entered p source id bonus first) []
  let bonuses := bonuses ++ (search.bind (·.banishedAttackBonus)).toList.flatMap fun (source, bonus) =>
    let op := match bonus with
      | .power amount => some (EffectOp.addPower amount)
      | .keyword keyword => some (.grantKeyword keyword)
      | .resourceDiscount _ => none
    op.toList.flatMap fun modifier =>
      playable.zipIdx.map fun (id, index) =>
        let timestamp := entered.nextTimestamp + permissions.length + bonuses.length + index
        { id := timestamp, source, controller := p, target := .playTrackedCard id
          op := modifier, duration := .thisTurn, timestamp := ⟨timestamp⟩ }
  let continuation := search.bind (·.banishContinuation)
  let recovered := events.any fun
    | .moved _ _ (.player _ .graveyard) (.player owner .hand) => owner == p
    | _ => false
  let recoveryReward := if !recovered then [] else
    (search.bind (·.keywordOnHandMove)).toList.map fun (source, keyword) =>
      Frame.run p source false [] [.grant .self_ (.grantKeyword keyword) .thisChainLink]
  let afterBanish := (continuation.bind fun plan => do
    if search.any (fun choice => choice.requiresOneFromEachGroup &&
        banished.length != choice.exclusiveGroups.length) then none else
    let id ← banished.head?
    let face := (entered.objectFace? id).map fun printed =>
      ((entered.characteristics id).map fun live =>
        { printed with name := live.name, splitNames := live.names }).getD printed
    let branch := if face.any (cardFaceMatches plan.classify) then plan.ifMatches else plan.otherwise
    some (.run plan.controller plan.source plan.fromArsenal plan.env [branch.bindChosenBanishFace face (some id)])).toList
  let crankEntry := (chosenCrankPermanent? s search selected).toList.map fun (player, card, kind) =>
    Frame.run player card false [] [.prim (.putCrankPermanent card player kind)]
  let decomposition := (search.bind (·.decomposing)).toList.flatMap fun plan =>
    if movedToBanished.length == 3 then [.run p plan.source plan.fromArsenal plan.env [plan.reward]] else []
  let pairDamage : List Frame := match search.bind (·.banishedActionPairDamage), movedToBanished with
    | some (source, amount), [(owner, first), (otherOwner, second)] =>
      let kinds := [first, second].filterMap entered.objectFace?
      if owner == otherOwner && kinds.any (cardFaceMatches .attackAction) &&
          kinds.any (cardFaceMatches { types := [.action], excludeSubtypes := [.attack] }) then
        [.run p source false [] [.prim (.dealDamage .arcane (.seated owner) (.const amount))]]
      else []
    | _, _ => []
  let banishedAttackEffects : List ContinuousEffect := match search.bind (·.banishedAttackPower), selected with
    | some (source, talent, power), [id] =>
      let timestamp := entered.nextTimestamp + permissions.length + bonuses.length
      let permission : ContinuousEffect := {
        id := timestamp, source, controller := p, target := .obj id, op := .allowBanishedPlay none
        duration := .thisTurn, timestamp := ⟨timestamp⟩ }
      [permission, { permission with
        id := timestamp + 1, timestamp := ⟨timestamp + 1⟩
        target := .playTrackedCard id, op := .addPowerAgainstHeroTalent talent power }]
    | _, _ => []
  let credit := (search.bind (·.banishingPlayer)).or (continuation.map (·.controller))
  let view := if search.any (·.inspectSelected) then acknowledgePrivateCards p selected.reverse else []
  let discard := (search.bind (·.discardSelection)).toList.flatMap fun (owner, draw) =>
    selected.head?.toList.map fun id => Frame.run p ⟨0⟩ false [] [.prim (.discardInspectedCard owner id draw)]
  let distribution := (search.bind (·.counterDistribution)).toList.flatMap fun placement =>
    selected.reverse.eraseDups.map fun id =>
      let change := match placement.transfer with
        | some (filter, _) => .instructCounters placement.kind (.gatherFrom filter id (selected.count id))
        | none => if placement.clearAll then Prim.removeAllCounters (.declared id) (some placement.kind)
          else .addCounter (.declared id) placement.kind (.const (Int.ofNat (placement.amount * selected.count id)))
      Frame.run p placement.source false [] [.prim change]
  let unpaid := search.toList.flatMap fun choice =>
    choice.maintenancePayment.toList.flatMap fun (source, count, origin) =>
      let paid := events.countP fun
        | .moved _ _ previous current => previous == origin && current == choice.destination
        | _ => false
      if paid == count then [] else [Frame.run p source false [] [.prim (.destroy .self_)]]
  let exchange := (search.bind (·.cycleArsenal)).toList.flatMap fun (source, subtype, keyword) =>
    selected.head?.toList.map fun id =>
      Frame.run p source false [] [.prim (.cycleArsenal .controller subtype keyword (some id))]
  let defenderOrigin := (search.bind (·.defendingSource)).getD .deck
  let defender := (search.bind (·.defendingPlayer)).getD p
  let movedDefenders := events.filterMap fun
    | .moved original id (.player owner origin) .combatChain =>
      if owner == defender && origin == defenderOrigin then some (original, id) else none
    | _ => none
  let defenders := movedDefenders.map Prod.snd
  let assignments := (search.map (·.defendingTargets)).getD []
  let combat := entered.combat.map fun chain => chain.updateActiveLink fun link =>
    let added := movedDefenders.foldl (fun current (original, id) =>
      current.addDefender id (defenderOrigin == .hand) ((entered.objectFace? id).any (·.hasType .action))
        (recipient := assignments.lookup original)) link
    if chain.step == .attack || chain.step == .defend then
      { added with earlierDefenders := link.earlierDefenders ++ defenders }
    else added
  let individualDefense := (defenders.head?.map (nextDefendEffects entered defender ·)).getD entered.activeEffects
  let defenseEffects := nextDefendGroupEffects entered defender defenders individualDefense
  let inspectedDefense := (search.bind (·.defenderInspection)).toList.flatMap fun (source, inspection) =>
    match inspection with
    | .hand _ => []
    | .deckTop _ color =>
      defenders.filterMap fun id => do
        let chars ← entered.characteristics id
        if chars.color == some color then
          let effect : ContinuousEffect := {
            id := entered.nextTimestamp
            source := source
            controller := p
            target := .obj id
            op := .setBaseDefense 0
            duration := .thisCombatChain
            timestamp := ⟨entered.nextTimestamp⟩ }
          some effect
        else none
  let stageStartingGraveyard := search.any (·.stageStartingGraveyard)
  let startingGraveyardCards := if !stageStartingGraveyard then entered.startingGraveyardCards else
    entered.startingGraveyardCards ++ events.filterMap fun
      | .moved _ id (.player owner .deck) (.player sameOwner .inventory) =>
        if owner == p && sameOwner == p then some (p, id) else none
      | _ => none
  let actionDefenders := if defenders.any (fun id => matchesPublicCombatCard entered .attackAction id)
    then insertUnique defender entered.attackCardDefendersThisTurn else entered.attackCardDefendersThisTurn
  let returnFrames : List Frame := (search.bind (·.banishReturnOwner)).toList.flatMap fun owner =>
    movedToBanished.filterMap fun (o, id) =>
      if o == owner then some (Frame.run p ⟨0⟩ false []
        [.onPlayerEndPhase (.seated owner) (.prim (.moveCard (.declared id) .hand .top false))])
      else none
  let aimFrames : List Frame := if search.any (·.loadedArrowAim) then
      (events.filterMap fun
        | .moved _ id _ (.player owner .arsenal) => if owner == p then some id else none
        | _ => none).map fun id =>
          Frame.run p ⟨0⟩ false [] [.prim (.addCounter (.declared id) .aim (.const 1))]
    else []
  let finished := { entered with
    combat
    startingGraveyardCards
    attackCardDefendersThisTurn := actionDefenders
    chargedThisTurn := List.replicate charged.length p ++ entered.chargedThisTurn
    pending := exchange ++ arcaneReward ++ shuffle ++ placeOnTop ++ topOrder ++ inspectedOrder ++ bottomSelection ++ draw ++ arsenalReward ++ token ++ soulReward ++
      afterBanish ++ randomArsenal ++ decomposition ++ pairDamage ++ recoveryReward ++ crankEntry ++
      view ++ searchNames ++ discard ++ distribution ++ unpaid ++ banishedDefense ++ arrowBonus ++ revealHand ++ daggerFlicks ++ borrowAura ++ sourceShield ++ pitch ++
      graveyardPitch ++ graveyardPower ++ delayedArsenal ++ nextHeldChoice ++ returnFrames ++ aimFrames ++ rest
    activeEffects := defenseEffects ++ permissions ++ bonuses ++ banishedAttackEffects ++ inspectedDefense
    nextTimestamp := entered.nextTimestamp + permissions.length + bonuses.length + banishedAttackEffects.length + inspectedDefense.length }
  let recorded := if stageStartingGraveyard then [] else
    revealed ++ heaves.map Prod.snd ++ events ++ charged.map (.charged p) ++
    movedToBanished.map (fun (owner, id) =>
    .banished owner id ((entered.obj? id).any (·.faceDown)) credit)
  let defenseTriggers := (defenders.flatMap (defendingCardTriggers finished defender · (defenderOrigin == .arsenal))) ++
    attackDefendedTriggers finished defenders
  let spectra := (attack.bind fun (_, target) => target.permanent?).toList.flatMap fun id =>
    if !attackableWithSpectra s id then [] else
      (s.characteristics id).toList.map fun card =>
        ({ id := 0, controller := card.controller, source := id, sourceLki := captureLki s id card.controller
           effect := .prim (.destroy (.declared id)) : PendingTrigger }, false)
  let queued := queueCardTriggers finished (heaves.map Prod.fst ++ defenseTriggers ++ spectra)
  let layers := defenders.foldl (recordReplicatedChainFaces queued) queued.layerMeta
  let queued := { queued with layerMeta := layers }
  let attribution := ((search.bind (·.banishingSource)).or
    (continuation.map fun plan => (plan.controller, plan.source))).or (selectionEffectSource? rest)
  (queueRuleEventTriggers queued recorded (resolvingActionOrActivation s rest)
    (before := some s) (source := attribution), recorded)

/-- A selected card joins the active link only if no rule forbids that defense (CR 7.0.5b). -/
def allowedShuffleMovers (s : GameState) (player : PlayerId) (search : Option DeckSearchChoice)
    (selected : List ObjId) : List ObjId :=
  let movers := if (chosenCrankPermanent? s search selected).isSome then [] else
    let order := shuffleSelectionMovers search selected
    let destination := (search.map (·.destination)).getD (.player player .deck)
    let redirected := shuffleSelectionPosition search == .top &&
      deckInsertionPosition s destination .top == .bottom
    if redirected && search.any (·.topSelection.isSome) then order.reverse else order
  if !search.any (fun choice => choice.destination == .combatChain) then movers else
    let forced := search.any (·.defendingPlayer.isSome)
    let defender := (search.bind (·.defendingPlayer)).getD player
    match s.combat.bind CombatChain.activeLink? with
    | some link =>
      let original := if link.additionalAttackRecipients.isEmpty || !link.attackedHeroes.contains defender then link
        else link.focusAttackRecipient (.hero defender) defender
      if original.defender != defender || !original.targetsHero then [] else
      let origin := (search.bind (·.defendingSource)).getD .deck
      let assignments := (search.map (·.defendingTargets)).getD []
      let eligible := movers.filter fun id =>
        let focused := (assignments.lookup id).map (fun target =>
          link.focusAttackRecipient target ((target.defendingHero s).getD defender)) |>.getD original
        (s.zone (.player defender origin)).contains id &&
          !s.isCardNameRestricted id (forPlay := true) (announcing := some defender) &&
          linkAllowsDefender s focused id && (s.characteristics id).any (fun card =>
            (card.defense.isSome || search.any (·.defenderInspection.isSome)) &&
              !s.hasObjectRestriction id .preventDefending &&
              (!card.types.contains .equipment || !linkForbidsEquipment s focused) &&
              (card.types.contains .block || linkCanAddNonBlockDefense s focused) &&
              (origin == .deck || origin == .banished || ((forced || canActivateDefenseReaction s defender) &&
                canLinkTakeDefenseReaction s original defender (origin == .hand) (card.types.contains .block))) &&
              (!card.types.contains .action || !linkHasKeyword s link .overpower ||
                focused.defendedActionCount == 0))
      if origin != .banished || !linkHasKeyword s link .overpower then eligible
      else
        let (_, allowed) := eligible.foldl (fun (assigned, kept) id =>
          let group := assignments.lookup id
          if assigned.contains group then (assigned, kept) else (group :: assigned, id :: kept)) ([], [])
        allowed.reverse
    | none => []

/-- A forced reveal can determine the selected card's movement without another player choice. -/
def finishRevealSelection (s : GameState) (selected : List ObjId) (search : Option DeckSearchChoice) :
    Option DeckSearchChoice :=
  search.map fun choice =>
    match choice.revealHandChoice, selected with
    | some request, [id] =>
      if request.followUp != .defendActionOrDiscard then choice
      else if (s.characteristics id).any (·.types.contains .action) then
        { choice with
          revealHandChoice := none, reveal := true, destination := .combatChain
          defendingSource := some .hand, defendingPlayer := some request.owner }
      else
        { choice with revealHandChoice := none, reveal := true, discardSelection := some (request.owner, false) }
    | _, _ => choice

/-- Resolve a confirmed search or shuffle selection, then schedule shuffle and draw (CR 8.5.19, 8.5.20b). -/
def confirmShuffleCards (s : GameState) (p : PlayerId) (selected : List ObjId)
    (drawSame : Bool) (search : Option DeckSearchChoice) (rest : List Frame) : GameState × List Event :=
  let destination := (search.map (·.destination)).getD (.player p .deck)
  let position := shuffleSelectionPosition search
  let movers := allowedShuffleMovers s p search selected
  let moved := moveManyObjs s movers destination position (search.any (·.moveFaceDown))
  let entered := applySelectionEntryCounter moved.1 moved.2 search
  finishShuffleSelection s entered moved.2 p selected drawSame search rest

/-- Public attack targets to which an effect may assign a defender. -/
def defendingRecipientCandidates (s : GameState) (link : ChainLink) : List AttackTarget :=
  link.attackRecipients.filter fun target =>
    validAttackRecipient s link.attacker target (link.attackSource.or link.attack) link.attack

/-- Ask the effect controller to assign each selected card before adding the defenders. -/
def finishOrChooseDefendingRecipients (s : GameState) (p : PlayerId) (selected : List ObjId)
    (drawSame : Bool) (search : Option DeckSearchChoice) (rest : List Frame) : GameState × List Event :=
  let fallback := fun _ : Unit => confirmShuffleCards s p selected drawSame search rest
  match search, s.combat.bind CombatChain.activeLink? with
  | some wanted, some link =>
    if wanted.defendingSource.isNone || selected.isEmpty || link.additionalAttackRecipients.isEmpty then
      fallback ()
    else
      let candidates := defendingRecipientCandidates s link
      match candidates with
      | [] => fallback ()
      | [target] =>
        let assigned := { wanted with defendingTargets := selected.map (·, target) }
        confirmShuffleCards s p selected drawSame (some assigned) rest
      | _ =>
        let chooser := (selectionEffectSource? rest).map Prod.fst |>.getD p
        let choice := DefendingRecipientChoice.cards p selected selected.reverse drawSame wanted
        ({ s with pending := .chooseDefendingRecipient chooser candidates choice :: rest }, [])
  | _, _ => fallback ()

/-- Enumerate ordered selections of printed modes up to each mode's allowed count. -/
def orderedTriggerModes : Nat → List Effect → List (List Effect)
  | 0, _ => [[]]
  | count + 1, available =>
    available.eraseDups.flatMap fun mode =>
      (orderedTriggerModes count (available.erase mode)).map (mode :: ·)

/-- Add a triggered layer with its declared targets, then continue trigger ordering (CR 6.6.6). -/
def stackPendingTrigger (s : GameState) (p : PlayerId) (trig : PendingTrigger)
    (hero : Option PlayerId) (equipment : Option ObjId) (graveyard : List ObjId)
    (rem : List PlayerId) (rest : List Frame) (secondTarget : Option ObjId := none) :
    Option (GameState × List Event) := do
  let layerObj : Object :=
    { kind := .layer trig.source (some trig.sourceLki) trig.abilityIdx true
      owner := p
      controller := p
      timestamp := ⟨s.nextTimestamp⟩ }
  let (s1, lid) ← addObject s .stack layerObj .top
  let remTrigs := s1.pendingTriggers.filter (fun t => t.id != trig.id)
  let living := (trig.livingTarget.filter (·.maxCount == some 1)).bind fun spec => equipment.map (·, spec)
  let livingTargets := (trig.livingTarget.filter (·.maxCount == some 2)).map fun spec =>
    (spec, equipment.toList ++ secondTarget.toList)
  let selectedAttack := if let some spec := trig.optionalAttackTarget then
    equipment.map (spec, ·)
    else trig.attackTarget
  let declared := if trig.optionalAttackTarget.isSome then
    some ((selectedAttack.map fun (_, target) => bindCombatCardTarget (some target) true trig.effect).getD .nop)
  else if trig.defendingTarget.isSome || trig.permanentTarget.isSome || trig.itemTarget.isSome ||
      trig.selectedModeTarget.isSome then
    some (bindCombatCardTarget equipment false trig.effect)
  else if trig.auraTarget.isSome && (match trig.effect with | .prim (.banish (.slot 0) _) => true | _ => false) then
    some (bindCombatCardTarget equipment false trig.effect)
  else if trig.livingTarget.isSome then some .nop
  else if trig.effect.needsHeroObjectDeclaration then
    (hero.bind s.heroTargetObject?).map (fun target => Effect.prim (.copyHeroUntilNextTurn (.declared target)))
  else some (trig.declaredEffect hero equipment)
  let generatedKind := generatedArenaAttackTrigger? trig.effect
  let generatedSource := generatedKind.bind fun subtype => do
    let source ← if subtype == .ally then some trig.source else do
      let link ← s.combat.bind fun chain => chain.links.find? (·.attack == some trig.source)
      link.attackSource
    if (s.characteristics source).any (fun chars => chars.subtypes.contains subtype && chars.controller == p &&
        (if subtype == .ally then chars.life.any (· > 0) else chars.types.contains .weapon)) &&
        !(availableAttackRecipients s p (some source)).isEmpty then some source else none
  let info : LayerInfo :=
    { controller := p
      fromArsenal := trig.fromArsenal
      heroTarget := hero
      weaponTarget := generatedSource.filter (fun _ => generatedKind != some .ally)
      allyEntryAttackSource := generatedSource.filter (fun _ => generatedKind == some .ally)
      triggerEffect := some (match living with
        | some (target, _) => (bindLivingCardTarget (some target) (activationHeroTarget? s target) trig.effect).getD .nop
        | none => if livingTargets.isSome then trig.effect else declared.getD .nop)
      capturedDefenderFace := trig.capturedDefenderFace
      triggerDamageOrigin := trig.damageOrigin
      triggerModalBeneficiary := trig.modalBeneficiary
      triggerAttackPowerCheck := trig.attackPowerCheck
      triggerSourceAttackPower := trig.sourceAttackPower
      triggerLivingTarget := living
      triggerLivingTargets := livingTargets
      invalidTargetEffect := living.bind fun (_, spec) =>
        if spec.resolveUntargetedEffects then bindLivingCardTarget none none trig.effect else none
      triggerOpposingHero := if trig.requiresOpposingHero then hero else none
      triggerAura := trig.auraTarget.bind fun (player, spec) => equipment.map (player, spec.filter, ·)
      triggerPermanent := trig.permanentTarget.bind fun filter => equipment.map (filter, ·)
      triggerModeTarget := trig.selectedModeTarget.bind fun spec => equipment.map (spec, ·)
      triggerItem := trig.itemTarget.bind fun player => equipment.map (player, ·)
      triggerEquipment := trig.equipmentTarget.bind fun (player, counter) =>
        equipment.map (fun target => (player, target, counter))
      triggerDagger := trig.daggerTarget.bind fun offLink => equipment.map (·, offLink)
      triggerDaggerHero := if trig.effect.needsDaggerHeroDeclaration then hero.bind s.heroTargetObject? else none
      triggerGraveyard := trig.graveyardTargets.map fun (_, filter) => (filter, graveyard)
      triggerAttackTarget := selectedAttack
      triggerDefenseTarget := trig.defendingTarget.bind fun filter => equipment.map (filter, ·) }
  let s2 := { s1 with pendingTriggers := remTrigs, layerMeta := s1.layerMeta.insert lid.n info }
  let objectEvent := match living with
    | some (target, _) => [Event.targetedLivingCard lid target]
    | none => if let some (_, targets) := livingTargets then targets.map (.targetedLivingCard lid)
      else if trig.optionalAttackTarget.isSome then []
      else if trig.defendingTarget.isSome then (equipment.map (.targetedDefendingCard lid)).toList
      else if trig.permanentFreezeTarget || trig.permanentTarget.isSome || trig.itemTarget.isSome ||
          trig.selectedModeTarget.isSome then
        (equipment.map (.targetedPermanent lid)).toList
      else if trig.auraTarget.isSome then (equipment.map (.targetedAura lid)).toList
      else if trig.daggerTarget.isSome then equipment.toList.map fun id =>
        if (s.characteristics id).any (·.types.contains .weapon) then .targetedWeapon lid id
        else .targetedAttack lid id
      else (equipment.map (.targetedEquipment lid)).toList
  let events := (hero.map (.targetedHero lid)).toList ++ objectEvent ++ graveyard.map (.targetedGraveyardCard lid) ++
    (selectedAttack.map (fun (_, target) => Event.targetedAttack lid target)).toList
  let recipient := generatedSource.bind (attackRecipientPromptForSource s2 p lid)
  some ({ s2 with pending := recipient.toList ++ nextTriggerFrame s2 (p :: rem) ++ rest }, events)

/-- Whether a declared optional discard actually completed a Beat Chest payment. -/
def beatChestCompleted (before : GameState) (payer : PlayerId) (layerId : ObjId)
    (events : List Event) : Bool :=
  let didDiscard := events.any fun
    | .discarded player _ => player == payer
    | _ => false
  didDiscard && (before.optionalDiscardForPlay layerId).isSome &&
    (before.objectFace? layerId).any (fun face => face.keywords.contains .beatChest)

/-- Record Beat Chest only after a declared optional discard actually occurs. -/
def recordBeatChestPayment (before after : GameState) (payer : PlayerId) (layerId : ObjId)
    (events : List Event) : GameState :=
  { after with beatenChestThisTurn := if beatChestCompleted before payer layerId events then
      insertUnique payer after.beatenChestThisTurn
    else after.beatenChestThisTurn }

/-- Record the required arsenal or optional hand cost after its card reaches the deck. -/
def recordTopDeckAdditionalCost (s : GameState) (p : PlayerId) (layerId : ObjId)
    (arsenalCost : Bool := false) : GameState :=
  let info := s.layerMeta.getD layerId.n { controller := p }
  { s with layerMeta := if arsenalCost || info.payTopDeckAdditionalCost then
      s.layerMeta.insert layerId.n { info with additionalCostPaid := true }
    else s.layerMeta }

/-- Resolve a private card payment after verifying the selected card is eligible. -/
def paySelectedHandCardCost (s : GameState) (p : PlayerId) (layerId id : ObjId)
    (fromArsenal : Bool) (modeIdx : Option Nat) (cost : HandCardCost) (rest : List Frame) :
    Option (GameState × List Event) :=
  match cost with
  | .reserveForActivation assets _ =>
    let info := s.layerMeta.getD layerId.n { controller := p }
    some ({ s with
      layerMeta := s.layerMeta.insert layerId.n { info with activationHandCard := some id }
      pending := .playPayCost p layerId false none assets :: rest }, [])
  | .putOnDeck position arsenalCost =>
    let deck := Zone.player p .deck
    match moveObj s id deck (deckInsertionPosition s deck position) false with
    | some (moved, newId) =>
      let recorded := recordTopDeckAdditionalCost moved p layerId arsenalCost
      some (finishPaidPlay recorded p layerId fromArsenal modeIdx rest,
        [.moved id newId (.player p (if arsenalCost then .arsenal else .hand)) deck])
    | none => none
  | .charge =>
    let actual := soulEntryDestination s id p
    match moveObj s id actual .bottom false with
    | some (moved, charged) =>
      let events := [Event.moved id charged (.player p .hand) actual, .charged p charged]
      let info := moved.layerMeta.getD layerId.n { controller := p }
      let outcome := { info with
        additionalCostPaid := true
        chargedForPlay := true
        chargedColor := (s.objectFace? id).bind (·.color)
        chargedCards := (moved.objectFace? charged).toList }
      let players := p :: moved.chargedThisTurn
      let paid := { moved with chargedThisTurn := players, layerMeta := moved.layerMeta.insert layerId.n outcome }
      some (finishPaidPlay (queueRuleEventTriggers paid events) p layerId fromArsenal modeIdx rest, events)
    | none => none
  | .discard _ =>
    let (discarded, events) := discardManyObjs s p [id]
    let recorded := recordBeatChestPayment s discarded p layerId events
    let events := if beatChestCompleted s p layerId events then events ++ [Event.beatChest p] else events
    let paid := queueRuleEventTriggers recorded events (before := some s)
    some (finishPaidPlay paid p layerId fromArsenal modeIdx rest (s.objectFaceWithLivePower? id)
      (discardEvents := events), events)
  | .banish _ =>
    let (banished, events) := banishManyObjs s p false [id]
    if !events.any (fun | .banished _ _ false _ => true | _ => false) then
      some (rollbackPlay s rest, [])
    else
      let recorded := recordBanishPayment banished p layerId events
      let paid := queueRuleEventTriggers recorded events (before := some s)
      some (finishPaidPlay paid p layerId fromArsenal modeIdx rest, events)
  | .reveal filter =>
    match revealCostCard? s id filter with
    | some card =>
      let events := [Event.revealed p id card]
      let queued := queueCardTriggers s (compoundRevealTriggers s events)
      some (finishPaidPlay queued p layerId fromArsenal modeIdx rest (revealedHandCost := true), events)
    | none => none

/-- Becoming an attack-target queues Spectra's triggered layer above the paid attack. -/
def queueAttackTargetTrigger (s : GameState) (target : AttackTarget) (rest : List Frame) : GameState :=
  let framed := { s with pending := rest }
  match target with
  | .spectra id =>
    match s.characteristics id with
    | some card =>
      let trigger : PendingTrigger :=
        { id := 0, controller := card.controller, source := id, sourceLki := captureLki s id card.controller
          effect := .prim (.destroy (.declared id)) }
      queueCardTriggers framed [(trigger, false)]
    | none => framed
  | _ => framed

/-- Identify an arena source whose controller may destroy it to reroll a batch. -/
def dieRerollController? (s : GameState) (id : ObjId) : Option PlayerId := do
  let object ← s.obj? id
  let chars ← s.characteristics id
  let face ← s.objectFace? id
  if !object.faceDown && !chars.abilitiesLost && (s.locate id).any Zone.isArena &&
      s.turnOrder.contains chars.controller &&
      face.abilities.contains (.replacement .outcome .wouldRollDie6 { body := .prim (.destroy .self_) }) then
    some chars.controller
  else none

/-- Bind only the highest face of the final batch after rerolls and ignores (CR 8.5.28, 8.5.33). -/
def finishDie6 (batch : Die6Roll) (rolled : List Nat) : Frame :=
  let kept := rolled.foldl max 0
  .run batch.controller batch.source batch.fromArsenal ((batch.bindVar, Int.ofNat kept) :: batch.env)
    [.prim (.recordDieResult kept), batch.branches.select kept, batch.continuation]

/-- Offer the next living player's available rerolls in the chosen replacement order. -/
def nextDieReroll (s : GameState) (batch : Die6Roll) (rolled : List Nat)
    (sources : List (PlayerId × ObjId)) : Frame :=
  let live := sources.filter fun (controller, id) => dieRerollController? s id == some controller
  match live.head? with
  | none => finishDie6 batch rolled
  | some (player, _) =>
    let owned := fun source : PlayerId × ObjId => source.1 == player
    .chooseDieReroll player batch rolled ((live.takeWhile owned).map Prod.snd) (live.dropWhile owned)

/-- Offer rerolls after all dice are visible. The initial roll chooses clockwise order only once. -/
def afterDie6Batch (s : GameState) (batch : Die6Roll) (rolled : List Nat)
    (rerolls : Option (List (PlayerId × ObjId))) : Frame :=
  match rerolls with
  | some remaining => nextDieReroll s batch rolled remaining
  | none =>
    let equipment := ((activationArenaZones s).flatMap s.zone).eraseDups
    let sources := equipment.filterMap fun id => (dieRerollController? s id).map (·, id)
    match sources with
    | [] => finishDie6 batch rolled
    | [(player, id)] => .chooseDieReroll player batch rolled [id] []
    | _ => .chooseDieRerollStart (s.active.getD batch.controller) batch rolled sources

/-- Resolve the sacrifice, leaving the enclosing effect suspended until the new batch is settled. -/
def useDieReroll (s : GameState) (batch : Die6Roll) (rolled : List Nat) (source : ObjId)
    (remaining : List (PlayerId × ObjId)) (rest : List Frame) : GameState × List Event :=
  let (destroyed, events) := destroyManyObjs s [source]
  let controller := (dieRerollController? s source).getD batch.controller
  let queued := queueRuleEventTriggers destroyed events (before := some s) (source := some (controller, source))
  let next := if events.contains (.destroyed source) then
    Frame.chanceDie6 batch batch.extraDice [] (some remaining)
  else nextDieReroll queued batch rolled remaining
  ({ queued with pending := next :: rest }, events)

/-- The discarded card qualifies using its live type at the time of the discard, including either meld face. -/
def qualifiesAsDiscardedInstant (s : GameState) (id : ObjId) : Bool :=
  (s.characteristics id).any (·.types.contains .instant) ||
    (s.baseCardDefOf? id).any fun card => card.splitRight.isSome &&
      (card.front.hasType .instant || card.splitRight.any (·.hasType .instant))

/-- Resolve one completed discard selection before resuming its effect. -/
def finishChosenDiscard (s : GameState) (p : PlayerId) (chosen : List ObjId)
    (resume : Option SelectionContinuation) (rest : List Frame) : GameState × List Event :=
  let (discarded, events) := discardManyObjs s p chosen
  let continuation := resume.bind fun plan =>
    (events.findSome? fun
      | .discarded _ moved => (discarded.objectFace? moved).map (moved, ·)
      | _ => none).map fun (moved, face) =>
        let effect := if cardFaceMatches plan.classify face then plan.ifMatches else plan.otherwise
        let resolved := match effect with
          | .prim (.prepareGraveyardPlay (.allowDiscardedInstant none)) =>
            let allowed := events.any fun
              | .moved original current (.player fromOwner .hand) (.player intoOwner .graveyard) =>
                current == moved && fromOwner == p && intoOwner == p && qualifiesAsDiscardedInstant s original
              | _ => false
            if allowed then .prim (.prepareGraveyardPlay (.allowDiscardedInstant (some moved))) else .nop
          | _ => effect
        let env := plan.bindPitch.elim plan.env fun pitchVar =>
          let previous := events.findSome? fun
            | .moved original current (.player _ .hand) _ =>
              if current == moved then s.objectFace? original else none
            | _ => none
          (pitchVar, Int.ofNat ((previous.getD face).pitch.getD 0)) :: plan.env
        Frame.run plan.controller plan.source plan.fromArsenal env [resolved]
  let queued := queueRuleEventTriggers discarded events (before := some s) (source := selectionEffectSource? rest)
  ({ queued with pending := continuation.toList ++ rest }, events)

/-- A single untargeted Phantasm trigger has no ordering choice before priority. -/
def implicitDefenseTrigger? (s : GameState) : Option PendingTrigger :=
  match s.pendingTriggers with
  | [trigger] =>
    match trigger.effect with
    | .prim (.phantasmOperation (.resolve _ _)) => some trigger
    | _ => none
  | _ => none

/-- Place the existing triggers before the continuation of the defend step. -/
def finishQueuedDefenseTriggers (s : GameState) (rest : List Frame) : GameState :=
  let manual := { s with pending := (if s.pendingTriggers.isEmpty then [] else [.flushTriggers]) ++ rest }
  match implicitDefenseTrigger? s with
  | some trigger =>
    (stackPendingTrigger s trigger.controller trigger none none [] [] rest).map Prod.fst |>.getD manual
  | none => manual

/-- Observe all the declared cards for one hero as one defend event (CR 7.3.2d, 7.3.2e). -/
def queueDeclaredDefenseEvents (s : GameState) : GameState :=
  let active := s.combat.bind CombatChain.activeLink?
  let declared := (active.map fun link =>
    (link.defendersAgainst link.primaryAttackRecipient).filter (!link.earlierDefenders.contains ·)).getD []
  let controlled := declared.filterMap fun id => (s.obj? id).map fun obj => (obj.controller, id)
  let groups := (controlled.map Prod.fst).eraseDups.map fun player =>
    (player, (controlled.filter fun entry => entry.1 == player).map Prod.snd)
  let attackCardDefenders := groups.foldl (fun players (player, cards) =>
    if cards.any (matchesDamageCard s · .attackAction) then insertUnique player players else players)
    s.attackCardDefendersThisTurn
  let recorded := { s with
    attackCardDefendersThisTurn := attackCardDefenders
    activeEffects := groups.foldl (fun effects (player, cards) =>
      nextDefendGroupEffects s player cards effects) s.activeEffects }
  let triggers := controlled.flatMap fun (player, id) =>
    let protects := active.any (·.defender != player)
    defendingCardTriggers recorded player id (together := declared) ++
      (if protects then installedCardTriggers recorded player (· == .onProtectAnotherHero) else [])
  let queued := queueCardTriggers recorded (triggers ++ attackDefendedTriggers recorded declared)
  let layers := declared.foldl (recordReplicatedChainFaces queued) queued.layerMeta
  queueCombatStateTriggers { queued with layerMeta := layers }

/-- Finish the defend step after its declarations and defending triggers. -/
def finishDefendDeclarations (s : GameState) (rest : List Frame) : GameState :=
  finishQueuedDefenseTriggers (queueDeclaredDefenseEvents s)
    (.gameStateProcess :: .priority (s.active.getD ⟨0⟩) 0 :: rest)

/-- Visit the attacked player first, then each eligible protector in seating order. -/
def defendingPlayerFrames (s : GameState) (link : ChainLink) : List Frame :=
  let clockwise := (s.turnOrder.dropWhile (· != link.defender)).drop 1 ++
    s.turnOrder.takeWhile (· != link.defender)
  let suppliesProtect (face : CardFace) :=
    face.keywords.contains .protect || face.abilities.any fun
      | .static_ _ _ (.grantKeyword .protect)
      | .static_ _ _ (.giveEquipmentKeywordAtDefense .protect _) => true
      | _ => false
  let available := s.cards.cards.any (fun card =>
    suppliesProtect card.front || card.back.any suppliesProtect || card.splitRight.any suppliesProtect) ||
    s.activeEffects.any (·.op == .grantKeyword .protect)
  let protectors := if available then clockwise.filter fun player =>
    (link.isPalaceEventAttack || player != link.attacker) && player != link.defender && playerStillAlive s player &&
      (!(s.zone (.player player .hand)).isEmpty ||
        (equipZoneIds s player ++ weaponSlotDefenders s player ++ heroEquipmentDefenders s player).any
          (canProtectWith s link player))
    else []
  .defendPick link.defender :: protectors.map .defendPick

/-- Heroes declare defense in clockwise turn order after the attacker. -/
def combatTargetHeroOrder (s : GameState) (link : ChainLink) : List PlayerId :=
  let order := if link.isPalaceEventAttack then rotateTurnOrderFrom s.turnOrder link.attacker
    else (s.turnOrder.dropWhile (· != link.attacker)).drop 1 ++ s.turnOrder.takeWhile (· != link.attacker)
  order.filter link.attackedHeroes.contains

/-- Advance to the next legally attacked hero's defense group without giving priority. -/
def startDefending (s : GameState) (attack : ObjId) (rest : List Frame) : GameState :=
  let reaction : List Frame := .combatStep .reaction attack :: rest
  match s.combat with
  | none => { s with pending := rest }
  | some combat =>
    let defending := { combat with step := .defend }
    match combat.activeLink? with
    | none => { s with combat := some defending, pending := reaction }
    | some link =>
      let live := { link with handDefenseForbiddenAtDeclaration := activeAttackForbidsHandDefense s }
      if link.additionalAttackRecipients.isEmpty then
        { s with
          combat := some (defending.updateActiveLink fun _ => live)
          pending := if link.targetsHero then defendingPlayerFrames s live ++ reaction else reaction }
      else
        let groups := if combat.step == .defend then combat.remainingDefenseGroups else combatTargetHeroOrder s live
        match groups with
        | [] => { s with combat := some defending, pending := reaction }
        | hero :: others =>
          let group := live.focusAttackRecipient (.hero hero) hero
          let visiting := { (defending.updateActiveLink fun _ => group) with remainingDefenseGroups := others }
          let continuation := if others.isEmpty then reaction else .combatStep .defend attack :: rest
          { s with combat := some visiting, pending := defendingPlayerFrames s group ++ continuation }

/-- Entering the next defense group updates only the combat and decision state. -/
theorem startDefending_fields (s : GameState) (attack : ObjId) (rest : List Frame) :
    let next := startDefending s attack rest
    next.config = s.config ∧ next.objects = s.objects ∧ next.zones = s.zones ∧
    next.nextId = s.nextId ∧ next.playRollback = s.playRollback ∧
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold startDefending
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i combat _
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i link _
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · dsimp only
        generalize (if combat.step == .defend then combat.remainingDefenseGroups
          else combatTargetHeroOrder s
            { link with handDefenseForbiddenAtDeclaration := activeAttackForbidsHandDefense s }) = groups
        cases groups <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Validate the source and active link when an effect offers or adds an equipment defender (CR 7.0.5). -/
def equipmentDefensePlan? (s : GameState) (source : ObjId) (recipient : Option AttackTarget := none) :
    Option (CombatChain × ChainLink × Zone) := do
  let chain ← s.combat
  let original ← chain.activeLink?
  let link ← if original.additionalAttackRecipients.isEmpty then some original else do
    let eligible := defendingRecipientCandidates s original
    let target ← (recipient.orElse fun _ => eligible.head?).filter eligible.contains
    pure (original.focusAttackRecipient target ((target.defendingHero s).getD original.defender))
  let origin ← s.locate source
  let face ← s.characteristics source
  let eligibleSource := match origin with
    | .player _ slot => ZoneKind.equipmentSlots.contains slot
    | .combatChain => chain.links.tail.any (·.defending.contains source)
    | _ => false
  if chain.step != .reaction || !eligibleSource || link.defending.contains source ||
      !(s.obj? source).any (!·.faceDown) || !face.types.contains .equipment || face.defense.isNone ||
      s.hasObjectRestriction source .preventDefending || s.isCardNameRestricted source ||
      linkForbidsEquipment s link || !linkAllowsDefender s link source ||
      (!face.types.contains .block && !linkCanAddNonBlockDefense s link) ||
      (face.types.contains .action && linkHasKeyword s link .overpower && 1 ≤ link.defendedActionCount) then
    none
  else some (chain, link, origin)

/-- Equipment moving between links stays the same physical object in the combat chain zone. -/
def placeEquipmentDefender (s : GameState) (source : ObjId) (origin : Zone) :
    Option (GameState × ObjId × List Event) :=
  if origin == .combatChain then some (s, source, []) else do
    let (moved, id) ← moveObj s source .combatChain .top false
    return (moved, id, [.moved source id origin .combatChain])

/-- Move the defender designation, retain its original equipment slot, and fire defense triggers. -/
def recordEquipmentDefense (s : GameState) (source defender : ObjId) (chain : CombatChain)
    (link : ChainLink) (origin : Zone) (controller : PlayerId) : GameState :=
  let isAction := (s.characteristics defender).any (·.types.contains .action)
  let older := chain.links.tail
  let slot := if origin == .combatChain then
    older.findSome? fun prior =>
      (prior.defendingEquipmentOrigins.find? (·.1 == source)).map Prod.snd
    else if (s.characteristics defender).any (·.types.contains .equipment) then some origin else none
  let previous := older.map fun prior =>
    if prior.defending.contains source then prior.removeDefender source isAction else prior
  let defended := link.addDefender defender false isAction slot
  let defended := if chain.step == .attack || chain.step == .defend then
    { defended with earlierDefenders := link.earlierDefenders ++ [defender] } else defended
  let actionDefenders := if matchesPublicCombatCard s .attackAction defender then
    insertUnique controller s.attackCardDefendersThisTurn else s.attackCardDefendersThisTurn
  let onChain := { s with
    combat := some { chain with links := defended :: previous }
    attackCardDefendersThisTurn := actionDefenders }
  let effects := nextDefendGroupEffects onChain controller [defender] (nextDefendEffects onChain controller defender)
  let ready := { onChain with activeEffects := effects }
  let queued := queueCardTriggers ready
    (defendingCardTriggers ready controller defender false ++ attackDefendedTriggers ready [defender])
  { queued with combat := queued.combat.map fun current => current.updateActiveLink fun recorded =>
    match chain.activeLink? with
    | none => recorded
    | some original =>
      { recorded with
        attackRecipient := original.attackRecipient
        defender := original.defender
        additionalAttackRecipients := original.additionalAttackRecipients } }

/-- Apply one selected group for an equipment allowed to defend by its resolving effect. -/
def placeSourceEquipmentDefense (s : GameState) (ctrl : PlayerId) (source : ObjId)
    (recipient : Option AttackTarget) (next : List Frame) : GameState × List Event :=
  match equipmentDefensePlan? s source recipient with
  | none => ({ s with pending := next }, [])
  | some (chain, link, origin) =>
    match placeEquipmentDefender s source origin with
    | none => ({ s with pending := next }, [])
    | some (moved, id, events) =>
      let defender := ((moved.characteristics id).map (·.controller)).getD ctrl
      let defended := recordEquipmentDefense moved source id chain link origin defender
      ({ defended with pending := next }, events)

/-- Resume a paid pitch's continuation after its resource and trigger events are recorded. -/
def continueAfterResolvedPitch (s pitched : GameState) (p : PlayerId) (id : ObjId)
    (resume : PitchReplacementResume) (rest : List Frame) : GameState :=
  match resume with
  | .prevention => { s with pending := rest }
  | .play layer fromArsenal mode cost =>
    let info := s.layerMeta.getD layer.n { controller := p }
    let paid := { info with pitchedForPlay := info.pitchedForPlay ++ (s.objectFace? id).toList }
    { s with
      layerMeta := s.layerMeta.insert layer.n paid
      pending := .playPayCost p layer fromArsenal mode cost :: rest }
  | .effect plan =>
    let face := if plan.origin == .hand then pitched.pitchedCardFacesThisTurn.head?.map Prod.snd
      else pitched.objectFace? id
    let reward := plan.reward.toList.filterMap fun (filter, effect) =>
      if face.any (cardFaceMatches filter) then some effect else none
    let next := Frame.run plan.controller plan.source plan.fromArsenal plan.env (plan.onSuccess :: reward)
    { s with pending := next :: rest }

/-- Resume the payment or resolving effect after the chosen replacement. -/
def finishPitchWithReplacement (s : GameState) (p : PlayerId) (card : ObjId) (resume : PitchReplacementResume)
    (rest : List Frame) (first : Option ObjId) : Option (GameState × List Event) :=
  match pitchOne s p card resume.origin first with
  | none => none
  | some (pitched, id, events) =>
    let fromEffect := match resume with
      | .effect plan => some (plan.controller, plan.source)
      | _ => none
    let fromAction := fromEffect.isSome && resolvingActionOrActivation s rest
    let observed := queueRuleEventTriggers pitched events fromAction (before := some s) (source := fromEffect)
    let queued := if fromEffect.isSome then observed else queuePitchTriggers observed p id
    some (continueAfterResolvedPitch queued pitched p id resume rest, events)

/-- Hold a pitch until the payer has ordered any competing resource replacements. -/
def startHandPitch (s : GameState) (p : PlayerId) (card : ObjId) (resume : PitchReplacementResume)
    (rest : List Frame) : Option (GameState × List Event) :=
  let choices := orderedPitchResourceSources s p card
  if 1 < choices.length then
    some ({ s with pending := .choosePitchResourceReplacement p card choices resume :: rest }, [])
  else finishPitchWithReplacement s p card resume rest none

/-- Return to the same source selection if an already chosen pitch cannot be committed. -/
def PitchReplacementResume.retry (resume : PitchReplacementResume) (p : PlayerId) : Frame :=
  match resume with
  | .play layer fromArsenal mode cost => .choosePitch p layer fromArsenal mode cost
  | .prevention => .choosePreventionPitch p
  | .effect plan => .run plan.controller plan.source plan.fromArsenal plan.env [plan.onFailure]

/-- Settle a previously announced pitch in its original payment or effect. -/
def settlePitchWithReplacement (s : GameState) (p : PlayerId) (card : ObjId) (resume : PitchReplacementResume)
    (rest : List Frame) (first : ObjId) : GameState × List Event :=
  match finishPitchWithReplacement s p card resume rest (some first) with
  | some result => result
  | none => ({ s with pending := resume.retry p :: rest }, [])

/-- Apply a decision answer to the top frame of `s.pending` (CR 1.11, 4.1-4.4, 5.1). -/
def applyFrame (s : GameState) (a : Action) : Option (GameState × List Event) :=
  match s.pending, a.actor, a.kind with
  | .chanceFirstPlayer :: rest, .chance, .chanceFirstChooser chooser =>
    some ({ s with pending := .chooseFirstPlayer chooser :: rest }, [])
  | .chooseFirstPlayer chooser :: rest, .player p, .pickFirstPlayer first =>
    if p = chooser then
      let order := clockwiseFrom s.playerCount first
      let loadouts := order.map Frame.chooseLoadout
      let palaceShuffle := if s.config.smashPalace && !(s.zone .eventDeck).isEmpty then
        [Frame.chanceShuffle .eventDeck] else []
      let shuffles := (order.map fun q => Frame.chanceShuffle (.player q .deck)) ++ palaceShuffle
      some ({ s with
                turnOrder := order
                active := some first
                pending := loadouts ++ [.revealLoadouts] ++ shuffles ++
                  [.openingDraws, .beginTurn] ++ rest },
            [])
    else
      none
  | .chooseLoadout p :: rest, .player q, .loadoutEquip id =>
    if p = q then
      match loadoutEquipDest? s p id with
      | none => none
      | some dst =>
        match moveObj s id dst .top true with
        | none => none
        | some (s1, id') =>
          let events := if dst == .player p .permanent then []
            else [Event.moved id id' (.player p .inventory) dst]
          some ({ s1 with pending := .chooseLoadout p :: rest },
                events)
    else
      none
  | .chooseLoadout p :: rest, .player q, .loadoutToDeck id =>
    if p = q ∧ loadoutCanAddDeck s p id = true then
      match moveObj s id (.player p .deck) .bottom false with
      | none => none
      | some (s1, id') =>
        some ({ s1 with pending := .chooseLoadout p :: rest },
              [.moved id id' (.player p .inventory) (.player p .deck)])
    else
      none
  | .chooseLoadout p :: rest, .player q, .loadoutDone =>
    if p = q ∧ loadoutCanFinish s p = true then
      some ({ s with pending := rest }, [])
    else
      none
  | .chanceShuffle z :: rest, .chance, .shuffleOrder l =>
    some ({ s.reorder z l with pending := rest }, [])
  | .chanceShufflePrefix z count :: rest, .chance, .shuffleOrder l =>
    some ({ s.reorder z (shufflePrefixOrder (s.zone z) l count) with pending := rest }, [])
  | .priority p passCount :: rest, .player q, .pass =>
    if p = q then
      let nextPass := passCount + 1
      if nextPass < s.turnOrder.length then
        let nextP := nextInOrder s.turnOrder p
        some ({ s with pending := .priority nextP nextPass :: rest }, [])
      else if (resolvableStack s).isEmpty then
        some ({ s with pending := rest }, [])
      else
        some ({ s with pending := .resolveStack :: rest }, [])
    else
      none
  | .priority p _ :: rest, .player q, .playCard id asInstant mode =>
    if p = q ∧ canPlayCard s p id asInstant mode = true then
      let srcZone := (s.locate id).getD (.player p .hand)
      let fromArsenal := match srcZone with | .player _ .arsenal => true | _ => false
      let fromBanished := match srcZone with | .player _ .banished => true | _ => false
      let fromGraveyard := srcZone == .player p .graveyard
      let snap := s.snapshot
      let discount := banishedPlayDiscount s p id
      let original := s.baseCardDefOf? id
      let selected := original.map fun c =>
        let face := s.withOwnedHeroClasses id (c.declaredSplitFace mode)
        { c with front := s.withOwnedAbilitySuppression id face }
      let baseCost := original.bind fun card =>
        if card.splitRight.isSome then some (meldEffectiveCost card mode) else none
      let deckGrant := if srcZone == .player p .deck then
        ((deckTopInstantPlay? s p).filter (·.1 == id)).map Prod.snd else none
      let printedCost := match selected with
        | some c => modifiedCardPlayCost s p c
            (additionalResources := (deckGrant.map (·.resourceSurcharge)).getD 0)
            (banishedDiscount := discount) (baseCost := baseCost)
            (fromBanished := fromBanished) (source := some id)
        | none => {}
      let instantSpeed := asInstant || canPlayFromBanished s p id true
      let groups := if !fromBanished || instantSpeed then [] else banishedPlayGroups s p id
      let hasRegularPermission := fromBanished && !instantSpeed &&
        hasBanishedPlayPermission s p id (includeWaiver := false) (includeGroup := false)
      let permissions := (if hasRegularPermission then [none] else []) ++ groups.map some
      let banishedPlayGroup := if hasRegularPermission then none else groups.head?
      let timingGrant := if asInstant then selected.bind fun card =>
        rewardedInstantPermission? s p id card.front else none
      let timed (value : AssetCost) : AssetCost :=
        if instantSpeed then { value with actionPoints := 0 } else value
      let canGate := canRuneGate s p id
      let mustGate := canGate && !hasBanishedPlayPermission s p id
      let gatedCost := selected.map fun card => timed (modifiedCardPlayCost s p card
        (replaceBaseResources := true) (baseCost := baseCost) (fromBanished := fromBanished) (source := some id))
      let waiver := fromBanished && banishedPlayWaivesResources s p id
      let mayWaive := waiver && hasBanishedPlayPermission s p id (includeWaiver := false)
      let useWaiver := (waiver && !mayWaive) ||
        (fromGraveyard && graveyardPlayWaivesResources s p id)
      let cost := if mustGate || useWaiver then gatedCost.getD (timed printedCost) else timed printedCost
      let modes := match selected with
        | some card => if (mixedPlayCost? card).isSome then 0 else cardModeCount card
        | none => 0
      let isAtkCard := match selected with
        | some c => c.front.hasType .action &&
          (c.front.hasSubtype .attack || (cardWeaponAttackSubtype? c).isSome)
        | none => false
      let rest' := if isAtkCard then dropPendingClose rest else rest
      match moveObj s id .stack .top false with
      | none => none
      | some (board, layerId) =>
        let declaration := if original.any (·.splitRight.isSome) then some mode else none
        let moved := updateSingleObject board layerId (fun obj =>
          { obj with controller := p, splitPlay := declaration })
        let fromHand := srcZone == .player p .hand
        let faceUpFromArsenal := fromArsenal && (s.obj? id).any (fun obj => !obj.faceDown)
        let layerMeta := if discount = 0 && !canGate && !fromBanished && !fromGraveyard && !instantSpeed &&
            !faceUpFromArsenal && !fromHand then
            moved.layerMeta
          else moved.layerMeta.insert layerId.n {
            controller := p
            fromBanished
            banishedPlayGroup
            fromGraveyard
            fromHand
            playedAsInstant := instantSpeed
            instantTimingGrant := timingGrant
            deckTopPlayGrant := deckGrant
            faceUpFromArsenal
            banishedResourceDiscount := if mustGate || useWaiver then 0 else discount
            waivesBaseResources := useWaiver
            banishedWaiverAlternative := if mayWaive then gatedCost else none
            runeGated := mustGate
            runeGateAlternative := if canGate && !mustGate then gatedCost else none }
        let announced := Event.moved id layerId srcZone .stack
        let s1 := queueCardTriggers { moved with layerMeta } (graveyardAuraDepartureTriggers s announced)
        let effects := if fromArsenal || fromBanished then s1.activeEffects.map (·.followPlayedCard id layerId)
          else s1.activeEffects
        let target := if 0 < modes then none else cardAttackTarget? s1 p layerId none
        let counted := (s1.cardDefOf? layerId).any (fun card => (card.front.playEffect.bind (·.countedModes)).isSome)
        let nextFrame :=
          if let some card := selected.filter (fun card => card.front.playEffect.any (·.playModesXPlusOne)) then
            let limit := match card.front.playEffect.bind (·.variableCounterCost) with
              | some kind =>
                ((s1.combat.bind (·.activeLink?)).bind (·.attackSource)).map
                  (fun weapon => (s1.obj? weapon).map (·.counterCount kind) |>.getD 0) |>.getD 0
              | none => if useWaiver then 0 else printedXLimit s1 p card discount fromBanished (some layerId)
            Frame.chooseVariableResources p layerId fromArsenal none cost limit false
          else if 0 < modes && !counted then
            Frame.chooseMode p layerId fromArsenal modes cost
          else
            cardPlayTargetFrame s1 p layerId fromArsenal none cost
        let choosePermission := if permissions.length ≤ 1 then [] else
          let options := permissions.map (fun provider => Effect.prim (.banishedCardEffect (.declarePlayPermission provider)))
          [Frame.chooseModal p layerId fromArsenal [] options]
        let next := if 0 < modes then nextFrame :: rest'
          else attackRecipientFrames s1 p layerId nextFrame rest'
        some ({ s1 with
                  playRollback := some snap
                  activeEffects := effects
                  layerMeta := layerMetaWithAttackTarget s1 p layerId target
                  pending := choosePermission ++ next },
              [announced] ++ (target.map (.targetedAttack layerId)).toList)
    else
      none
  | .priority p _ :: rest, .player q, .attackWeapon wid =>
    if p = q ∧ canDeclareWeaponAttack s p wid = true then
      let snap := s.snapshot
      let weaponCard := weaponAttackCardDef? s wid
      let base := (weaponCard.map weaponAttackCost).getD { actionPoints := 1 }
      let surcharge := paymentResourceSurcharge s p + nextActionSurcharge s p + nextAttackSurcharge s p
      let costFor (baseResources : Nat) := { base with
        resources := nextWeaponAttackResourceCost s p wid (baseResources + surcharge) }
      let cost := costFor base.resources
      let alternatives := (((weaponCard.bind weaponAttackEffectDef?).map (·.permanentsInsteadOfResources)).getD []).filter
        fun (filter, count) => decide (0 < count ∧ count ≤ (permanentDestructionChoices s p filter).length)
      let lki := weaponProxyLki s wid p
      let proxyObj : Object :=
        { kind := .attackProxy wid (some lki)
          owner := p
          controller := p
          timestamp := ⟨s.nextTimestamp⟩ }
      match addObject s .stack proxyObj .top with
      | none => none
      | some (s1, proxyId) =>
        let payment := weaponCard.bind fun card => do
          let count := weaponAttackCounterCost? card
          let addCounters := weaponAttackAddCounterCost? card
          let tap := weaponAttackTapCost? card
          let delayed := weaponAttackCombatCloseCost? card
          let index ← (count.map (·.1)).or (addCounters.map (·.1)) |>.or tap |>.or delayed
          let weapon ← s.obj? wid
          let origin ← s.locate wid
          some {
            source := wid, index, origin, owner := weapon.owner, destroySource := false
            tracksTurnUsage := false, removeCounters := count.map (·.2), isAction := true
            destroySourceOnCombatClose := delayed.isSome
            addCounters := addCounters.map (·.2)
            tapTargets := tap.toList.map (fun _ => (p, wid, true)) }
        let layers := payment.elim s1.layerMeta fun cost =>
          s1.layerMeta.insert proxyId.n { controller := p, activationPayment := some cost }
        let rest' := dropPendingClose rest
        some ({ s1 with
                  layerMeta := layers
                  playRollback := some snap
                  pending := attackRecipientFrames s1 p proxyId
                    (if mayWaiveWeaponAttackBaseResources s p wid then
                      .chooseOptionalPlayCost p proxyId false none cost (.waiveWeaponBaseResources (costFor 0) alternatives)
                    else permanentResourcePaymentFrame p proxyId false none cost (costFor 0) none alternatives) rest' },
              [])
    else
      none
  | .priority p _ :: rest, .player q, .activateAbility source index target secondTarget =>
    if p = q then startActivation s p source index target rest secondTarget else none
  | .defendPick defender :: rest, .player q, .defendCard id =>
    match s.combat.bind CombatChain.activeLink? with
    | some _ =>
      if defender = q ∧ id ∈ (defendingOptions s defender).1 then
        let fromHand := id ∈ s.zone (.player defender .hand)
        let isAction := match s.objectFace? id with | some f => f.hasType .action | none => false
        match s.locate id, moveObj s id .combatChain .top false with
        | some srcZ, some (s1, id') =>
          let equippedAt := match srcZ with
            | .player _ zone => if ZoneKind.equipmentSlots.contains zone || zone == .hero then some srcZ else none
            | _ => none
          let cc' := s1.combat.map fun cc => cc.updateActiveLink fun l =>
            l.addDefender id' fromHand isAction equippedAt
          some ({ s1 with
                    combat := cc'
                    activeEffects := nextDefendEffects s1 defender id'
                    pending := .defendPick defender :: rest },
                [.moved id id' srcZ .combatChain])
        | _, _ => none
      else
        none
    | none => none
  | .defendPick defender :: rest, .player q, .defendDone =>
    if defender = q ∧ (defendingOptions s defender).2 = true then
      let finished := match rest with
        | .defendPick _ :: _ => { s with pending := rest }
        | .combatStep .defend _ :: _ => { queueDeclaredDefenseEvents s with pending := rest }
        | _ => finishDefendDeclarations s rest
      some (finished, [])
    else
      none
  | .chooseAttackRecipient p layer candidates canFinish :: rest, .player q, action =>
    if p != q then none
    else if action == .cancelPlay then some (rollbackPlay s rest, [])
    else if canFinish && action == .pass then some ({ s with pending := rest }, [])
    else do
      let target ← candidates.find? (fun candidate => candidate.selection == action)
      let info := s.layerMeta.getD layer.n { controller := p }
      let info := match info.attackRecipient with
        | none => { info with attackRecipient := some target }
        | some _ => { info with additionalAttackRecipients := info.additionalAttackRecipients ++ [target] }
      let selected := { s with layerMeta := s.layerMeta.insert layer.n info }
      let source := (attackProxySource? selected layer).getD layer
      let next := (attackRecipientPromptForSource selected p layer source).toList ++ rest
      let queued := if info.triggerEffect.any searchesDeckForAttack then { selected with pending := next }
        else queueAttackTargetTrigger selected target next
      return (queued, [])
  | .chooseCombatDamageOrder p candidates :: rest, .player q, action => do
    if p != q then none else
    let target ← candidates.find? (fun candidate => candidate.selection == action)
    let combat := s.combat.map fun active =>
      { active with damageTargetOrder := active.damageTargetOrder ++ [target] }
    some ({ s with combat, pending := rest }, [])
  | .chooseDefendingRecipient p candidates choice :: rest, .player q, action => do
    if p != q then none else
    let target ← candidates.find? (fun candidate => candidate.selection == action)
    match choice with
    | .cards owner selected unassigned drawSame search =>
      match unassigned with
      | [] => some (confirmShuffleCards s owner selected drawSame (some search) rest)
      | id :: remaining =>
        let recorded := { search with defendingTargets := search.defendingTargets ++ [(id, target)] }
        let next := Frame.chooseDefendingRecipient p candidates (.cards owner selected remaining drawSame recorded)
        if remaining.isEmpty then some (confirmShuffleCards s owner selected drawSame (some recorded) rest)
        else some ({ s with pending := next :: rest }, [])
    | .equipment source fromArsenal env more =>
      let next := Frame.run p source fromArsenal env more :: rest
      some (placeSourceEquipmentDefense s p source (some target) next)
  | .chooseMode p layerId fromArsenal modeCount cost :: rest, .player q, .pickMode idx =>
    if p = q ∧ idx < modeCount ∧ canPickCardMode s p layerId idx = true then
      if (s.cardDefOf? layerId).any (fun card => card.front.playEffect.any (·.playModesXPlusOne)) then
        let info := s.layerMeta.getD layerId.n { controller := p }
        let chosen := info.orderedPlayModes ++ [idx]
        let recorded := { s with layerMeta := s.layerMeta.insert layerId.n { info with orderedPlayModes := chosen } }
        if chosen.length < min modeCount (info.variableResources.getD 0 + 1) then
          some ({ recorded with pending := .chooseMode p layerId fromArsenal modeCount cost :: rest }, [])
        else
          let target := cardAttackTarget? recorded p layerId (some idx)
          let declared := { recorded with layerMeta := layerMetaWithAttackTarget recorded p layerId target }
          some ({ declared with pending := cardPlayTargetFrame declared p layerId fromArsenal (some idx) cost :: rest }, [])
      else if (s.cardDefOf? layerId).any (fun card => (card.front.playEffect.bind (·.countedModes)).isSome) then
        let info := s.layerMeta.getD layerId.n { controller := p }
        let selection := { info with countedModeIndices := info.countedModeIndices ++ [idx] }
        let declared := { s with layerMeta := s.layerMeta.insert layerId.n selection }
        let pending := attackRecipientFrames declared p layerId
          (cardPlayTargetFrame declared p layerId fromArsenal none cost) rest
        some ({ declared with pending }, [])
      else
        let color := (s.cardDefOf? layerId).bind fun card =>
          card.front.playEffect.bind fun effect => effect.modes[idx]?.bind (·.addedPlayColor)
        let colorEffects : List ContinuousEffect := color.toList.map fun added => {
          id := s.nextTimestamp, source := layerId, controller := p
          target := .playTrackedCard layerId, op := .addPlayColor added
          duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
        let declared := { s with
          activeEffects := s.activeEffects ++ colorEffects, nextTimestamp := s.nextTimestamp + colorEffects.length }
        let info := declared.layerMeta.getD layerId.n { controller := p }
        let cost := if color.isNone then cost else
          ((declared.cardDefOf? layerId).map fun definition =>
            let printed := modifiedCardPlayCost declared p definition
              (banishedDiscount := info.banishedResourceDiscount) (replaceBaseResources := info.waivesBaseResources)
              (fromBanished := info.fromBanished) (source := some layerId)
            { printed with actionPoints := cost.actionPoints }).getD cost
        let target := cardAttackTarget? declared p layerId (some idx)
        let pending := if (declared.cardDefOf? layerId).any (fun card => (mixedPlayCost? card).isSome) then
            Frame.playPayCost p layerId fromArsenal (some idx) cost :: rest
          else attackRecipientFrames declared p layerId
            (cardPlayTargetFrame declared p layerId fromArsenal (some idx) cost) rest
        some ({ declared with
                  layerMeta := layerMetaWithAttackTarget declared p layerId target
                  pending },
            (target.map (.targetedAttack layerId)).toList)
    else
      none
  | .chooseMode p _ _ _ _ :: rest, .player q, .cancelPlay =>
    if p = q then
      some (rollbackPlay s rest, [])
    else
      none
  | .choosePlayHero p layerId fromArsenal modeIdx cost :: rest, .player q, .pickHeroTarget hero =>
    if p = q ∧ hero ∈ cardPlayHeroChoices s p layerId modeIdx then
      let info := s.layerMeta.getD layerId.n { controller := p }
      let targets := ((s.cardDefOf? layerId).map (cardPlayTargets · modeIdx)).getD []
      let needSecond := targets == [{ kind := .hero }, { kind := .hero }] && info.heroTarget.isNone
      let declared := if info.heroTarget.isNone then { info with heroTarget := some hero }
        else { info with secondHeroTarget := some hero }
      let recorded := { s with layerMeta := s.layerMeta.insert layerId.n declared }
      let next : Frame := if needSecond then .choosePlayHero p layerId fromArsenal modeIdx cost
        else if (heroAndLivingPlaySpec? targets).isSome ||
            ((s.cardDefOf? layerId).bind (·.front.playEffect) |>.bind (·.variablePlayTargets)) ==
              some .zeroCostAurasOfTargetHero then
          cardPlayTargetFrame recorded p layerId fromArsenal modeIdx cost
        else cardPaymentFrame s p layerId fromArsenal modeIdx cost
      some ({ recorded with pending := next :: rest },
        [.targetedHero layerId hero])
    else
      none
  | .choosePlayHero p _ _ _ _ :: rest, .player q, .cancelPlay =>
    if p = q then
      some (rollbackPlay s rest, [])
    else
      none
  | .chooseAfflictionController p layerId candidates :: rest, .player q, .pickHeroTarget hero =>
    if p = q ∧ hero ∈ candidates then
      let info := s.layerMeta.getD layerId.n { controller := p }
      some ({ s with
        layerMeta := s.layerMeta.insert layerId.n { info with afflictionController := some hero }
        pending := rest }, [])
    else none
  | .chooseDamageOrder p controller source damages kind :: rest, .player q, .pickHeroTarget hero =>
    if p = q ∧ hero ∈ damages.map Prod.fst then
      let start := damages.findIdx (fun damage => damage.1 == hero)
      let remaining := damages.drop start ++ damages.take start
      let batch : DamageBatch := { controller, source, remaining, kind }
      some ({ s with pending := nextDamageBatchFrame s batch ++ rest }, [])
    else none
  | .choosePlayWeapon p layerId fromArsenal modeIdx cost candidates :: rest, .player q, .pickWeaponTarget id =>
    if p = q ∧ id ∈ candidates then
      let info := s.layerMeta.getD layerId.n { controller := p }
      let event := if (s.characteristics id).any (·.types.contains .weapon) then
        Event.targetedWeapon layerId id else Event.targetedCombatCard layerId id
      let declared := { s with layerMeta := s.layerMeta.insert layerId.n { info with weaponTarget := some id } }
      let pay := cardPaymentFrame s p layerId fromArsenal modeIdx cost
      let pending := if ((s.cardDefOf? layerId).bind cardWeaponAttackSubtype?).isSome then
        attackRecipientFramesForSource declared p layerId id pay rest
      else pay :: rest
      some ({ declared with pending }, [event])
    else none
  | .choosePlayWeapon p _ _ _ _ _ :: rest, .player q, .cancelPlay =>
    if p = q then some (rollbackPlay s rest, []) else none
  | .choosePlayObject p layerId fromArsenal modeIdx cost candidates :: rest, .player q, .pickObjectTarget id =>
    if p = q ∧ id ∈ candidates then
      let info := s.layerMeta.getD layerId.n { controller := p }
      let card := s.cardDefOf? layerId
      if card.any (fun card => (card.front.playEffect.bind (·.countedModes)).isSome) then
        let selected := { info with countedModeTargets := info.countedModeTargets ++ [id] }
        let declared := { s with layerMeta := s.layerMeta.insert layerId.n selected }
        let event := if (s.characteristics id).any (·.types.contains .weapon) then
          Event.targetedWeapon layerId id else Event.targetedAttack layerId id
        some ({ declared with pending := cardPlayTargetFrame declared p layerId fromArsenal none cost :: rest }, [event])
      else
      let targets := (card.map (cardPlayTargets · modeIdx)).getD []
      let publicPair := pairedPublicTargetSpecs targets
      let mixedPair := livingThenPublicTargetSpecs targets
      let selectingMixedPublic := mixedPair.isSome && !info.playLivingTargets.isEmpty
      let selectingMultiple := hasMultiplePublicTargets targets
      let targetIndex := info.declaredPublicPlayTargets.length
      let spec := if selectingMultiple then targets[targetIndex]?
        else if (publicPair.isSome && info.playObjectTarget.isSome) || selectingMixedPublic then
          targets[1]? else targets.head?
      let event := match spec.map (·.kind) with
        | some .attackOnChainOrQueue | some .controlledAttackOnChainOrQueue
        | some .attackAboveBasePower => Event.targetedAttack layerId id
        | some (.cardDefendingAttack _) => Event.targetedDefendingCard layerId id
        | some .combatCard | some .attackingOrDefendingCard | some (.stackCardCostBelowControlled _) =>
          Event.targetedCombatCard layerId id
        | some (.cardInZone .controller .graveyard)
        | some (.cardInZone .opposingHero .graveyard) => Event.targetedGraveyardCard layerId id
        | some (.cardInZone .controller .arsenal) => Event.targetedArsenalCard layerId id
        | some .anyEquipment => Event.targetedEquipment layerId id
        | some (.permanent _) | some .anyPermanent | some .opposingPermanent | some .frozenPermanent
        | some (.aura .controller) => Event.targetedPermanent layerId id
        | _ => Event.targetedLivingCard layerId id
      let discount := (card.bind (·.front.playEffect)).bind (·.resourceDiscountForObjectTarget)
      let payment := match discount with
        | some (filter, amount) =>
          if matchesPublicCombatCard s filter id then { cost with resources := cost.resources - amount }
          else cost
        | none => cost
      let pair := pairedLivingTargetSpecs targets
      let next := if selectingMultiple then
          match targets[targetIndex + 1]? with
          | some nextTarget =>
            .choosePlayObject p layerId fromArsenal modeIdx payment ((publicCardTargetChoices s p nextTarget).getD [])
          | none => cardPaymentFrame s p layerId fromArsenal modeIdx payment
        else if publicObjectThenHero targets then
          Frame.choosePlayHero p layerId fromArsenal modeIdx payment
        else if let some (_, second) := pair.filter (fun _ => info.playLivingTargets.isEmpty) then
          let later := (livingTargetChoices s p second).filter (fun other => !second.distinctFromEarlier || other != id)
          .choosePlayObject p layerId fromArsenal modeIdx payment later
        else if let some (_, second) := mixedPair.filter (fun _ => !selectingMixedPublic) then
          let later := (publicCardTargetChoices s p second).getD [] |>.filter
            (fun other => !second.distinctFromEarlier || other != id)
          .choosePlayObject p layerId fromArsenal modeIdx payment later
        else if let some (_, second) := publicPair.filter (fun _ => info.playObjectTarget.isNone) then
          let later := (publicCardTargetChoices s p second).getD [] |>.filter
            (fun other => !second.distinctFromEarlier || other != id)
          .choosePlayObject p layerId fromArsenal modeIdx payment later
        else cardPaymentFrame s p layerId fromArsenal modeIdx payment
      let selected := if selectingMultiple then
          { info with declaredPublicPlayTargets := info.declaredPublicPlayTargets ++ [id] }
        else if pair.isSome || (mixedPair.isSome && !selectingMixedPublic) then
          { info with playLivingTargets := info.playLivingTargets ++ [id] }
        else if publicPair.isSome && info.playObjectTarget.isSome then
          { info with secondPlayObjectTarget := some id }
        else
          let controller := match spec.map (·.kind) with
            | some (.stackCardCostBelowControlled _) => (s.obj? id).map (·.controller)
            | _ => none
          { info with playObjectTarget := some id, playStackTargetController := controller }
      some ({ s with
        layerMeta := s.layerMeta.insert layerId.n selected
        pending := next :: rest }, [event])
    else none
  | .choosePlayObject p _ _ _ _ _ :: rest, .player q, .cancelPlay =>
    if p = q then some (rollbackPlay s rest, []) else none
  | .choosePitch p layerId fromArsenal modeIdx cost :: rest, .player q, .pitchCard id =>
    if p = q ∧ canPitchPaymentCard s p layerId id = true then
      startHandPitch s p id (.play layerId fromArsenal modeIdx cost) rest
    else none
  | .choosePitch p _ _ _ _ :: rest, .player q, .cancelPlay =>
    if p = q then
      some (rollbackPlay s rest, [])
    else
      none
  | .chooseOptionalPlayCost p layerId fromArsenal modeIdx cost extra :: rest, .player q,
      .pickMay accept =>
    if p = q then
      let info := s.layerMeta.getD layerId.n { controller := p }
      let total := match extra with
        | .resources n =>
          if !accept then cost
          else match s.cardDefOf? layerId with
          | some card =>
            if info.banishedResourceDiscount == 0 && !info.waivesBaseResources &&
                cardPlayOrActivationDiscount s p (cardPlayPaymentSupertypes s p card (some layerId)) == 0 then
              { cost with resources := cost.resources + n }
            else
              { modifiedCardPlayCost s p card n info.banishedResourceDiscount
                  (replaceBaseResources := info.waivesBaseResources) (fromBanished := info.fromBanished)
                  (source := some layerId) with
                actionPoints := cost.actionPoints }
          | none => { cost with resources := cost.resources + n }
        | .boost _ | .charge | .revealFromHand _ | .revealHandPower _ _ | .fusion _ | .discardFromHand _ | .banishFromHand _
        | .putHandCardOnDeckTop | .destroyPermanents _ _ => cost
        | .handCardInsteadOfResources adjusted | .banishHandInsteadOfResources adjusted | .runeGate adjusted
        | .waiveWeaponBaseResources adjusted _
        | .permanentsInsteadOfResources adjusted _ _ _ _ | .waiveBanishedResources adjusted
        | .discardInsteadOfResources adjusted _ | .countersInsteadOfResources adjusted _ _ _ =>
          if accept then adjusted else cost
      let declared := match extra with
        | .resources _ => { info with payAdditionalResources := accept }
        | .boost _ => { info with boostsChosen := info.boostsChosen + if accept then 1 else 0 }
        | .charge => { info with chargeChosen := accept }
        | .revealFromHand filter => { info with optionalRevealCost := if accept then some filter else none }
        | .revealHandPower filter minimum =>
          { info with optionalPowerRevealCost := if accept then some (filter, minimum) else none }
        | .discardFromHand filter | .discardInsteadOfResources _ filter =>
          { info with optionalDiscardCost := if accept then some filter else none }
        | .banishFromHand filter => { info with optionalBanishCost := if accept then some filter else none }
        | .putHandCardOnDeckTop => { info with payTopDeckAdditionalCost := accept }
        | .destroyPermanents _ _ | .waiveWeaponBaseResources _ _ => info
        | .fusion requirement => { info with fusionRequirement := if accept then some requirement else none }
        | .handCardInsteadOfResources _ => { info with payHandCardInsteadOfResources := accept }
        | .banishHandInsteadOfResources _ => { info with payHandBanishInsteadOfResources := accept }
        | .countersInsteadOfResources _ filter kind count =>
          { info with counterResourceAlternative := if accept then some (filter, kind, count) else none }
        | .permanentsInsteadOfResources _ filter count _ _ =>
          { info with permanentResourceAlternative := if accept then some (filter, count) else none }
        | .waiveBanishedResources _ =>
          { info with
            banishedWaiverAlternative := none
            waivesBaseResources := accept
            banishedResourceDiscount := if accept then 0 else info.banishedResourceDiscount }
        | .runeGate _ =>
          { info with
            runeGateAlternative := none
            runeGated := accept
            banishedResourceDiscount := if accept then 0 else info.banishedResourceDiscount }
      let recorded := { s with layerMeta := s.layerMeta.insert layerId.n declared }
      let next := match extra with
        | .runeGate _ | .waiveBanishedResources _ =>
          cardPaymentFrame recorded p layerId fromArsenal modeIdx total
        | .countersInsteadOfResources _ filter kind count =>
          if accept then
            let donors := (counterGatherChoices recorded p layerId kind filter).map Prod.fst
            .choosePermanentCost p layerId fromArsenal modeIdx total count donors []
          else .playPayCost p layerId fromArsenal modeIdx total
        | .waiveWeaponBaseResources adjusted alternatives =>
          if accept then .playPayCost p layerId fromArsenal modeIdx adjusted
          else permanentResourcePaymentFrame p layerId fromArsenal modeIdx cost adjusted none alternatives
        | .permanentsInsteadOfResources adjusted filter count remaining discardAlternative =>
          if accept then
            .choosePermanentCost p layerId fromArsenal modeIdx total count
              (permanentDestructionChoices recorded p filter) []
          else permanentResourcePaymentFrame p layerId fromArsenal modeIdx cost adjusted discardAlternative remaining
        | .destroyPermanents filter count =>
          if accept then
            .choosePermanentCost p layerId fromArsenal modeIdx total count
              (permanentDestructionChoices recorded p filter) []
          else .playPayCost p layerId fromArsenal modeIdx total
        | .boost (remaining + 2) =>
          .chooseOptionalPlayCost p layerId fromArsenal modeIdx total (.boost (remaining + 1))
        | .boost _ => cardPaymentFrame recorded p layerId fromArsenal modeIdx total (offerBoost := false)
        | _ => .playPayCost p layerId fromArsenal modeIdx total
      let pending := match extra with
        | .resources _ =>
          if 0 < attackExtraTargetCount s layerId then
            attackRecipientFrames recorded p layerId next rest
          else next :: rest
        | _ => next :: rest
      some ({ recorded with pending }, [])
    else
      none
  | .chooseOptionalPlayCost p _ _ _ _ _ :: rest, .player q, .cancelPlay =>
    if p = q then some (rollbackPlay s rest, []) else none
  | .chooseVariableResources p layerId fromArsenal modeIdx cost limit optional allowed :: rest, .player q,
      .pickVariableResources amount =>
    if p = q ∧ validVariableResources limit optional amount allowed = true then
      let info := s.layerMeta.getD layerId.n { controller := p }
      let counted := (s.cardDefOf? layerId).any (fun card => (card.front.playEffect.bind (·.countedModes)).isSome)
      let soulCost := info.activationPayment.filter (·.variableSoulCost.isSome)
      let total := if counted || soulCost.isSome ||
          (info.activationPayment.bind (·.removeCountersX)).isSome then cost
        else if let some (base, reductions) := info.activationPayment.bind (·.resourceX) then
        { cost with resources := base + amount.getD 0 - reductions }
      else match amount, s.cardDefOf? layerId with
        | some x, some card =>
          let factor := if optional then max 1 card.front.xCostFactor else card.front.xCostFactor
          { modifiedCardPlayCost s p card (x * factor)
              info.banishedResourceDiscount (replaceBaseResources := info.waivesBaseResources)
              (fromBanished := info.fromBanished) (declaredX := x) (source := some layerId) with
            actionPoints := cost.actionPoints }
        | _, _ => cost
      let count := amount.getD 0
      let activated := soulCost.map fun payment => { payment with
        variableSoulCost := none
        banishSoulCost := if count == 0 then none else some count }
      let body := if activated.isNone then info.triggerEffect else
        info.triggerEffect.map fun effect =>
          match effect with
          | .onHeroDamageThisTurn (.reflectFromWeapon weapon .xValue) effect =>
            .onHeroDamageThisTurn (.reflectFromWeapon weapon (.const (Int.ofNat count))) effect
          | _ => effect
      let recorded := if counted then { info with countedModeCount := amount } else { info with
        variableResources := amount
        activationPayment := activated.or info.activationPayment
        triggerEffect := body }
      let chosen := { s with layerMeta := s.layerMeta.insert layerId.n recorded }
      let counterXFrame :=
        if counted then none else
        (info.activationPayment.bind (·.removeCountersX)).map fun kind =>
          Frame.run p layerId fromArsenal []
            [.prim (.removeCounter (.declared (info.activationPayment.map (·.source) |>.getD layerId))
              kind (.const count))]
      let next := match activated with
        | some payment =>
          if count > 0 && soulCost.any (·.variableSoulCost == some .banishedCards) then
            let targets := publicConcealCandidates s p { scope := .anyBanished }
            let selection : DeckSearchChoice := {
              destination := .player p .banished, reveal := false, mayFail := false, shuffleAfter := false
              searchesDeck := false, exactSelectionCount := some count
              declarePlayTargets := some {
                zone := .activationBanishments, layer := layerId
                fromArsenal, modeIndex := modeIdx, cost } }
            .chooseShuffleCards p count targets [] false (some selection)
          else activationPaymentFrame chosen p layerId cost payment
        | none => if optional || info.activationPayment.isSome then .playPayCost p layerId fromArsenal modeIdx total
          else if let some card := (s.cardDefOf? layerId).filter (fun card => card.front.playEffect.any (·.playModesXPlusOne)) then
            .chooseMode p layerId fromArsenal (cardModeCount card) total
          else if allowed.isSome then cardPlayTargetFrame chosen p layerId fromArsenal modeIdx total
          else cardPaymentFrame chosen p layerId fromArsenal modeIdx total
      let counterFrame :=
        if counted then none else
        (((s.cardDefOf? layerId).bind (·.front.playEffect)).bind (·.variableCounterCost)).bind fun kind =>
          ((s.combat.bind (·.activeLink?)).bind (·.attackSource)).map fun weapon =>
            Frame.run p layerId fromArsenal []
              [.prim (.removeCounter (.declared weapon) kind (.const count))]
      let pending := match counterXFrame.orElse (fun _ => counterFrame) with
        | some frame => frame :: next :: rest
        | none => next :: rest
      some ({ chosen with pending }, [])
    else none
  | .chooseVariableResources p _ _ _ _ _ _ _ :: rest, .player q, .cancelPlay =>
    if p = q then some (rollbackPlay s rest, []) else none
  | .choosePermanentCost p layerId fromArsenal modeIdx cost remaining candidates selected :: rest,
      .player q, .pickObjectTarget picked =>
    if p = q ∧ picked ∈ candidates then
      let selected := picked :: selected
      if remaining > 1 then
        let available := match (s.layerMeta.get? layerId.n).bind (·.counterResourceAlternative) with
          | none => candidates.erase picked
          | some (_, kind, _) =>
            if (s.obj? picked).any (fun donor => selected.count picked < donor.counterCount kind)
            then candidates else candidates.erase picked
        let choose := Frame.choosePermanentCost p layerId fromArsenal modeIdx cost
          (remaining - 1) available selected
        some ({ s with pending := choose :: rest }, [])
      else
        let info := s.layerMeta.getD layerId.n { controller := p }
        let layers := s.layerMeta.insert layerId.n { info with permanentCost := some selected.reverse }
        some ({ s with layerMeta := layers, pending := .playPayCost p layerId fromArsenal modeIdx cost :: rest }, [])
    else none
  | .choosePermanentCost p _ _ _ _ _ _ _ :: rest, .player q, .cancelPlay =>
    if p = q then some (rollbackPlay s rest, []) else none
  | .chooseGraveyardCost p layerId fromArsenal modeIdx cost candidates :: rest, .player q,
      .pickGraveyardCost choice =>
    if p = q ∧ choice.all candidates.contains = true then
      let info := s.layerMeta.getD layerId.n { controller := p }
      some ({ s with
        layerMeta := s.layerMeta.insert layerId.n { info with graveyardCost := choice }
        pending := .playPayCost p layerId fromArsenal modeIdx cost :: rest }, [])
    else none
  | .chooseGraveyardCost p _ _ _ _ _ :: rest, .player q, .cancelPlay =>
    if p = q then some (rollbackPlay s rest, []) else none
  | .chooseHandCardCost p layerId fromArsenal modeIdx cost :: rest, .player q, .pickHandCostCard id =>
    if p = q ∧ canPickHandCostCard s p cost id = true then
      paySelectedHandCardCost s p layerId id fromArsenal modeIdx cost rest
    else none
  | .chooseHandCardCost p _ _ _ _ :: rest, .player q, .cancelPlay =>
    if p = q then some (rollbackPlay s rest, []) else none
  | .chooseMay ctrl src fromArsenal env body ifDone :: rest, .player q, .pickMay choice =>
    if ctrl = q then
      if choice then
        some ({ s with pending := .run ctrl src fromArsenal env [body, ifDone] :: rest }, [])
      else
        some ({ s with pending := rest }, [])
    else
      none
  | .chooseEffectPayment payment :: rest, .player q, .pickMay accept =>
    if q = payment.payer ∧ canAnswerEffectPayment s payment accept = true then
      let next := if accept then Frame.payEffectResources payment else payment.onDecline
      some ({ s with pending := next :: rest }, [])
    else none
  | .chooseModal ctrl src fromArsenal env modes chooser :: rest, .player q, .pickMode idx =>
    if chooser.getD ctrl = q ∧ idx < modes.length then
      let chosen := modes.getD idx .nop
      some ({ s with pending := .run ctrl src fromArsenal env [chosen] :: rest }, [])
    else
      none
  | .chanceEffect ctrl src fromArsenal env outcomes :: rest, .chance, .pickMode index =>
    if h : index < outcomes.length then
      some ({ s with pending := .run ctrl src fromArsenal env [outcomes[index]] :: rest }, [])
    else none
  | .chanceDie6 batch extra rolled rerolls :: rest, .chance, .die6Roll roll =>
    if 1 ≤ roll ∧ roll ≤ 6 then
      let seen := roll :: rolled
      let next : Frame := match extra with
        | 0 => afterDie6Batch s batch seen.reverse rerolls
        | n + 1 => .chanceDie6 batch n seen rerolls
      some ({ s with pending := next :: rest }, [])
    else
      none
  | .chooseDieRerollStart tp batch rolled sources :: rest, .player q, .pickTriggerStart first =>
    if tp = q ∧ first ∈ s.turnOrder then
      let ordered := (rotateTurnOrderFrom s.turnOrder first).flatMap fun player =>
        sources.filter (·.1 == player)
      some ({ s with pending := nextDieReroll s batch rolled ordered :: rest }, [])
    else none
  | .chooseDieReroll p batch rolled sources later :: rest, .player q, .pickReplacement choice =>
    if p = q then
      match choice with
      | none => some ({ s with pending := nextDieReroll s batch rolled later :: rest }, [])
      | some n =>
        let id : ObjId := ⟨n⟩
        if id ∈ sources then
          let remaining := (sources.erase id).map (p, ·) ++ later
          some (useDieReroll s batch rolled id remaining rest)
        else none
    else none
  | .chooseHandToDeck p pos :: rest, .player q, .handToDeckPick id =>
    if p = q ∧ id ∈ s.zone (.player p .hand) then
      let deck := Zone.player p .deck
      match moveObj s id deck (deckInsertionPosition s deck pos.toPos) false with
      | none => none
      | some (s1, id') =>
        some ({ s1 with pending := rest }, [.moved id id' (.player p .hand) (.player p .deck)])
    else
      none
  | .chooseDiscard p remaining candidates selected resume :: rest, .player q, .pickDiscardCard id =>
    if q = p ∧ 0 < remaining ∧ id ∈ candidates then
      if remaining = 1 then
        some (finishChosenDiscard s p (id :: selected).reverse resume rest)
      else
        some ({ s with pending :=
          .chooseDiscard p (remaining - 1) (candidates.erase id) (id :: selected) resume :: rest }, [])
    else none
  | .chooseShuffleCards p remaining candidates selected drawSame search :: rest, .player q, .pickShuffleCard choice =>
    if p = q then
      match choice with
      | some id =>
        if 0 < remaining ∧ id ∈ candidates then
          let next := Frame.chooseShuffleCards p (remaining - 1)
            (shuffleSelectionRemaining search selected candidates id) (id :: selected) drawSame search
          some ({ s with pending := next :: rest }, [])
        else none
      | none =>
        if shuffleSelectionCanConfirm selected search then
          match search.bind (·.fusion) with
          | some fusion => some (finishFusionPayment s p fusion selected rest)
          | none =>
            match search.bind (·.powerReveal) with
            | some payment => some (finishPowerRevealPayment s p payment selected rest)
            | none =>
              match search.bind (·.activationCardCost) with
              | some (layer, cost, _) => some (reserveActivationCostCards s p layer cost selected rest, [])
              | none =>
                match search.bind (·.banishPayment) with
                | some payment => some (finishBanishPlayPayment s p payment selected rest)
                | none =>
                  match search.bind (·.chargePayment) with
                  | some (layer, fromArsenal, modeIndex) =>
                    some (finishRepeatedChargePayment s p layer fromArsenal modeIndex selected rest)
                  | none =>
                    match search.bind (·.declarePlayTargets) with
                    | some choice =>
                      let layer := choice.layer
                      let info := s.layerMeta.getD layer.n { controller := p }
                      let targets := selected.reverse
                      let pay := Frame.playPayCost p layer choice.fromArsenal choice.modeIndex choice.cost
                      let next := match choice.zone with
                        | .additionalPermanentCost | .countedModePayment | .activationBanishedActions => pay
                        | .additionalMixedCost modal =>
                          if modal && !targets.isEmpty then
                            let count := (s.cardDefOf? layer).map cardModeCount |>.getD 0
                            .chooseMode p layer choice.fromArsenal count choice.cost
                          else pay
                        | .activationBanishments =>
                          (info.activationPayment.map (activationPaymentFrame s p layer choice.cost)).getD pay
                        | _ => cardPaymentFrame s p layer choice.fromArsenal choice.modeIndex choice.cost
                      let (recorded, events) : LayerInfo × List Event := match choice.zone with
                        | .graveyard => ({ info with playGraveyardTargets := targets }, targets.map (.targetedGraveyardCard layer))
                        | .livingArena => ({ info with playLivingTargets := targets }, targets.map (.targetedLivingCard layer))
                        | .controlledObjects =>
                          ({ info with playControlledTargets := targets }, targets.map (.targetedPermanent layer))
                        | .activationBanishedActions =>
                          ({ info with activationBanishedActions := targets }, targets.map (.targetedBanishedAction layer))
                        | .attackHeroes =>
                          let heroes := s.turnOrder.filterMap fun hero => do
                            let object ← s.heroTargetObject? hero
                            if targets.contains object then some (AttackTarget.hero hero) else none
                          let recorded : LayerInfo := { info with
                            attackTargetsExplicit := true
                            attackRecipient := heroes.head?
                            additionalAttackRecipients := heroes.drop 1 }
                          (recorded, [])
                        | .countedModePayment =>
                          ({ info with permanentCost := some targets }, [])
                        | .additionalPermanentCost =>
                          ({ info with permanentCost := if targets.isEmpty then none else some targets }, [])
                        | .additionalMixedCost _ => ({ info with permanentCost := some targets }, [])
                        | .activationBanishments =>
                          let conceal := Prim.concealPublicCards
                            (.finish { scope := .anyBanished, optional := false, limit := targets.length } targets)
                          ({ info with triggerEffect := some (.prim conceal) },
                            targets.map (.targetedBanishedCard layer))
                      some ({ s with
                        layerMeta := s.layerMeta.insert layer.n recorded, pending := next :: rest }, events)
                    | none =>
                      some (finishOrChooseDefendingRecipients s p selected drawSame
                        (finishRevealSelection s selected search) rest)
        else none
    else none
  | .chooseOpt p cardId others topCount bottomCount :: rest, .player q, .optPick putOnTop selection =>
    if q = p ∧ selection.all others.contains = true then
      let chosen := selection.getD cardId
      let todo := (cardId :: others).erase chosen
      let putOnTop := putOnTop && !deckTopMovesToBottom s
      let top := topCount + if putOnTop then 1 else 0
      let bottom := bottomCount + if putOnTop then 0 else 1
      let pending := match todo with
        | [] => rest
        | next :: remaining =>
          .chooseOpt p next remaining top bottom :: rest
      let events := if todo.isEmpty then [Event.opted p top bottom] else []
      let deckZone := Zone.player p .deck
      if deckZone.Valid s.playerCount then
        let order := optDeckOrder (s.zone deckZone) topCount chosen putOnTop
        some ({ s.reorder deckZone order with pending }, events)
      else
        some ({ s with pending }, events)
    else
      none
  | .chooseArsenal tp :: rest, .player q, .arsenalPut id =>
    if tp = q ∧ s.hasArsenalSpace tp ∧ id ∈ s.zone (.player tp .hand) then
      match moveObj s id (.player tp .arsenal) .top true with
      | none => none
      | some (s1, id') =>
        some ({ s1 with pending := rest },
              [.moved id id' (.player tp .hand) (.player tp .arsenal)])
    else
      none
  | .chooseArsenal tp :: rest, .player q, .arsenalSkip =>
    if tp = q then
      some ({ s with pending := rest }, [])
    else
      none
  | .choosePitchOrder p :: rest, .player q, .pitchReturnPick id =>
    if p = q ∧ id ∈ s.zone (.player p .pitch) then
      match moveObj s id (.player p .deck) .bottom false with
      | none => none
      | some (s1, id') =>
        some ({ s1 with pending := .returnPitch p :: rest },
              [.moved id id' (.player p .pitch) (.player p .deck)])
    else
      none
  | .chooseTriggerStart tp :: rest, .player q, .pickTriggerStart start =>
    if tp = q ∧ start ∈ s.turnOrder then
      let order := rotateTurnOrderFrom s.turnOrder start
      some ({ s with pending := nextTriggerFrame s order ++ rest }, [])
    else
      none
  | .chooseTriggerOrder p rem :: rest, .player q, .pickTrigger tid hero equipment secondTarget =>
    if p = q then
      match s.pendingTriggers.find? (fun t => t.matchesDeclaration s tid p hero equipment secondTarget) with
      | none => none
      | some trig =>
        let modes := match trig.modeCount with
          | none => trig.modes
          | some requested =>
            let count := min trig.modes.length (evalNumExpr s p [] requested (some trig.source)).toNat
            if count == 0 then [] else (orderedTriggerModes count trig.modes).map Effect.seqL
        if modes.isEmpty then
          match trig.graveyardTargets with
          | some (remaining + 1, filter) =>
            let candidates := graveyardTargetChoices s p filter
            some ({ s with pending := .chooseTriggerGraveyard p rem trig (remaining + 1) candidates [] :: rest }, [])
          | _ => stackPendingTrigger s p trig hero equipment [] rem rest secondTarget
        else some ({ s with pending := .chooseTriggerMode p rem { trig with modes } :: rest }, [])
    else
      none
  | .chooseTriggerMode p rem trig :: rest, .player q, .pickMode idx =>
    if trig.modalBeneficiary.getD p = q ∧ trig.canChooseMode s idx then
      let effect := trig.modes[idx]?.getD .nop
      let chosen := { trig with effect, selectedModeTarget := trig.modeTargets[idx]?.join }
      if chosen.selectedModeTarget.isSome then
        some ({ s with pending := .chooseTriggerMode p rem chosen :: rest }, [])
      else stackPendingTrigger s p chosen none none [] rem rest
    else none
  | .chooseTriggerMode p rem trig :: rest, .player q, .pickObjectTarget id =>
    if trig.modalBeneficiary.getD p = q ∧ id ∈ trig.chosenModeTargets s then
      stackPendingTrigger s p trig none (some id) [] rem rest
    else none
  | .chooseTriggerGraveyard p rem trig remaining candidates selected :: rest, .player q,
      .pickTriggerGraveyardCard id =>
    if p = q ∧ id ∈ candidates then
      if 1 < remaining then
        let next := Frame.chooseTriggerGraveyard p rem trig (remaining - 1)
          (candidates.erase id) (id :: selected)
        some ({ s with pending := next :: rest }, [])
      else
        stackPendingTrigger s p trig none none (id :: selected).reverse rem rest
    else none
  | .choosePreventionPitch p :: rest, .player q, .pitchCard id =>
    if p = q ∧ canPitchForEffect s p id rest = true then startHandPitch s p id .prevention rest
    else none
  | .chooseReplacement aff _ cands canDecl :: rest, .player q, .pickReplacement choice =>
    let validChoice : Bool :=
      match choice with
      | some cid => cands.contains cid
      | none => canDecl
    if aff = q ∧ validChoice = true then
      some ({ s with
                chosenReplacements := s.chosenReplacements ++ [choice]
                pending := rest }, [])
    else
      none
  | .choosePitchResourceReplacement p card choices resume :: rest, .player q, .pickReplacement (some choice) =>
    if p = q ∧ ObjId.mk choice ∈ choices then
      some (settlePitchWithReplacement s p card resume rest ⟨choice⟩)
    else none
  | .choosePitchResourceReplacement p _ _ resume :: rest, .player q, .cancelPlay =>
    if p = q ∧ resume.canCancel = true then some (rollbackPlay s rest, []) else none
  | _, _, _ => none

/-- Apply any legal `Action` (concession in 1v1, tournament action, or an answer to the top
frame). -/
def applyAction (s : GameState) (a : Action) : Option (GameState × List Event) :=
  match a.actor, a.kind with
  | .player p, .concede =>
    let winners := (allPlayers s.playerCount).filter (· != p)
    some ({ s with result := some (.won winners), pending := [], playRollback := none }, [])
  | .clock, .timeExpired =>
    some (applyTimeExpired s, [])
  | .judge, .judgeLoopDraw =>
    some (applyJudgeLoopDraw s, [])
  | .player p, .offerDraw =>
    some (applyOfferDraw s p, [])
  | .player _, .acceptDraw =>
    some (applyAcceptDraw s, [])
  | .player _, .declineDraw =>
    some (applyDeclineDraw s, [])
  | _, _ => applyFrame s a

/-- Each face-up Ally with Decay triggers at the start of its controller's end phase (CR 8.3.45). -/
def decayTriggers (s : GameState) (p : PlayerId) : List (PendingTrigger × Bool) :=
  let permanents := (allPlayers s.playerCount).flatMap fun seat => s.zone (.player seat .permanent)
  permanents.filterMap fun source => do
    let object ← s.obj? source
    let chars ← s.characteristics source
    if !object.faceDown && !chars.abilitiesLost && chars.controller == p &&
        chars.subtypes.contains .ally && chars.keywords.contains .decay then
      let trigger : PendingTrigger := {
        id := 0
        source
        sourceLki := captureLki s source p
        controller := p
        effect := .prim .resolveDecay }
      some (trigger, false)
    else none

/-- Make one end-phase layer per ability and bind the heroes qualifying when it triggers (CR 6.6.5b). -/
def pitchThresholdEndPhaseTriggers (s : GameState) : List (PendingTrigger × Bool) :=
  let qualifying (filter : CardFilter) (minimum : Nat) :=
    s.turnOrder.filter fun hero => s.lifeOf hero > 0 && minimum ≤ countMatchingInZone s hero .pitch filter
  s.turnOrder.flatMap fun controller =>
    let triggers := installedCardTriggers s controller fun
      | .onEachEndPhaseWithPitch filter minimum => !(qualifying filter minimum).isEmpty
      | _ => false
    triggers.filterMap fun (trigger, once) => do
      let abilities := ((s.objectFace? trigger.source).map (·.abilities)).getD []
      let .triggered (.onEachEndPhaseWithPitch filter minimum) _ _ _ _ ← abilities[trigger.abilityIdx]? | none
      let heroes := qualifying filter minimum
      let bindToHeroes (effect : Effect) := Effect.seqL (heroes.map (effect.bindDefendingHero ·))
      some ({ trigger with effect := bindToHeroes trigger.effect, modes := trigger.modes.map bindToHeroes }, once)

/-- Queue every eligible Blood Debt card as its own triggered layer (CR 5.4.6, 8.3.11). -/
def queueEndPhaseBloodDebt (s : GameState) (p : PlayerId) : GameState :=
  let entering := { (s.expireEffects .thisActionPhase).startEndPhaseEffects p with phase := .endPhase }
  let cards := (entering.faceUpBanishedContents p).filter (isFaceUpBloodDebt entering)
  queueCardTriggers s (cards.map fun card =>
    ({
      id := 0, source := card, controller := p, sourceLki := captureLki entering card p
      effect := .prim (.lifeLossEffect .bloodDebt) }, false))

/-- Stack installed and delayed end-phase triggers before the rest of the phase (CR 4.4.2). -/
def beginEndPhase (s : GameState) (tp : PlayerId) (rest : List Frame)
    (lifeLossEvents : List Event := []) : GameState :=
  let phaseState := { (s.expireEffects .thisActionPhase).startEndPhaseEffects tp with phase := .endPhase }
  let lifeLoss := lifeLossEvents.flatMap fun
    | .lifeLost p amount => ownTurnLifeLossTriggers s p amount
    | _ => []
  let grantedDamage := (phaseState.afflictionModifiers tp).flatMap fun modifier =>
    match modifier with
    | .endPhaseDamageFromControlledPermanents filter amount =>
      (phaseState.zone (.player tp .permanent)).filterMap fun id =>
        if matchesPublicCombatCard phaseState filter id (includeTokens := true) &&
            (phaseState.characteristics id).any (fun chars => chars.controller == tp && !chars.abilitiesLost) then
          some ({
            id := 0, source := id, controller := tp, sourceLki := captureLki phaseState id tp
            effect := .prim (.dealDamage .arcane .controller (.const amount)) : PendingTrigger
          }, false)
        else none
    | _ => []
  let arenaOpponentTriggers := phaseState.delayedTriggers.filterMap fun trigger => do
    let .arenaOpponent opponent _ := trigger.watch | none
    if opponent != tp then none else
    let controller ← arenaOpponentWatcherController phaseState trigger.source
    some ({
      id := trigger.id, source := trigger.source, controller
      sourceLki := captureLki phaseState trigger.source controller, effect := trigger.effect : PendingTrigger
    }, false)
  let scheduled := installedCardTriggers phaseState tp (· == .onStartOfEndPhase) ++
    mentorArsenalTriggers phaseState tp false (· == .onStartOfEndPhase) ++ grantedDamage ++ arenaOpponentTriggers ++
    (phaseState.turnOrder.flatMap fun controller => installedCardTriggers phaseState controller (· == .onEachEndPhase)) ++
    pitchThresholdEndPhaseTriggers phaseState ++ decayTriggers phaseState tp ++ lifeLoss
  let captured := scheduled.map fun (trigger, once) =>
    match trigger.effect with
    | .prim (.lifeLossEffect (.forPhasePermanentCount filter threshold none)) =>
      let count := (controlledPermanentsMatching phaseState tp filter).length
      let effect := Effect.prim (.lifeLossEffect (.forPhasePermanentCount filter threshold (some (tp, count))))
      ({ trigger with effect }, once)
    | _ => (trigger, once)
  let queued := queueCardTriggers phaseState captured
  let selected := s.delayedTriggers.partition fun trigger =>
    trigger.watch == .phase .endPhase || trigger.watch == .playerEndPhase tp ||
      trigger.watch == .intimidationReturn s.turn
  let delayed := selected.1.map fun trigger =>
    { id := trigger.id
      source := trigger.source
      sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
      controller := trigger.controller
      abilityIdx := 0
      effect := trigger.effect : PendingTrigger }
  let pendingTriggers := queued.pendingTriggers ++ delayed
  let candidates := if phaseState.hasArsenalSpace tp then
      (phaseState.zone (.player tp .hand)).filter (fun id => (heaveCost? phaseState id).isSome)
    else []
  let heaves : List Frame := if candidates.isEmpty then [] else
    let choice : DeckSearchChoice :=
      { destination := .player tp .arsenal, reveal := false, mayFail := true, shuffleAfter := false
        searchesDeck := false, declareHeave := true }
    [.chooseShuffleCards tp candidates.length candidates [] false (some choice)]
  let triggerFrames := if pendingTriggers.isEmpty && heaves.isEmpty then [] else [.flushTriggers, .resolveStack]
  { phaseState with
    nextTimestamp := queued.nextTimestamp
    triggeredThisTurn := queued.triggeredThisTurn
    delayedTriggers := selected.2
    pendingTriggers := pendingTriggers
    pending := heaves ++ triggerFrames ++ [.endPhaseArsenal tp] ++
      s.turnOrder.map Frame.returnPitch ++ [.endTurnCleanup tp] ++ rest }

/-- Validate the reserved counter quantities and settle the alternative as part of the play. -/
def paySelectedPlayCounters (s : GameState) (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
    (modeIdx : Option Nat) (selected : List ObjId) (rest : List Frame)
    (filter : CardFilter) (kind : CounterKind) (count : Nat) : Option (GameState × List Event) :=
  let limits := counterGatherChoices s p layerId kind filter
  let removals := selected.eraseDups.map fun donor => (donor, kind, selected.count donor)
  if selected.length != count || !removals.all (fun (donor, _, spent) => spent ≤ (limits.lookup donor).getD 0)
  then none
  else
    let (paid, events) := removeCountersFromObjects s removals
    let queued := queueRuleEventTriggers paid events (before := some s)
    some (finishPaidPlay queued p layerId fromArsenal modeIdx rest, events)

/-- Check an optional set of permanents selected before paying for this play. -/
def declaredPermanentPlayCost? (s : GameState) (p : PlayerId) (card : CardDef) (layer : ObjId)
    (selected : List ObjId) : Option (CardFilter × Nat) :=
  match anyPermanentPlayCost? card with
  | none => (singlePermanentPlayCost? card (s.declaredCardX layer)).or (optionalPermanentPlayCost? card)
  | some filters =>
    if selected.all (optionalPermanentCostChoices s p filters).contains then some (.any, selected.length)
    else none

/-- Keep the relevant live card properties of the permanents destroyed by one play payment. -/
def destroyedPlayCostFaces (s : GameState) (selected : List ObjId) (events : List Event) : List CardFace :=
  selected.filterMap fun id => do
    if !events.contains (.destroyed id) then none else
    let face ← s.objectFace? id
    let live ← s.characteristics id
    return { face with
      name := live.name, splitNames := live.names, types := live.types, subtypes := live.subtypes,
      supertypes := live.supertypes, color := live.color, extraColors := live.extraColors, keywords := live.keywords,
      cost := live.cost, power := live.power, defense := live.defense,
      abilities := if live.abilitiesLost then [] else face.abilities }

/-- Pay mixed materials in the order the player selected them (CR 1.14.4a). -/
def spendMixedPlayMaterials (s : GameState) (p : PlayerId) (hand : List ObjId) :
    List ObjId → GameState × List Event
  | [] => (s, [])
  | id :: remaining =>
    let (paid, events) := if hand.contains id then discardManyObjs s p [id] else destroyObject s id
    let (finished, later) := spendMixedPlayMaterials paid p hand remaining
    (finished, events ++ later)

/-- Pay the reserved mixed cost as one declaration, then enqueue its destruction and discard observers. -/
def payMixedPlayCost (s : GameState) (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool)
    (modeIdx : Option Nat) (selected : List ObjId) (rest : List Frame)
    (filter : CardFilter) (limit modeCap : Nat) (optional : Bool) : Option (GameState × List Event) := do
  let materials := selected.partition ((s.zone (.player p .hand)).contains)
  let discarded := materials.1
  let permanents := materials.2
  let validHand := discarded.all fun id => (s.objectFace? id).any (cardFaceMatches filter)
  let validPermanents := permanents.all (permanentDestructionChoices s p filter).contains
  if selected.eraseDups.length != selected.length || !validHand || !validPermanents ||
      discarded.length > limit || permanents.length > limit ||
      (!optional && selected.length != 1) ||
      (modeCap > 0 && !selected.isEmpty && !modeIdx.any (canPickCardMode s p layerId)) then none
  else
    let (paid, events) := spendMixedPlayMaterials s p discarded selected
    let prior := paid.layerMeta.getD layerId.n { controller := p }
    let paidInfo := { prior with
      additionalCostPaid := !selected.isEmpty
      permanentsDestroyedForPlay := destroyedPlayCostFaces s permanents events }
    let paid := { paid with layerMeta := paid.layerMeta.insert layerId.n paidInfo }
    let queued := queueRuleEventTriggers paid events (before := some s)
    some (finishPaidPlay queued p layerId fromArsenal modeIdx rest (discardEvents := events), events)

/-- Settle a declared play-cost selection, preserving the distinction between additional and alternative costs. -/
def paySelectedPlayPermanents (s : GameState) (p : PlayerId) (layerId : ObjId)
    (fromArsenal : Bool) (modeIdx : Option Nat) (selected : List ObjId) (rest : List Frame) :
    Option (GameState × List Event) := do
  let counted := ((s.cardDefOf? layerId).bind (·.front.playEffect)).bind (·.countedModes)
  if let some spec := counted then
    let info := s.layerMeta.getD layerId.n { controller := p }
    let count := info.countedModeCount.getD 0
    if selected.length != count || !(decide selected.Nodup) ||
        !selected.all (countedModePaymentChoices s p spec.payment).contains then none else
    let (paid, events) ← match spec.payment with
      | .destroyPermanents filter => destroySelectedCostPermanents s p filter count selected
      | .banishSoul =>
        let moved := banishManyObjs s p false selected
        let complete := moved.2.countP (fun event => match event with
          | .banished _ _ false (some player) => player == p
          | _ => false)
        if complete == count then some moved else none
    let queued := queueRuleEventTriggers paid events (before := some s)
    some (finishPaidPlay queued p layerId fromArsenal modeIdx rest, events)
  else if let some (filter, kind, count) := (s.layerMeta.get? layerId.n).bind (·.counterResourceAlternative) then
    paySelectedPlayCounters s p layerId fromArsenal modeIdx selected rest filter kind count
  else if let some filter := (s.cardDefOf? layerId).bind variablePermanentTapCost? then
    let info := s.layerMeta.getD layerId.n { controller := p }
    let count := info.variableResources.getD 0
    if selected.length != count || selected.eraseDups.length != count ||
        !selected.all (permanentTapCostChoices s p filter).contains then none
    else
      let tapped := changeTapStates s selected true
      let paid := { tapped.1 with
        layerMeta := tapped.1.layerMeta.insert layerId.n { info with additionalCostPaid := true } }
      let queued := queueRuleEventTriggers paid tapped.2 (before := some s)
      some (finishPaidPlay queued p layerId fromArsenal modeIdx rest, tapped.2)
  else if let some (filter, limit, modeCap, optional) := (s.cardDefOf? layerId).bind mixedPlayCost? then
    payMixedPlayCost s p layerId fromArsenal modeIdx selected rest filter limit modeCap optional
  else
  let alternative := (s.layerMeta.get? layerId.n).bind (·.permanentResourceAlternative)
  let (filter, count) ← alternative.orElse fun _ =>
    (s.cardDefOf? layerId).bind fun card => declaredPermanentPlayCost? s p card layerId selected
  let (destroyed, events) ← destroySelectedCostPermanents s p filter count selected
    (allowReplaced := alternative.isSome)
  let prior := destroyed.layerMeta.getD layerId.n { controller := p }
  let paidInfo := {
    prior with
    additionalCostPaid := prior.additionalCostPaid || alternative.isNone
    permanentsDestroyedForPlay := destroyedPlayCostFaces s selected events }
  let paid := { destroyed with layerMeta := destroyed.layerMeta.insert layerId.n paidInfo }
  let queued := queueRuleEventTriggers paid events (before := some s) (destroyer := some p)
  some (finishPaidPlay queued p layerId fromArsenal modeIdx rest, events)

/-- Collect triggers while the sources are still in their pre-close locations (CR 7.7.3). -/
def combatCloseTriggers (s : GameState) (chain : CombatChain) : List (PendingTrigger × Bool) :=
  let closedCards := chain.links.reverse.flatMap fun link =>
    ((link.attackSource.or link.attack).toList ++ link.defending).map (·, link)
  let onChain := (closedCards.eraseDupsBy (fun first second => first.1 == second.1)).flatMap fun (id, link) =>
    if !(s.zone .combatChain).contains id then [] else
      match s.characteristics id, s.objectFace? id with
      | some chars, some face =>
        if chars.abilitiesLost || !(s.obj? id).any (fun obj => !obj.faceDown) then [] else
          let fromArsenal := link.attack == some id && link.playedFromArsenal
          let abilities := face.abilities ++ grantedAttackAbilities s id
          let triggers := matchingCardTriggers s id chars.controller fromArsenal abilities fun kind cond =>
            let qualifies := match kind with
              | .onChainClose => true
              | .onChainCloseDefendingPowerAtMost maximum =>
                link.defending.contains id && linkAttackExists s link && decide (linkAttackPower s link ≤ maximum)
              | _ => false
            qualifies && cond.all (evalCondition s chars.controller id fromArsenal)
          triggers.map fun (trigger, once) =>
            (trigger.bindDefendingHero link.defender, once)
      | _, _ => []
  let installed := (allPlayers s.playerCount).flatMap fun player =>
    (installedCardTriggers s player (· == .onChainClose)).filter (fun (trig, _) =>
      !(s.zone .combatChain).contains trig.source)
  let delayed := s.delayedTriggers.filterMap fun trigger =>
    if trigger.watch != .combatClose then none else
      some ({ id := trigger.id, source := trigger.source, controller := trigger.controller
              sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
              effect := trigger.effect }, false)
  onChain ++ installed ++ delayed

/-- Attacks and reactions waiting on the stack are cleared before close-time layers (CR 7.7.3). -/
def isCombatLayerToClear (s : GameState) (id : ObjId) : Bool :=
  match (s.obj? id).map Object.kind with
  | some (.layer _ _ _ _) =>
    (s.layerMeta.get? id.n).any fun info =>
      info.isAttackReactionActivation || info.isDefenseReactionActivation || info.triggerEffect.any searchesDeckForAttack ||
        (match info.triggerEffect with | some (.prim (.phantasmOperation (.resolve _ _))) => true | _ => false)
  | _ => isAttackLayer s id || ((s.cardDefOf? id).bind cardWeaponAttackSubtype?).isSome ||
      (s.objectFace? id).any fun face =>
        face.hasType .attackReaction || face.hasType .defenseReaction

/-- Clear a pending combat layer and record the actual destination of any physical card. -/
def clearCombatStackLayer (s : GameState) (id : ObjId) : GameState × List Event :=
  let emptied := { s with layerMeta := s.layerMeta.erase id.n }
  match s.obj? id with
  | none => (emptied, [])
  | some obj =>
    if obj.kind.isCard then
      if isPalaceAttackEvent s id then
        match moveObj emptied id .eventDeck .bottom true with
        | some (moved, current) => (moved, [.moved id current .stack .eventDeck])
        | none => (emptied, [])
      else
      let dst := Zone.player obj.owner .graveyard
      match moveRuleObj emptied id dst .top false with
      | some (moved, nextId) => (moved, ruleMoveEvents s id nextId .stack dst)
      | none => (emptied, [])
    else (removeNonPhysObj emptied id, [])

/-- Clear all declared combat layers without disturbing unrelated layers (CR 7.7.3). -/
def clearCombatStack (layers : List ObjId) (s : GameState) : GameState × List Event :=
  match layers with
  | [] => (s, [])
  | id :: rest =>
    let cleared := clearCombatStackLayer s id
    let others := clearCombatStack rest cleared.1
    (others.1, cleared.2 ++ others.2)

/-- Enter Close Step and resolve outstanding layers before returning combat-chain objects. -/
def beginCombatClose (s : GameState) (chain : CombatChain)
    (triggers : List (PendingTrigger × Bool)) (rest : List Frame) : GameState × List Event :=
  let started := { s with
    combat := some { chain with step := .close }
    delayedTriggers := s.delayedTriggers.filter (fun trigger => trigger.watch != .combatClose) }
  let (cleared, events) := clearCombatStack ((s.zone .stack).filter (isCombatLayerToClear s)) started
  let queued := queueArenaDepartures s (queueCardTriggers cleared triggers) events
  let flush := if queued.pendingTriggers.isEmpty then [] else [.flushTriggers]
  ({ queued with pending := flush ++ (.resolveStack :: .finishCombatClose :: rest) }, events)

/-- Return objects after close-time layers and state actions have completed (CR 7.7.5). -/
def finishCombatClose (s : GameState) (rest : List Frame) : GameState × List Event :=
  let (closed, events) := closeCombatChainStep s
  let settled := processGameStateWithDeaths (queueArenaDepartures s closed events)
  let player := settled.active.getD ⟨0⟩
  let flush := if settled.pendingTriggers.isEmpty then [] else [.flushTriggers]
  let next := if palaceCombatTurnPlayerDefeated s then rest else .priority player 0 :: rest
  ({ settled with pending := flush ++ next }, events)

/-- Collect printed and granted abilities of the live cards on the resolving link (CR 7.6.2). -/
def combatLinkResolutionTriggers (s : GameState) (link : ChainLink) : List (PendingTrigger × Bool) :=
  let participants := (link.attack.toList ++ link.attackSource.toList ++ link.defending).eraseDups
  participants.flatMap fun id =>
    let liveWeapon := link.attackSource == some id && (s.locate id).any Zone.isArena
    if !(s.zone .combatChain).contains id && !liveWeapon then [] else
    match s.characteristics id, s.objectFace? id with
    | some chars, some face =>
      if chars.abilitiesLost || !(s.obj? id).any (fun obj => !obj.faceDown) then [] else
        let fromArsenal := link.attack == some id && link.playedFromArsenal
        let attackAbilities := if link.attack == some id then
          linkActiveGrantedAbilities s link ++ installedAttackTriggerGrants s id link.attacker else []
        let abilities := face.abilities ++ grantedAttackAbilities s id ++ attackAbilities
        let abilities := matchingCardTriggers s id chars.controller fromArsenal abilities fun trigger condition =>
          trigger == .onChainLinkResolves &&
            condition.all (evalCondition s chars.controller id fromArsenal)
        let abilities := abilities.filter fun (trigger, _) =>
          face.abilities.length ≤ trigger.abilityIdx || !s.activeEffects.any fun effect =>
            effect.target == .playTrackedCard id && effect.op == .suppressPrintedResolutionTrigger trigger.abilityIdx
        abilities.map fun (trigger, once) =>
          let bound := trigger.bindDefendingHero link.defender
          let bound := match bound.effect with
            | .prim (.banishAllDefendingCards filter none playWithoutResources) =>
              { bound with effect := .prim (.banishAllDefendingCards filter (some link.linkId) playWithoutResources) }
            | _ => bound
          (bound, once)
    | _, _ => []

/-- Clear the invalid stack layer, then enter the normal Close Step (CR 7.7.2b). -/
def closeWithInvalidAttack (s : GameState) (layer : ObjId) (rest : List Frame) : GameState × List Event :=
  let cleared := if s.locate layer == some .stack then clearCombatStackLayer s layer else (s, [])
  let queued := queueRuleEventTriggers cleared.1 cleared.2 (before := some s)
  let chain := queued.combat.getD { step := .attack, links := [] }
  ({ queued with combat := some chain, pending := .combatStep .close layer :: rest }, cleared.2)

/-- Evaluate conditions that depend on the active link's computed attack or defense. -/
def resolveCombatEffectConditions (s : GameState) (controller : PlayerId) (source : ObjId) : List Effect → List Effect
  | .ifThen (.targetAttackHasKeyword attack keyword) yes no :: more =>
    let hasKeyword := (evalObjRef source attack).any fun id =>
      let link := s.combat.bind fun chain => chain.links.find? (·.attack == some id)
      (link.map (fun current => linkHasKeyword s current keyword)).getD
        ((s.characteristics id).any (·.keywords.contains keyword))
    .ifThen (if hasKeyword then .always else .not_ .always) yes no :: more
  | .ifThen (.targetAttackHasGoAgain attack) yes no :: more =>
    let link := (evalObjRef source attack).bind fun id =>
      (s.combat.bind fun chain => chain.links.find? (·.attack == some id))
    let hasGoAgain := link.any fun current => linkHasKeyword s current .goAgain
    .ifThen (if hasGoAgain then .always else .not_ .always) yes no :: more
  | .ifThen (.controlsAttackAtPower minimum) yes no :: more =>
    let qualifies := s.combat.any fun chain => chain.links.any fun link =>
      link.attack.any (s.zone .combatChain).contains && liveAttackController s link == controller &&
        decide (minimum ≤ linkAttackPower s link)
    .ifThen (if qualifies then .always else .not_ .always) yes no :: more
  | .ifThen .sourceAttackAboveDoubleBase yes no :: more =>
    let qualifies := (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.attack.any (s.zone .combatChain).contains &&
        (link.attack == some source || link.attackSource == some source) &&
        ((link.attackSource.or link.attack).bind s.characteristics).any fun chars =>
          chars.basePower.any fun base => Int.ofNat (linkAttackPower s link) > 2 * base
    .ifThen (if qualifies then .always else .not_ .always) yes no :: more
  | .ifThen (.defendedByDefenseAtLeast filter minimum) yes no :: more =>
    let qualifies := (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.defending.any fun id => matchesPublicCombatCard s filter id (includeTokens := true) &&
        decide (Int.ofNat minimum ≤ cardDefenseOnLink s link id)
    .ifThen (if qualifies then .always else .not_ .always) yes no :: more
  | .ifThen (.sourceDefenseAtLeast minimum) yes no :: more =>
    let defending := s.combat.bind fun chain => chain.links.find? (·.defending.contains source)
    let defense := if (s.zone .combatChain).contains source then
        (defending.map fun link => cardDefenseOnLink s link source).orElse
          (fun _ => (s.characteristics source).bind (·.defense))
      else (s.characteristics source).bind (·.defense)
    let qualifies := defense.any (fun value => decide (Int.ofNat minimum ≤ value))
    .ifThen (if qualifies then .always else .not_ .always) yes no :: more
  | .prim (.chooseDefendingCardMove (.banishBelowChainLinks tag none) filter) :: more =>
    let limit := Int.ofNat (s.controlledChainLinkCount controller tag)
    let links := (s.combat.map (·.links)).getD []
    let candidates := (links.flatMap fun link =>
      link.defending.filter fun id =>
        s.locate id == some .combatChain && matchesPublicCombatCard s filter id (includeTokens := true) &&
          (s.characteristics id).any (·.defense.isSome) && cardDefenseOnLink s link id < limit).eraseDups
    .prim (.chooseDefendingCardMove (.banishBelowChainLinks tag (some candidates)) filter) :: more
  | .prim (.revealDeckTop (.compareAttackPower player bonus none)) :: more =>
    let link := (s.combat.bind CombatChain.activeLink?).filter fun link =>
      link.attack == some source && (s.zone .combatChain).contains source
    .prim (.revealDeckTop (.compareAttackPower player bonus (link.map (linkAttackPower s)))) :: more
  | todo => todo

/-- Resolve effects that need the combat rules, falling back to the ordinary IR interpreter. -/
def runResolvedEffectStep (s : GameState) (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool)
    (env : List (VarId × Int)) (todo : List Effect) (rest : List Frame) : GameState × List Event :=
  match todo with
  | .defendWithSourceEquipment choice :: more =>
    let next := .run ctrl src fromArsenal env more :: rest
    let recipients := (s.combat.bind CombatChain.activeLink?).toList.flatMap fun link =>
      if link.additionalAttackRecipients.isEmpty then [] else
      (defendingRecipientCandidates s link).filter fun target => (equipmentDefensePlan? s src (some target)).isSome
    if choice == .optional then
      if recipients.isEmpty && (equipmentDefensePlan? s src).isNone then ({ s with pending := next }, [])
      else ({ s with pending := .chooseMay ctrl src fromArsenal env (.defendWithSourceEquipment .accepted) .nop :: next }, [])
    else match recipients with
      | [] => placeSourceEquipmentDefense s ctrl src none next
      | [target] => placeSourceEquipmentDefense s ctrl src (some target) next
      | _ =>
        let choice := DefendingRecipientChoice.equipment src fromArsenal env more
        ({ s with pending := .chooseDefendingRecipient ctrl recipients choice :: rest }, [])
  | .prim (.revealDeckTop (.defendMatchingAndDiscard filter requested)) :: more =>
    let next := .run ctrl src fromArsenal env more :: rest
    match revealedDeckTop s ctrl with
    | none => ({ s with pending := next }, [])
    | some (top, card) =>
      let reveal := Event.revealed ctrl top card.id
      if !(s.revealedObjectFace? top).any (cardFaceMatches filter) then
        ({ s with pending := next }, [reveal])
      else
        let discard := Effect.prim (.discardChoice .controller .any (.const 1))
        let after := Frame.run ctrl src fromArsenal env (discard :: more) :: rest
        let origin := Zone.player ctrl .deck
        let plan : Option (CombatChain × ChainLink) := do
          let chain ← s.combat
          let link ← chain.activeLink?
          let choice : DeckSearchChoice := {
            destination := .combatChain, defendingSource := some .deck,
            reveal := false, mayFail := false, searchesDeck := false, shuffleAfter := false }
          if requested != some link.linkId || !(allowedShuffleMovers s ctrl (some choice) [top]).contains top then none
          else some (chain, link)
        match plan with
        | none => ({ s with pending := after }, [reveal])
        | some (chain, link) =>
          match placeEquipmentDefender s top origin with
          | none => ({ s with pending := after }, [reveal])
          | some (moved, defender, events) =>
            let defended := recordEquipmentDefense moved top defender chain link origin ctrl
            ({ defended with pending := after }, reveal :: events)
  | .prim (.chooseDefendingCardMove (.joinBanishedCards cards) _) :: more =>
    let choice : DeckSearchChoice := {
      destination := .combatChain, defendingSource := some .banished, defendingPlayer := some ctrl
      reveal := false, mayFail := true, shuffleAfter := false, searchesDeck := false }
    let next := Frame.run ctrl src fromArsenal env more :: rest
    finishOrChooseDefendingRecipients s ctrl cards.reverse false (some choice) next
  | _ => interpRunStep s ctrl src fromArsenal env todo rest

/-- Setting aside a starting graveyard card is part of setup, before game triggers can fire. -/
def ruleTriggerEventsForEffect (phase : Phase) (events : List Event) : List Event :=
  events.filter fun
    | .moved _ _ (.player _ .inventory) (.player _ .graveyard) => phase != .setup
    | _ => true

/-- Identify who performs a destruction instruction rather than who controls its recipient. -/
def effectDestroyer (controller : PlayerId) : Effect → Option PlayerId
  | .finishDestroyPermanentChoice _ _ _ _ _ player | .payDestroyedPermanents player .. => some player
  | .destroyThen .. | .destroyDeckTop ..
  | .prim (.destroy _) | .prim (.destroyCards ..) | .prim (.destroyItemsForDamage ..)
  | .prim (.arcaneDamageToMany .afterDestroyingDeclaredAuras) | .prim (.destroyHitLinkDefenders _)
  | .prim (.destroyControlledRunechants _) | .prim (.destroyFrozenAlly _) | .prim (.finishGalvanize ..)
  | .prim (.payUsurp _) | .prim .destroyAllArsenals | .prim (.finishCure ..)
  | .prim (.payCounterMaintenance (.destroyControlled ..)) => some controller
  | _ => none

/-- Preserve the controller of an instruction that makes another player create a token. -/
def effectSourceController (performer : PlayerId) : Effect → PlayerId
  | .prim (.equipmentOperation (.createTokenFromEffect controller _ _))
  | .prim (.equipmentOperation (.resumeTokenEntry _ _ _ _ _ _ _ _ _ (some controller))) => controller
  | _ => performer

/-- Run one effect step and record the rule events produced by that step. -/
def runEffectWithTriggers (s : GameState) (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool)
    (env : List (VarId × Int)) (todo : List Effect) (rest : List Frame) : GameState × List Event :=
  let resolved := resolveCombatEffectConditions s ctrl src todo
  let ran := runResolvedEffectStep s ctrl src fromArsenal env resolved rest
  let destroyer := resolved.head?.bind (effectDestroyer ctrl)
  let effectController := (resolved.head?.map (effectSourceController ctrl)).getD ctrl
  let cleared := clearOrphanedSubcards ran.1
  let events := if cleared.2.isEmpty then ran.2 else ran.2 ++ cleared.2
  let actionDraw := (ran.2.any fun | .drawn _ _ => true | _ => false) && effectFromActionCard s src rest
  let triggerEvents := ruleTriggerEventsForEffect s.phase events
  (queueRuleEventTriggers cleared.1 triggerEvents (resolvingActionOrActivation s rest)
    (before := some s) (source := some (effectController, src))
    (drawFromActionCard := actionDraw) (destroyer := destroyer), events)

/-- Before shuffling, privately set aside a card from the presented deck (CR 4.1.6b). -/
def startingGraveyardFrames (s : GameState) : List Frame :=
  s.turnOrder.filterMap fun p => do
    let hero ← (s.zone (.player p .hero)).head?
    let filter ← (s.cardDefOf? hero).bind (·.startingGraveyardCard)
    let eligible := (s.zone (.player p .deck)).filter fun id =>
      (s.cardDefOf? id).any (fun card => cardFaceMatches filter card.front)
    let selection : DeckSearchChoice := {
      destination := .player p .inventory, stageStartingGraveyard := true
      reveal := false, mayFail := true, shuffleAfter := false, searchesDeck := false
      moveFaceDown := true, viewedCards := some eligible }
    some (.chooseShuffleCards p 1 eligible [] false (some selection))

/-- Collect only the active attack's triggers as its Reaction Step begins. -/
def startOfOwnReactionStepTriggers (s : GameState) (attack : ObjId) : List (PendingTrigger × Bool) :=
  let triggers : Option (List (PendingTrigger × Bool)) := do
    let link ← s.combat.bind CombatChain.activeLink?
    if link.attack != some attack then none else
    let chars ← s.characteristics attack
    if chars.abilitiesLost then none else
    let printed : List Ability := ((s.objectFace? attack).map fun face => face.abilities).getD []
    let abilities := printed ++ grantedAttackAbilities s attack
    some (matchingCardTriggers s attack chars.controller link.playedFromArsenal abilities fun trigger cond =>
      trigger == .onStartOfOwnReactionStep && cond.all (evalCondition s chars.controller attack link.playedFromArsenal))
  triggers.getD []

/-- Advance the turn schedule while leaving the ordinary clockwise successor in place for extra turns. -/
def selectNextTurn (s : GameState) : PlayerId × List ContinuousEffect :=
  if !s.config.smashPalace || s.turn == 0 then (turnPlayerAt s.turnOrder s.turn, s.activeEffects)
  else
    let bonuses := s.activeEffects.filter (·.op == .scheduledExtraTurn)
    let ordinary := s.active.bind fun active =>
      ((clockwiseFrom s.playerCount active).drop 1).find? (fun player =>
        s.turnOrder.contains player && playerStillAlive s player)
    let next := ordinary.orElse (fun _ => s.turnOrder.find? (fun player => s.lifeOf player > 0))
    match bonuses.find? (fun bonus => s.turnOrder.contains bonus.controller && s.lifeOf bonus.controller > 0) with
    | none => (next.getD ⟨0⟩, s.activeEffects)
    | some bonus => (bonus.controller, s.activeEffects.eraseP (·.id == bonus.id))

/-- Event layers return face down to the bottom of their deck when their effects resolve. -/
def resolvedPhysicalLayerDestination (s : GameState) (layer : ObjId) (owner : PlayerId)
    (receiver : Option PlayerId) : Zone × Pos × Bool :=
  if isPalaceEvent s layer then
    (.eventDeck, .bottom, true)
  else ((receiver.map (fun player => Zone.player player .permanent)).getD (.player owner .graveyard),
    .top, false)

/-- Advance a single automatic work frame on top of `s.pending` (non-recursive: design.md §6.1). -/
def microStep (s : GameState) : Option (GameState × List Event) :=
  match s.pending with
  | .payEffectResources payment :: rest =>
    some (payEffectResources s payment rest, [])
  | .revealLoadouts :: rest =>
    let s1 := revealAllLoadouts s
    some ({ s1 with pending := startingGraveyardFrames s1 ++ rest }, [])
  | .openingDraws :: rest =>
    let placements := s.startingGraveyardCards.map fun (player, card) =>
      Frame.run player card false [] [.prim (.moveCard (.declared card) .graveyard .top false)]
    let equipped := s.turnOrder.flatMap fun p => (s.equippedCardIds p).flatMap fun id =>
      (equippedObjectTriggers s p id).map fun (trigger, _) => Frame.run p id false [] [trigger.effect]
    let draws := s.turnOrder.map fun p => Frame.draw p (s.intellectOf p)
    let omens := if s.config.usesOmensOfArcana then s.turnOrder.filterMap fun player =>
      (s.heroTargetObject? player).map fun hero =>
        Frame.run player hero false [] [.prim (.createToken .controller ⟨"OMN_203"⟩ 1)]
      else []
    some ({ s with pending := placements ++ equipped ++ draws ++ omens ++ rest, startingGraveyardCards := [] }, [])
  | .draw _ 0 :: rest =>
    some ({ s with pending := rest }, [])
  | .draw p (n + 1) :: rest =>
    let (s1, es) := drawOne s p
    some ({ s1 with pending := .draw p n :: rest }, es)
  | .beginTurn :: rest =>
    match s.tournament.tickAtTurnStart with
    | none =>
      if s.result.isNone then
        some ({ s with
                  result := some (.draw .timeLimit)
                  pending := []
                  playRollback := none }, [])
      else
        some ({ s with pending := [] }, [])
    | some ts' =>
      let next := selectNextTurn s
      let tp := next.1
      let starting := { s with
        turn := s.turn + 1
        active := some tp
        phase := .startPhase
        tournament := ts'
        activeEffects := next.2 }
      let opening := if s.turn == 0 then
          s.turnOrder.flatMap fun player => (s.zone (.player player .permanent)).flatMap
            (controlledPermanentEntryTriggers starting)
        else []
      let queued := queueCardTriggers starting opening
      let entryFrames := if opening.isEmpty then [] else [Frame.flushTriggers, .resolveStack]
      some ({ queued with pending := entryFrames ++ turnFrames tp ++ [.beginTurn] ++ rest }, [])
  | .startPhaseWork tp :: rest =>
    let (selected, waiting) := s.delayedTriggers.partition fun trigger =>
      match trigger.watch with
      | .nextPlayerStartPhase player afterTurn => player == tp && afterTurn < s.turn
      | _ => false
    let starting := { s.startTurnEffects with phase := .startPhase, delayedTriggers := waiting }
    let delayed := selected.map fun trigger =>
      ({
        id := trigger.id, source := trigger.source, controller := trigger.controller
        sourceLki := trigger.sourceLki.getD (captureLki starting trigger.source trigger.controller)
        effect := trigger.effect : PendingTrigger
      }, false)
    let opponents := (allPlayers starting.playerCount).filter (· != tp)
    let others := opponents.flatMap fun player =>
      installedCardTriggers starting player (· == .onOpponentStartOfTurn)
    let initialCounters := if starting.turn == 1 then
        ((installedArenaZones starting).flatMap starting.zone).flatMap (fun id => initialEmptyCounterTriggers starting id)
      else []
    let queued := queueCardTriggers starting
      (initialCounters ++ installedCardTriggers starting tp (· == .onStartOfTurn) ++
        graveyardStartOfTurnTriggers starting tp ++ others ++
        mentorArsenalTriggers starting tp true (· == .onStartOfTurnFaceDownInArsenal) ++ delayed)
    let offered := cloakedStartOffers starting tp
    let triggers := if queued.pendingTriggers.isEmpty && offered.isEmpty then [] else [.flushTriggers, .resolveStack]
    let defeat := if s.lifeOf tp > 0 && starting.lifeOf tp == 0 then [.gameStateProcess] else []
    some ({ queued with pending := defeat ++ offered ++ triggers ++ rest }, [])
  | .actionPhaseStart tp :: rest =>
    let s1 := { s.startActionPhaseEffects tp with phase := .actionPhase }
    let every := s1.turnOrder.flatMap fun controller =>
      (installedCardTriggers s1 controller (· == .onEachActionPhase)).map fun (trigger, once) =>
        ({ trigger with effect := (trigger.effect.bindHeroTarget tp).getD trigger.effect }, once)
    let queued := queueCardTriggers s1 (installedCardTriggers s1 tp (· == .onStartOfActionPhase) ++ every)
    let flush := if queued.pendingTriggers.isEmpty then [] else [.flushTriggers]
    let ready := queued.setPool tp ((s.poolOf tp).addActionPoints 1)
    let flipped := revealPalaceEvent ready tp
    some ({ flipped.1 with pending := flush ++ (.priority tp 0 :: rest) }, flipped.2)
  | .playPayCost p layerId fromArsenal modeIdx cost :: rest =>
    let payable := attackRecipientPaymentCost s p layerId cost
    match spendAssetCost s p payable with
    | some s1 =>
      if (s.layerMeta.get? layerId.n).any (fun info => decide (0 < info.boostsChosen)) then
        some (finishBoostedPlay s1 p layerId fromArsenal modeIdx rest)
      else if let some payment := (s.layerMeta.get? layerId.n).bind (·.activationPayment) then
        match finishPaidActivation s1 p layerId payment rest with
        | some finished => some finished
        | none => some (rollbackPlay s rest, [])
      else if let some choose := usurpPaymentFrame? s1 p layerId then
        some ({ s1 with pending := choose :: .playPayCost p layerId fromArsenal modeIdx {} :: rest }, [])
      else if let some selected := (s.layerMeta.get? layerId.n).bind (·.permanentCost) then
        match paySelectedPlayPermanents s1 p layerId fromArsenal modeIdx selected rest with
        | some outcome => some outcome
        | none => some (rollbackPlay s rest, [])
      else if let some selected := (s.layerMeta.get? layerId.n).bind (·.graveyardCost) then
        let graveyard := Zone.player p .graveyard
        let banished := Zone.player p .banished
        if s1.locate selected == some graveyard then
          match moveObj s1 selected banished .top false with
          | some (moved, id) =>
            let info := moved.layerMeta.getD layerId.n { controller := p }
            let layerMeta := moved.layerMeta.insert layerId.n { info with additionalCostPaid := true }
            let paid := { moved with layerMeta := layerMeta }
            some (finishPaidPlay paid p layerId fromArsenal modeIdx rest,
              [.moved selected id graveyard banished, .banished p id false])
          | none => some (rollbackPlay s rest, [])
        else some (rollbackPlay s rest, [])
      else if let some selection := cardSelectionPayment? s1 p layerId fromArsenal modeIdx then
        match selection with
        | some frame => some ({ s1 with pending := frame :: rest }, [])
        | none => some (rollbackPlay s rest, [])
      else
      match cardPlayHandCost? s layerId with
      | some handCost =>
        if (s1.zone (.player p handCost.zoneKind)).any (canPickHandCostCard s1 p handCost) then
          some ({ s1 with pending := .chooseHandCardCost p layerId fromArsenal modeIdx handCost :: rest }, [])
        else
          some (rollbackPlay s rest, [])
      | none =>
        if let some (count, fromHand) := (s.cardDefOf? layerId).bind randomBanishPlayCost? then
          let source := randomBanishCostZone p fromHand
          let available := (randomBanishCostCards s1 p fromHand).length
          if count ≤ available then
            let pay := Frame.payRandomBanish p layerId fromArsenal modeIdx count fromHand :: rest
            let next := if 0 < count && count < available then .chanceShuffle source :: pay else pay
            some ({ s1 with pending := next }, [])
          else some (rollbackPlay s rest, [])
        else
          let count := cardPlayRandomDiscardCost s layerId
          if count = 0 then
            some (finishPaidPlayWithLife s s1 p layerId fromArsenal modeIdx payable.life rest)
          else if count ≤ (s1.zone (.player p .hand)).length then
            let hand := Zone.player p .hand
            let pay := Frame.payRandomDiscard p layerId fromArsenal modeIdx count :: rest
            let next := if count < (s1.zone hand).length then .chanceShuffle hand :: pay else pay
            some ({ s1 with pending := next }, [])
          else
            some (rollbackPlay s rest, [])
    | none =>
      if canPitchForCost s p payable (paymentSource? s p layerId) then
        some ({ s with pending := .choosePitch p layerId fromArsenal modeIdx cost :: rest }, [])
      else
        some (rollbackPlay s rest, [])
  | .arcaneDamage p effects proposed stage attack :: rest =>
    some (advanceArcaneDamage s p effects proposed stage rest attack)
  | .payRandomDiscard p layerId fromArsenal modeIdx count :: rest =>
    let (paid, discardedEvents) := discardManyObjs s p ((s.zone (.player p .hand)).take count)
    let events := markRandomDiscards discardedEvents
    let discarded := events.reverse.findSome? fun
      | .discarded _ id => paid.objectFaceWithLivePower? id
      | _ => none
    some (finishPaidPlay (queueRuleEventTriggers paid events) p layerId fromArsenal modeIdx rest discarded
      (discardEvents := events), events)
  | .payRandomBanish p layerId fromArsenal modeIdx count fromHand :: rest =>
    let candidates := (randomBanishCostCards s p fromHand).take count
    let chooseOrder := (s.cardDefOf? layerId).any (fun card => card.front.playEffect.any (·.orderRandomBanishCost))
    if chooseOrder && 1 < count then
      let source := if fromHand then ZoneKind.hand else .graveyard
      let payment : BanishPlaySelection := ⟨layerId, fromArsenal, modeIdx, count, count, source, false⟩
      let selection : DeckSearchChoice := {
        destination := .player p .banished
        reveal := false
        mayFail := false
        shuffleAfter := false
        searchesDeck := false
        banishPayment := some payment }
      some ({ s with pending := .chooseShuffleCards p count candidates [] false (some selection) :: rest }, [])
    else
      let (paid, events) := banishManyObjs s p false candidates
      let recorded := recordBanishPayment paid p layerId events
      let queued := queueRuleEventTriggers recorded events (before := some s)
      some (finishPaidPlay queued p layerId fromArsenal modeIdx rest, events)
  | .resolveStack :: rest =>
    match resolvableStack s with
    | topId :: _ =>
      if isAttackLayer s topId then
        let next := if (s.layerMeta.get? topId.n).any (·.generatedAttack) then dropPendingClose rest else rest
        some ({ s with pending := .combatStep .attack topId :: next }, [])
      else
        let info := s.layerMeta.getD topId.n
          { controller := s.active.getD ⟨0⟩ }
        let invalidMeld := meldedTargetsInvalid s topId info
        let eff := nonAttackLayerEffect s topId info invalidMeld
        let (controller, source) := layerEffectOrigin s topId info
        let crank := if (s.cardDefOf? topId).any (·.front.hasSubtype .item) &&
            physicalCardCanCrank s topId controller then
          [Effect.may (.prim (.declareCardCrank topId)) .nop] else []
        let beforeResolution := s.turnOrder.filterMap fun player =>
          ((s.zone (.player player .deck)).head?).map (player, ·)
        let updated := { info with
          meldRightResolved := info.meldRightResolved || invalidMeld
          deckTopsAtResolution := beforeResolution }
        let layers := s.layerMeta.insert topId.n updated
        some ({ s with
                  layerMeta := layers
                  pending := .run controller source info.fromArsenal [] (eff :: crank) ::
                    .finishResolve topId :: rest },
              [])
    | [] =>
      let next := if resolvesWithoutPriority s then rest else afterLayerResolution s :: rest
      some ({ s with pending := .gameStateProcess :: next }, [])
  | .finishResolve layerId :: rest =>
    let info := s.layerMeta.getD layerId.n { controller := s.active.getD ⟨0⟩ }
    if !info.meldRightResolved && (s.zone .stack).contains layerId &&
        (s.obj? layerId).any (·.splitPlay == some .both) then
      some (finishMeldRight s layerId info rest, [])
    else if let some decision := afflictionControllerPrompt? s layerId info then
      some ({ s with pending := decision :: .finishResolve layerId :: rest }, [])
    else
    let isDefReact := isDefenseReactionLayer s layerId
    let joinsDefense := isDefReact && canResolveDefenseReaction s layerId info
    let grantGoAgain := resolvedLayerGoAgain s layerId info && (!isDefReact || joinsDefense)
    let s1 :=
      if grantGoAgain then
        s.setPool info.controller ((s.poolOf info.controller).addActionPoints 1)
      else
        s
    let (s2, es) :=
      if layerId ∈ s1.zone .stack then
        if joinsDefense then
          match moveObj s1 layerId .combatChain .top false with
          | some (sMoved, id') =>
            let cc' := sMoved.combat.map fun cc => cc.updateActiveLink fun link =>
              let forHero := if link.additionalAttackRecipients.isEmpty then link
                else link.focusAttackRecipient (.hero info.controller) info.controller
              let defended := forHero.addDefender id' (!info.fromArsenal && !info.fromBanished && !info.fromGraveyard) false
              if link.additionalAttackRecipients.isEmpty then defended
              else { defended with
                attackRecipient := link.attackRecipient
                defender := link.defender
                additionalAttackRecipients := link.additionalAttackRecipients }
            ({ sMoved with
                combat := cc'
                activeEffects := defenseReactionEffects
                  (nextDefendEffects sMoved info.controller id' (some layerId)) layerId id' },
             [.moved layerId id' .stack .combatChain])
          | none => (s1, [])
        else
          match s1.obj? layerId with
          | some o =>
            match o.kind with
            | .layer _ _ _ _ => (removeNonPhysObj s1 layerId, [])
            | _ =>
              let receiver := resolvedPermanentController s1 layerId info
              let placement := resolvedPhysicalLayerDestination s1 layerId o.owner receiver
              match moveRuleObj s1 layerId placement.1 placement.2.1 placement.2.2 with
              | some (sMoved, id') =>
                let (entered, crankEvents) := settleCardCrank sMoved info.controller id' (receiver.isSome && info.crankOnEntry)
                (entered, ruleMoveEvents s1 layerId id' .stack placement.1 ++ crankEvents)
              | none => (s1, [])
          | none => (s1, [])
      else
        (s1, [])
    let goAgain := if grantGoAgain then goAgainResolutionTriggers s info.controller else []
    let queued := queueCardTriggers s2 (goAgain ++ weaponAttackKeywordGainTriggers s s2)
    some (finishResolvedLayer queued layerId info es rest, es)
  | .combatStep .layer _ :: rest =>
    some ({ s with pending := rest }, [])
  | .combatStep .attack layerId :: rest =>
    let info := s.layerMeta.getD layerId.n { controller := s.active.getD ⟨0⟩ }
    if !canEnterAttackLayer s layerId info then
      some (closeWithInvalidAttack s layerId rest)
    else
      let eff := cardLayerEffect s layerId info
      let ready := normalizeLayerAttackRecipients s layerId info
      let (entered, atkId, es) := enterAttackStep ready layerId info.controller
      let eventAttack := isPalaceAttackEvent s layerId
      let marked := if eventAttack then ([], []) else markedHeroAttackTriggers entered
      let weapons := if eventAttack then ([], []) else declaredWeaponAttackTriggers entered
      let fired := marked.2 ++ weapons.2
      let waiting := { entered with delayedTriggers := entered.delayedTriggers.filter (!fired.contains ·.id) }
      let s1 := queueCardTriggers waiting (weapons.1 ++ weaponAttackKeywordGainTriggers s entered ++ marked.1)
      let tp := s1.active.getD ⟨0⟩
      let effFrames :=
        if eff == .nop then [] else [.run info.controller atkId info.fromArsenal [] [eff]]
      let treasure := if !eventAttack && s.attackRecipientsThisTurn.isEmpty &&
          (s1.combat.bind CombatChain.activeLink?).any (·.targetsHero) then
          treasureIslandTrigger s1 info.controller (.addGold false)
        else []
      let queued := queueCardTriggers s1
        (attackingCardTriggers s1 atkId info.controller info.fromArsenal info.attackAbilities ++
          (if eventAttack then [] else installedAttackStepTriggers s1) ++ treasure)
      let triggerFrames := if queued.pendingTriggers.isEmpty && eff == .nop then [] else [.flushTriggers]
      some ({ queued with
                pending := effFrames ++ [.gameStateProcess] ++ triggerFrames ++
                  [.priority tp 0, .combatStep .defend atkId] ++ rest },
            es)
  | .combatStep .defend atkId :: rest =>
    some (startDefending s atkId rest, [])
  | .combatStep .reaction atkId :: rest =>
    let tp := s.active.getD ⟨0⟩
    let phantasmHit :=
      match s.combat.bind CombatChain.activeLink? with
      | some link =>
        s.combat.all (fun (chain : CombatChain) =>
          !chain.phantasmDefenses.any (fun (attack, _) => link.attack == some attack)) &&
          phantasmTriggered s link
      | none => false
    if (s.combat.bind CombatChain.activeLink?).any (fun link => !linkAttackExists s link) then
      some (closeWithInvalidAttack s atkId rest)
    else if phantasmHit then
      let attack := s.combat.bind CombatChain.activeLink? |>.bind (·.attack)
      let (destroyed, events) := (attack.map (destroyByPhantasm s)).getD (s, [])
      let queued := queueArenaDepartures s destroyed events
      some ({ queued with pending := .combatStep .close atkId :: rest }, events)
    else
      let cc' : Option CombatChain := s.combat.map fun cc => { cc with step := .reaction }
      let reaction : GameState := { s with combat := cc' }
      let queued := queueCardTriggers reaction (startOfOwnReactionStepTriggers reaction atkId)
      let flush : List Frame := if queued.pendingTriggers.isEmpty then [] else [.flushTriggers]
      some ({ queued with
        pending := flush ++ (.gameStateProcess :: .priority tp 0 :: .combatStep .damage atkId :: rest) }, [])
  | .combatStep .damage atkId :: rest =>
    match s.combat.bind CombatChain.activeLink? with
    | some link =>
      let amount := linkDamageBeforePrevention s link
      if !linkAttackExists s link then
        some (closeWithInvalidAttack s atkId rest)
      else if !link.additionalAttackRecipients.isEmpty then
        some (startCombatDamageSequence s link atkId rest)
      else if !link.attackRecipient.all (fun target =>
          validAttackRecipient s link.attacker target (link.attackSource.or link.attack) link.attack) then
        some (finishCombatDamage s atkId 0 rest, [])
      else
        match link.attackRecipient.bind AttackTarget.permanent? with
        | some target =>
          let preventable := linkDamagePreventable s link
          let incoming := modifiedDamageAmount s atkId .physical amount
          match livingDamagePreventionFrame? s link.attacker atkId target .physical incoming
              preventable (attack := some atkId) with
          | some prevention => some ({ s with pending := prevention :: rest }, [])
          | none =>
            let (damaged, events, _) := execPrim s link.attacker atkId []
              (.dealDamageToLiving .physical (.declared target) (.const (Int.ofNat amount)) preventable)
            let dealt := events.findSome? fun
              | .damageDealtToLivingCard _ .physical n => some n
              | _ => none
            let queued := queueRuleEventTriggers damaged events (before := some s)
            some (finishCombatDamage queued atkId (dealt.getD 0) rest, events)
        | none =>
          let preventable := linkDamagePreventable s link
          let origin := some (link.attacker, atkId)
          match damagePreventionFrame? s link.defender .physical amount (some atkId)
              (origin := origin) (preventable := preventable) with
          | some prevention => some ({ s with pending := prevention :: rest }, [])
          | none =>
            let (settled, events) := applyDamageWithPrevention s link.defender .physical amount
              (origin := origin) (preventable := preventable)
            let dealt := events.reverse.findSome? fun
              | .damageDealt _ .physical n => some n
              | _ => none
            let afterDepartures := queueArenaDepartures s settled events
            let firstDamage := firstDamageDealtTriggers s settled link.attacker events
            let observed := queueFirstCombatDamageTriggers s afterDepartures firstDamage
            let palace := queuePalaceCombatEvents s observed events origin
            some (finishCombatDamage palace atkId (dealt.getD 0) rest, events)
    | none => some (finishCombatDamage s atkId 0 rest, [])
  | .combatStep .resolution atkId :: rest =>
    let tp := s.active.getD ⟨0⟩
    match s.combat with
    | some cc =>
      match cc.activeLink? with
      | some link =>
        let grantGA := s.active == some link.attacker && s.phase == .actionPhase &&
          linkHasKeyword s link .goAgain && !link.goAgainGranted
        let cc' := { cc with step := .resolution }.updateActiveLink fun l =>
          { l with goAgainGranted := l.goAgainGranted || grantGA }
        let s1 := { s with combat := some cc' }
        let s2 :=
          if grantGA then
            s1.setPool link.attacker ((s1.poolOf link.attacker).addActionPoints 1)
          else
            s1
        let (ready, waiting) := if cc.step == .resolution then ([], s.delayedTriggers) else
          s.delayedTriggers.partition fun watch =>
            watch.watch == .combatLinkResolves link.linkId ||
              (watch.watch == .sourceAttackLinkResolves && link.attackSource == some watch.source)
        let delayed := ready.map fun trigger =>
          let pending : PendingTrigger := {
            id := trigger.id, source := trigger.source, controller := trigger.controller
            sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
            effect := if trigger.onlyIfLinkMissed && link.hit then .nop else trigger.effect }
          (pending, false)
        let triggers := if cc.step == .resolution then [] else combatLinkResolutionTriggers s link
        let goAgain := if grantGA then goAgainResolutionTriggers s link.attacker else []
        let queued := queueCardTriggers { s2 with delayedTriggers := waiting } (goAgain ++ triggers ++ delayed)
        let flush := if queued.pendingTriggers.isEmpty then [] else [.flushTriggers]
        some ({ s2 with
                  pendingTriggers := queued.pendingTriggers
                  delayedTriggers := queued.delayedTriggers
                  triggeredThisTurn := queued.triggeredThisTurn
                  nextTimestamp := queued.nextTimestamp
                  pending := flush ++ (.gameStateProcess ::
                    (if palaceCombatTurnPlayerDefeated queued then .priority (palaceCombatPriorityPlayer queued) 0
                     else afterLayerResolution queued) :: .combatStep .close atkId :: rest) }, [])
      | none =>
        some ({ s with
                  combat := some { cc with step := .resolution }
                  pending := .priority tp 0 :: .combatStep .close atkId :: rest }, [])
    | none =>
      some ({ s with pending := rest }, [])
  | .combatStep .close _ :: rest =>
    match s.combat with
    | none => some (finishCombatClose s rest)
    | some chain =>
      if chain.step == .close then some ({ s with pending := rest }, []) else
        let closing := combatCloseTriggers s chain
        if closing.isEmpty && (s.zone .stack).isEmpty && s.pendingTriggers.isEmpty then
          some (finishCombatClose s rest)
        else some (beginCombatClose s chain closing rest)
  | .finishCombatClose :: rest => some (finishCombatClose s rest)
  | .gameStateProcess :: rest =>
    let s1 := processGameStateWithDeaths s
    let flush := if s.pendingTriggers.length < s1.pendingTriggers.length then [.flushTriggers] else []
    some ({ s1 with pending := if s1.result.isSome then [] else flush ++ rest }, [])
  | .run ctrl src fromArsenal env todo :: rest =>
    some (runEffectWithTriggers s ctrl src fromArsenal env todo rest)
  | .optStep _ 0 :: rest =>
    some ({ s with pending := rest }, [])
  | .optStep p (n + 1) :: rest =>
    match s.zone (.player p .deck) with
    | topId :: tail =>
      some ({ s with pending := .chooseOpt p topId (tail.take n) 0 :: rest }, [])
    | [] =>
      some ({ s with pending := rest }, [])
  | .endPhaseStart tp :: rest =>
    let (returning, waiting) := s.delayedTriggers.partition (·.watch == .finishActionPhaseControl)
    if returning.isEmpty then
      some (beginEndPhase (queueEndPhaseBloodDebt s tp) tp rest, [])
    else
      let returns := returning.reverse.map fun trigger =>
        Frame.run trigger.controller trigger.source false [] [trigger.effect]
      some ({ s with delayedTriggers := waiting, pending := returns ++ (.endPhaseStart tp :: rest) }, [])
  | .endPhaseArsenal tp :: rest =>
    let next :=
      if s.hasArsenalSpace tp && !(s.zone (.player tp .hand)).isEmpty then
        .chooseArsenal tp :: rest
      else
        rest
    some ({ s with pending := next }, [])
  | .returnPitch p :: rest =>
    if (s.zone (.player p .pitch)).isEmpty then
      some ({ s with pending := rest }, [])
    else
      some ({ s with pending := .choosePitchOrder p :: rest }, [])
  | .endTurnCleanup tp :: rest =>
    let s0 := resetAlliesLife s
    let s1 := untapPlayer s0 tp (fun id => s0.untapForbidden id || s0.skipsEndPhaseUntap id)
    let s2 := { s1 with
      pools := ∅
      activeReplacements := []
      chargedThisTurn := []
      fusedTalentsThisTurn := []
      completedContractsThisTurn := []
      cardsEnteredBanishedThisTurn := []
      banishedCardSupertypesThisTurn := []
      bloodDebtBanishersThisTurn := []
      usedBanishedPlaySources := []
      cardsEnteredSoulThisTurn := []
      colorsEnteredSoulThisTurn := []
      soulEntryNamesThisTurn := []
      colorsEnteredGraveyardThisTurn := []
      playedWateryGraveFromGraveyardThisTurn := []
      alliesEnteredGraveyardThisTurn := []
      playedFromBanishmentThisTurn := []
      instantsEnteredGraveyardThisTurn := []
      cardEnteredGraveyardThisTurn := false
      drewCardThisTurn := []
      boostsThisTurn := []
      boostCardsPlayedThisTurn := []
      crankedThisTurn := []
      crankEventsThisTurn := []
      boostsOnChain := []
      boostBanishedThisTurn := []
      delayedTriggers := s.delayedTriggers.filter fun trigger =>
        match trigger.watch with
        | .attackActionHitsThisChain | .combatLinkResolves _ | .sourceAttackLinkResolves => false
        | .arenaOpponent _ _ => (s.locate trigger.source).any Zone.isArena
        | .boostThisTurn turn | .nextAttackActionHitThisTurn turn | .suppressNextAttackActionHitThisTurn turn
        | .attackHitThisTurn turn _
        | .heroDamageThisTurn _ turn | .weaponAttackThisTurn turn _ _ | .attackMarkedHeroThisTurn turn _
        | .nextOpposingActionPhaseDraw turn
        | .nextActionCardThisTurn turn _ | .nextBanishedCardThisTurn turn _ | .matchingCardThisTurn turn _
        | .nextInstantCardThisLink turn _ _
        | .nextTalentFusionThisTurn turn _ | .nextHeroArcaneDamageThisTurn turn _
        | .nextHeroPhysicalDamageAtLeastThisTurn turn _ | .nextArcaneDamageThisTurn turn
        | .goAgainThisTurn turn _ | .arenaAuraDepartureThisTurn turn _
        | .randomDiscardForRevealThisTurn turn _ | .nextBoostBanishThisTurn turn _
        | .contractCompletedThisTurn turn _ | .firstDiseaseDestructionThisTurn turn => turn != s.turn
        | .actionCardThroughNextTurn hero created | .activatedAbilityThroughNextTurn hero created =>
          hero != tp || s.turn <= created
        | _ => true
      banishedSixPowerThisTurn := []
      usurpersThisTurn := []
      discardedSixPowerThisTurn := []
      itemsDestroyedThisTurn := []
      destroyedCardsThisTurn := []
      destroyedCardsByPlayerThisTurn := []
      illusionistAttackDestroyedByPhantasmThisTurn := []
      tokensLeftArenaThisTurn := []
      clashesWonThisTurn := []
      failedClashThisTurn := []
      ownEffectGoldThisTurn := []
      intimidatedOpponentsThisTurn := []
      abilityActivationsThisTurn := []
      pitchedCardFacesThisTurn := []
      beatenChestThisTurn := []
      destroyedDiseaseNamesThisTurn := []
      crowdResponsesThisTurn := []
      dieResultsThisTurn := []
      activatedThisTurn := []
      paidAbilityActivationsThisTurn := []
      heroAbilityActivatedThisTurn := []
      extraBowActivationsUsed := []
      weaponHitsThisTurn := []
      weaponHitSubtypesThisTurn := []
      weaponAttacksThisTurn := []
      cannonActivatedThisTurn := []
      weaponActivatedThisTurn := []
      stoleGoldThisTurn := []
      weaponSourcesAttackedThisTurn := []
      weaponsGainedGoAgainThisTurn := []
      weaponAttackHitsThisTurn := []
      attackActionHitsThisTurn := []
      nonAttackActionsThisTurn := []
      tookActionThisTurn := []
      attackActionCardsPlayedThisTurn := []
      bloodDebtCardsPlayedThisTurn := []
      cardNamesPlayedThisTurn := []
      auraActivityThisTurn := []
      holoAuraEnteredThisTurn := []
      auraCreationsThisTurn := []
      objectsCreatedThisTurn := []
      objectAbilitiesActivatedThisTurn := []
      tokensControlledThisTurn := []
      supertypesPlayedThisTurn := []
      nonAttackActionSupertypesThisTurn := []
      cardColorsPlayedThisTurn := []
      cardPlaysThisTurn := []
      transcendedThisTurn := []
      arcaneDamageThisTurn := []
      nonArcaneDamageThisTurn := []
      combatDamageDealersThisTurn := []
      heroDamageThisTurn := []
      heroesHitByPlayerThisTurn := []
      livingSourcesDamagingHeroesThisTurn := []
      physicalDamageParticipantsThisTurn := []
      lifeGainsThisTurn := []
      effectResourceGainedThisTurn := false
      combatStatGainedThisTurn := false
      lifeLostThisTurn := []
      firstDamagePreventionsThisTurn := []
      heroesWithDamageProposedThisTurn := []
      sharpenedThisTurn := []
      attacksThisTurn := []
      attackNamesThisTurn := []
      paidWeaponAttackNamesThisTurn := []
      attacksWithWagerWinThisTurn := []
      attackSubtypesThisTurn := []
      attackSupertypesThisTurn := []
      attackKeywordsThisTurn := []
      attackRecipientsThisTurn := []
      firstAttacksTargetingThisTurn := []
      heroAttacksThisTurn := []
      weaponAttackersThisTurn := []
      attackCardAttackersThisTurn := []
      attackCardDefendersThisTurn := []
      defendedThisTurn := []
      defendedCardColorsThisTurn := []
      attacksFragmentedThisTurn := []
      triggeredThisTurn := [] }
    let draws := endPhaseDrawFrames s2 tp
    some ({ s2 with pending := draws ++ [.endTurnFinish] ++ rest }, [])
  | .endTurnFinish :: rest =>
    let (returns, remaining) := s.delayedTriggers.partition (·.watch == .finishTurnControl)
    let frames := returns.reverse.map fun trigger =>
      Frame.run trigger.controller trigger.source false [] [trigger.effect]
    some ({ s.finishTurnEffects with delayedTriggers := remaining, pending := frames ++ rest }, [])
  | .flushTriggers :: rest =>
    let triggers := s.pendingTriggers.filter fun t => !(t.targetChoices s).isEmpty
    if triggers.isEmpty then
      some ({ s with pendingTriggers := [], pending := rest }, [])
    else
      let tp := palaceCombatPriorityPlayer s
      some ({ s with pendingTriggers := triggers, pending := .chooseTriggerStart tp :: rest }, [])
  | _ => none

end Fab

end
