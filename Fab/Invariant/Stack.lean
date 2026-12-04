module

public import Fab.Invariant.Step

/-!
# Stack, priority, rollback, and interpreter invariants (M4)

Proves M4 theorems from `docs/roadmap.md`:
- **I9** (Stack LIFO, priority retention, automatic end-phase resolution):
  `playCard_pushes_stack_top`, `playPayCost_retains_priority`, `resolveStack_lifo`,
  `finishResolve_continues_stack`
- **I16** (Priority passing): `priority_pass_rotates`, `priority_all_passed_resolves_stack`,
  `priority_all_passed_ends_action_phase`
- **I18** (Mandatory prompt on optional choices): `run_may_prompts`
- **No Over-Pitching**: `playPayCost_no_pitch_when_canPay`
- **Play rollback exactness**: `cancelPlay_restores_exact`, `playPayCost_unpayable_restores_exact`
- **I5** (Progress on M4 decision frames): `progress_m4_decisions`
-/

@[expose] public section

namespace Fab

/-- **I16** (priority rotation): passing priority when fewer than `turnOrder.length` players have
passed rotates priority to the next player clockwise and increments `passCount` (CR 1.11). -/
theorem priority_pass_rotates {s : GameState} {p : PlayerId} {passCount : Nat} {rest : List Frame}
    (hp : s.pending = .priority p passCount :: rest)
    (hlt : passCount + 1 < s.turnOrder.length) :
    applyFrame s ⟨.player p, .pass⟩ =
      some ({ s with pending := .priority (nextInOrder s.turnOrder p) (passCount + 1) :: rest }, []) := by
  unfold applyFrame
  rw [hp]
  simp [hlt]

/-- **I16** (all-pass resolves stack): when all players pass consecutively and a layer can
resolve, `resolveStack` is scheduled to resolve the top eligible layer (CR 1.11, 5.3). -/
theorem priority_all_passed_resolves_stack {s : GameState} {p : PlayerId} {passCount : Nat}
    {rest : List Frame} {topId : ObjId} {below : List ObjId}
    (hp : s.pending = .priority p passCount :: rest)
    (hge : ¬ (passCount + 1 < s.turnOrder.length))
    (hstack : resolvableStack s = topId :: below) :
    applyFrame s ⟨.player p, .pass⟩ =
      some ({ s with pending := .resolveStack :: rest }, []) := by
  unfold applyFrame
  rw [hp]
  simp [hge, hstack]

/-- **I16** (all-pass ends Action Phase): when all players pass consecutively and no stack layer
can resolve, priority pops and control advances to `rest` (End Phase) (CR 4.3.3). -/
theorem priority_all_passed_ends_action_phase {s : GameState} {p : PlayerId} {passCount : Nat}
    {rest : List Frame}
    (hp : s.pending = .priority p passCount :: rest)
    (hge : ¬ (passCount + 1 < s.turnOrder.length))
    (hemp : resolvableStack s = []) :
    applyFrame s ⟨.player p, .pass⟩ =
      some ({ s with pending := rest }, []) := by
  unfold applyFrame
  rw [hp]
  simp [hge, hemp]

/-- **I9** (Stack LIFO push): playing a card moves it to the top (head) of `Zone.stack`
(CR 5.1.1b). -/
theorem playCard_pushes_stack_top {s s1 sOut : GameState} {p : PlayerId} {passCount : Nat}
    {rest : List Frame} {id layerId : ObjId} {es : List Event} {asInstant : Bool} {mode : MeldMode}
    (hp : s.pending = .priority p passCount :: rest)
    (hcan : canPlayCard s p id asInstant mode = true)
    (hm : moveObj s id .stack .top false = some (s1, layerId))
    (happ : applyFrame s ⟨.player p, .playCard id asInstant mode⟩ = some (sOut, es)) :
    sOut.zone .stack = layerId :: s.zone .stack := by
  unfold applyFrame at happ
  rw [hp] at happ
  dsimp only at happ
  simp only [hcan, and_self, ↓reduceIte, hm, Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨rfl, _⟩ := happ
  have hzone (f : Object → Object) : (updateSingleObject s1 layerId f).zone .stack = s1.zone .stack := by
    unfold updateSingleObject
    split <;> rfl
  change (updateSingleObject s1 layerId _).zone .stack = layerId :: s.zone .stack
  rw [hzone]
  obtain ⟨_, destination, moved, _, _, normalized⟩ := moveObj_spec_dst hm
  simpa only [normalized, Zone.normalize, Pos.insert] using moved.zone_dst

set_option maxHeartbeats 6000000 in
private theorem finishBoostedPlay_pool (s : GameState) (p : PlayerId) (layerId : ObjId)
    (fromArsenal : Bool) (modeIdx : Option Nat) (rest : List Frame) :
    (finishBoostedPlay s p layerId fromArsenal modeIdx rest).1.poolOf p = s.poolOf p := by
  let count := ((s.layerMeta.get? layerId.n).map (·.boostsChosen)).getD 0
  let paid := payDeclaredBoosts p layerId count s
  have pools : paid.state.pools = s.pools := payDeclaredBoosts_pools p layerId count s
  unfold finishBoostedPlay finishPaidPlay
  change paid.state.poolOf p = s.poolOf p
  unfold GameState.poolOf
  rw [pools]

set_option maxHeartbeats 6000000 in
private theorem finishPaidPlay_pending (s : GameState) (p : PlayerId) (layerId : ObjId)
    (fromArsenal : Bool) (modeIdx : Option Nat) (rest : List Frame)
    (discarded : Option CardFace := none) (boostPaid : Option Bool := none)
    (boostBanished : List CardFace := []) :
    let finished := finishPaidPlay s p layerId fromArsenal modeIdx rest discarded boostPaid boostBanished
    finished.pending =
      (if finished.pendingTriggers.isEmpty then [] else [.flushTriggers]) ++ (.priority p 0 :: rest) := by
  unfold finishPaidPlay
  rfl

set_option maxHeartbeats 6000000 in
private theorem finishBoostedPlay_pending (s : GameState) (p : PlayerId) (layerId : ObjId)
    (fromArsenal : Bool) (modeIdx : Option Nat) (rest : List Frame) :
    let finished := (finishBoostedPlay s p layerId fromArsenal modeIdx rest).1
    finished.pending =
      (if finished.pendingTriggers.isEmpty then [] else [.flushTriggers]) ++ (.priority p 0 :: rest) := by
  unfold finishBoostedPlay
  dsimp only [Prod.fst]
  apply finishPaidPlay_pending

set_option maxHeartbeats 1800000 in
private theorem characteristics_after_setPool (s : GameState) (p : PlayerId) (pool : AssetPool)
    (id : ObjId) : (s.setPool p pool).characteristics id = s.characteristics id := by
  have hcore : (s.setPool p pool).characteristicsBeforeAttackKeywordDenial id =
      s.characteristicsBeforeAttackKeywordDenial id := by
    have same_obj : (s.setPool p pool).obj? = s.obj? := rfl
    have same_declaredCardDefOf : (s.setPool p pool).declaredCardDefOf? = s.declaredCardDefOf? := rfl
    have same_copiedObjectFace : (s.setPool p pool).copiedObjectFace? = s.copiedObjectFace? := rfl
    have same_withPublicFaceUpTalents : (s.setPool p pool).withPublicFaceUpTalents = s.withPublicFaceUpTalents := rfl
    have same_withModularSubtype : (s.setPool p pool).withModularSubtype = s.withModularSubtype := rfl
    have same_withOwnedBasePropertyLoss : (s.setPool p pool).withOwnedBasePropertyLoss = s.withOwnedBasePropertyLoss := rfl
    have same_propertyStaticFace : (s.setPool p pool).propertyStaticFace = s.propertyStaticFace := rfl
    have same_materialKeywords : (s.setPool p pool).materialKeywords = s.materialKeywords := rfl
    have same_ownedCardHeroClassGrants : (s.setPool p pool).ownedCardHeroClassGrants = s.ownedCardHeroClassGrants := rfl
    have same_installedOwnedCardEffects : (s.setPool p pool).installedOwnedCardEffects = s.installedOwnedCardEffects := rfl
    have same_isAttackDamageSource : (s.setPool p pool).isAttackDamageSource = s.isAttackDamageSource := rfl
    have same_isSourceAttacking : (s.setPool p pool).isSourceAttacking = s.isSourceAttacking := rfl
    have same_isSourceDefending : (s.setPool p pool).isSourceDefending = s.isSourceDefending := rfl
    have same_nonAttackActionGoAgainDenied :
        (s.setPool p pool).nonAttackActionGoAgainDenied = s.nonAttackActionGoAgainDenied := rfl
    have same_arenaCombatEffects : (s.setPool p pool).arenaCombatEffects = s.arenaCombatEffects := rfl
    have same_boundPermanentPowerEffects : (s.setPool p pool).boundPermanentPowerEffects = s.boundPermanentPowerEffects := rfl
    have same_otherAttackBasePowerEffects : (s.setPool p pool).otherAttackBasePowerEffects = s.otherAttackBasePowerEffects := rfl
    have same_physicalMaterialEffects : (s.setPool p pool).physicalMaterialEffects = s.physicalMaterialEffects := rfl
    have same_conditionalSelfStaticEffects : (s.setPool p pool).conditionalSelfStaticEffects = s.conditionalSelfStaticEffects := rfl
    have same_chainAttackSupertypes : (s.setPool p pool).chainAttackSupertypes = s.chainAttackSupertypes := rfl
    have same_losesOwnedNames : (s.setPool p pool).losesOwnedNames = s.losesOwnedNames := rfl
    have same_installedEquipmentDefenseKeywords : (s.setPool p pool).installedEquipmentDefenseKeywords = s.installedEquipmentDefenseKeywords := rfl
    have same_ownedEndPhaseKeywordLosses : (s.setPool p pool).ownedEndPhaseKeywordLosses = s.ownedEndPhaseKeywordLosses := rfl
    have same_ownedCardGoAgainDenied : (s.setPool p pool).ownedCardGoAgainDenied = s.ownedCardGoAgainDenied := rfl
    have same_hasActionPhaseEffect : (s.setPool p pool).hasActionPhaseEffect = s.hasActionPhaseEffect := rfl
    have same_zone : (s.setPool p pool).zone = s.zone := rfl
    have same_activeEffects : (s.setPool p pool).activeEffects = s.activeEffects := rfl
    have same_phase : (s.setPool p pool).phase = s.phase := rfl
    have same_turn : (s.setPool p pool).turn = s.turn := rfl
    have same_combat : (s.setPool p pool).combat = s.combat := rfl
    have same_active : (s.setPool p pool).active = s.active := rfl
    have same_config : (s.setPool p pool).config = s.config := rfl
    have same_gainedChainAbilities : (s.setPool p pool).gainedChainAbilities = s.gainedChainAbilities := rfl
    have same_defendingDefenseRestrictions : (s.setPool p pool).defendingDefenseRestrictions = s.defendingDefenseRestrictions := rfl
    have same_hasPublicFace : (s.setPool p pool).hasPublicFace = s.hasPublicFace := rfl
    have same_printedPowerGainBonus : (s.setPool p pool).printedPowerGainBonus = s.printedPowerGainBonus := rfl
    have same_suppressesOwnedNonEquipmentAbilities : (s.setPool p pool).suppressesOwnedNonEquipmentAbilities = s.suppressesOwnedNonEquipmentAbilities := rfl
    have same_continuousPowerGainBonuses : (s.setPool p pool).continuousPowerGainBonuses = s.continuousPowerGainBonuses := rfl
    have same_nonAttackActionGoAgainDenied :
        (s.setPool p pool).nonAttackActionGoAgainDenied = s.nonAttackActionGoAgainDenied := rfl
    have same_arena : activationArenaZones (s.setPool p pool) = activationArenaZones s := rfl
    unfold GameState.characteristicsBeforeAttackKeywordDenial
    simp only [same_obj, same_declaredCardDefOf, same_copiedObjectFace,
      same_withPublicFaceUpTalents, same_withModularSubtype, same_withOwnedBasePropertyLoss,
      same_propertyStaticFace, same_materialKeywords, same_ownedCardHeroClassGrants,
      same_installedOwnedCardEffects, same_isAttackDamageSource, same_isSourceAttacking,
      same_isSourceDefending, same_arenaCombatEffects, same_boundPermanentPowerEffects,
      same_otherAttackBasePowerEffects, same_physicalMaterialEffects, same_conditionalSelfStaticEffects,
      same_chainAttackSupertypes, same_losesOwnedNames, same_installedEquipmentDefenseKeywords,
      same_ownedEndPhaseKeywordLosses, same_ownedCardGoAgainDenied, same_hasActionPhaseEffect,
      same_zone, same_activeEffects, same_phase,
      same_turn, same_combat, same_active,
      same_config, same_gainedChainAbilities, same_defendingDefenseRestrictions,
      same_hasPublicFace, same_printedPowerGainBonus, same_suppressesOwnedNonEquipmentAbilities,
      same_continuousPowerGainBonuses, same_arena, same_nonAttackActionGoAgainDenied]
  have hcombat : (s.setPool p pool).combat = s.combat := rfl
  have hdenied : (s.setPool p pool).attackKeywordDenied = s.attackKeywordDenied := rfl
  unfold GameState.characteristics
  rw [hcore, hcombat, hdenied, show (s.setPool p pool).attackObjectKeywordDenials id =
    s.attackObjectKeywordDenials id from rfl]

private theorem matchingHandBanishChoices_after_setPool (s : GameState) (p : PlayerId) (pool : AssetPool)
    (filter : CardFilter) :
    matchingHandBanishChoices (s.setPool p pool) p filter = matchingHandBanishChoices s p filter := by
  have zones : (s.setPool p pool).zone = s.zone := rfl
  have faces : (s.setPool p pool).objectFace? = s.objectFace? := rfl
  have chars : (s.setPool p pool).characteristics = s.characteristics :=
    funext (characteristics_after_setPool s p pool)
  simp only [matchingHandBanishChoices, GameState.objectFaceWithLivePower?, zones, faces, chars]

private theorem banishPaymentCandidates_after_setPool (s : GameState) (p : PlayerId) (pool : AssetPool)
    (selection : BanishPlaySelection) :
    banishPaymentCandidates (s.setPool p pool) p selection = banishPaymentCandidates s p selection := by
  have zones : (s.setPool p pool).zone = s.zone := rfl
  have objects : (s.setPool p pool).obj? = s.obj? := rfl
  have faces : (s.setPool p pool).objectFace? = s.objectFace? := rfl
  have defs : (s.setPool p pool).cardDefOf? = s.cardDefOf? := rfl
  have chars : (s.setPool p pool).characteristics = s.characteristics :=
    funext (characteristics_after_setPool s p pool)
  have grave : (s.setPool p pool).faceUpGraveyardContents p = s.faceUpGraveyardContents p := by
    simp only [GameState.faceUpGraveyardContents, zones, objects]
  have variableChoices (filter : CardFilter) :
      variableGraveyardBanishChoices (s.setPool p pool) p filter =
        variableGraveyardBanishChoices s p filter := by
    unfold variableGraveyardBanishChoices
    rw [grave]
    apply congrArg (fun test => (s.faceUpGraveyardContents p).filter test)
    funext id
    simp only [matchesPublicCombatCard, objects, faces, chars, Bool.false_eq_true, ↓reduceIte]
  simp only [banishPaymentCandidates, defs, variableChoices, grave,
    matchingHandBanishChoices_after_setPool, zones, objects, chars]

set_option maxHeartbeats 700000 in
private theorem noCardSelection_after_setPool {s : GameState} {p : PlayerId}
    {layerId : ObjId} {fromArsenal : Bool} {modeIdx : Option Nat}
    (pool : AssetPool) (h : cardSelectionPayment? s p layerId fromArsenal modeIdx = none) :
    cardSelectionPayment? (s.setPool p pool) p layerId fromArsenal modeIdx = none := by
  unfold cardSelectionPayment? at h ⊢
  rw [show (s.setPool p pool).fusionRequirementForPlay layerId = s.fusionRequirementForPlay layerId from rfl,
    show (s.setPool p pool).optionalPowerRevealForPlay layerId = s.optionalPowerRevealForPlay layerId from rfl,
    show (s.setPool p pool).handBanishAlternativeForPlay layerId = s.handBanishAlternativeForPlay layerId from rfl,
    show (s.setPool p pool).cardDefOf? layerId = s.cardDefOf? layerId from rfl,
    show (s.setPool p pool).declaredCardX layerId = s.declaredCardX layerId from rfl]
  cases hfuse : s.fusionRequirementForPlay layerId with
  | some _ => simp [hfuse] at h
  | none =>
    cases hpower : s.optionalPowerRevealForPlay layerId with
    | some payment =>
      obtain ⟨filter, minimum⟩ := payment
      simp [hfuse, hpower] at h
    | none =>
      cases hhand : s.handBanishAlternativeForPlay layerId with
      | true => simp [hfuse, hpower, hhand] at h
      | false =>
        have hzone : (s.setPool p pool).zone (.player p .hand) = s.zone (.player p .hand) := rfl
        by_cases hwhole : (s.cardDefOf? layerId).any (fun card => card.front.playEffect.any fun effect =>
            effect.extraCosts == [{ cost := .banishEntireHand }]) = true
        · by_cases hempty : s.zone (.player p .hand) = []
          · simp [hwhole, hzone, hempty]
          · simp [hfuse, hpower, hhand, hwhole, hempty] at h
        · cases hmatch : (s.cardDefOf? layerId).bind matchingHandBanishPlayCost? with
          | some matched =>
            obtain ⟨filter, returns⟩ := matched
            have hmatching := matchingHandBanishChoices_after_setPool s p pool filter
            by_cases hempty : matchingHandBanishChoices s p filter = []
            · simp [hwhole, hmatching, hempty]
            · simp [hfuse, hpower, hhand, hwhole, hmatch, hempty] at h
          | none =>
            by_cases hvariable : (((s.cardDefOf? layerId).bind variableGraveyardBanishCost?).isSome &&
                decide (0 < s.declaredCardX layerId)) = true
            · simp [hfuse, hpower, hhand, hwhole, hmatch, hvariable] at h
            · cases hbanish : (s.cardDefOf? layerId).bind selectedBanishPlayCost? with
              | some payment =>
                obtain ⟨fromSoul, minimum, maximum⟩ := payment
                simp [hfuse, hpower, hhand, hwhole, hmatch, hvariable, hbanish] at h
              | none =>
                have hand : (s.setPool p pool).zone (.player p .hand) = s.zone (.player p .hand) := rfl
                have faces : (s.setPool p pool).objectFace? = s.objectFace? := funext (fun _ => rfl)
                simp only [hfuse, hpower, hhand, hwhole, hmatch, ite_eq_right hvariable, hbanish, hand, faces,
                  banishPaymentFrame?, banishPaymentCandidates_after_setPool] at h ⊢
                exact h

private theorem usurpPaymentFrame_after_setPool (s : GameState) (p : PlayerId) (pool : AssetPool)
    (layer : ObjId) : usurpPaymentFrame? (s.setPool p pool) p layer = usurpPaymentFrame? s p layer := by
  have hcharacteristics : (s.setPool p pool).characteristics = s.characteristics :=
    funext (characteristics_after_setPool s p pool)
  have hface : (s.setPool p pool).objectFace? = s.objectFace? := funext (fun _ => rfl)
  have hobj : (s.setPool p pool).obj? = s.obj? := rfl
  have hzone : (s.setPool p pool).zone = s.zone := rfl
  have harena : activationArenaZones (s.setPool p pool) = activationArenaZones s := rfl
  have hmeta : (s.setPool p pool).layerMeta = s.layerMeta := rfl
  have hrune : isControlledRunechant (s.setPool p pool) p = isControlledRunechant s p := by
    funext id
    simp only [isControlledRunechant, hcharacteristics, hface, hobj]
  simp only [usurpPaymentFrame?, usurpChoices, controlledRunechants,
    hcharacteristics, hzone, harena, hmeta, hrune]

set_option maxHeartbeats 18000000 in
/-- **I9** (priority retention & no over-pitching): when `p`'s pool can already pay `cost`
and card payment has no remaining choice or discard to pay,
`playPayCost` spends the cost immediately without prompting `choosePitch`, clears `playRollback`,
and retains priority for `p` with `passCount = 0` after any on-play triggers are stacked
(CR 1.14.3b, 5.1.1i, 6.6.6). -/
theorem playPayCost_retains_priority {s : GameState} {p : PlayerId} {layerId : ObjId}
    {fromArsenal : Bool} {modeIdx : Option Nat} {cost : AssetCost} {rest : List Frame}
    (hp : s.pending = .playPayCost p layerId fromArsenal modeIdx cost :: rest)
    (hcard : (s.layerMeta.get? layerId.n).bind (·.activationPayment) = none)
    (hpermanent : (s.layerMeta.get? layerId.n).bind (·.permanentCost) = none)
    (hgrave : (s.layerMeta.get? layerId.n).bind (·.graveyardCost) = none)
    (husurp : usurpPaymentFrame? s p layerId = none)
    (hselection : cardSelectionPayment? s p layerId fromArsenal modeIdx = none)
    (hpay : (s.poolOf p).canPay (attackRecipientPaymentCost s p layerId cost)) (hhand : cardPlayHandCost? s layerId = none)
    (hdiscard : cardPlayRandomDiscardCost s layerId = 0)
    (hlife : (attackRecipientPaymentCost s p layerId cost).life = 0)
    (hbanish : (s.cardDefOf? layerId).bind randomBanishPlayCost? = none) :
    let payable := attackRecipientPaymentCost s p layerId cost
    ∃ s' es, microStep s = some (s', es) ∧
      (s'.pending = .priority p 0 :: rest ∨ s'.pending = .flushTriggers :: .priority p 0 :: rest) ∧
      s'.playRollback = none ∧
      (s'.poolOf p).actionPoints + payable.actionPoints = (s.poolOf p).actionPoints ∧
      (s'.poolOf p).totalEnergy + (payable.resources + payable.chi) = (s.poolOf p).totalEnergy := by
  let payable := attackRecipientPaymentCost s p layerId cost
  have hsp : ∃ pool', (s.poolOf p).spend payable (payable.resources - (s.poolOf p).resources) = some pool' := by
    change (s.poolOf p).canPay payable at hpay
    unfold AssetPool.canPay at hpay
    refine ⟨{ actionPoints := (s.poolOf p).actionPoints - payable.actionPoints
              resources := (s.poolOf p).resources - (payable.resources - (payable.resources - (s.poolOf p).resources))
              chi := (s.poolOf p).chi - (payable.chi + (payable.resources - (s.poolOf p).resources)) }, ?_⟩
    unfold AssetPool.spend
    dsimp only
    have hcond : payable.actionPoints ≤ (s.poolOf p).actionPoints ∧
        payable.resources - (s.poolOf p).resources ≤ payable.resources ∧
        payable.chi + (payable.resources - (s.poolOf p).resources) ≤ (s.poolOf p).chi ∧
        payable.resources - (payable.resources - (s.poolOf p).resources) ≤ (s.poolOf p).resources := by
      omega
    simp only [hcond, and_self, ite_true]
  obtain ⟨pool', hpool'⟩ := hsp
  have hacc := AssetPool.spend_accounting hpool'
  have hspend : spendAssetCost s p payable = some (s.setPool p pool') := by
    unfold spendAssetCost
    dsimp only
    rw [hpool']
  unfold microStep
  rw [hp]
  dsimp only
  rw [show spendAssetCost s p (attackRecipientPaymentCost s p layerId cost) =
      some (s.setPool p pool') from hspend]
  have husurpPaid : usurpPaymentFrame? (s.setPool p pool') p layerId = none := by
    rw [usurpPaymentFrame_after_setPool, husurp]
  have hselectionPaid := noCardSelection_after_setPool pool' hselection
  simp only [hcard, hpermanent, hgrave, hhand, hdiscard, hbanish, husurpPaid, hselectionPaid,
    finishPaidPlayWithLife, hlife, beq_self_eq_true, ↓reduceIte]
  have hpriority (empty : Bool) :
      (if empty then [] else [Frame.flushTriggers]) ++ (.priority p 0 :: rest) =
        .priority p 0 :: rest ∨
      (if empty then [] else [Frame.flushTriggers]) ++ (.priority p 0 :: rest) =
        .flushTriggers :: .priority p 0 :: rest := by
    cases empty <;> first | exact Or.inl rfl | exact Or.inr rfl
  split
  · let paid := finishBoostedPlay (s.setPool p pool') p layerId fromArsenal modeIdx rest
    have hpaidPool : paid.1.poolOf p = pool' :=
      (finishBoostedPlay_pool (s.setPool p pool') p layerId fromArsenal modeIdx rest).trans
        (GameState.poolOf_setPool_self s p pool')
    refine ⟨paid.1, paid.2, rfl, ?_, rfl, ?_, ?_⟩
    · have pending := finishBoostedPlay_pending (s.setPool p pool') p layerId fromArsenal modeIdx rest
      change paid.1.pending =
        (if paid.1.pendingTriggers.isEmpty then [] else [.flushTriggers]) ++ (.priority p 0 :: rest) at pending
      rw [pending]
      exact hpriority paid.1.pendingTriggers.isEmpty
    · exact (congrArg (fun pool => pool.actionPoints + payable.actionPoints) hpaidPool).trans hacc.1
    · exact (congrArg (fun pool => pool.totalEnergy + (payable.resources + payable.chi)) hpaidPool).trans hacc.2
  · refine ⟨_, [], rfl, ?_, rfl, ?_, ?_⟩
    · rw [finishPaidPlay_pending]
      exact hpriority _
    · change ((s.setPool p pool').poolOf p).actionPoints + payable.actionPoints = _
      rw [GameState.poolOf_setPool_self]
      exact hacc.1
    · change ((s.setPool p pool').poolOf p).totalEnergy + (payable.resources + payable.chi) = _
      rw [GameState.poolOf_setPool_self]
      exact hacc.2

/-- **I9** (Stack LIFO resolution): `resolveStack` resolves a non-attack head layer `topId` of
the resolvable stack before any eligible layer beneath it (CR 5.3). -/
theorem resolveStack_lifo {s : GameState} {topId : ObjId} {below : List ObjId}
    {rest : List Frame}
    (hp : s.pending = .resolveStack :: rest)
    (hstack : resolvableStack s = topId :: below)
    (hna : isAttackLayer s topId = false) :
    let info := s.layerMeta.getD topId.n { controller := s.active.getD ⟨0⟩ }
    let (controller, origin) := info.triggerDamageOrigin.getD
      (info.triggerModalBeneficiary.getD info.controller, resolvingSource s topId)
    let source := if (info.triggerEffect.bind generatedArenaAttackTrigger?).isSome ||
        info.triggerEffect.any searchesDeckForAttack then topId else origin
    ∃ eff continuation,
      microStep s = some ({ s with
        layerMeta := s.layerMeta.insert topId.n { info with
          meldRightResolved := info.meldRightResolved || meldedTargetsInvalid s topId info
          deckTopsAtResolution := s.turnOrder.filterMap fun player =>
            (s.zone (.player player .deck)).head?.map (player, ·) }
        pending := .run controller source info.fromArsenal [] (eff :: continuation) ::
          .finishResolve topId :: rest }, []) := by
  unfold microStep
  rw [hp]
  dsimp only
  rw [hstack]
  simp only [hna, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, _, rfl⟩

private theorem afterPermanentEntry_pending (s : GameState) (triggers : List PendingTrigger)
    (rest : List Frame) :
    (afterPermanentEntry s triggers rest).pending = afterLayerResolution (afterPermanentEntry s triggers rest) :: rest ∨
      (afterPermanentEntry s triggers rest).pending =
        .flushTriggers :: afterLayerResolution (afterPermanentEntry s triggers rest) :: rest := by
  have continuation : afterLayerResolution (afterPermanentEntry s triggers rest) = afterLayerResolution s := rfl
  rw [continuation]
  unfold afterPermanentEntry
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem resolvedLayerContinuation_pending (s finished : GameState)
    (info : LayerInfo) (rest : List Frame)
    (hp : finished.pending = afterLayerResolution finished :: rest ∨
      finished.pending = .flushTriggers :: afterLayerResolution finished :: rest) :
    let next := { finished with pending := resolvedLayerContinuation s info rest finished.pending }
    (next.pending = afterLayerResolution next :: rest ∨
      next.pending = .flushTriggers :: afterLayerResolution next :: rest) ∨
    ∃ attack, next.pending =
      afterPhantasmCloseFrames attack rest := by
  dsimp only
  have hnext (pending : List Frame) :
      afterLayerResolution { finished with pending := pending } = afterLayerResolution finished := rfl
  rw [hnext]
  have continuation (close : Option ObjId) :
      let pending := match close with
        | none => finished.pending
        | some attack => afterPhantasmCloseFrames attack rest
      (pending = afterLayerResolution finished :: rest ∨
        pending = .flushTriggers :: afterLayerResolution finished :: rest) ∨
      ∃ attack, pending = afterPhantasmCloseFrames attack rest := by
    cases close with
    | none => exact Or.inl hp
    | some attack => exact Or.inr ⟨attack, rfl⟩
  unfold resolvedLayerContinuation
  exact continuation _

private theorem finishResolvedLayer_pending (s : GameState) (layer : ObjId) (info : LayerInfo)
    (events : List Event) (rest : List Frame) :
    let next := finishResolvedLayer s layer info events rest
    (next.pending = afterLayerResolution next :: rest ∨
      next.pending = .flushTriggers :: afterLayerResolution next :: rest) ∨
    ∃ attack, next.pending =
      afterPhantasmCloseFrames attack rest := by
  unfold finishResolvedLayer
  apply resolvedLayerContinuation_pending
  apply afterPermanentEntry_pending

/-- **I9**: a resolved layer resumes priority or automatic resolution, preceded by pending
triggers, allows a resolving Affliction's controller to choose an opponent, or closes the
affected combat chain for late Phantasm (CR 5.3.5, 6.6.6, 8.2.11c, 8.3.13). -/
theorem finishResolve_continues_stack {s s' : GameState} {layerId : ObjId} {rest : List Frame}
    {es : List Event}
    (hp : s.pending = .finishResolve layerId :: rest)
    (hm : microStep s = some (s', es)) :
    (s'.pending = afterLayerResolution s' :: rest ∨
      s'.pending = .flushTriggers :: afterLayerResolution s' :: rest) ∨
    (∃ attack, s'.pending =
      afterPhantasmCloseFrames attack rest) ∨
    ∃ decision,
      afflictionControllerPrompt? s layerId (s.layerMeta.getD layerId.n { controller := s.active.getD ⟨0⟩ }) =
        some decision ∧ s'.pending = decision :: .finishResolve layerId :: rest := by
  unfold microStep at hm
  rw [hp] at hm
  dsimp only at hm
  split at hm
  · simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    exact Or.inl (afterPermanentEntry_pending _ [] rest)
  split at hm
  · rename_i decision choice
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    exact Or.inr (Or.inr ⟨decision, choice, rfl⟩)
  · simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    exact (finishResolvedLayer_pending _ layerId _ _ rest).elim Or.inl (fun close => Or.inr (Or.inl close))

private theorem moveObj_pending {s s' : GameState} {id id' : ObjId} {dst : Zone} {pos : Pos}
    {faceDown : Bool} (moved : moveObj s id dst pos faceDown = some (s', id')) :
    s'.pending = s.pending := by
  unfold moveObj at moved
  split at moved
  · dsimp only at moved
    split at moved
    · cases moved
    · split at moved <;> cases moved <;> rfl
  · cases moved

private theorem applyRuleMove_pending {s s' : GameState} {id id' : ObjId} {src dst : Zone}
    {pos : Pos} {faceDown : Bool} {events : List Event}
    (moved : applyRuleMove s id src dst pos faceDown = some (s', id', events)) :
    s'.pending = s.pending := by
  unfold applyRuleMove at moved
  cases hmove : moveRuleObj s id dst pos faceDown with
  | some result =>
    obtain ⟨next, movedId⟩ := result
    rw [hmove] at moved
    cases moved
    exact moveObj_pending hmove
  | none =>
    by_cases revealed : redirectedBanishmentReveals s id src dst pos faceDown = true
    · simp only [hmove, revealed, ite_true, Option.some.injEq, Prod.mk.injEq] at moved
      obtain ⟨hstate, _, _⟩ := moved
      subst s'
      unfold updateSingleObject
      split <;> rfl
    · simp [hmove, revealed] at moved

private theorem moveManyObjs_pending (dest : Zone) (position : Pos) (faceDown : Bool) :
    ∀ (ids : List ObjId) (s : GameState),
      (moveManyObjs s ids dest position faceDown).1.pending = s.pending
  | [], _ => rfl
  | id :: rest, s => by
    cases hloc : s.locate id with
    | none =>
      simp only [moveManyObjs, hloc]
      exact moveManyObjs_pending dest position faceDown rest s
    | some source =>
      cases hmove : applyRuleMove s id source dest position faceDown with
      | none =>
        simp only [moveManyObjs, hloc, hmove]
        exact moveManyObjs_pending dest position faceDown rest s
      | some result =>
        obtain ⟨next, movedId, events⟩ := result
        simp only [moveManyObjs, hloc, hmove]
        exact (moveManyObjs_pending dest position faceDown rest next).trans (applyRuleMove_pending hmove)

private theorem clearOrphanedSubcards_pending (s : GameState) :
    (clearOrphanedSubcards s).1.pending = s.pending :=
  moveManyObjs_pending (.player ⟨0⟩ .graveyard) .top false (orphanedSubcards s) s

/-- **I18** (mandatory prompt for optional choices): `microStep` on `Frame.run` with head
`Effect.may` always prompts `Frame.chooseMay` rather than deciding silently. -/
theorem run_may_prompts {s : GameState} {ctrl : PlayerId} {src : ObjId} {fa : Bool}
    {env : List (VarId × Int)} {body ifDone : Effect} {more : List Effect} {rest : List Frame}
    (hp : s.pending = .run ctrl src fa env (.may body ifDone :: more) :: rest) :
    (microStep s).map (fun next => next.1.pending) =
      some (.chooseMay ctrl src fa env body ifDone :: .run ctrl src fa env more :: rest) := by
  simp only [microStep, hp, runEffectWithTriggers, resolveCombatEffectConditions, runResolvedEffectStep, interpRunStep,
    queueRuleEventTriggers, Option.map_some, clearOrphanedSubcards_pending]

/-- **Play Rollback Exactness**: cancelling a card play during `choosePitch` when `playRollback`
holds `s0.snapshot` restores the exact pre-play board state `s0` (provided fixed metadata matches
and `s0.playRollback = none`) (CR 5.1.1). -/
theorem cancelPlay_restores_exact {s0 s : GameState} {p : PlayerId} {layerId : ObjId}
    {fromArsenal : Bool} {modeIdx : Option Nat} {cost : AssetCost} {rest : List Frame}
    (hp : s.pending = .choosePitch p layerId fromArsenal modeIdx cost :: rest)
    (hrb : s.playRollback = some s0.snapshot)
    (h0rb : s0.playRollback = none)
    (hcfg : s.config = s0.config) (hcards : s.cards = s0.cards)
    (hstarting : s.startingWeaponZones = s0.startingWeaponZones)
    (hturn : s.turn = s0.turn) (hact : s.active = s0.active)
    (hord : s.turnOrder = s0.turnOrder) (hph : s.phase = s0.phase)
    (hres : s.result = s0.result) (htourn : s.tournament = s0.tournament) :
    applyFrame s ⟨.player p, .cancelPlay⟩ = some (s0, []) := by
  unfold applyFrame
  rw [hp]
  simp only [↓reduceIte, rollbackPlay, hrb, Option.some.injEq, Prod.mk.injEq, and_true]
  cases s; cases s0
  simp only [GameState.restore, GameState.snapshot] at *
  subst h0rb hcfg hcards hstarting hturn hact hord hph hres htourn
  rfl

/-- **Automatic Rollback Exactness**: when `playPayCost` cannot pay and cannot pitch, it rolls back
to the exact pre-play board state `s0` (CR 5.1.1). -/
theorem playPayCost_unpayable_restores_exact {s0 s : GameState} {p : PlayerId} {layerId : ObjId}
    {fromArsenal : Bool} {modeIdx : Option Nat} {cost : AssetCost} {rest : List Frame}
    (hp : s.pending = .playPayCost p layerId fromArsenal modeIdx cost :: rest)
    (hnsp : spendAssetCost s p (attackRecipientPaymentCost s p layerId cost) = none)
    (hnpitch : canPitchForCost s p (attackRecipientPaymentCost s p layerId cost)
      (paymentSource? s p layerId) = false)
    (hrb : s.playRollback = some s0.snapshot)
    (h0rb : s0.playRollback = none)
    (hcfg : s.config = s0.config) (hcards : s.cards = s0.cards)
    (hstarting : s.startingWeaponZones = s0.startingWeaponZones)
    (hturn : s.turn = s0.turn) (hact : s.active = s0.active)
    (hord : s.turnOrder = s0.turnOrder) (hph : s.phase = s0.phase)
    (hres : s.result = s0.result) (htourn : s.tournament = s0.tournament) :
    microStep s = some (s0, []) := by
  unfold microStep
  rw [hp]
  dsimp only
  rw [hnsp, hnpitch]
  simp only [Bool.false_eq_true, ↓reduceIte, rollbackPlay, hrb, Option.some.injEq, Prod.mk.injEq,
    and_true]
  cases s; cases s0
  simp only [GameState.restore, GameState.snapshot] at *
  subst h0rb hcfg hcards hstarting hturn hact hord hph hres htourn
  rfl

/-- **I5** (Progress on M4 decision frames): every new M4 decision frame on an ongoing state has a
legal non-concede action (either a player action in `legalActions` or a chance die roll). -/
theorem progress_m4_decisions {s : GameState} (hres : s.result = none) :
    (∀ p lid fa mc cost rest, s.pending = .chooseMode p lid fa mc cost :: rest →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ p lid fa mi cost rest, s.pending = .choosePitch p lid fa mi cost :: rest →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ p lid fa mi cost extra rest,
      s.pending = .chooseOptionalPlayCost p lid fa mi cost extra :: rest →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ p lid fa mi cost limit optional allowed rest,
      s.pending = .chooseVariableResources p lid fa mi cost limit optional allowed :: rest →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ p lid fa mi cost count candidates selected rest,
      s.pending = .choosePermanentCost p lid fa mi cost count candidates selected :: rest →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ p lid fa mi cost candidates rest,
      s.pending = .chooseGraveyardCost p lid fa mi cost candidates :: rest →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ p lid fa mi cost rest, s.pending = .chooseHandCardCost p lid fa mi cost :: rest →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ ctrl src fa env b i rest, s.pending = .chooseMay ctrl src fa env b i :: rest →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ ctrl src fa env m ms chooser rest,
      s.pending = .chooseModal ctrl src fa env (m :: ms) chooser :: rest →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ p pos c cs rest, s.pending = .chooseHandToDeck p pos :: rest →
      s.zone (.player p .hand) = c :: cs →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ p cid others topCount bottomCount rest,
      s.pending = .chooseOpt p cid others topCount bottomCount :: rest →
      ∃ a ∈ legalActions s, a.kind ≠ .concede) ∧
    (∀ batch extra rolled rerolls rest,
      s.pending = .chanceDie6 batch extra rolled rerolls :: rest →
      ∃ a, Legal s a ∧ a.actor = .chance) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p lid fa mc cost rest hp
    refine ⟨⟨.player p, .cancelPlay⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩
  · intro p lid fa mi cost rest hp
    refine ⟨⟨.player p, .cancelPlay⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩
  · intro p lid fa mi cost extra rest hp
    refine ⟨⟨.player p, .pickMay false⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩
  · intro p lid fa mi cost limit optional allowed rest hp
    refine ⟨⟨.player p, .cancelPlay⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩
  · intro p lid fa mi cost count candidates selected rest hp
    refine ⟨⟨.player p, .cancelPlay⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩
  · intro p lid fa mi cost candidates rest hp
    refine ⟨⟨.player p, .pickGraveyardCost none⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩
  · intro p lid fa mi cost rest hp
    refine ⟨⟨.player p, .cancelPlay⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩
  · intro ctrl src fa env b i rest hp
    refine ⟨⟨.player ctrl, .pickMay false⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩
  · intro ctrl src fa env m ms chooser rest hp
    refine ⟨⟨.player (chooser.getD ctrl), .pickMode 0⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩
  · intro p pos c cs rest hp hne
    refine ⟨⟨.player p, .handToDeckPick c⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp, hne])⟩, rfl⟩
  · intro p cid others topCount bottomCount rest hp
    refine ⟨⟨.player p, .optPick true⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩
  · intro batch extra rolled rerolls rest hp
    exact ⟨⟨.chance, .die6Roll 1⟩, ⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩

/-- **I5**: a player declaring a weapon target can always cancel the in-progress play. -/
theorem progress_choosePlayWeapon {s : GameState} (hres : s.result = none)
    {p : PlayerId} {lid : ObjId} {fromArsenal : Bool} {mode : Option Nat} {cost : AssetCost}
    {targets : List ObjId} {rest : List Frame}
    (hp : s.pending = .choosePlayWeapon p lid fromArsenal mode cost targets :: rest) :
    ∃ a ∈ legalActions s, a.kind ≠ .concede := by
  refine ⟨⟨.player p, .cancelPlay⟩, ?_, by simp⟩
  rw [legalActions_iff]
  exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩

/-- **I5**: a discard selection has a legal action when a card is available and still needed. -/
theorem progress_chooseDiscard {s : GameState} (hres : s.result = none)
    {p : PlayerId} {remaining : Nat} {id : ObjId} {cs selected : List ObjId} {rest : List Frame}
    (hp : s.pending = .chooseDiscard p remaining (id :: cs) selected :: rest)
    (hpos : 0 < remaining) : ∃ a ∈ legalActions s, a.kind ≠ .concede := by
  refine ⟨⟨.player p, .pickDiscardCard id⟩, ?_, by simp⟩
  rw [legalActions_iff]
  exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp, hpos])⟩, rfl⟩

/-- **I5**: a player declaring a hero target can always cancel the in-progress play. -/
theorem progress_choosePlayHero {s : GameState} (hres : s.result = none)
    {p : PlayerId} {lid : ObjId} {fromArsenal : Bool} {mode : Option Nat} {cost : AssetCost}
    {rest : List Frame} (hp : s.pending = .choosePlayHero p lid fromArsenal mode cost :: rest) :
    ∃ a ∈ legalActions s, a.kind ≠ .concede := by
  refine ⟨⟨.player p, .cancelPlay⟩, ?_, by simp⟩
  rw [legalActions_iff]
  exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp])⟩, rfl⟩

/-- **I5**: an affected hero provides a legal answer to a damage replacement order choice. -/
theorem progress_chooseDamageOrder {s : GameState} (hres : s.result = none)
    {p controller hero : PlayerId} {source : ObjId} {damage : Nat} {damages : List (PlayerId × Nat)}
    {kind : DamageKind} {rest : List Frame}
    (hp : s.pending = .chooseDamageOrder p controller source damages kind :: rest)
    (hhero : (hero, damage) ∈ damages) : ∃ a ∈ legalActions s, a.kind ≠ .concede := by
  refine ⟨⟨.player p, .pickHeroTarget hero⟩, ?_, by simp⟩
  rw [legalActions_iff]
  have htarget : hero ∈ damages.map Prod.fst := List.mem_map_of_mem hhero
  exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp, htarget])⟩, rfl⟩

end Fab

end
