module

public import Fab.Engine.Step
public import Fab.Rules.Setup

/-!
# Engine invariants (M2b + M3 + M4)

Proves the core engine theorems over `step`, `advance`, `Legal`, and `legalActions` (roadmap.md):
- **I1**: `step_physIds` (physical card conservation)
- **I3**: `step_wf`, `step_ownerOk`, `step_rollbackOk` (structural, ownership, and rollback invariants)
- **I4**: `step_not_internal` and `Reachable.not_internal` (no internal engine errors)
- **I6**: `legal_of_step_ok` (completeness), `step_sound` (soundness), and `legalActions_iff`
  (constructive enumeration matches `Legal`)
- **I15**: `advance_mono` and `step_mono` (fuel monotonicity)
- `Reachable`: inductive reachability from any valid `GameState.initial`
-/

@[expose] public section

namespace Fab

/-- Combined invariant preservation bundle for a single transition `s → s'`. -/
structure StepPreserves (s s' : GameState) : Prop where
  /-- Structural well-formedness is preserved (I3). -/
  wf : s'.WF
  /-- Non-Arena ownership is preserved. -/
  ownerOk : s'.OwnerOk
  /-- Rollback snapshot invariant is preserved. -/
  rollbackOk : s'.RollbackOk
  /-- Multiset of physical cards is preserved (I1). -/
  physIds : s'.physIds.Perm s.physIds
  /-- Game configuration is immutable. -/
  config : s'.config = s.config

/-- Reflexivity of `StepPreserves` for any valid state. -/
theorem StepPreserves.refl {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s s :=
  ⟨hwf, hok, hrb, List.Perm.refl _, rfl⟩

/-- Transitivity of `StepPreserves`. -/
theorem StepPreserves.trans {s1 s2 s3 : GameState}
    (h12 : StepPreserves s1 s2) (h23 : StepPreserves s2 s3) :
    StepPreserves s1 s3 :=
  ⟨h23.wf, h23.ownerOk, h23.rollbackOk, h23.physIds.trans h12.physIds, h23.config.trans h12.config⟩

/-- Helper: if a player zone holds an object in a `WF` state, that player is seated. -/
theorem player_lt_of_mem_zone {s : GameState} (hwf : s.WF) {p : PlayerId} {k : ZoneKind}
    {id : ObjId} (hmem : id ∈ s.zone (.player p k)) :
    p.n < s.playerCount := by
  have hin : (Zone.player p k).key ∈ s.zones := by
    unfold GameState.zone at hmem
    cases hg : s.zones[(Zone.player p k).key]? with
    | none =>
      rw [Std.ExtTreeMap.getD_eq_getD_getElem?, hg] at hmem
      simp at hmem
    | some _ =>
      exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [hg]; rfl)
  obtain ⟨z, hz, hzk⟩ := hwf.zones_valid _ hin
  have heq : z = Zone.player p k := Zone.key_inj hzk
  subst heq
  unfold allZones at hz
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hz
  rcases hz with h | h | h | ⟨i, hi, k', _, hpeq⟩
  · cases h
  · cases h
  · cases h
  · simp only [Zone.player.injEq] at hpeq
    cases hpeq.1
    exact hi

/-- Helper: `loadoutEquipDest?` returning `some dst` implies `id` is in `p`'s inventory and
`dst` is an Arena zone of player `p`. -/
theorem loadoutEquipDest?_spec {s : GameState} {p : PlayerId} {id : ObjId} {dst : Zone}
    (h : loadoutEquipDest? s p id = some dst) :
    id ∈ s.zone (.player p .inventory) ∧
    ∃ k : ZoneKind, dst = .player p k ∧ k.isArena = true := by
  unfold loadoutEquipDest? at h
  split at h
  · rename_i hmem
    refine ⟨hmem, ?_⟩
    cases hc : s.cardDefOf? id with
    | none => simp only [hc] at h; cases h
    | some c =>
      simp only [hc] at h
      split at h
      · cases h
      · cases hs : c.equipSlot? with
        | some slot =>
          simp only [hs] at h
          cases slot
          · dsimp only at h
            split at h
            · simp only [Option.some.injEq] at h; subst h; exact ⟨.head, rfl, rfl⟩
            · cases h
          · dsimp only at h
            split at h
            · simp only [Option.some.injEq] at h; subst h; exact ⟨.chest, rfl, rfl⟩
            · cases h
          · dsimp only at h
            split at h
            · simp only [Option.some.injEq] at h; subst h; exact ⟨.arms, rfl, rfl⟩
            · cases h
          · dsimp only at h
            split at h
            · simp only [Option.some.injEq] at h; subst h; exact ⟨.legs, rfl, rfl⟩
            · cases h
        | none =>
          simp only [hs] at h
          split at h
          · simp only [Option.some.injEq] at h; subst h; exact ⟨.weapon, rfl, rfl⟩
          · split at h
            · split at h
              · simp only [Option.some.injEq] at h; subst h; exact ⟨.head, rfl, rfl⟩
              · split at h
                · simp only [Option.some.injEq] at h; subst h; exact ⟨.chest, rfl, rfl⟩
                · split at h
                  · simp only [Option.some.injEq] at h; subst h; exact ⟨.arms, rfl, rfl⟩
                  · split at h
                    · simp only [Option.some.injEq] at h; subst h; exact ⟨.legs, rfl, rfl⟩
                    · cases h
            · split at h
              · simp only [Option.some.injEq] at h; subst h; exact ⟨.permanent, rfl, rfl⟩
              · cases h

  · cases h

/-- Helper: `loadoutCanAddDeck` implies `id` is in `p`'s inventory. -/
theorem mem_inventory_of_loadoutCanAddDeck {s : GameState} {p : PlayerId} {id : ObjId}
    (h : loadoutCanAddDeck s p id = true) :
    id ∈ s.zone (.player p .inventory) := by
  unfold loadoutCanAddDeck at h
  split at h
  · assumption
  · cases h

/-- Helper: `canAttackWithWeapon` implies `wid` is an available weapon attack source. -/
theorem mem_weaponCandidates_of_canDeclareWeaponAttack {s : GameState} {p : PlayerId} {wid : ObjId}
    (h : canDeclareWeaponAttack s p wid = true) :
    wid ∈ weaponAttackCandidateIds s p := by
  unfold canDeclareWeaponAttack canAttackWithWeapon at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  grind only

/-- Helper: `canDefendWith` implies `id` is in `defendCandidateIds s p`. -/
theorem mem_defendCandidates_of_canDefendWith {s : GameState} {link : ChainLink}
    {p : PlayerId} {id : ObjId} (h : canDefendWith s link p id = true) :
    id ∈ defendCandidateIds s p := by
  unfold canDefendWith at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-- A card offered through the deck-top permission is in the player's deck. -/
theorem mem_deck_of_deckTopInstantPlay {s : GameState} {p : PlayerId} {id : ObjId}
    (h : id ∈ ((deckTopInstantPlay? s p).map Prod.fst).toList) : id ∈ s.zone (.player p .deck) := by
  unfold deckTopInstantPlay? at h
  cases visible : visibleDeckTopId? s p with
  | none => simp [visible] at h
  | some top =>
    cases granted : deckTopPlayGrant? s p top with
    | none => simp [visible, granted] at h
    | some grant =>
      have equal : id = top := by simpa [visible, granted] using h
      subst id
      unfold visibleDeckTopId? at visible
      exact List.mem_of_head? (Option.filter_eq_some_iff.mp visible).1

/-- A playable card is in the set of cards considered by the priority action enumerator. -/
theorem mem_playCardCandidateIds_of_canPlayCard {s : GameState} {p : PlayerId} {id : ObjId}
    {asInstant : Bool} {mode : MeldMode} (h : canPlayCard s p id asInstant mode = true) :
    id ∈ playCardCandidateIds s p := by
  unfold canPlayCard at h
  dsimp only at h
  split at h
  · rename_i hor
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hor
    simp only [playCardCandidateIds, List.mem_append]
    rcases hor.2 with (((hh | ha) | hb) | hg) | hd
    · exact Or.inl (Or.inl (Or.inl (Or.inl hh)))
    · obtain ⟨origin, found⟩ := Option.isSome_iff_exists.mp ha
      have target : origin.2 = id := by simpa using List.find?_some found
      exact Or.inl (Or.inl (Or.inl (Or.inr
        (List.mem_map.mpr ⟨origin, List.mem_of_find?_eq_some found, target⟩))))
    · simp only [canPlayFromBanished, Bool.and_eq_true, List.contains_iff_mem] at hb
      exact Or.inl (Or.inl (Or.inr hb.1.1))
    · exact Or.inl (Or.inr (List.contains_iff_mem.mp hg.2))
    · right
      cases htop : deckTopInstantPlay? s p with
      | none => simp [htop] at hd
      | some play =>
        have equal : play.1 = id := by simpa [htop] using hd.2
        simp [equal]
  · cases h

/-- Helper: `canPitchCard` implies `id` is in `p`'s hand. -/
theorem mem_hand_of_canPitchCard {s : GameState} {p : PlayerId} {id : ObjId}
    (h : canPitchCard s p id = true) :
    id ∈ s.zone (.player p .hand) := by
  unfold canPitchCard at h
  split at h
  · assumption
  · cases h

/-- Helper: `rollbackPlay` preserves `StepPreserves`. -/
theorem rollbackPlay_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (fallback : List Frame) :
    StepPreserves s (rollbackPlay s fallback) := by
  unfold rollbackPlay
  cases h : s.playRollback with
  | none =>
    dsimp only
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
           GameState.OwnerOk.congr hok rfl rfl,
           GameState.RollbackOk.of_none rfl,
           List.Perm.refl _, rfl⟩
  | some snap =>
    dsimp only
    obtain ⟨hwf', hok', hperm⟩ := hrb snap h
    exact ⟨hwf', hok', GameState.RollbackOk.of_none rfl, hperm, rfl⟩

/-- Helper: moving an element to the back of a list produces a permutation. -/
theorem erase_append_singleton_perm {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α}
    (h : x ∈ l) :
    (l.erase x ++ [x]).Perm l := by
  have h1 : (l.erase x ++ [x]).Perm (x :: l.erase x) := by
    have hc := List.perm_append_comm (l₁ := l.erase x) (l₂ := [x])
    simpa only [List.singleton_append] using hc
  exact h1.trans (List.perm_cons_erase h).symm

/-- Helper: restoring `s.snapshot` into any state with the same `config` yields `s.physIds`. -/
theorem restore_snapshot_physIds (s s1 : GameState) (hc : s1.config = s.config) :
    (s1.restore s.snapshot).physIds = s.physIds := by
  unfold GameState.physIds GameState.zoneIds GameState.playerCount GameState.restore
    GameState.snapshot GameState.zone GameState.obj?
  rw [hc]

/-- Helper: `spendAssetCost` preserves `StepPreserves` (only updates `pools`). -/
theorem spendAssetCost_preserves {s s' : GameState} {p : PlayerId} {cost : AssetCost}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : spendAssetCost s p cost = some s') :
    StepPreserves s s' ∧ s'.playRollback = s.playRollback := by
  unfold spendAssetCost at h
  dsimp only at h
  cases hs : (s.poolOf p).spend cost (cost.resources - (s.poolOf p).resources) with
  | none => rw [hs] at h; cases h
  | some pool' =>
    rw [hs] at h
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨⟨GameState.WF.congr hwf rfl rfl rfl rfl,
             GameState.OwnerOk.congr hok rfl rfl,
             GameState.RollbackOk.preserve hrb rfl rfl (List.Perm.refl _),
             List.Perm.refl _, rfl⟩, rfl⟩

/-- Helper: `moveObj` preserves `StepPreserves` (keeping `playRollback` intact). -/
theorem moveObj_preserves {s s' : GameState} {id id' : ObjId} {dst : Zone} {pos : Pos} {fd : Bool}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : moveObj s id dst pos fd = some (s', id')) :
    StepPreserves s s' := by
  have hmeta := moveObj_config_rollback h
  have hp := moveObj_physIds hwf h
  exact ⟨moveObj_wf hwf h, moveObj_ownerOk hwf hok h,
         GameState.RollbackOk.preserve hrb hmeta.1 hmeta.2 hp, hp, hmeta.1⟩

/-- Helper: updating only metadata/pending fields preserves `StepPreserves`. -/
theorem sameBoard_preserves {s s' : GameState} (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (hc : s'.config = s.config) (ho : s'.objects = s.objects) (hz : s'.zones = s.zones)
    (hn : s'.nextId = s.nextId) (hr : s'.playRollback = s.playRollback) :
    StepPreserves s s' := by
  have hp : s'.physIds = s.physIds := by
    unfold GameState.physIds GameState.zoneIds GameState.playerCount GameState.zone GameState.obj?
    rw [hc, ho, hz]
  have hperm : s'.physIds.Perm s.physIds := by rw [hp]
  exact ⟨GameState.WF.congr hwf hc ho hz hn,
         GameState.OwnerOk.congr hok ho hz,
         GameState.RollbackOk.preserve hrb hc hr hperm,
         hperm, hc⟩

/-- Updating the continuation does not change the board or its rollback snapshot. -/
private theorem StepPreserves.withPending {s s' : GameState}
    (preserved : StepPreserves s s') (pending : List Frame) :
    StepPreserves s { s' with pending } := by
  exact preserved.trans (sameBoard_preserves (s := s') (s' := { s' with pending })
    preserved.wf preserved.ownerOk preserved.rollbackOk rfl rfl rfl rfl rfl)

private theorem queueRuleEventTriggers_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (events : List Event) (fromActionOrActivation : Bool := false)
    (before : Option GameState := none) (source : Option (PlayerId × ObjId) := none)
    (drawFromActionCard : Bool := false) (destroyer : Option PlayerId := none) :
    StepPreserves s (queueRuleEventTriggers s events fromActionOrActivation before source drawFromActionCard destroyer) := by
  unfold queueRuleEventTriggers
  exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

private theorem returnLinkedBanished_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (effect : ContinuousEffect) :
    StepPreserves s (returnLinkedBanished s effect).1 := by
  unfold returnLinkedBanished
  split
  · split
    · dsimp only
      split
      · rename_i moved newId hm
        have preserved := moveObj_preserves hwf hok hrb hm
        exact preserved.trans (queueRuleEventTriggers_preserves preserved.wf preserved.ownerOk
          preserved.rollbackOk _ (before := some s))
      · exact StepPreserves.refl hwf hok hrb
    · exact StepPreserves.refl hwf hok hrb
  · exact StepPreserves.refl hwf hok hrb

private theorem returnLinkedBanishments_preserves : ∀ (effects : List ContinuousEffect) {s : GameState},
    s.WF → s.OwnerOk → s.RollbackOk → StepPreserves s (returnLinkedBanishments s effects).1
  | [], _, hwf, hok, hrb => StepPreserves.refl hwf hok hrb
  | effect :: rest, _, hwf, hok, hrb =>
    let preserved := returnLinkedBanished_preserves hwf hok hrb effect
    preserved.trans (returnLinkedBanishments_preserves rest preserved.wf preserved.ownerOk preserved.rollbackOk)

/-- Automatic returns preserve ownership, physical card identity, and rollback invariants. -/
theorem settleTemporaryBanishments_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) : StepPreserves s (settleTemporaryBanishments s).1 := by
  unfold settleTemporaryBanishments
  split
  · exact StepPreserves.refl hwf hok hrb
  · let pending := s.activeEffects.partition fun effect =>
      effect.op == .returnBanishedWhenSourceLeaves && !(s.locate effect.source).any Zone.isArena
    have kept : StepPreserves s { s with activeEffects := pending.2 } :=
      sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    have returned := returnLinkedBanishments_preserves pending.1 kept.wf kept.ownerOk kept.rollbackOk
    exact kept.trans (returned.withPending _)

private theorem queueCardTriggers_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (candidates : List (PendingTrigger × Bool)) :
    StepPreserves s (queueCardTriggers s candidates) :=
  sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

private theorem pending_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) (pending : List Frame) :
    StepPreserves s { s with pending } :=
  sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

set_option maxHeartbeats 1000000 in
private theorem payActivationCostsAfterArsenal_preserves {s paid : GameState}
    {payment : ActivationPayment} {events : List Event} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (h : payActivationCostsAfterArsenal s payment = some (paid, events)) :
    StepPreserves s paid := by
  unfold payActivationCostsAfterArsenal at h
  split at h
  · rename_i token _
    obtain ⟨controller, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · cases h
    · cases h
      let count := tokenCreationCount s controller token 1 (some controller)
      let costEvents := List.replicate ((createTokens s controller token count).nextId - s.nextId)
        (Event.tokenCreated controller controller token)
      have hc := createTokens_meta controller token count s
      have hp := createTokens_physIds controller token count hwf
      have created : StepPreserves s (createTokens s controller token count) :=
        ⟨createTokens_wf controller token count hwf, createTokens_ownerOk controller token count hwf hok,
          GameState.RollbackOk.preserve hrb hc.1 hc.2 hp, hp, hc.1⟩
      exact created.trans (queueRuleEventTriggers_preserves created.wf created.ownerOk created.rollbackOk costEvents
        (before := some s))
  · split at h
    · rename_i p id _
      split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        let expose := fun obj : Object => { obj with faceDown := false }
        have hw := updateSingleObject_wf hwf id expose
        have ho := updateSingleObject_ownerOk hok id (f := expose) (fun _ => rfl)
        have hp := updateSingleObject_physIds s id (f := expose) (fun _ => rfl)
        have hm := updateSingleObject_meta s id expose
        have hperm : (updateSingleObject s id expose).physIds.Perm s.physIds := by rw [hp]
        exact ⟨hw, ho, GameState.RollbackOk.preserve hrb hm.1 hm.2 hperm, hperm, hm.1⟩
      · cases h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · cases h
        · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          let expose := fun obj : Object => { obj with faceDown := false }
          have hw := updateSingleObject_wf hwf payment.source expose
          have ho := updateSingleObject_ownerOk hok payment.source (f := expose) (fun _ => rfl)
          have hp := updateSingleObject_physIds s payment.source (f := expose) (fun _ => rfl)
          have hm := updateSingleObject_meta s payment.source expose
          have hperm : (updateSingleObject s payment.source expose).physIds.Perm s.physIds := by rw [hp]
          exact ⟨hw, ho, GameState.RollbackOk.preserve hrb hm.1 hm.2 hperm, hperm, hm.1⟩
      · split at h
        · rename_i player _
          let banished := banishManyObjs s player false [payment.source]
          change (if banished.2.isEmpty then none else
            some (queueRuleEventTriggers banished.1 banished.2 (before := some s), banished.2)) =
              some (paid, events) at h
          split at h
          · cases h
          · cases h
            obtain ⟨hw, ho, hp, hc, hr⟩ := banishManyObjs_inv player false [payment.source] hwf hok
            let moved : StepPreserves s banished.1 :=
              ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
            exact moved.trans (queueRuleEventTriggers_preserves moved.wf moved.ownerOk moved.rollbackOk
              banished.2 (before := some s))
        · split at h
          · rename_i p _
            let movedFromHand := payHandSource s p payment.source payment.banishHandSource
            change (if movedFromHand.2.isEmpty then none else some (queueRuleEventTriggers movedFromHand.1 movedFromHand.2
              (before := some s),
              movedFromHand.2)) = some (paid, events) at h
            split at h
            · cases h
            · cases h
              have invariant : movedFromHand.1.WF ∧ movedFromHand.1.OwnerOk ∧ movedFromHand.1.physIds.Perm s.physIds ∧
                  movedFromHand.1.config = s.config ∧ movedFromHand.1.playRollback = s.playRollback := by
                let selected := (s.zone (.player p .hand)).filter (· == payment.source)
                dsimp only [movedFromHand, payHandSource]
                split
                · exact banishManyObjs_inv p false selected hwf hok
                · exact discardManyObjs_inv p selected hwf hok
              obtain ⟨hw, ho, hp, hc, hr⟩ := invariant
              have moved : StepPreserves s movedFromHand.1 :=
                ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
              exact moved.trans (queueRuleEventTriggers_preserves moved.wf moved.ownerOk moved.rollbackOk movedFromHand.2
                (before := some s))
          · split at h
            · cases hrem : payment.counterRemoval with
              | none =>
                simp only [hrem] at h
                split at h
                · cases h
                  exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
                · rename_i kind n _
                  cases h
                  let add := fun obj : Object => obj.addCounterVal kind n
                  have hw := updateSingleObject_wf hwf payment.source add
                  have ho := updateSingleObject_ownerOk hok payment.source (Object.addCounterVal_owner · kind n)
                  have hp := updateSingleObject_physIds s payment.source (Object.addCounterVal_kind · kind n)
                  have hm := updateSingleObject_meta s payment.source add
                  have hperm : (updateSingleObject s payment.source add).physIds.Perm s.physIds := by rw [hp]
                  exact ⟨hw, ho, GameState.RollbackOk.preserve hrb hm.1 hm.2 hperm, hperm, hm.1⟩
              | some removal =>
                obtain ⟨id, kind, n⟩ := removal
                simp only [hrem] at h
                split at h
                · cases h
                  let f := fun o : Object => o.removeCounterVal kind n
                  have hw := updateSingleObject_wf hwf id f
                  have ho := updateSingleObject_ownerOk hok id (Object.removeCounterVal_owner · kind n)
                  have hp := updateSingleObject_physIds s id (Object.removeCounterVal_kind · kind n)
                  have hm := updateSingleObject_meta s id f
                  have hperm : (updateSingleObject s id f).physIds.Perm s.physIds := by rw [hp]
                  have updated : StepPreserves s (updateSingleObject s id f) :=
                    ⟨hw, ho, GameState.RollbackOk.preserve hrb hm.1 hm.2 hperm, hperm, hm.1⟩
                  exact updated.trans (queueRuleEventTriggers_preserves updated.wf updated.ownerOk
                    updated.rollbackOk (counterRemovalEvents s id kind n))
                · cases h
            · obtain ⟨⟨moved, spent⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
              cases h
              have hp := moveObj_preserves hwf hok hrb hm
              exact hp.trans (sameBoard_preserves hp.wf hp.ownerOk hp.rollbackOk rfl rfl rfl rfl rfl)

private theorem payActivationSourceCosts_preserves {s paid : GameState}
    {payment : ActivationPayment} {events : List Event} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (h : payActivationSourceCosts s payment = some (paid, events)) :
    StepPreserves s paid := by
  unfold payActivationSourceCosts at h
  split at h
  · split at h
    · cases h
    · obtain ⟨⟨_, _⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨_, _⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have moved := moveObj_preserves hwf hok hrb hm
      exact moved.trans (payActivationCostsAfterArsenal_preserves moved.wf moved.ownerOk moved.rollbackOk hs)
  · exact payActivationCostsAfterArsenal_preserves hwf hok hrb h

private theorem payActivationTaps_preserves (taps : List (PlayerId × ObjId × Bool))
    {s paid : GameState} {events : List Event} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (h : payActivationTaps s taps = some (paid, events)) :
    StepPreserves s paid := by
  induction taps generalizing s paid events with
  | nil =>
    cases h
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  | cons tap rest ih =>
    obtain ⟨player, id, tapped⟩ := tap
    simp only [payActivationTaps] at h
    obtain ⟨changed, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨spent, spentEvents⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold payActivationTapCost at ht
    split at ht
    · cases ht
      let change (object : Object) : Object := { object with tapped }
      have hWf := updateSingleObject_wf hwf id change
      have hOwner := updateSingleObject_ownerOk hok id (f := change) (fun _ => rfl)
      have ⟨hConfig, hRollback⟩ := updateSingleObject_meta s id change
      have hPerm : (updateSingleObject s id change).physIds.Perm s.physIds := by
        rw [updateSingleObject_physIds s id (f := change) (fun _ => rfl)]
      have hNext : StepPreserves s (updateSingleObject s id change) :=
        ⟨hWf, hOwner, GameState.RollbackOk.preserve hrb hConfig hRollback hPerm, hPerm, hConfig⟩
      exact hNext.trans (ih hWf hOwner hNext.rollbackOk hs)
    · cases ht

private theorem payActivationSource_preserves {s paid : GameState}
    {payment : ActivationPayment} {events : List Event} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (h : payActivationSource s payment = some (paid, events)) :
    StepPreserves s paid := by
  unfold payActivationSource at h
  obtain ⟨⟨changed, tapEvents⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨spent, paidEvents⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have before := payActivationTaps_preserves payment.tapTargets hwf hok hrb ht
  exact before.trans (payActivationSourceCosts_preserves before.wf before.ownerOk before.rollbackOk hs)

set_option maxHeartbeats 12000000 in
private theorem finishPaidPlay_preserves_board {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (p : PlayerId) (layerId : ObjId) (fromArsenal : Bool) (modeIdx : Option Nat) (rest : List Frame)
    (discarded : Option CardFace := none) (revealedHandCost : Bool := false) (discardEvents : List Event := [])
    (boostPaid : Option Bool := none) (boostBanished : List CardFace := []) :
    StepPreserves s (finishPaidPlay s p layerId fromArsenal modeIdx rest discarded boostPaid boostBanished
      (revealedHandCost := revealedHandCost) (discardEvents := discardEvents)) := by
  let paid := finishPaidPlay s p layerId fromArsenal modeIdx rest discarded boostPaid boostBanished
    (revealedHandCost := revealedHandCost) (discardEvents := discardEvents)
  change StepPreserves s paid
  have hconfig : paid.config = s.config := rfl
  have hobjects : paid.objects = s.objects := rfl
  have hzones : paid.zones = s.zones := rfl
  have hzone : paid.zone = s.zone := funext fun zone => by simp only [GameState.zone, hzones]
  have hnext : paid.nextId = s.nextId := rfl
  have hrollback : paid.playRollback = none := rfl
  have hphys : paid.physIds = s.physIds := by
    simp only [GameState.physIds, GameState.zoneIds, GameState.playerCount, GameState.obj?,
      hconfig, hzone, hobjects]
  have hperm : paid.physIds.Perm s.physIds := by rw [hphys]
  exact ⟨GameState.WF.congr hwf hconfig hobjects hzones hnext, GameState.OwnerOk.congr hok hobjects hzones,
    GameState.RollbackOk.of_none hrollback, hperm, hconfig⟩

set_option maxHeartbeats 800000 in
private theorem finishBoostedPlay_preserves {s s' : GameState} {p : PlayerId} {layerId : ObjId}
    {fromArsenal : Bool} {modeIdx : Option Nat} {rest : List Frame} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk)
    (h : finishBoostedPlay s p layerId fromArsenal modeIdx rest = (s', es)) :
    StepPreserves s s' := by
  have heq : (finishBoostedPlay s p layerId fromArsenal modeIdx rest).1 = s' := congrArg Prod.fst h
  subst s'
  let count := ((s.layerMeta.get? layerId.n).map (·.boostsChosen)).getD 0
  let paid := payDeclaredBoosts p layerId count s
  obtain ⟨wf, owner, ids, config, _⟩ := payDeclaredBoosts_inv p layerId count hwf hok
  change StepPreserves s (finishPaidPlay paid.state p layerId fromArsenal modeIdx rest none paid.paid paid.faces)
  have finished := finishPaidPlay_preserves_board (s := paid.state) wf owner p layerId fromArsenal modeIdx rest
    (boostPaid := paid.paid) (boostBanished := paid.faces)
  exact ⟨finished.wf, finished.ownerOk, finished.rollbackOk, finished.physIds.trans ids,
    finished.config.trans config⟩

set_option maxHeartbeats 1000000 in
private theorem destroySelectedCostPermanents_preserves {s s' : GameState}
    {p : PlayerId} {filter : CardFilter} {count : Nat} {selected : List ObjId}
    {events : List Event} {allowReplaced : Bool}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : destroySelectedCostPermanents s p filter count selected allowReplaced = some (s', events)) :
    StepPreserves s s' := by
  obtain ⟨wf, owner, ids, config, rollback⟩ := destroySelectedCostPermanents_inv hwf hok h
  exact ⟨wf, owner, GameState.RollbackOk.preserve hrb config rollback ids, ids, config⟩

set_option maxHeartbeats 1000000 in
private theorem payActivationPermanents_preserves {s s' : GameState}
    {p : PlayerId} {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : payActivationPermanents s p layerId payment = some (s', events)) :
    StepPreserves s s' := by
  unfold payActivationPermanents at h
  split at h
  · rename_i id _
    split at h
    · cases h
    · let spent := if payment.subcardPaymentBanishes then banishManyObjs s p false [id]
          else destroyManyObjs s [id]
      let paidCost := paidActivationSubcardCost p id payment.subcardPaymentBanishes spent.2
      change (if !paidCost then none
        else some (queueRuleEventTriggers spent.1 spent.2 (before := some s) (destroyer := some p), spent.2)) = some (s', events) at h
      by_cases failed : (!paidCost) = true
      · simp only [failed, ↓reduceIte] at h
        cases h
      · simp only [failed] at h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
        have preserved : StepPreserves s spent.1 := by
          have fields : spent.1.WF ∧ spent.1.OwnerOk ∧ spent.1.physIds.Perm s.physIds ∧
              spent.1.config = s.config ∧ spent.1.playRollback = s.playRollback := by
            unfold spent
            split
            · exact banishManyObjs_inv p false [id] hwf hok
            · exact destroyManyObjs_inv [id] hwf hok
          obtain ⟨wf, owner, ids, config, rollback⟩ := fields
          exact ⟨wf, owner, GameState.RollbackOk.preserve hrb config rollback ids, ids, config⟩
        exact preserved.trans
          (queueRuleEventTriggers_preserves preserved.wf preserved.ownerOk preserved.rollbackOk spent.2 (before := some s) (destroyer := some p))
  ·
    split at h
    · cases h
      exact StepPreserves.refl hwf hok hrb
    · obtain ⟨selected, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨destroyed, spent⟩, hpay, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      have paid := destroySelectedCostPermanents_preserves hwf hok hrb hpay
      let cures := if payment.cureController.isSome then curedEvents s destroyed selected else []
      have queued : StepPreserves destroyed
          (queueRuleEventTriggers destroyed (spent ++ cures) (before := some s) (destroyer := some p)) :=
        queueRuleEventTriggers_preserves paid.wf paid.ownerOk paid.rollbackOk (spent ++ cures)
          (before := some s) (destroyer := some p)
      exact paid.trans queued

set_option maxHeartbeats 1200000 in
private theorem payActivationSingleHand_preserves {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : payActivationSingleHand s p layerId payment = some (s', events)) :
    StepPreserves s s' := by
  cases hdestination : payment.handDestination with
  | none =>
    unfold payActivationSingleHand at h
    rw [hdestination] at h
    dsimp only at h
    cases h
    exact StepPreserves.refl hwf hok hrb
  | some destination =>
    unfold payActivationSingleHand at h
    rw [hdestination] at h
    dsimp only at h
    obtain ⟨info, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨id, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · split at h
      · have heq := congrArg Prod.fst (Option.some.inj h)
        dsimp only at heq
        subst s'
        obtain ⟨hw, ho, hphys, hcfg, hr⟩ := discardManyObjs_inv p [id] hwf hok
        let paid := discardManyObjs s p [id]
        have paidOk : StepPreserves s paid.1 :=
          ⟨hw, ho, GameState.RollbackOk.preserve hrb hcfg hr hphys, hphys, hcfg⟩
        let recorded := { paid.1 with
          layerMeta := paid.1.layerMeta.insert layerId.n { info with activationHandCard := none } }
        have recordedOk : StepPreserves paid.1 recorded :=
          sameBoard_preserves paidOk.wf paidOk.ownerOk paidOk.rollbackOk rfl rfl rfl rfl rfl
        exact paidOk.trans (recordedOk.trans (queueRuleEventTriggers_preserves
          recordedOk.wf recordedOk.ownerOk recordedOk.rollbackOk paid.2 (before := some s)))
      · split at h
        · obtain ⟨⟨moved, current⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
          have eq := congrArg Prod.fst (Option.some.inj h)
          dsimp only at eq
          subst s'
          have movedOk := moveObj_preserves hwf hok hrb hm
          let paid := { moved with
            layerMeta := moved.layerMeta.insert layerId.n { info with activationHandCard := none }
            chargedThisTurn := p :: moved.chargedThisTurn }
          have paidOk : StepPreserves moved paid :=
            sameBoard_preserves movedOk.wf movedOk.ownerOk movedOk.rollbackOk rfl rfl rfl rfl rfl
          let chargeEvents := [Event.moved id current (.player p .hand) (soulEntryDestination s id p), .charged p current]
          exact movedOk.trans (paidOk.trans (queueRuleEventTriggers_preserves
            paidOk.wf paidOk.ownerOk paidOk.rollbackOk chargeEvents (before := some s)))
        · obtain ⟨⟨moved, current⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
          have eq := congrArg Prod.fst (Option.some.inj h)
          dsimp only at eq
          subst s'
          have before := moveObj_preserves hwf hok hrb hm
          exact ⟨GameState.WF.congr before.wf rfl rfl rfl rfl,
            GameState.OwnerOk.congr before.ownerOk rfl rfl,
            before.rollbackOk, before.physIds, before.config⟩

private theorem payActivationHand_preserves {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : payActivationHand s p layerId payment = some (s', events)) :
    StepPreserves s s' := by
  unfold payActivationHand at h
  cases hc : payment.discardHandCost with
  | none => exact payActivationSingleHand_preserves hwf hok hrb (by simpa only [hc] using h)
  | some cost =>
    obtain ⟨filter, count⟩ := cost
    simp only [hc] at h
    split at h
    · cases h
    · have heq := congrArg Prod.fst (Option.some.inj h)
      dsimp only at heq
      subst s'
      let paid := discardManyObjs s p (selectedActivationCostCards s p layerId)
      obtain ⟨hw, ho, hp, hcfg, hr⟩ := discardManyObjs_inv p (selectedActivationCostCards s p layerId) hwf hok
      have paymentOk : StepPreserves s paid.1 :=
        ⟨hw, ho, GameState.RollbackOk.preserve hrb hcfg hr hp, hp, hcfg⟩
      exact paymentOk.trans (queueRuleEventTriggers_preserves hw ho paymentOk.rollbackOk paid.2
        (before := some s))

private theorem payActivationHeldCards_preserves {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : payActivationHeldCards s p layerId payment = some (s', events)) :
    StepPreserves s s' := by
  unfold payActivationHeldCards at h
  cases hc : payment.bottomHeldCardCost with
  | none => exact payActivationHand_preserves hwf hok hrb (by simpa only [hc] using h)
  | some count =>
    simp only [hc] at h
    split at h
    · cases h
    · split at h
      · cases h
      · have heq := congrArg Prod.fst (Option.some.inj h)
        dsimp only at heq
        subst s'
        let selected := selectedActivationCostCards s p layerId
        let deck : Zone := .player p .deck
        let paid := moveManyObjs s selected deck .bottom true
        obtain ⟨hw, ho, hp, hcfg, hr⟩ := moveManyObjs_inv deck .bottom true selected hwf hok
        have paymentOk : StepPreserves s paid.1 :=
          ⟨hw, ho, GameState.RollbackOk.preserve hrb hcfg hr hp, hp, hcfg⟩
        exact paymentOk.trans (queueRuleEventTriggers_preserves hw ho paymentOk.rollbackOk paid.2
          (before := some s))

private theorem payActivationCards_preserves {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : payActivationCards s p layerId payment = some (s', events)) :
    StepPreserves s s' := by
  unfold payActivationCards at h
  cases hc : activationBanishGroups s p payment with
  | none => exact payActivationHeldCards_preserves hwf hok hrb (by simpa only [hc] using h)
  | some count =>
    simp only [hc] at h
    split at h
    · cases h
    · split at h
      · cases h
      · have heq := congrArg Prod.fst (Option.some.inj h)
        dsimp only at heq
        subst s'
        let selected := selectedActivationCostCards s p layerId
        let paid := banishManyObjs s p false selected
        obtain ⟨hw, ho, hp, hcfg, hr⟩ := banishManyObjs_inv p false selected hwf hok
        have paymentOk : StepPreserves s paid.1 :=
          ⟨hw, ho, GameState.RollbackOk.preserve hrb hcfg hr hp, hp, hcfg⟩
        exact paymentOk.trans (queueRuleEventTriggers_preserves hw ho paymentOk.rollbackOk paid.2
          (before := some s))

private theorem payActivationPermanentBanishment_preserves {s s' : GameState}
    {p : PlayerId} {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : payActivationPermanentBanishment s p layerId payment = some (s', events)) :
    StepPreserves s s' := by
  unfold payActivationPermanentBanishment at h
  cases reservation : payment.banishPermanent with
  | none =>
    simp only [reservation, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact StepPreserves.refl hwf hok hrb
  | some selected =>
    simp only [reservation] at h
    split at h
    · cases h
    · obtain ⟨current, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      let paid := banishManyObjs s p false [selected.object]
      obtain ⟨wf, owner, ids, config, rollback⟩ := banishManyObjs_inv p false [selected.object] hwf hok
      have moved : StepPreserves s paid.1 :=
        ⟨wf, owner, GameState.RollbackOk.preserve hrb config rollback ids, ids, config⟩
      let retained := (s.obj? selected.object).any (·.kind.isCard)
      let state := if retained then paid.1 else removeNonPhysObj paid.1 current
      have cleaned : StepPreserves paid.1 state := by
        unfold state
        split
        · exact StepPreserves.refl moved.wf moved.ownerOk moved.rollbackOk
        · have metaInfo := removeNonPhysObj_meta paid.1 current
          have cards := removeNonPhysObj_physIds moved.wf current
          exact ⟨removeNonPhysObj_wf moved.wf current, removeNonPhysObj_ownerOk moved.ownerOk current,
            GameState.RollbackOk.preserve moved.rollbackOk metaInfo.1 metaInfo.2 cards, cards, metaInfo.1⟩
      let events := if retained then paid.2 else paid.2.filter fun
        | .banished .. => false
        | _ => true
      let metadata := state.layerMeta.getD layerId.n { controller := p }
      let body : Option Effect := match metadata.triggerEffect with
        | some (.prim (.transform (.returnActivationBanishedPermanent counter))) =>
          some (if retained then .prim (.putCrankPermanent current p (some counter)) else .nop)
        | other => other
      let bound := { state with layerMeta := state.layerMeta.insert layerId.n { metadata with triggerEffect := body } }
      have paymentOk : StepPreserves state bound :=
        sameBoard_preserves cleaned.wf cleaned.ownerOk cleaned.rollbackOk rfl rfl rfl rfl rfl
      exact moved.trans (cleaned.trans (paymentOk.trans
        (queueRuleEventTriggers_preserves paymentOk.wf paymentOk.ownerOk paymentOk.rollbackOk events
          (before := some s))))

set_option maxHeartbeats 4000000 in
private theorem finishPaidActivation_preserves {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {rest : List Frame} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : finishPaidActivation s p layerId payment rest = some (s', es)) : StepPreserves s s' := by
  unfold finishPaidActivation at h
  obtain ⟨⟨handPaid, handEvents⟩, hhand, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨sourcePaid, sourceEvents⟩, hsource, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨destroyed, spent⟩, hpay, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨committed, _⟩, hbanish, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h, -⟩ := h
  have hand := payActivationCards_preserves hwf hok hrb hhand
  have first := hand.trans (payActivationSource_preserves hand.wf hand.ownerOk hand.rollbackOk hsource)
  have destroyedOk := first.trans (payActivationPermanents_preserves first.wf first.ownerOk first.rollbackOk hpay)
  have hc := destroyedOk.trans
    (payActivationPermanentBanishment_preserves destroyedOk.wf destroyedOk.ownerOk destroyedOk.rollbackOk hbanish)
  let concealed := concealActivationBanishment committed p payment
  have concealedOk : StepPreserves committed concealed := by
    unfold concealed concealActivationBanishment
    split
    · obtain ⟨hw, ho, ids, config, rollback⟩ :=
        concealCards_inv (committed.faceUpBanishedContents p) hc.wf hc.ownerOk
      let perm := List.Perm.of_eq ids
      exact ⟨hw, ho, GameState.RollbackOk.preserve hc.rollbackOk config rollback perm, perm, config⟩
    · exact sameBoard_preserves hc.wf hc.ownerOk hc.rollbackOk rfl rfl rfl rfl rfl
  let paid := recordPaidActivationUse s concealed p payment sourceEvents
  have hp : StepPreserves s paid :=
    hc.trans (concealedOk.trans (sameBoard_preserves concealedOk.wf concealedOk.ownerOk
      concealedOk.rollbackOk rfl rfl rfl rfl rfl))
  let uses := if payment.tracksTurnUsage then (payment.source, payment.index) :: paid.activatedThisTurn
    else paid.activatedThisTurn
  let base := { paid with activatedThisTurn := uses }
  have hb : StepPreserves paid base :=
    sameBoard_preserves hp.wf hp.ownerOk hp.rollbackOk rfl rfl rfl rfl rfl
  have ha := finishPaidPlay_preserves_board hb.wf hb.ownerOk p layerId false none (dropPendingClose rest)
  have hi := finishPaidPlay_preserves_board hp.wf hp.ownerOk p layerId false none rest
  change finalizePaidActivation s sourcePaid paid p layerId payment rest = s' at h
  simp only [finalizePaidActivation] at h
  split at h
  · split at h
    · subst s'
      exact hp.trans (hb.trans (ha.trans
        (sameBoard_preserves ha.wf ha.ownerOk ha.rollbackOk rfl rfl rfl rfl rfl)))
    · subst s'
      exact hp.trans (hb.trans ha)
  · split at h
    · subst s'
      exact hp.trans hi
    · subst s'
      let info := paid.layerMeta.getD layerId.n { controller := p }
      let pitch := some (payment.index, info.pitchedForPlay)
      let candidates := paidActivationTriggers paid p (some payment.source) (s.objectFace? payment.source) pitch ++
        opposingAttackReactionTriggers paid p payment.isAttackReaction ++
        linkReactionPaymentTriggers paid p payment.isAttackReaction payment.isDefenseReaction
      have queued := queueCardTriggers_preserves hp.wf hp.ownerOk hp.rollbackOk candidates
      exact hp.trans (queued.trans ⟨
        GameState.WF.congr queued.wf rfl rfl rfl rfl,
        GameState.OwnerOk.congr queued.ownerOk rfl rfl, GameState.RollbackOk.of_none rfl,
        List.Perm.refl _, rfl⟩)

private theorem startActivation_preserves {s s' : GameState} {p : PlayerId}
    {source : ObjId} {index : Nat} {target secondTarget : Option ObjId} {rest : List Frame} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk)
    (h : startActivation s p source index target rest secondTarget = some (s', es)) : StepPreserves s s' := by
  unfold startActivation at h
  obtain ⟨plan, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨stacked, layerId⟩, hadd, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have configOfAdd (object : Object) (added : addObject s .stack object = some (stacked, layerId)) :
      stacked.config = s.config := by
    unfold addObject at added
    split at added <;> cases added <;> rfl
  have hcfg : stacked.config = s.config := configOfAdd _ hadd
  have hwf' := addObject_wf hwf hadd
  have hok' := addObject_ownerOk hwf hok hadd
  have hperm := addObject_physIds hwf (by dsimp only; split <;> rfl) hadd
  refine ⟨GameState.WF.congr hwf' rfl rfl rfl rfl,
    GameState.OwnerOk.congr hok' rfl rfl, ?_, hperm, hcfg⟩
  intro snap hs
  simp only [Option.some.injEq] at hs
  subst snap
  refine ⟨GameState.WF.congr hwf hcfg rfl rfl rfl,
    GameState.OwnerOk.congr hok rfl rfl, ?_⟩
  change (stacked.restore s.snapshot).physIds.Perm stacked.physIds
  rw [restore_snapshot_physIds s stacked hcfg]
  exact hperm.symm

private theorem applySelectionEntryCounter_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (events : List Event) (search : Option DeckSearchChoice) :
    StepPreserves s (applySelectionEntryCounter s events search) := by
  unfold applySelectionEntryCounter
  split
  · exact StepPreserves.refl hwf hok hrb
  · rename_i kind _
    dsimp only
    split
    · exact StepPreserves.refl hwf hok hrb
    · rename_i id _
      let add := fun obj : Object => obj.addCounterVal kind 1
      have hm := updateSingleObject_meta s id add
      have hp := updateSingleObject_physIds s id (fun obj => Object.addCounterVal_kind obj kind 1)
      have hperm : (updateSingleObject s id add).physIds.Perm s.physIds := by rw [hp]
      exact ⟨updateSingleObject_wf hwf id add,
        updateSingleObject_ownerOk hok id (fun obj => Object.addCounterVal_owner obj kind 1),
        GameState.RollbackOk.preserve hrb hm.1 hm.2 hperm, hperm, hm.1⟩

private theorem finishShuffleSelection_preserves {s state : GameState}
    (hwf : state.WF) (hok : state.OwnerOk) (hrb : state.RollbackOk)
    (events : List Event) (p : PlayerId) (selected : List ObjId) (drawSame : Bool)
    (search : Option DeckSearchChoice) (rest : List Frame) :
    StepPreserves state (finishShuffleSelection s state events p selected drawSame search rest).1 := by
  unfold finishShuffleSelection queueRuleEventTriggers
  exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

set_option maxHeartbeats 1000000 in
private theorem confirmShuffleCards_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (p : PlayerId) (selected : List ObjId) (drawSame : Bool)
    (search : Option DeckSearchChoice) (rest : List Frame) :
    StepPreserves s (confirmShuffleCards s p selected drawSame search rest).1 := by
  let movers := allowedShuffleMovers s p search selected
  let destination := (search.map (·.destination)).getD (.player p .deck)
  let position := shuffleSelectionPosition search
  let faceDown := search.any (·.moveFaceDown)
  let moved := moveManyObjs s movers destination position faceDown
  obtain ⟨hw, ho, hp, hc, hr⟩ := moveManyObjs_inv destination position faceDown movers hwf hok
  have hMoved : StepPreserves s moved.1 :=
    ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
  let entered := applySelectionEntryCounter moved.1 moved.2 search
  have hEntered : StepPreserves moved.1 entered :=
    applySelectionEntryCounter_preserves hMoved.wf hMoved.ownerOk hMoved.rollbackOk moved.2 search
  exact hMoved.trans (hEntered.trans
    (finishShuffleSelection_preserves hEntered.wf hEntered.ownerOk hEntered.rollbackOk
      moved.2 p selected drawSame search rest))

private theorem placeEquipmentDefender_preserves {s moved : GameState} {src id : ObjId}
    {origin : Zone} {events : List Event} (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : placeEquipmentDefender s src origin = some (moved, id, events)) : StepPreserves s moved := by
  unfold placeEquipmentDefender at h
  split at h
  · cases h
    exact StepPreserves.refl hwf hok hrb
  · cases hm : moveObj s src .combatChain .top false with
    | none => simp [hm] at h
    | some placed =>
      obtain ⟨board, current⟩ := placed
      simp only [hm] at h
      cases h
      exact moveObj_preserves hwf hok hrb hm

private theorem placeSourceEquipmentDefense_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) (ctrl : PlayerId) (source : ObjId)
    (recipient : Option AttackTarget) (next : List Frame) :
    StepPreserves s (placeSourceEquipmentDefense s ctrl source recipient next).1 := by
  unfold placeSourceEquipmentDefense
  split
  · exact pending_preserves hwf hok hrb _
  · split
    · exact pending_preserves hwf hok hrb _
    · rename_i hplace
      have placed := placeEquipmentDefender_preserves hwf hok hrb hplace
      exact placed.trans (sameBoard_preserves placed.wf placed.ownerOk placed.rollbackOk rfl rfl rfl rfl rfl)

private theorem finishOrChooseDefendingRecipients_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) (p : PlayerId) (selected : List ObjId)
    (drawSame : Bool) (search : Option DeckSearchChoice) (rest : List Frame) :
    StepPreserves s (finishOrChooseDefendingRecipients s p selected drawSame search rest).1 := by
  unfold finishOrChooseDefendingRecipients
  split
  · rename_i link _
    split
    · exact confirmShuffleCards_preserves hwf hok hrb _ _ _ _ _
    · dsimp only
      cases defendingRecipientCandidates s link with
      | nil => exact confirmShuffleCards_preserves hwf hok hrb _ _ _ _ _
      | cons target remaining =>
        cases remaining with
        | nil => exact confirmShuffleCards_preserves hwf hok hrb _ _ _ _ _
        | cons next others => exact pending_preserves hwf hok hrb _
  · exact confirmShuffleCards_preserves hwf hok hrb _ _ _ _ _

private theorem stackPendingTrigger_preserves {s s' : GameState} {p : PlayerId}
    {trig : PendingTrigger} {hero : Option PlayerId} {equipment secondTarget : Option ObjId}
    {targets : List ObjId} {rem : List PlayerId} {rest : List Frame} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : stackPendingTrigger s p trig hero equipment targets rem rest secondTarget = some (s', es)) :
    StepPreserves s s' := by
  unfold stackPendingTrigger at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  · rename_i added hadd
    rcases added with ⟨s1, lid⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    have hcfg : s1.config = s.config ∧ s1.playRollback = s.playRollback := by
      unfold addObject at hadd
      split at hadd
      · dsimp only at hadd; simp only [Option.some.injEq, Prod.mk.injEq] at hadd
        obtain ⟨rfl, rfl⟩ := hadd; exact ⟨rfl, rfl⟩
      · cases hadd
    have hwf1 := addObject_wf hwf hadd
    have hok1 := addObject_ownerOk hwf hok hadd
    have hperm : s1.physIds.Perm s.physIds := addObject_physIds hwf rfl hadd
    exact ⟨GameState.WF.congr hwf1 rfl rfl rfl rfl,
           GameState.OwnerOk.congr hok1 rfl rfl,
           GameState.RollbackOk.preserve hrb hcfg.1 hcfg.2 hperm,
           hperm, hcfg.1⟩

private theorem finishQueuedDefenseTriggers_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) (rest : List Frame) :
    StepPreserves s (finishQueuedDefenseTriggers s rest) := by
  unfold finishQueuedDefenseTriggers
  dsimp only
  cases implicitDefenseTrigger? s with
  | none => exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  | some trigger =>
    cases h : stackPendingTrigger s trigger.controller trigger none none [] [] rest with
    | none =>
      simp only [h, Option.map, Option.getD]
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    | some result =>
      rcases result with ⟨next, events⟩
      simp only [h, Option.map, Option.getD]
      exact stackPendingTrigger_preserves hwf hok hrb h

private theorem queueDeclaredDefenseEvents_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (queueDeclaredDefenseEvents s) := by
  unfold queueDeclaredDefenseEvents queueCombatStateTriggers queueCardTriggers
  exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

private theorem finishDefendDeclarations_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) (rest : List Frame) :
    StepPreserves s (finishDefendDeclarations s rest) := by
  have queued := queueDeclaredDefenseEvents_preserves hwf hok hrb
  exact queued.trans (finishQueuedDefenseTriggers_preserves queued.wf queued.ownerOk queued.rollbackOk _)

private theorem finishFusionPayment_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (p : PlayerId) (fusion : FusionSelection) (selected : List ObjId)
    (rest : List Frame) : StepPreserves s (finishFusionPayment s p fusion selected rest).1 := by
  let prior := s.layerMeta.getD fusion.layer.n { controller := p }
  let tags := ((fusion.selectedMaterials selected).flatMap Prod.snd).eraseDups
  let paid := { prior with additionalCostPaid := true, fusedTalents := tags, fusionRequirement := none }
  let records := { s with layerMeta := s.layerMeta.insert fusion.layer.n paid }
  let events := selected.reverse.filterMap fun id =>
    (s.cardDefOf? id).map (fun card => Event.revealed p id card.id)
  let queued := queueCardTriggers records (compoundRevealTriggers s events)
  change StepPreserves s (finishPaidPlay queued p fusion.layer fusion.fromArsenal fusion.modeIndex rest)
  have recorded : StepPreserves s queued := sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  exact recorded.trans (finishPaidPlay_preserves_board recorded.wf recorded.ownerOk
    p fusion.layer fusion.fromArsenal fusion.modeIndex rest)

private theorem finishPowerRevealPayment_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (p : PlayerId) (payment : PowerRevealSelection) (selected : List ObjId)
    (rest : List Frame) : StepPreserves s (finishPowerRevealPayment s p payment selected rest).1 := by
  let info := s.layerMeta.getD payment.layer.n { controller := p }
  let paid := { info with additionalCostPaid := true, optionalPowerRevealCost := none }
  let records := { s with layerMeta := s.layerMeta.insert payment.layer.n paid }
  let events := selected.reverse.filterMap fun id =>
    (s.cardDefOf? id).map (fun card => Event.revealed p id card.id)
  let queued := queueCardTriggers records (compoundRevealTriggers s events)
  change StepPreserves s (finishPaidPlay queued p payment.layer payment.fromArsenal payment.modeIndex rest)
  have recorded : StepPreserves s queued := sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  exact recorded.trans (finishPaidPlay_preserves_board recorded.wf recorded.ownerOk
    p payment.layer payment.fromArsenal payment.modeIndex rest)

private theorem finishBanishPlayPayment_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (p : PlayerId) (payment : BanishPlaySelection) (selected : List ObjId)
    (rest : List Frame) : StepPreserves s (finishBanishPlayPayment s p payment selected rest).1 := by
  unfold finishBanishPlayPayment
  split
  · exact rollbackPlay_preserves hwf hok hrb rest
  · have hinv := banishManyObjs_inv p false selected.reverse hwf hok
    generalize banishManyObjs s p false selected.reverse = banished at hinv ⊢
    rcases banished with ⟨paid, events⟩
    dsimp only at hinv ⊢
    split
    · exact rollbackPlay_preserves hwf hok hrb rest
    · obtain ⟨hwf1, hok1, hperm, hcfg, hr⟩ := hinv
      have hPaid : StepPreserves s paid :=
        ⟨hwf1, hok1, GameState.RollbackOk.preserve hrb hcfg hr hperm, hperm, hcfg⟩
      let handOrder := if payment.source == .hand then some (s, selected.reverse) else none
      let recorded := recordBanishPayment paid p payment.layer events
        (!s.handBanishAlternativeForPlay payment.layer) payment.scrap handOrder
      let marked := markScrapPayments payment.scrap p events
      have hRecorded : StepPreserves paid recorded :=
        sameBoard_preserves hPaid.wf hPaid.ownerOk hPaid.rollbackOk rfl rfl rfl rfl rfl
      have hQueued := queueRuleEventTriggers_preserves hRecorded.wf hRecorded.ownerOk hRecorded.rollbackOk
        marked (before := some s)
      exact hPaid.trans (hRecorded.trans (hQueued.trans (finishPaidPlay_preserves_board hQueued.wf
        hQueued.ownerOk p payment.layer payment.fromArsenal payment.modeIndex rest)))

private theorem finishRepeatedChargePayment_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (p : PlayerId) (layer : ObjId) (fromArsenal : Bool) (mode : Option Nat)
    (selected : List ObjId) (rest : List Frame) :
    StepPreserves s (finishRepeatedChargePayment s p layer fromArsenal mode selected rest).1 := by
  unfold finishRepeatedChargePayment
  split
  · exact rollbackPlay_preserves hwf hok hrb rest
  · have hinv := moveManyObjs_inv (.player p .soul) .bottom false selected.reverse hwf hok
    generalize moveManyObjs s selected.reverse (.player p .soul) .bottom false = moved at hinv ⊢
    rcases moved with ⟨paid, moves⟩
    dsimp only at hinv ⊢
    split
    · exact rollbackPlay_preserves hwf hok hrb rest
    · obtain ⟨hw, ho, hp, hc, hr⟩ := hinv
      have hPaid : StepPreserves s paid :=
        ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
      let recorded := recordRepeatedCharge paid p layer (cardsMovedForSoul p moves)
      have hRecorded : StepPreserves paid recorded :=
        sameBoard_preserves hPaid.wf hPaid.ownerOk hPaid.rollbackOk rfl rfl rfl rfl rfl
      have hQueued := queueRuleEventTriggers_preserves hRecorded.wf hRecorded.ownerOk hRecorded.rollbackOk
        (chargeEventsForMoves p moves)
      exact hPaid.trans (hRecorded.trans (hQueued.trans
        (finishPaidPlay_preserves_board hQueued.wf hQueued.ownerOk p layer fromArsenal mode rest)))

set_option maxHeartbeats 4000000 in
private theorem selectedHandCardCost_preserves {s s' : GameState} {p : PlayerId}
    {layerId id : ObjId} {fromArsenal : Bool} {modeIdx : Option Nat}
    {cost : HandCardCost} {rest : List Frame} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : paySelectedHandCardCost s p layerId id fromArsenal modeIdx cost rest = some (s', es)) :
    StepPreserves s s' := by
  cases cost with
  | reserveForActivation _ _ =>
    unfold paySelectedHandCardCost at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  | putOnDeck position arsenalCost =>
    unfold paySelectedHandCardCost at h
    cases hm : moveObj s id (.player p .deck) (deckInsertionPosition s (.player p .deck) position) false with
    | none => simp [hm] at h
    | some outcome =>
      rcases outcome with ⟨moved, newId⟩
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have movedOk := moveObj_preserves hwf hok hrb hm
      let paid := recordTopDeckAdditionalCost moved p layerId arsenalCost
      have recorded : StepPreserves moved paid :=
        sameBoard_preserves movedOk.wf movedOk.ownerOk movedOk.rollbackOk rfl rfl rfl rfl rfl
      exact movedOk.trans (recorded.trans
        (finishPaidPlay_preserves_board recorded.wf recorded.ownerOk p layerId fromArsenal modeIdx rest))
  | charge =>
    unfold paySelectedHandCardCost at h
    cases hm : moveObj s id (soulEntryDestination s id p) .bottom false with
    | none => simp [hm] at h
    | some outcome =>
      rcases outcome with ⟨moved, newId⟩
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have movedOk := moveObj_preserves hwf hok hrb hm
      let events := [Event.moved id newId (.player p .hand) (soulEntryDestination s id p), .charged p newId]
      let info := moved.layerMeta.getD layerId.n { controller := p }
      let outcome := { info with
        additionalCostPaid := true
        chargedForPlay := true
        chargedColor := (s.objectFace? id).bind (·.color)
        chargedCards := (moved.objectFace? newId).toList }
      let players := p :: moved.chargedThisTurn
      let charged := { moved with chargedThisTurn := players, layerMeta := moved.layerMeta.insert layerId.n outcome }
      have recorded : StepPreserves moved charged :=
        sameBoard_preserves movedOk.wf movedOk.ownerOk movedOk.rollbackOk rfl rfl rfl rfl rfl
      have queued := queueRuleEventTriggers_preserves recorded.wf recorded.ownerOk recorded.rollbackOk events
      exact movedOk.trans (recorded.trans (queued.trans
        (finishPaidPlay_preserves_board queued.wf queued.ownerOk p layerId fromArsenal modeIdx rest)))
  | discard _ =>
    unfold paySelectedHandCardCost at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨hw, ho, hp, hc, hr⟩ := discardManyObjs_inv p [id] hwf hok
    let discarded := discardManyObjs s p [id]
    have moved : StepPreserves s discarded.1 :=
      ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
    let recorded := recordBeatChestPayment s discarded.1 p layerId discarded.2
    have recordedOk : StepPreserves discarded.1 recorded :=
      sameBoard_preserves moved.wf moved.ownerOk moved.rollbackOk rfl rfl rfl rfl rfl
    let events := if beatChestCompleted s p layerId discarded.2
      then discarded.2 ++ [Event.beatChest p] else discarded.2
    have queued := queueRuleEventTriggers_preserves recordedOk.wf recordedOk.ownerOk recordedOk.rollbackOk
      events (before := some s)
    exact moved.trans (recordedOk.trans (queued.trans
      (finishPaidPlay_preserves_board queued.wf queued.ownerOk p layerId fromArsenal modeIdx rest (s.objectFaceWithLivePower? id)
        (discardEvents := events))))
  | banish _ =>
    unfold paySelectedHandCardCost at h
    dsimp only at h
    split at h
    · cases h
      exact rollbackPlay_preserves hwf hok hrb rest
    · cases h
      obtain ⟨hw, ho, hp, hc, hr⟩ := banishManyObjs_inv p false [id] hwf hok
      let moved := banishManyObjs s p false [id]
      have hMoved : StepPreserves s moved.1 :=
        ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
      let recorded := recordBanishPayment moved.1 p layerId moved.2
      have hRecorded : StepPreserves moved.1 recorded :=
        sameBoard_preserves hMoved.wf hMoved.ownerOk hMoved.rollbackOk rfl rfl rfl rfl rfl
      have queued := queueRuleEventTriggers_preserves hRecorded.wf hRecorded.ownerOk hRecorded.rollbackOk
        moved.2 (before := some s)
      exact hMoved.trans (hRecorded.trans (queued.trans
        (finishPaidPlay_preserves_board queued.wf queued.ownerOk p layerId fromArsenal modeIdx rest)))
  | reveal filter =>
    unfold paySelectedHandCardCost at h
    cases hm : revealCostCard? s id filter with
    | none => simp [hm] at h
    | some card =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      let queued := queueCardTriggers s (compoundRevealTriggers s [.revealed p id card])
      have added : StepPreserves s queued := sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      exact added.trans (finishPaidPlay_preserves_board added.wf added.ownerOk p layerId fromArsenal modeIdx rest
        (revealedHandCost := true))

private theorem selectedCounterCost_preserves {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {fromArsenal : Bool} {modeIdx : Option Nat}
    {selected : List ObjId} {rest : List Frame} {events : List Event}
    {filter : CardFilter} {kind : CounterKind} {count : Nat}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : paySelectedPlayCounters s p layerId fromArsenal modeIdx selected rest filter kind count = some (s', events)) :
    StepPreserves s s' := by
  unfold paySelectedPlayCounters at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    let removals := selected.eraseDups.map fun donor => (donor, kind, selected.count donor)
    let paid := removeCountersFromObjects s removals
    obtain ⟨hw, ho, hp, hc, hr⟩ := removeCountersFromObjects_inv hwf hok removals
    have permutation := List.Perm.of_eq hp
    have stable : StepPreserves s paid.1 :=
      ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr permutation, permutation, hc⟩
    have queued := queueRuleEventTriggers_preserves hw ho stable.rollbackOk paid.2 (before := some s)
    exact stable.trans (queued.trans (finishPaidPlay_preserves_board queued.wf queued.ownerOk p layerId
      fromArsenal modeIdx rest))

private theorem spendMixedPlayMaterials_preserves (p : PlayerId) (hand selected : List ObjId)
    {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (spendMixedPlayMaterials s p hand selected).1 := by
  induction selected generalizing s with
  | nil => exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  | cons id remaining ih =>
    let first := if hand.contains id then discardManyObjs s p [id] else destroyObject s id
    have paid : StepPreserves s first.1 := by
      unfold first
      split
      · obtain ⟨w, o, physical, config, rollback⟩ := discardManyObjs_inv p [id] hwf hok
        exact ⟨w, o, GameState.RollbackOk.preserve hrb config rollback physical, physical, config⟩
      · obtain ⟨w, o, physical, config, rollback⟩ := destroyManyObjs_inv [id] hwf hok
        exact ⟨w, o, GameState.RollbackOk.preserve hrb config rollback physical, physical, config⟩
    exact paid.trans (ih paid.wf paid.ownerOk paid.rollbackOk)

private theorem mixedPlayCost_preserves {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {fromArsenal : Bool} {modeIdx : Option Nat} {selected : List ObjId}
    {rest : List Frame} {filter : CardFilter} {limit modeCap : Nat} {optional : Bool} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : payMixedPlayCost s p layerId fromArsenal modeIdx selected rest filter limit modeCap optional =
      some (s', events)) : StepPreserves s s' := by
  unfold payMixedPlayCost at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    let materials := selected.partition ((s.zone (.player p .hand)).contains)
    let spent := spendMixedPlayMaterials s p materials.1 selected
    let prior := spent.1.layerMeta.getD layerId.n { controller := p }
    let paid := { spent.1 with layerMeta := spent.1.layerMeta.insert layerId.n { prior with
      additionalCostPaid := !selected.isEmpty
      permanentsDestroyedForPlay := destroyedPlayCostFaces s materials.2 spent.2 } }
    have spentOk := spendMixedPlayMaterials_preserves p materials.1 selected hwf hok hrb
    have recorded : StepPreserves spent.1 paid :=
      sameBoard_preserves spentOk.wf spentOk.ownerOk spentOk.rollbackOk rfl rfl rfl rfl rfl
    have queued := queueRuleEventTriggers_preserves recorded.wf recorded.ownerOk recorded.rollbackOk
      spent.2 (before := some s)
    exact spentOk.trans (recorded.trans (queued.trans
      (finishPaidPlay_preserves_board queued.wf queued.ownerOk p layerId
        fromArsenal modeIdx rest (discardEvents := spent.2))))

set_option maxHeartbeats 1200000 in
private theorem selectedPermanentCost_preserves {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {fromArsenal : Bool} {modeIdx : Option Nat}
    {selected : List ObjId} {rest : List Frame} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : paySelectedPlayPermanents s p layerId fromArsenal modeIdx selected rest = some (s', events)) :
    StepPreserves s s' := by
  unfold paySelectedPlayPermanents at h
  dsimp only at h
  split at h
  · rename_i spec _
    split at h
    · cases h
    · have preserveFinished (paid : GameState) (spent : List Event) (preserved : StepPreserves s paid)
          (finished : some (finishPaidPlay (queueRuleEventTriggers paid spent (before := some s))
            p layerId fromArsenal modeIdx rest, spent) = some (s', events)) : StepPreserves s s' := by
        have queued := queueRuleEventTriggers_preserves preserved.wf preserved.ownerOk preserved.rollbackOk spent
          (before := some s)
        have state : _ = s' := congrArg Prod.fst (Option.some.inj finished)
        rw [← state]
        exact preserved.trans (queued.trans
          (finishPaidPlay_preserves_board queued.wf queued.ownerOk p layerId fromArsenal modeIdx rest))
      cases method : spec.payment with
      | destroyPermanents _ =>
        simp only [method] at h
        obtain ⟨⟨paid, spent⟩, payment, finished⟩ := Option.bind_eq_some_iff.mp h
        exact preserveFinished paid spent (destroySelectedCostPermanents_preserves hwf hok hrb payment) finished
      | banishSoul =>
        simp only [method] at h
        split at h
        · obtain ⟨wf, owner, physical, config, rollback⟩ := banishManyObjs_inv p false selected hwf hok
          exact preserveFinished _ _
            ⟨wf, owner, GameState.RollbackOk.preserve hrb config rollback physical, physical, config⟩ h
        · cases h
  split at h
  · exact selectedCounterCost_preserves hwf hok hrb h
  split at h
  · split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      let tapped := changeTapStates s selected true
      obtain ⟨hw, ho, hp, hc, hr⟩ := changeTapStates_inv hwf hok selected true
      have stable : StepPreserves s tapped.1 :=
        ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
      let info := s.layerMeta.getD layerId.n { controller := p }
      let paid := { tapped.1 with
        layerMeta := tapped.1.layerMeta.insert layerId.n { info with additionalCostPaid := true } }
      have recorded : StepPreserves tapped.1 paid :=
        sameBoard_preserves stable.wf stable.ownerOk stable.rollbackOk rfl rfl rfl rfl rfl
      have queued := queueRuleEventTriggers_preserves recorded.wf recorded.ownerOk recorded.rollbackOk
        tapped.2 (before := some s)
      exact stable.trans (recorded.trans (queued.trans
        (finishPaidPlay_preserves_board queued.wf queued.ownerOk p layerId fromArsenal modeIdx rest)))
  split at h
  · exact mixedPlayCost_preserves hwf hok hrb h
  obtain ⟨⟨filter, count⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨destroyed, spentEvents⟩, hpay, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  let alternative := (s.layerMeta.get? layerId.n).bind (·.permanentResourceAlternative)
  let prior := destroyed.layerMeta.getD layerId.n { controller := p }
  let paidInfo := {
    prior with
    additionalCostPaid := prior.additionalCostPaid || alternative.isNone
    permanentsDestroyedForPlay := destroyedPlayCostFaces s selected spentEvents }
  let paid := { destroyed with layerMeta := destroyed.layerMeta.insert layerId.n paidInfo }
  have gone := destroySelectedCostPermanents_preserves hwf hok hrb hpay
  have recorded : StepPreserves destroyed paid :=
    sameBoard_preserves gone.wf gone.ownerOk gone.rollbackOk rfl rfl rfl rfl rfl
  have queued := queueRuleEventTriggers_preserves recorded.wf recorded.ownerOk recorded.rollbackOk
    spentEvents (before := some s) (destroyer := some p)
  exact gone.trans (recorded.trans (queued.trans
    (finishPaidPlay_preserves_board queued.wf queued.ownerOk p layerId fromArsenal modeIdx rest)))

private theorem useDieReroll_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (batch : Die6Roll) (rolled : List Nat) (source : ObjId)
    (remaining : List (PlayerId × ObjId)) (rest : List Frame) :
    StepPreserves s (useDieReroll s batch rolled source remaining rest).1 := by
  obtain ⟨hw, ho, hp, hc, hr⟩ := destroyManyObjs_inv [source] hwf hok
  have removed : StepPreserves s (destroyManyObjs s [source]).1 :=
    ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
  let controller := (dieRerollController? s source).getD batch.controller
  have queued := queueRuleEventTriggers_preserves removed.wf removed.ownerOk removed.rollbackOk
    (destroyManyObjs s [source]).2 (before := some s) (source := some (controller, source))
  exact removed.trans (queued.trans (pending_preserves queued.wf queued.ownerOk queued.rollbackOk _))

private theorem continueAfterResolvedPitch_preserves (s pitched : GameState) (p : PlayerId) (id : ObjId)
    (resume : PitchReplacementResume) (rest : List Frame)
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (continueAfterResolvedPitch s pitched p id resume rest) := by
  cases resume <;> exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

private theorem finishPitchWithReplacement_preserves {s s' : GameState} {p : PlayerId} {card : ObjId}
    {resume : PitchReplacementResume} {rest : List Frame} {first : Option ObjId} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : finishPitchWithReplacement s p card resume rest first = some (s', events)) : StepPreserves s s' := by
  unfold finishPitchWithReplacement at h
  cases hpitch : pitchOne s p card resume.origin first with
  | none =>
    rw [hpitch] at h
    cases h
  | some value =>
    obtain ⟨pitched, id, es⟩ := value
    rw [hpitch] at h
    have hmeta := pitchOne_config_rollback hpitch
    have hperm := pitchOne_physIds hwf hpitch
    have paid : StepPreserves s pitched :=
      ⟨pitchOne_wf hwf hpitch, pitchOne_ownerOk hwf hok hpitch,
        GameState.RollbackOk.preserve hrb hmeta.1 hmeta.2 hperm, hperm, hmeta.1⟩
    let fromEffect := match resume with
      | .effect plan => some (plan.controller, plan.source)
      | _ => none
    let fromAction := fromEffect.isSome && resolvingActionOrActivation s rest
    let observed := queueRuleEventTriggers pitched es fromAction (before := some s) (source := fromEffect)
    have seen : StepPreserves pitched observed :=
      queueRuleEventTriggers_preserves paid.wf paid.ownerOk paid.rollbackOk es fromAction
        (before := some s) (source := fromEffect)
    let queued := if fromEffect.isSome then observed else queuePitchTriggers observed p id
    have resumed : StepPreserves observed queued := by
      unfold queued
      split
      · exact StepPreserves.refl seen.wf seen.ownerOk seen.rollbackOk
      · exact queueCardTriggers_preserves seen.wf seen.ownerOk seen.rollbackOk (pitchEventTriggers observed p id)
    have stable := paid.trans (seen.trans resumed)
    have result : (continueAfterResolvedPitch queued pitched p id resume rest, es) = (s', events) :=
      Option.some.inj h
    have updated : continueAfterResolvedPitch queued pitched p id resume rest = s' := congrArg Prod.fst result
    rw [← updated]
    exact stable.trans (continueAfterResolvedPitch_preserves _ _ _ _ _ _ stable.wf stable.ownerOk stable.rollbackOk)

private theorem startHandPitch_preserves {s s' : GameState} {p : PlayerId} {card : ObjId}
    {resume : PitchReplacementResume} {rest : List Frame} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : startHandPitch s p card resume rest = some (s', events)) : StepPreserves s s' := by
  by_cases multiple : 1 < (orderedPitchResourceSources s p card).length
  · rw [startHandPitch, ite_eq_left multiple] at h
    cases h
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · rw [startHandPitch, ite_eq_right multiple] at h
    exact finishPitchWithReplacement_preserves hwf hok hrb h

private theorem startHandPitch_isSome (s : GameState) (p : PlayerId) (card : ObjId)
    (resume : PitchReplacementResume) (rest : List Frame)
    (hwf : s.WF) (hok : s.OwnerOk) (hcard : canPitchCard s p card = true) (hand : resume.origin = .hand) :
    (startHandPitch s p card resume rest).isSome = true := by
  have hmem := mem_hand_of_canPitchCard hcard
  have hpitch : (pitchOne s p card).isSome = true :=
    pitchOne_isSome hwf hok (player_lt_of_mem_zone hwf hmem) hcard
  by_cases multiple : 1 < (orderedPitchResourceSources s p card).length
  · rw [startHandPitch, ite_eq_left multiple]
    rfl
  · rw [startHandPitch, ite_eq_right multiple]
    unfold finishPitchWithReplacement
    rw [hand]
    cases chosen : pitchOne s p card with
    | none =>
      rw [chosen] at hpitch
      cases hpitch
    | some result =>
      obtain ⟨state, id, events⟩ := result
      rfl

private theorem settlePitchWithReplacement_preserves (s : GameState) (p : PlayerId) (card : ObjId)
    (resume : PitchReplacementResume) (rest : List Frame) (first : ObjId)
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (settlePitchWithReplacement s p card resume rest first).1 := by
  unfold settlePitchWithReplacement
  split
  · rename_i result completed
    exact finishPitchWithReplacement_preserves hwf hok hrb completed
  · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

set_option maxHeartbeats 4800000 in
/-- Applying a legal frame answer preserves `WF`, `OwnerOk`, `RollbackOk`, `physIds`, and `config`. -/
theorem applyFrame_preserves {s s' : GameState} {a : Action} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (hl : LegalFrame s a) (h : applyFrame s a = some (s', es)) :
    StepPreserves s s' := by
  unfold applyFrame at h
  unfold LegalFrame at hl
  split at h
  · -- chanceFirstPlayer
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- chooseFirstPlayer
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- loadoutEquip
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hm
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          have hp := moveObj_preserves hwf hok hrb hm
          exact hp.trans (sameBoard_preserves hp.wf hp.ownerOk hp.rollbackOk rfl rfl rfl rfl rfl)
    · cases h
  · -- loadoutToDeck
    split at h
    · split at h
      · cases h
      · rename_i hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hp := moveObj_preserves hwf hok hrb hm
        exact hp.trans (sameBoard_preserves hp.wf hp.ownerOk hp.rollbackOk rfl rfl rfl rfl rfl)
    · cases h
  · -- loadoutDone
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chanceShuffle
    rename_i z rest l hp ha hk
    rw [hp, ha, hk] at hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    have hperm := GameState.physIds_reorder hl.1 hl.2
    exact ⟨GameState.WF.congr (GameState.wf_reorder hwf hl.1 hl.2) rfl rfl rfl rfl,
           GameState.OwnerOk.congr (GameState.ownerOk_reorder hok hl.2) rfl rfl,
           GameState.RollbackOk.preserve hrb rfl rfl hperm,
           hperm, rfl⟩
  · -- chanceShufflePrefix
    rename_i z count rest l hp ha hk
    rw [hp, ha, hk] at hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    have shuffled := shufflePrefixOrder_perm hl.2
    have hperm := GameState.physIds_reorder hl.1 shuffled
    exact ⟨GameState.WF.congr (GameState.wf_reorder hwf hl.1 shuffled) rfl rfl rfl rfl,
           GameState.OwnerOk.congr (GameState.ownerOk_reorder hok shuffled) rfl rfl,
           GameState.RollbackOk.preserve hrb rfl rfl hperm,
           hperm, rfl⟩
  · -- priority pass
    split at h
    · dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · split at h <;>
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- priority playCard
    split at h
    · rename_i p passCount tail q id instant mode hpending hactor hkind hplay
      dsimp only at h
      split at h
      · cases h
      · rename_i s1 layerId hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hmeta := moveObj_config_rollback hm
        have hperm := moveObj_physIds hwf hm
        let declaration := if (s.baseCardDefOf? id).any (·.splitRight.isSome) then some mode else none
        let select (obj : Object) := { obj with controller := p, splitPlay := declaration }
        let declared := updateSingleObject s1 layerId select
        have hphysical : declared.physIds = s1.physIds :=
          updateSingleObject_physIds s1 layerId (f := select) (fun _ => rfl)
        have hconfig : declared.config = s.config :=
          (updateSingleObject_meta s1 layerId select).1.trans hmeta.1
        have hWF := updateSingleObject_wf (moveObj_wf hwf hm) layerId select
        have hOwner := updateSingleObject_ownerOk (moveObj_ownerOk hwf hok hm) layerId
          (f := select) (fun _ => rfl)
        have hpermDeclared : declared.physIds.Perm s.physIds := by
          rw [hphysical]
          exact hperm
        refine ⟨GameState.WF.congr hWF rfl rfl rfl rfl,
                GameState.OwnerOk.congr hOwner rfl rfl,
                ?_, hpermDeclared, hconfig⟩
        intro snap hs
        simp only [Option.some.injEq] at hs
        subst hs
        refine ⟨GameState.WF.congr hwf hconfig rfl rfl rfl,
                GameState.OwnerOk.congr hok rfl rfl, ?_⟩
        change (declared.restore s.snapshot).physIds.Perm declared.physIds
        rw [restore_snapshot_physIds s declared hconfig, hphysical]
        exact hperm.symm
    · cases h
  · -- priority attackWeapon
    split at h
    · dsimp only at h
      split at h
      · cases h
      · rename_i s1 proxyId hadd
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hcfg : s1.config = s.config := by
          unfold addObject at hadd
          split at hadd
          · dsimp only at hadd; simp only [Option.some.injEq, Prod.mk.injEq] at hadd
            obtain ⟨rfl, rfl⟩ := hadd; rfl
          · cases hadd
        have hwf1 := addObject_wf hwf hadd
        have hok1 := addObject_ownerOk hwf hok hadd
        have hperm : s1.physIds.Perm s.physIds := addObject_physIds hwf rfl hadd
        refine ⟨GameState.WF.congr hwf1 rfl rfl rfl rfl,
                GameState.OwnerOk.congr hok1 rfl rfl,
                ?_, hperm, hcfg⟩
        intro snap hs
        simp only [Option.some.injEq] at hs
        subst hs
        refine ⟨GameState.WF.congr hwf hcfg rfl rfl rfl,
                GameState.OwnerOk.congr hok rfl rfl, ?_⟩
        change (s1.restore s.snapshot).physIds.Perm s1.physIds
        rw [restore_snapshot_physIds s s1 hcfg]
        exact hperm.symm
    · cases h
  · -- priority activateAbility
    split at h
    · exact startActivation_preserves hwf hok h
    · cases h
  · -- defendPick defendCard
    split at h
    · split at h
      · dsimp only at h
        split at h
        · rename_i srcZ s1 id' _ hm
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          have hp := moveObj_preserves hwf hok hrb hm
          exact hp.trans (sameBoard_preserves hp.wf hp.ownerOk hp.rollbackOk rfl rfl rfl rfl rfl)
        · cases h
      · cases h
    · cases h
  · -- defendPick defendDone
    split at h
    · dsimp only at h
      split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h)
      · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · have queued := queueDeclaredDefenseEvents_preserves hwf hok hrb
        exact queued.trans (pending_preserves queued.wf queued.ownerOk queued.rollbackOk _)
      · exact finishDefendDeclarations_preserves hwf hok hrb _
    · cases h
  · -- chooseAttackRecipient
    split at h
    · cases h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact rollbackPlay_preserves hwf hok hrb _
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact pending_preserves hwf hok hrb _
        · obtain ⟨target, _, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
          have preserveTarget (selected : GameState) (next : List Frame)
              (hwfTemplate : selected.WF) (hokTemplate : selected.OwnerOk) (hrbTemplate : selected.RollbackOk) :
              StepPreserves selected (queueAttackTargetTrigger selected target next) := by
            unfold queueAttackTargetTrigger
            cases target with
            | spectra id =>
              cases hCard : selected.characteristics id <;> simp only [hCard] <;>
                exact sameBoard_preserves hwfTemplate hokTemplate hrbTemplate rfl rfl rfl rfl rfl
            | _ => exact sameBoard_preserves hwfTemplate hokTemplate hrbTemplate rfl rfl rfl rfl rfl
          have fromSelected (selected : GameState) (next : List Frame)
              (hc : selected.config = s.config) (ho : selected.objects = s.objects)
              (hz : selected.zones = s.zones) (hn : selected.nextId = s.nextId)
              (hr : selected.playRollback = s.playRollback) :
              StepPreserves s (queueAttackTargetTrigger selected target next) := by
            have hSelected := sameBoard_preserves hwf hok hrb hc ho hz hn hr
            exact hSelected.trans (preserveTarget selected next hSelected.wf hSelected.ownerOk hSelected.rollbackOk)
          have chosen (selected : GameState) (next : List Frame) (info : LayerInfo)
              (hc : selected.config = s.config) (ho : selected.objects = s.objects)
              (hz : selected.zones = s.zones) (hn : selected.nextId = s.nextId)
              (hr : selected.playRollback = s.playRollback) :
              StepPreserves s (if info.triggerEffect.any searchesDeckForAttack then
                { selected with pending := next } else queueAttackTargetTrigger selected target next) := by
            split
            · exact sameBoard_preserves hwf hok hrb hc ho hz hn hr
            · exact fromSelected selected next hc ho hz hn hr
          exact chosen _ _ _ rfl rfl rfl rfl rfl
  · -- chooseCombatDamageOrder
    split at h
    · cases h
    · obtain ⟨target, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- chooseDefendingRecipient
    split at h
    · cases h
    · obtain ⟨target, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · split at h
        · have he : _ = s' := congrArg Prod.fst (Option.some.inj h)
          rw [← he]
          exact confirmShuffleCards_preserves hwf hok hrb _ _ _ _ _
        · split at h <;>
            (have he : _ = s' := congrArg Prod.fst (Option.some.inj h)
             rw [← he]
             first
             | exact confirmShuffleCards_preserves hwf hok hrb _ _ _ _ _
             | exact pending_preserves hwf hok hrb _)
      · have he : _ = s' := congrArg Prod.fst (Option.some.inj h)
        rw [← he]
        exact placeSourceEquipmentDefense_preserves hwf hok hrb _ _ _ _
  · -- chooseMode pickMode
    split at h
    · split at h
      · dsimp only at h
        split at h <;>
          (have state : _ = s' := congrArg Prod.fst (Option.some.inj h)
           rw [← state]
           exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl)
      · split at h <;>
          (have state : _ = s' := congrArg Prod.fst (Option.some.inj h)
           rw [← state]
           exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl)
    · cases h
  · -- chooseMode cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · -- choosePlayHero pickHeroTarget
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- choosePlayHero cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · -- chooseAfflictionController pickHeroTarget
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseDamageOrder pickHeroTarget
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- choosePlayWeapon pickWeaponTarget
    split at h
    · cases h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- choosePlayWeapon cancelPlay
    split at h
    · cases h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · -- choosePlayObject pickObjectTarget
    split at h
    · (try dsimp only at h)
      split at h <;>
        (have state : _ = s' := congrArg Prod.fst (Option.some.inj h)
         rw [← state]
         exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl)
    · cases h
  · -- choosePlayObject cancelPlay
    split at h
    · cases h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · -- choosePitch pitchCard
    split at h
    · exact startHandPitch_preserves hwf hok hrb h
    · cases h
  · -- choosePitch cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · -- chooseOptionalPlayCost pickMay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseOptionalPlayCost cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · -- chooseVariableResources pickVariableResources
    split at h
    · cases h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseVariableResources cancelPlay
    split at h
    · cases h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · -- choosePermanentCost pickObjectTarget
    split at h
    · split at h <;>
      · cases h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- choosePermanentCost cancelPlay
    split at h
    · cases h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · -- chooseGraveyardCost pickGraveyardCost
    split at h
    · cases h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseGraveyardCost cancelPlay
    split at h
    · cases h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · -- chooseHandCardCost pickHandCostCard
    split at h
    · exact selectedHandCardCost_preserves hwf hok hrb h
    · cases h
  · -- chooseHandCardCost cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · -- chooseMay pickMay
    split at h
    · split at h <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseEffectPayment pickMay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseModal pickMode
    split at h
    · dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chanceEffect pickMode
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chanceDie6 die6Roll
    split at h
    · dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseDieRerollStart pickTriggerStart
    split at h
    · cases h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseDieReroll pickReplacement
    split at h
    · split at h
      · cases h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · dsimp only at h
        split at h
        · have hstate := congrArg Prod.fst (Option.some.inj h)
          change _ = s' at hstate
          rw [← hstate]
          exact useDieReroll_preserves hwf hok hrb _ _ _ _ _
        · cases h
    · cases h
  · -- chooseHandToDeck handToDeckPick
    split at h
    · dsimp only at h
      split at h
      · cases h
      · rename_i hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hp := moveObj_preserves hwf hok hrb hm
        exact hp.trans (sameBoard_preserves hp.wf hp.ownerOk hp.rollbackOk rfl rfl rfl rfl rfl)
    · cases h
  · -- chooseDiscard pickDiscardCard
    split at h
    · split at h
      · rename_i p _ _ selected _ rest _ id _ _ _ _ _
        have hinv := discardManyObjs_inv p ((id :: selected).reverse) hwf hok
        unfold finishChosenDiscard at h
        dsimp only at h
        generalize discardManyObjs s p (id :: selected).reverse = outcome at h hinv
        rcases outcome with ⟨discarded, events⟩
        have hResult : _ = s' := congrArg Prod.fst (Option.some.inj h)
        obtain ⟨hwf1, hok1, hids, hconfig, hrollback⟩ := hinv
        have hDiscarded : StepPreserves s discarded :=
          ⟨hwf1, hok1, GameState.RollbackOk.preserve hrb hconfig hrollback hids, hids, hconfig⟩
        have hQueued := queueRuleEventTriggers_preserves hDiscarded.wf hDiscarded.ownerOk
          hDiscarded.rollbackOk events (before := some s) (source := selectionEffectSource? rest)
        rw [← hResult]
        exact hDiscarded.trans (hQueued.trans (pending_preserves hQueued.wf hQueued.ownerOk hQueued.rollbackOk _))
      · cases h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseShuffleCards pickShuffleCard
    split at h
    · split at h
      · split at h
        · cases h
          exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
        · cases h
      · split at h
        · split at h
          · cases h
            exact finishFusionPayment_preserves hwf hok hrb _ _ _ _
          · split at h
            · have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
              rw [← heq]
              exact finishPowerRevealPayment_preserves hwf hok hrb _ _ _ _
            · split at h
              · cases h
                exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
              · split at h
                · have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
                  rw [← heq]
                  exact finishBanishPlayPayment_preserves hwf hok hrb _ _ _ _
                · split at h
                  · have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
                    rw [← heq]
                    exact finishRepeatedChargePayment_preserves hwf hok hrb _ _ _ _ _ _
                  · split at h
                    · cases h
                      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
                    · have selected : _ = s' := congrArg Prod.fst (Option.some.inj h)
                      rw [← selected]
                      exact finishOrChooseDefendingRecipients_preserves hwf hok hrb _ _ _ _ _
        · cases h
    · cases h
  · -- chooseOpt optPick
    rename_i p cardId others topCount _ rest q putOnTop selection _ _ _
    split at h
    · dsimp only at h
      split at h
      · rename_i hz
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hp := optDeckOrder_perm (s.zone (.player p .deck)) topCount (selection.getD cardId)
          (putOnTop && !deckTopMovesToBottom s)
        have hperm := GameState.physIds_reorder hz hp
        exact ⟨GameState.WF.congr (GameState.wf_reorder hwf hz hp) rfl rfl rfl rfl,
               GameState.OwnerOk.congr (GameState.ownerOk_reorder hok hp) rfl rfl,
               GameState.RollbackOk.preserve hrb rfl rfl hperm, hperm, rfl⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseArsenal arsenalPut
    split at h
    · split at h
      · cases h
      · rename_i hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hp := moveObj_preserves hwf hok hrb hm
        exact hp.trans (sameBoard_preserves hp.wf hp.ownerOk hp.rollbackOk rfl rfl rfl rfl rfl)
    · cases h
  · -- chooseArsenal arsenalSkip
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- choosePitchOrder pitchReturnPick
    split at h
    · split at h
      · cases h
      · rename_i hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hp := moveObj_preserves hwf hok hrb hm
        exact hp.trans (sameBoard_preserves hp.wf hp.ownerOk hp.rollbackOk rfl rfl rfl rfl rfl)
    · cases h
  · -- chooseTriggerStart pickTriggerStart
    split at h
    · dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases h
  · -- chooseTriggerOrder pickTrigger
    dsimp only at h
    repeat' first
      | exact stackPendingTrigger_preserves hwf hok hrb h
      | (cases h; exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl)
      | contradiction
      | split at h
  · -- chooseTriggerMode pickMode
    split at h
    · try dsimp only at h
      split at h
      · cases h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · exact stackPendingTrigger_preserves hwf hok hrb h
    · cases h
  · -- chooseTriggerMode pickObjectTarget
    split at h
    · exact stackPendingTrigger_preserves hwf hok hrb h
    · cases h
  · -- chooseTriggerGraveyard pickTriggerGraveyardCard
    split at h
    · split at h
      · cases h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · exact stackPendingTrigger_preserves hwf hok hrb h
    · cases h
  · -- choosePreventionPitch pitchCard
    split at h
    · exact startHandPitch_preserves hwf hok hrb h
    · cases h
  · -- chooseReplacement pickReplacement
    dsimp only at h
    split at h <;>
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · cases h
  · -- choosePitchResourceReplacement pickReplacement
    split at h
    · have state : _ = s' := congrArg Prod.fst (Option.some.inj h)
      rw [← state]
      exact settlePitchWithReplacement_preserves _ _ _ _ _ _ hwf hok hrb
    · cases h
  · -- choosePitchResourceReplacement cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact rollbackPlay_preserves hwf hok hrb _
    · cases h
  · cases h

/-- Applying any legal `Action` preserves `StepPreserves`. -/
theorem applyAction_preserves {s s' : GameState} {a : Action} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (hl : Legal s a) (h : applyAction s a = some (s', es)) :
    StepPreserves s s' := by
  unfold applyAction at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
           GameState.OwnerOk.congr hok rfl rfl,
           GameState.RollbackOk.of_none rfl,
           List.Perm.refl _, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    obtain ⟨hwf1, hok1, hrb1, hp1, hc1⟩ := applyTimeExpired_inv hwf hok hrb
    exact ⟨hwf1, hok1, hrb1, by rw [hp1], hc1⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    obtain ⟨hwf1, hok1, hrb1, hp1, hc1⟩ := applyJudgeLoopDraw_inv hwf hok
    exact ⟨hwf1, hok1, hrb1, by rw [hp1], hc1⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    obtain ⟨hwf1, hok1, hrb1, hp1, hc1⟩ := applyOfferDraw_inv hwf hok hrb _
    exact ⟨hwf1, hok1, hrb1, by rw [hp1], hc1⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    obtain ⟨hwf1, hok1, hrb1, hp1, hc1⟩ := applyAcceptDraw_inv hwf hok
    exact ⟨hwf1, hok1, hrb1, by rw [hp1], hc1⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    obtain ⟨hwf1, hok1, hrb1, hp1, hc1⟩ := applyDeclineDraw_inv hwf hok hrb
    exact ⟨hwf1, hok1, hrb1, by rw [hp1], hc1⟩
  · rename_i hnc hnt hnj hno hna hnd
    rcases hl.2 with hlf | hlc | hlt
    · exact applyFrame_preserves hwf hok hrb hlf h
    · unfold LegalConcede at hlc
      cases ha : a.actor <;> cases hk : a.kind <;> simp [ha, hk] at hlc
      exact False.elim (hnc _ ha hk)
    · unfold LegalTournament at hlt
      cases ha : a.actor <;> cases hk : a.kind <;> simp [ha, hk] at hlt
      · exact False.elim (hno _ ha hk)
      · exact False.elim (hna _ ha hk)
      · exact False.elim (hnd _ ha hk)
      · exact False.elim (hnt ha hk)
      · exact False.elim (hnj ha hk)

private theorem afterPermanentEntry_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (triggers : List PendingTrigger) (rest : List Frame) :
    StepPreserves s (afterPermanentEntry s triggers rest) :=
  sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

private theorem beginEndPhase_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (player : PlayerId) (rest : List Frame) (lifeLossEvents : List Event) :
    StepPreserves s (beginEndPhase s player rest lifeLossEvents) := by
  refine sameBoard_preserves (s' := beginEndPhase s player rest lifeLossEvents) hwf hok hrb ?_ ?_ ?_ ?_ ?_ <;>
    simp only [beginEndPhase, GameState.expireEffects, GameState.startEndPhaseEffects]

/-- `gspRun` followed by setting `pending` preserves `StepPreserves`. -/
theorem gspRun_pending_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (newPending : List Frame) :
    StepPreserves s { gspRun s with pending := newPending } := by
  have hm := gspRun_meta s
  have hp := gspRun_physIds hwf
  exact ⟨GameState.WF.congr (gspRun_wf hwf) rfl rfl rfl rfl,
         GameState.OwnerOk.congr (gspRun_ownerOk hwf hok) rfl rfl,
         GameState.RollbackOk.preserve hrb hm.1 hm.2 hp,
         hp, hm.1⟩

/-- Same-board update followed by `gspRun` and setting `pending` preserves `StepPreserves`. -/
theorem sameBoard_gspRun_pending_preserves {s s1 : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk)
    (hc : s1.config = s.config) (ho : s1.objects = s.objects) (hz : s1.zones = s.zones)
    (hn : s1.nextId = s.nextId) (hr : s1.playRollback = s.playRollback)
    (newPending : List Frame) :
    StepPreserves s { gspRun s1 with pending := newPending } := by
  have hp1 := sameBoard_preserves hwf hok hrb hc ho hz hn hr
  exact hp1.trans (gspRun_pending_preserves hp1.wf hp1.ownerOk hp1.rollbackOk newPending)

private theorem clearOrphanedSubcards_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) : StepPreserves s (clearOrphanedSubcards s).1 := by
  obtain ⟨wf, owner, ids, config, rollback⟩ :=
    moveManyObjs_inv (.player ⟨0⟩ .graveyard) .top false (orphanedSubcards s) hwf hok
  exact ⟨wf, owner, GameState.RollbackOk.preserve hrb config rollback ids, ids, config⟩

private theorem processGameStateWithDeaths_core {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) : StepPreserves s (processGameStateWithDeaths s) := by
  let surviving := settleDefeatedUpfPlayers s
  let cleared := (clearOrphanedSubcards surviving).1
  let settled := gspRun cleared
  obtain ⟨wf, owner, ids, config, rollback⟩ := settleDefeatedUpfPlayers_inv hwf hok
  have hSurviving : StepPreserves s surviving :=
    ⟨wf, owner, GameState.RollbackOk.preserve hrb config rollback ids, ids, config⟩
  have hClear := hSurviving.trans (clearOrphanedSubcards_preserves wf owner hSurviving.rollbackOk)
  have hm := gspRun_meta cleared
  have hp := gspRun_physIds hClear.wf
  have hGsp : StepPreserves cleared settled :=
    ⟨gspRun_wf hClear.wf, gspRun_ownerOk hClear.wf hClear.ownerOk,
      GameState.RollbackOk.preserve hClear.rollbackOk hm.1 hm.2 hp, hp, hm.1⟩
  have hSettled := hClear.trans hGsp
  have hQueued : StepPreserves settled (processGameStateWithDeaths s) := by
    unfold processGameStateWithDeaths
    simp only [gspRunWithMoves_state]
    exact sameBoard_preserves hSettled.wf hSettled.ownerOk hSettled.rollbackOk rfl rfl rfl rfl rfl
  exact hSettled.trans hQueued

private theorem processGameStateWithDeaths_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (pending : List Frame) :
    StepPreserves s { processGameStateWithDeaths s with pending } := by
  have h := processGameStateWithDeaths_core hwf hok hrb
  exact h.trans (pending_preserves h.wf h.ownerOk h.rollbackOk pending)

private theorem sameBoard_processGameStateWithDeaths {s s1 : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (hc : s1.config = s.config) (ho : s1.objects = s.objects) (hz : s1.zones = s.zones)
    (hn : s1.nextId = s.nextId) (hr : s1.playRollback = s.playRollback)
    (pending : List Frame) :
    StepPreserves s { processGameStateWithDeaths s1 with pending } := by
  have board := sameBoard_preserves hwf hok hrb hc ho hz hn hr
  exact board.trans (processGameStateWithDeaths_preserves board.wf board.ownerOk board.rollbackOk pending)

set_option maxHeartbeats 6000000 in
private theorem finishCombatDamage_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (attack : ObjId) (amount : Nat) (rest : List Frame) (processDeaths : Bool := true) :
    StepPreserves s (finishCombatDamage s attack amount rest processDeaths) := by
  unfold finishCombatDamage
  split
  · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · dsimp only
    split
    · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · cases processDeaths
      · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · refine sameBoard_processGameStateWithDeaths hwf hok hrb ?_ ?_ ?_ ?_ ?_ _ <;> rfl

private theorem finishCombatDamageSequence_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (attack : ObjId) (dealt : List (AttackTarget × Nat)) (rest : List Frame) :
    StepPreserves s (finishCombatDamageSequence s attack dealt rest) := by
  let firstHit := dealt.find? (fun entry => entry.2 > 0)
  let wager := firstHit.orElse fun _ => dealt.head?
  have each (state : GameState) (prior : StepPreserves s state) :
      ∀ (packets : List (AttackTarget × Nat)), StepPreserves s (packets.foldl (recordCombatDamagePacket s.combat attack wager) state) := by
    intro packets
    induction packets generalizing state with
    | nil => exact prior
    | cons packet remaining ih =>
      let focused := focusCombatDamage { state with combat := s.combat } packet.1 packet.2 (wager == some packet)
      have focus : StepPreserves state focused :=
        sameBoard_preserves prior.wf prior.ownerOk prior.rollbackOk rfl rfl rfl rfl rfl
      have recorded := finishCombatDamage_preserves focus.wf focus.ownerOk focus.rollbackOk attack packet.2 [] false
      let resolved := finishCombatDamage focused attack packet.2 [] false
      have queued := pending_preserves recorded.wf recorded.ownerOk recorded.rollbackOk
        (state.pending ++ resolved.pending)
      exact ih _ (prior.trans (focus.trans (recorded.trans queued)))
  have observed := each { s with pending := [] } (pending_preserves hwf hok hrb []) dealt
  exact observed.trans (sameBoard_preserves observed.wf observed.ownerOk observed.rollbackOk rfl rfl rfl rfl rfl)

private theorem continueCombatDamageSequence_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (controller : PlayerId) (attack : ObjId) (preventable : Bool)
    (dealt : List (AttackTarget × Nat)) (rest : List Frame) (packets : List (AttackTarget × Nat)) :
    StepPreserves s (continueCombatDamageSequence s controller attack preventable dealt rest packets).1 := by
  induction packets generalizing s dealt with
  | nil => exact finishCombatDamageSequence_preserves hwf hok hrb attack dealt rest
  | cons packet remaining ih =>
    obtain ⟨target, amount⟩ := packet
    have living (id : ObjId) (target : AttackTarget) :
        let batch : DamageBatch := {
          controller, source := attack, kind := .physical, remaining := []
          combatSequence := some { remaining, dealt, preventable } }
        let resolved : GameState × List Event :=
          match livingDamagePreventionFrame? s controller attack id .physical amount
              preventable (batch := some batch) with
          | some prevention => ({ s with pending := prevention :: rest }, [])
          | none =>
            let primitive := Prim.dealDamageToLiving .physical (.declared id) (.const (Int.ofNat amount)) preventable
            let damage := execPrim s controller attack [] primitive
            let queued := queueRuleEventTriggers damage.1 damage.2.1 (before := some s)
            let actual := (damage.2.1.findSome? fun
              | Event.damageDealtToLivingCard _ .physical value => some value
              | _ => none).getD 0
            let later := continueCombatDamageSequence queued controller attack preventable
              (dealt ++ [(target, actual)]) rest remaining
            (later.1, damage.2.1 ++ later.2)
        StepPreserves s resolved.1 := by
      let primitive := Prim.dealDamageToLiving .physical (.declared id) (.const (Int.ofNat amount)) preventable
      let damage := execPrim s controller attack [] primitive
      dsimp only
      split
      · exact pending_preserves hwf hok hrb _
      · obtain ⟨hw, ho, hp, hc, hr⟩ := execPrim_inv hwf hok controller attack [] primitive
        have paid : StepPreserves s damage.1 :=
          ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
        have queued := queueRuleEventTriggers_preserves paid.wf paid.ownerOk paid.rollbackOk damage.2.1 (before := some s)
        exact paid.trans (queued.trans (ih queued.wf queued.ownerOk queued.rollbackOk _))
    cases target with
    | hero player =>
      simp only [continueCombatDamageSequence]
      split
      · exact ih hwf hok hrb _
      · split
        · exact pending_preserves hwf hok hrb _
        · exact ih hwf hok hrb _
    | ally id =>
      simp only [continueCombatDamageSequence]
      split
      · exact ih hwf hok hrb _
      · exact living id (.ally id)
    | spectra id =>
      simp only [continueCombatDamageSequence]
      split
      · exact ih hwf hok hrb _
      · exact living id (.spectra id)

private theorem startCombatDamageSequence_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (link : ChainLink) (attack : ObjId) (rest : List Frame) :
    StepPreserves s (startCombatDamageSequence s link attack rest).1 := by
  unfold startCombatDamageSequence
  dsimp only
  split
  · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · exact continueCombatDamageSequence_preserves hwf hok hrb _ _ _ _ _ _

private theorem applyDamageBatch_preserves {s : GameState} (batch : DamageBatch)
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (applyDamageBatch s batch).1 := by
  obtain ⟨hw, ho, hp, hc, hr⟩ := applyDamageBatch_inv batch hwf hok
  exact ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩

private theorem applyDamageBatchLosses_preserves {s : GameState} (batch : DamageBatch)
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (applyDamageBatchLosses s batch) :=
  sameBoard_preserves (s := s) (s' := applyDamageBatchLosses s batch) hwf hok hrb rfl rfl rfl rfl rfl

private theorem queueArenaDepartures_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (before : GameState) (events : List Event) :
    StepPreserves s (queueArenaDepartures before s events) := by
  unfold queueArenaDepartures rememberDepartedAttackPower
  dsimp only
  exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

private theorem queueFirstCombatDamageTriggers_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) (before : GameState)
    (triggers : List (PendingTrigger × Bool)) :
    StepPreserves s (queueFirstCombatDamageTriggers before s triggers) := by
  unfold queueFirstCombatDamageTriggers
  split
  · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · exact queueCardTriggers_preserves hwf hok hrb triggers

set_option maxHeartbeats 1000000 in
private theorem advanceOrCommitDamageBatch_preserves {s : GameState} (batch : DamageBatch)
    (rest : List Frame) (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (advanceOrCommitDamageBatch s batch rest).1 := by
  unfold advanceOrCommitDamageBatch
  dsimp only
  split
  · let losses := (applyDamageBatch s batch).1
    have hlosses := applyDamageBatch_preserves batch hwf hok hrb
    let damaged := checkHeroDefeat losses
    obtain ⟨hconfig, hrollback⟩ := checkHeroDefeat_config_rollback losses
    have hphys : damaged.physIds.Perm losses.physIds := by simp [damaged, checkHeroDefeat_physIds]
    have hdamaged : StepPreserves s damaged := hlosses.trans
      ⟨checkHeroDefeat_wf hlosses.wf, checkHeroDefeat_ownerOk hlosses.ownerOk,
        GameState.RollbackOk.preserve hlosses.rollbackOk hconfig hrollback hphys, hphys, hconfig⟩
    let events := (applyDamageBatch s batch).2
    have queued := queueRuleEventTriggers_preserves hdamaged.wf hdamaged.ownerOk hdamaged.rollbackOk events
      (before := some s) (source := some (batch.controller, batch.source))
    exact hdamaged.trans (queued.trans (pending_preserves queued.wf queued.ownerOk queued.rollbackOk _))
  · exact pending_preserves hwf hok hrb _

private theorem settleObservedDamagePrevention_preserves {s : GameState} (result : ReplacementState)
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (settleObservedDamagePrevention s result).1 := by
  let prevention := settleDamagePrevention s result
  obtain ⟨hw, ho, hp, hc, hr⟩ := settleDamagePrevention_inv hwf hok result
  have paid : StepPreserves s prevention.1 :=
    ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
  exact paid.trans (queueRuleEventTriggers_preserves paid.wf paid.ownerOk
    paid.rollbackOk prevention.2 (before := some s))

private theorem observeCombatDamagePacket_preserves {damaged : GameState}
    (before prepared : GameState) (batch : DamageBatch) (original recipient : PlayerId)
    (events : List Event) (hwf : damaged.WF) (hok : damaged.OwnerOk) (hrb : damaged.RollbackOk) :
    StepPreserves damaged (observeCombatDamagePacket before prepared damaged batch original recipient events) := by
  unfold observeCombatDamagePacket
  dsimp only
  split
  · exact queueRuleEventTriggers_preserves hwf hok hrb events (before := some prepared)
      (source := if isPalaceAttackEvent before batch.source then none else some (batch.controller, batch.source))
  · have departed := queueArenaDepartures_preserves hwf hok hrb prepared events
    split
    · exact departed
    · exact departed.trans (queueFirstCombatDamageTriggers_preserves departed.wf departed.ownerOk departed.rollbackOk
        (focusCombatDamage before (.hero original) 0 false)
        (firstDamageDealtTriggers prepared damaged batch.controller events))

set_option maxHeartbeats 3000000 in
private theorem finishDamageBatch_preserves {s : GameState} {p : PlayerId}
    {result : ReplacementState} {batch : DamageBatch} {rest : List Frame}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (finishDamageBatch s p result batch rest).1 := by
  have hprepared := settleObservedDamagePrevention_preserves result hwf hok hrb
  unfold finishDamageBatch
  generalize settleObservedDamagePrevention s result = outcome at hprepared ⊢
  obtain ⟨prepared, _⟩ := outcome
  dsimp only at hprepared ⊢
  split
  · rename_i sequence _
    let actual := remainingDamage result.event
    let original := (batch.remaining.head?.map Prod.fst).getD p
    let recipient := combatPacketDamagedHero result p
    let losses := applyDamageBatchLosses prepared { batch with settled := [(recipient, actual)] }
    let events := if actual == 0 then [] else [Event.damageDealt recipient .physical actual]
    have damaged : StepPreserves prepared losses :=
      applyDamageBatchLosses_preserves (s := prepared) _ hprepared.wf hprepared.ownerOk hprepared.rollbackOk
    have watched := observeCombatDamagePacket_preserves s prepared batch original recipient events
      damaged.wf damaged.ownerOk damaged.rollbackOk
    let hit := if original == recipient && result.damageSource == some (batch.controller, batch.source)
      then actual else 0
    have continued := continueCombatDamageSequence_preserves watched.wf watched.ownerOk watched.rollbackOk
      batch.controller batch.source sequence.preventable (sequence.dealt ++ [(.hero original, hit)]) rest sequence.remaining
    exact hprepared.trans (damaged.trans (watched.trans continued))
  · exact hprepared.trans (advanceOrCommitDamageBatch_preserves _ rest hprepared.wf hprepared.ownerOk hprepared.rollbackOk)

private theorem settleChosenLivingDamage_preserves {s : GameState} (target : ObjId)
    (result : ReplacementState) (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (settleChosenLivingDamage s target result).1 := by
  unfold settleChosenLivingDamage
  split
  · obtain ⟨hw, ho, hp, hc, hr⟩ := commitLivingDamage_inv hwf hok _ _ _ _ _ _ _
    exact ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
  · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

private theorem finishLivingDamagePrevention_preserves {s : GameState} {p : PlayerId}
    {target : ObjId} {result : ReplacementState} {rest : List Frame} {attack : Option ObjId}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (finishLivingDamagePrevention s p target result rest attack).1 := by
  unfold finishLivingDamagePrevention
  split
  · have settled := settleChosenLivingDamage_preserves target result hwf hok hrb
    let output := settleChosenLivingDamage s target result
    have queued := queueRuleEventTriggers_preserves settled.wf settled.ownerOk settled.rollbackOk
      output.2.1 (before := some s)
    exact settled.trans (queued.trans
      (continueCombatDamageSequence_preserves queued.wf queued.ownerOk queued.rollbackOk _ _ _ _ _ _))
  · have paid := settleObservedDamagePrevention_preserves result hwf hok hrb
    exact paid.trans (advanceOrCommitDamageBatch_preserves _ rest paid.wf paid.ownerOk paid.rollbackOk)
  · have settled := settleChosenLivingDamage_preserves target result hwf hok hrb
    let output := settleChosenLivingDamage s target result
    let attributed := if attack.isNone then result.damageSource else none
    have queued := queueRuleEventTriggers_preserves settled.wf settled.ownerOk settled.rollbackOk
      output.2.1 (before := some s) (source := attributed)
    cases attack with
    | none => exact settled.trans (queued.trans (pending_preserves queued.wf queued.ownerOk queued.rollbackOk _))
    | some id => exact settled.trans (queued.trans
        (finishCombatDamage_preserves queued.wf queued.ownerOk queued.rollbackOk id output.2.2 rest))


private theorem queuePalaceCombatEvents_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) (before : GameState)
    (events : List Event) (source : Option (PlayerId × ObjId)) :
    StepPreserves s (queuePalaceCombatEvents before s events source) :=
  sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

set_option maxHeartbeats 1500000 in
/-- Settling a damage event preserves the board invariants. -/
private theorem finishArcaneDamage_preserves {s : GameState} {p : PlayerId}
    {effects : List ReplacementEffect} {damage : ReplacementState} {rest : List Frame}
    {attack : Option ObjId} (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (finishArcaneDamage s p effects damage rest attack).1 := by
  let result := applyReplacementStage .outcome [] effects damage
  let outcome := settleDamage s p (preventionDamageKind damage) result
  let settled := outcome.1
  obtain ⟨hw, ho, hp, hc, hr⟩ := settleDamage_inv hwf hok p (preventionDamageKind damage) result
  have h : StepPreserves s settled :=
    ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
  unfold finishArcaneDamage
  dsimp only
  split
  · exact finishLivingDamagePrevention_preserves hwf hok hrb
  · split
    · exact finishDamageBatch_preserves hwf hok hrb
    · split
      · split
        · have redirected : StepPreserves settled (redirectedCombatDamage settled s outcome.2 result) := by
            unfold redirectedCombatDamage queueRuleEventTriggers
            exact sameBoard_preserves h.wf h.ownerOk h.rollbackOk rfl rfl rfl rfl rfl
          exact h.trans (redirected.trans
            (finishCombatDamage_preserves redirected.wf redirected.ownerOk redirected.rollbackOk _ 0 rest))
        · let departures := queueArenaDepartures_preserves h.wf h.ownerOk h.rollbackOk s outcome.2
          let firstDamage := result.damageSource.toList.flatMap fun (player, _) =>
            firstDamageDealtTriggers s settled player outcome.2
          have queued := queueFirstCombatDamageTriggers_preserves departures.wf departures.ownerOk
            departures.rollbackOk s firstDamage
          have palace := queuePalaceCombatEvents_preserves queued.wf queued.ownerOk queued.rollbackOk
            s outcome.2 result.damageSource
          exact h.trans (departures.trans (queued.trans (palace.trans
            (finishCombatDamage_preserves palace.wf palace.ownerOk palace.rollbackOk _ (remainingDamage result.event) rest))))
      · exact h.trans (sameBoard_preserves h.wf h.ownerOk h.rollbackOk rfl rfl rfl rfl rfl)

private theorem finishOrOrderDamageRewards_preserves {s : GameState} {p : PlayerId}
    {effects : List ReplacementEffect} {damage : ReplacementState} {rest : List Frame}
    {attack : Option ObjId} (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (finishOrOrderDamageRewards s p effects damage rest attack).1 := by
  unfold finishOrOrderDamageRewards
  dsimp only
  split
  · exact finishArcaneDamage_preserves hwf hok hrb
  · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

private theorem advanceArcaneDamage_preserves {s : GameState} {p : PlayerId}
    {effects : List ReplacementEffect} {damage : ReplacementState} {stage : ArcaneDamageStep}
    {rest : List Frame} {attack : Option ObjId} (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (advanceArcaneDamage s p effects damage stage rest attack).1 := by
  cases stage with
  | startStandard | readStandardStarter | standardGroup _ _ _ _ | chooseShatter _ _ _ _ _ =>
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  | readRewardStarter _ _ _ | rewardGroup _ _ _ | readRewardAmount _ _ _ =>
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  | finishRewardOrdering => exact finishOrOrderDamageRewards_preserves hwf hok hrb
  | offer =>
    unfold advanceArcaneDamage
    dsimp only
    split
    · exact finishOrOrderDamageRewards_preserves hwf hok hrb
    · split <;> exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  | readChoice =>
    unfold advanceArcaneDamage
    dsimp only
    split
    · exact finishOrOrderDamageRewards_preserves hwf hok hrb
    · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  | pay effect =>
    unfold advanceArcaneDamage
    dsimp only
    split
    · rename_i board hspend
      obtain ⟨h, _⟩ := spendAssetCost_preserves hwf hok hrb hspend
      exact h.trans (sameBoard_preserves h.wf h.ownerOk h.rollbackOk rfl rfl rfl rfl rfl)
    · split <;> exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  | chooseBarrierAmount _ | selectPermanent _ _ =>
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl

private theorem finishResolvedLayer_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (id : ObjId) (info : LayerInfo) (events : List Event) (rest : List Frame) :
    StepPreserves s (finishResolvedLayer s id info events rest) := by
  let queued := queueCardTriggers s (resolvedLayerEventTriggers s info events)
  let cleared : GameState := { queued with
    layerMeta := queued.layerMeta.erase id.n
    activeEffects := followRebanishingPermanent queued.activeEffects id events }
  have hclean : StepPreserves s cleared := sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  have hgsp : StepPreserves cleared (processGameStateWithDeaths cleared) :=
    processGameStateWithDeaths_core hclean.wf hclean.ownerOk hclean.rollbackOk
  let triggers := permanentEntryTriggers s info.fromArsenal events
  let finished := afterPermanentEntry (processGameStateWithDeaths cleared) triggers rest
  have hfinish : StepPreserves s finished := hclean.trans (hgsp.trans
    (afterPermanentEntry_preserves hgsp.wf hgsp.ownerOk hgsp.rollbackOk triggers rest))
  change StepPreserves s { finished with pending := resolvedLayerContinuation s info rest finished.pending }
  exact hfinish.withPending (resolvedLayerContinuation s info rest finished.pending)

private theorem clearCombatStackLayer_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) (id : ObjId) :
    StepPreserves s (clearCombatStackLayer s id).1 := by
  unfold clearCombatStackLayer
  let emptied := { s with layerMeta := s.layerMeta.erase id.n }
  have he : StepPreserves s emptied := sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  cases ho : s.obj? id with
  | none => exact he
  | some obj =>
    dsimp only
    split
    · split
      · cases hm : moveObj emptied id .eventDeck .bottom true with
        | none => exact he
        | some _ => exact he.trans (moveObj_preserves he.wf he.ownerOk he.rollbackOk hm)
      · cases hm : moveRuleObj emptied id (.player obj.owner .graveyard) .top false with
        | none => exact he
        | some outcome => exact he.trans (moveObj_preserves he.wf he.ownerOk he.rollbackOk hm)
    · have hm := removeNonPhysObj_meta emptied id
      have hp := removeNonPhysObj_physIds he.wf id
      exact he.trans ⟨removeNonPhysObj_wf he.wf id, removeNonPhysObj_ownerOk he.ownerOk id,
        GameState.RollbackOk.preserve he.rollbackOk hm.1 hm.2 hp, hp, hm.1⟩

private theorem clearCombatStack_preserves (layers : List ObjId) {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (clearCombatStack layers s).1 := by
  induction layers generalizing s with
  | nil => exact StepPreserves.refl hwf hok hrb
  | cons id rest ih =>
    have h := clearCombatStackLayer_preserves hwf hok hrb id
    exact h.trans (ih h.wf h.ownerOk h.rollbackOk)

private theorem beginCombatClose_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) (chain : CombatChain)
    (triggers : List (PendingTrigger × Bool)) (rest : List Frame) :
    StepPreserves s (beginCombatClose s chain triggers rest).1 := by
  unfold beginCombatClose
  dsimp only
  let started := { s with
    combat := some { chain with step := .close }
    delayedTriggers := s.delayedTriggers.filter
      (fun trigger => trigger.watch != DelayedTriggerWatch.combatClose) }
  have hs : StepPreserves s started := sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  let layers := (s.zone .stack).filter (isCombatLayerToClear s)
  let cleared := clearCombatStack layers started
  have hc : StepPreserves started cleared.1 := clearCombatStack_preserves layers hs.wf hs.ownerOk hs.rollbackOk
  let candidate := queueCardTriggers cleared.1 triggers
  have ht : StepPreserves cleared.1 candidate :=
    sameBoard_preserves hc.wf hc.ownerOk hc.rollbackOk rfl rfl rfl rfl rfl
  let queued := queueArenaDepartures_preserves ht.wf ht.ownerOk ht.rollbackOk s cleared.2
  have follow := sameBoard_preserves queued.wf queued.ownerOk queued.rollbackOk
    (s' := (beginCombatClose s chain triggers rest).1) rfl rfl rfl rfl rfl
  exact hs.trans (hc.trans (ht.trans (queued.trans follow)))

private theorem preservesOfOutput {s s' : GameState} {events : List Event}
    {output : GameState × List Event} (h : some output = some (s', events))
    (preserved : StepPreserves s output.1) : StepPreserves s s' := by
  have hs : output.1 = s' := congrArg Prod.fst (Option.some.inj h)
  exact hs ▸ preserved

private theorem finishCombatClose_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) (rest : List Frame) :
    StepPreserves s (finishCombatClose s rest).1 := by
  unfold finishCombatClose
  let closed := closeCombatChainStep s
  obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := closeCombatChainStep_inv hwf hok
  have hp1s : StepPreserves s closed.1 :=
    ⟨hwf1, hok1, GameState.RollbackOk.preserve hrb hc1 hr1 hp1, hp1, hc1⟩
  let queued := queueArenaDepartures_preserves hwf1 hok1 hp1s.rollbackOk s closed.2
  exact hp1s.trans (queued.trans
    (processGameStateWithDeaths_preserves queued.wf queued.ownerOk queued.rollbackOk _))

private theorem closeWithInvalidAttack_preserves {s : GameState} (attack : ObjId) (rest : List Frame)
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk) :
    StepPreserves s (closeWithInvalidAttack s attack rest).1 := by
  let moved := if s.locate attack == some .stack then clearCombatStackLayer s attack else (s, [])
  have hm : StepPreserves s moved.1 := by
    dsimp only [moved]
    split
    · exact clearCombatStackLayer_preserves hwf hok hrb attack
    · exact StepPreserves.refl hwf hok hrb
  let queued := queueRuleEventTriggers moved.1 moved.2 (before := some s)
  have ready : StepPreserves moved.1 queued :=
    queueRuleEventTriggers_preserves hm.wf hm.ownerOk hm.rollbackOk moved.2 (before := some s)
  let close (state : GameState) : GameState :=
    let chain := state.combat.getD { step := .attack, links := [] }
    { state with combat := some chain, pending := .combatStep .close attack :: rest }
  have markClose (state : GameState) (wf : state.WF) (owner : state.OwnerOk)
      (rollback : state.RollbackOk) : StepPreserves state (close state) :=
    sameBoard_preserves (s := state) (s' := close state) wf owner rollback rfl rfl rfl rfl rfl
  change StepPreserves s (close queued)
  exact StepPreserves.trans (s2 := moved.1) hm
    (StepPreserves.trans (s2 := queued) ready (markClose queued ready.wf ready.ownerOk ready.rollbackOk))

private theorem runResolvedEffectStep_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool) (env : List (VarId × Int))
    (todo : List Effect) (rest : List Frame) :
    StepPreserves s (runResolvedEffectStep s ctrl src fromArsenal env todo rest).1 := by
  have hmeta := interpRunStep_meta hwf hok ctrl src fromArsenal env todo rest
  have hperm := interpRunStep_physIds hwf hok ctrl src fromArsenal env todo rest
  have interpret : StepPreserves s (interpRunStep s ctrl src fromArsenal env todo rest).1 :=
    ⟨interpRunStep_wf hwf hok ctrl src fromArsenal env todo rest,
      interpRunStep_ownerOk hwf hok ctrl src fromArsenal env todo rest,
      GameState.RollbackOk.preserve hrb hmeta.1 hmeta.2 hperm, hperm, hmeta.1⟩
  unfold runResolvedEffectStep
  split
  · dsimp only
    split
    · split <;> exact pending_preserves hwf hok hrb _
    · split
      · exact placeSourceEquipmentDefense_preserves hwf hok hrb _ _ _ _
      · exact placeSourceEquipmentDefense_preserves hwf hok hrb _ _ _ _
      · exact pending_preserves hwf hok hrb _
  · split
    · exact pending_preserves hwf hok hrb _
    · split
      · exact pending_preserves hwf hok hrb _
      · dsimp only
        split
        · exact pending_preserves hwf hok hrb _
        · split
          · exact pending_preserves hwf hok hrb _
          · rename_i hplace
            have hp := placeEquipmentDefender_preserves hwf hok hrb hplace
            exact hp.trans (sameBoard_preserves hp.wf hp.ownerOk hp.rollbackOk rfl rfl rfl rfl rfl)
  · exact finishOrChooseDefendingRecipients_preserves hwf hok hrb _ _ _ _ _
  · exact interpret

private theorem runEffectWithTriggers_preserves {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool) (env : List (VarId × Int))
    (todo : List Effect) (rest : List Frame) :
    StepPreserves s (runEffectWithTriggers s ctrl src fromArsenal env todo rest).1 := by
  let todo := resolveCombatEffectConditions s ctrl src todo
  let ran := runResolvedEffectStep s ctrl src fromArsenal env todo rest
  let effectController := (todo.head?.map (effectSourceController ctrl)).getD ctrl
  let actionDraw := (ran.2.any fun | .drawn _ _ => true | _ => false) && effectFromActionCard s src rest
  have hRun := runResolvedEffectStep_preserves hwf hok hrb ctrl src fromArsenal env todo rest
  let cleared := clearOrphanedSubcards ran.1
  let events := if cleared.2.isEmpty then ran.2 else ran.2 ++ cleared.2
  have hClear := clearOrphanedSubcards_preserves hRun.wf hRun.ownerOk hRun.rollbackOk
  exact (hRun.trans hClear).trans (queueRuleEventTriggers_preserves hClear.wf hClear.ownerOk
    hClear.rollbackOk (ruleTriggerEventsForEffect s.phase events) (resolvingActionOrActivation s rest) (before := some s)
    (source := some (effectController, src)) (drawFromActionCard := actionDraw)
    (destroyer := todo.head?.bind (effectDestroyer ctrl)))

private theorem revealPalaceEvent_preserves {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (hrb : s.RollbackOk) (player : PlayerId) : StepPreserves s (revealPalaceEvent s player).1 := by
  obtain ⟨wf, owners, physical, config, rollback⟩ := revealPalaceEvent_inv hwf hok player
  exact ⟨wf, owners, GameState.RollbackOk.preserve hrb config rollback physical, physical, config⟩

set_option maxHeartbeats 55000000 in
/-- One `microStep` preserves `WF`, `OwnerOk`, `RollbackOk`, `physIds`, and `config` (L2 + L4). -/
theorem microStep_preserves {s s' : GameState} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : microStep s = some (s', es)) :
    StepPreserves s s' := by
  unfold microStep at h
  split at h
  · -- payEffectResources
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    unfold payEffectResources
    dsimp only
    split
    · rename_i paid hpaid
      obtain ⟨hp, _⟩ := spendAssetCost_preserves hwf hok hrb hpaid
      exact hp.trans (sameBoard_preserves hp.wf hp.ownerOk hp.rollbackOk rfl rfl rfl rfl rfl)
    · split <;> exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- revealLoadouts
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    have hperm : (revealAllLoadouts s).physIds.Perm s.physIds := by rw [revealAllLoadouts_physIds]
    exact ⟨GameState.WF.congr (revealAllLoadouts_wf hwf) rfl rfl rfl rfl,
           GameState.OwnerOk.congr (revealAllLoadouts_ownerOk hok) rfl rfl,
           GameState.RollbackOk.preserve hrb rfl rfl hperm,
           hperm, rfl⟩
  · -- openingDraws
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- draw 0
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- draw (n + 1)
    rename_i p _ _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    have hmeta := drawOne_meta s p
    have hperm := drawOne_physIds hwf (p := p)
    exact ⟨GameState.WF.congr (drawOne_wf hwf) rfl rfl rfl rfl,
           GameState.OwnerOk.congr (drawOne_ownerOk hwf hok) rfl rfl,
           GameState.RollbackOk.preserve hrb hmeta.1 hmeta.2 hperm,
           hperm, hmeta.1⟩
  · -- beginTurn
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
               GameState.OwnerOk.congr hok rfl rfl,
               GameState.RollbackOk.of_none rfl,
               List.Perm.refl _, rfl⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- startPhaseWork
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- actionPhaseStart
    rename_i player _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    let begun := { s.startActionPhaseEffects player with phase := .actionPhase }
    let every := begun.turnOrder.flatMap fun controller =>
      (installedCardTriggers begun controller (· == .onEachActionPhase)).map fun (trigger, once) =>
        ({ trigger with effect := (trigger.effect.bindHeroTarget player).getD trigger.effect }, once)
    let queued := queueCardTriggers begun (installedCardTriggers begun player (· == .onStartOfActionPhase) ++ every)
    let ready := queued.setPool player ((s.poolOf player).addActionPoints 1)
    have prepared : StepPreserves s ready := sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    have flipped := revealPalaceEvent_preserves prepared.wf prepared.ownerOk prepared.rollbackOk player
    exact prepared.trans (flipped.trans
      (sameBoard_preserves flipped.wf flipped.ownerOk flipped.rollbackOk rfl rfl rfl rfl rfl))
  · -- playPayCost
    rename_i p layerId _ _ cost _ _
    dsimp only at h
    generalize hspend : spendAssetCost s p (attackRecipientPaymentCost s p layerId cost) = outcome at h
    cases outcome with
    | some s1 =>
      obtain ⟨hp1, _⟩ := spendAssetCost_preserves hwf hok hrb hspend
      dsimp only at h
      split at h
      · exact hp1.trans (finishBoostedPlay_preserves hp1.wf hp1.ownerOk (Option.some.inj h))
      · split at h
        · split at h
          · rename_i _ hfinish
            cases h
            exact hp1.trans (finishPaidActivation_preserves hp1.wf hp1.ownerOk hp1.rollbackOk hfinish)
          · cases h
            exact rollbackPlay_preserves hwf hok hrb _
        · split at h
          · cases h
            exact hp1.trans (sameBoard_preserves hp1.wf hp1.ownerOk hp1.rollbackOk rfl rfl rfl rfl rfl)
          · split at h
            · split at h
              · rename_i result hpaid
                cases h
                exact hp1.trans (selectedPermanentCost_preserves hp1.wf hp1.ownerOk hp1.rollbackOk hpaid)
              · cases h
                exact rollbackPlay_preserves hwf hok hrb _
            · split at h
              · split at h
                · split at h
                  · rename_i moved id hm
                    cases h
                    have hmove := moveObj_preserves hp1.wf hp1.ownerOk hp1.rollbackOk hm
                    exact hp1.trans ⟨GameState.WF.congr hmove.wf rfl rfl rfl rfl,
                      GameState.OwnerOk.congr hmove.ownerOk rfl rfl,
                      GameState.RollbackOk.of_none rfl, hmove.physIds, hmove.config⟩
                  · cases h
                    exact rollbackPlay_preserves hwf hok hrb _
                · cases h
                  exact rollbackPlay_preserves hwf hok hrb _
              · split at h
                · split at h
                  · cases h
                    exact hp1.trans (sameBoard_preserves hp1.wf hp1.ownerOk hp1.rollbackOk rfl rfl rfl rfl rfl)
                  · cases h
                    exact rollbackPlay_preserves hwf hok hrb _
                · split at h
                  · split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                      exact hp1.trans (sameBoard_preserves hp1.wf hp1.ownerOk hp1.rollbackOk rfl rfl rfl rfl rfl)
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                      exact rollbackPlay_preserves hwf hok hrb _
                  · split at h
                    · split at h
                      · have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
                        rw [← heq]
                        exact hp1.trans (sameBoard_preserves hp1.wf hp1.ownerOk hp1.rollbackOk rfl rfl rfl rfl rfl)
                      · have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
                        rw [← heq]
                        exact rollbackPlay_preserves hwf hok hrb _
                    · split at h
                      · unfold finishPaidPlayWithLife at h
                        split at h
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                          exact ⟨GameState.WF.congr hp1.wf rfl rfl rfl rfl,
                            GameState.OwnerOk.congr hp1.ownerOk rfl rfl,
                            GameState.RollbackOk.of_none rfl, hp1.physIds, hp1.config⟩
                        · split at h
                          · cases h
                            exact rollbackPlay_preserves hwf hok hrb _
                          · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                            exact ⟨GameState.WF.congr hp1.wf rfl rfl rfl rfl,
                              GameState.OwnerOk.congr hp1.ownerOk rfl rfl,
                              GameState.RollbackOk.of_none rfl, hp1.physIds, hp1.config⟩
                      · split at h
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                          exact hp1.trans (sameBoard_preserves hp1.wf hp1.ownerOk hp1.rollbackOk rfl rfl rfl rfl rfl)
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                          exact rollbackPlay_preserves hwf hok hrb _
    | none =>
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact rollbackPlay_preserves hwf hok hrb _
  · -- arcaneDamage
    have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
    rw [← heq]
    exact advanceArcaneDamage_preserves hwf hok hrb
  · -- payRandomDiscard
    rename_i p layerId fromArsenal modeIdx count rest _
    let ids := (s.zone (.player p .hand)).take count
    have hinv := discardManyObjs_inv p ids hwf hok
    dsimp only at h
    generalize discardManyObjs s p ids = paid at h hinv
    rcases paid with ⟨paidState, events⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := hinv
    have hPaid : StepPreserves s paidState :=
      ⟨hwf1, hok1, GameState.RollbackOk.preserve hrb hc1 hr1 hp1, hp1, hc1⟩
    let marked := markRandomDiscards events
    have hQueued := queueRuleEventTriggers_preserves hPaid.wf hPaid.ownerOk hPaid.rollbackOk marked
    exact hPaid.trans (hQueued.trans
      (finishPaidPlay_preserves_board hQueued.wf hQueued.ownerOk p layerId fromArsenal modeIdx rest _
        (discardEvents := marked)))
  · -- payRandomBanish
    rename_i p layerId fromArsenal modeIdx count fromHand rest _
    let ids := (randomBanishCostCards s p fromHand).take count
    have hinv := banishManyObjs_inv p false ids hwf hok
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · generalize banishManyObjs s p false ids = paid at h hinv
      rcases paid with ⟨paidState, events⟩
      have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
      rw [← heq]
      obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := hinv
      have hPaid : StepPreserves s paidState :=
        ⟨hwf1, hok1, GameState.RollbackOk.preserve hrb hc1 hr1 hp1, hp1, hc1⟩
      let recorded := recordBanishPayment paidState p layerId events
      have hRecorded : StepPreserves paidState recorded :=
        sameBoard_preserves hPaid.wf hPaid.ownerOk hPaid.rollbackOk rfl rfl rfl rfl rfl
      have hQueued := queueRuleEventTriggers_preserves hRecorded.wf hRecorded.ownerOk hRecorded.rollbackOk
        events (before := some s)
      exact hPaid.trans (hRecorded.trans (hQueued.trans
        (finishPaidPlay_preserves_board hQueued.wf hQueued.ownerOk p layerId fromArsenal modeIdx rest)))
  · -- resolveStack
    split at h
    · split at h <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- finishResolve
    rename_i layerId rest _
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      unfold finishMeldRight
      let info := s.layerMeta.getD layerId.n { controller := s.active.getD ⟨0⟩ }
      let marked := { s with layerMeta := s.layerMeta.insert layerId.n { info with meldRightResolved := true } }
      have hMarked : StepPreserves s marked := sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      have hSettled := processGameStateWithDeaths_core hMarked.wf hMarked.ownerOk hMarked.rollbackOk
      exact hMarked.trans (hSettled.trans
        (afterPermanentEntry_preserves hSettled.wf hSettled.ownerOk hSettled.rollbackOk [] rest))
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    let info := s.layerMeta.getD layerId.n { controller := s.active.getD ⟨0⟩ }
    let isDefReact := isDefenseReactionLayer s layerId
    let joinsDefense := isDefReact && canResolveDefenseReaction s layerId info
    let s1 := if resolvedLayerGoAgain s layerId info && (!isDefReact || joinsDefense) then
      s.setPool info.controller ((s.poolOf info.controller).addActionPoints 1) else s
    have hp1 : StepPreserves s s1 := by
      dsimp only [s1]
      split
      · exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · exact StepPreserves.refl hwf hok hrb
    let p2 :=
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
             [Event.moved layerId id' .stack .combatChain])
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
    have hp2 : StepPreserves s1 p2.1 := by
      dsimp only [p2]
      split
      · split
        · cases hm : moveObj s1 layerId .combatChain .top false with
          | none => exact StepPreserves.refl hp1.wf hp1.ownerOk hp1.rollbackOk
          | some res =>
            have hpm := moveObj_preserves hp1.wf hp1.ownerOk hp1.rollbackOk hm
            exact hpm.trans (sameBoard_preserves hpm.wf hpm.ownerOk hpm.rollbackOk rfl rfl rfl rfl rfl)
        · cases ho : s1.obj? layerId with
          | none => exact StepPreserves.refl hp1.wf hp1.ownerOk hp1.rollbackOk
          | some o =>
            dsimp only
            cases o.kind with
            | layer _ _ _ _ =>
              have hrm := removeNonPhysObj_meta s1 layerId
              have hrp := removeNonPhysObj_physIds hp1.wf layerId
              exact ⟨removeNonPhysObj_wf hp1.wf layerId,
                     removeNonPhysObj_ownerOk hp1.ownerOk layerId,
                     GameState.RollbackOk.preserve hp1.rollbackOk hrm.1 hrm.2 hrp,
                     hrp, hrm.1⟩
            | card _ _ | createdCard _ | token _ | attackProxy _ _ =>
              dsimp only
              cases hm : moveRuleObj s1 layerId _ _ _ with
              | none => exact StepPreserves.refl hp1.wf hp1.ownerOk hp1.rollbackOk
              | some res =>
                have moved := moveObj_preserves hp1.wf hp1.ownerOk hp1.rollbackOk hm
                let receiver := resolvedPermanentController s1 layerId info
                let payCrank := receiver.isSome && info.crankOnEntry
                have crank := settleCardCrank_inv moved.wf moved.ownerOk info.controller res.2 payCrank
                obtain ⟨w, o, p, c, r⟩ := crank
                exact moved.trans ⟨w, o, GameState.RollbackOk.preserve moved.rollbackOk c r p, p, c⟩
      · exact StepPreserves.refl hp1.wf hp1.ownerOk hp1.rollbackOk
    let goAgain := if resolvedLayerGoAgain s layerId info && (!isDefReact || joinsDefense) then
      goAgainResolutionTriggers s info.controller else []
    let queued := queueCardTriggers p2.1 (goAgain ++ weaponAttackKeywordGainTriggers s p2.1)
    have hq : StepPreserves p2.1 queued :=
      sameBoard_preserves hp2.wf hp2.ownerOk hp2.rollbackOk rfl rfl rfl rfl rfl
    exact hp1.trans (hp2.trans (hq.trans
      (finishResolvedLayer_preserves hq.wf hq.ownerOk hq.rollbackOk layerId info p2.2 rest)))
  · -- combatStep .layer
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- combatStep .attack
    rename_i layerId rest _
    let info := s.layerMeta.getD layerId.n { controller := s.active.getD ⟨0⟩ }
    dsimp only at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact closeWithInvalidAttack_preserves layerId rest hwf hok hrb
    · let ready := normalizeLayerAttackRecipients s layerId info
      obtain ⟨hc, ho, hz, hn, hr, -⟩ := normalizeLayerAttackRecipients_fields s layerId info
      have prepared : StepPreserves s ready := sameBoard_preserves hwf hok hrb hc ho hz hn hr
      have hinv := enterAttackStep_inv prepared.wf prepared.ownerOk layerId info.controller
      generalize enterAttackStep ready layerId info.controller = entered at h hinv
      rcases entered with ⟨enteredState, attack, events⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := hinv
      exact prepared.trans ⟨GameState.WF.congr hwf1 rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok1 rfl rfl,
        GameState.RollbackOk.preserve prepared.rollbackOk hc1 hr1 hp1, hp1, hc1⟩
  · -- combatStep .defend
    rename_i attack rest _
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    obtain ⟨hc, ho, hz, hn, hr, -⟩ := startDefending_fields s attack rest
    exact sameBoard_preserves hwf hok hrb hc ho hz hn hr
  · -- combatStep .reaction
    rename_i atkId rest _
    dsimp only at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact closeWithInvalidAttack_preserves atkId rest hwf hok hrb
    · cases hact : s.combat.bind CombatChain.activeLink? with
      | none =>
        rw [hact] at h; dsimp only at h
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      | some link =>
        rw [hact] at h; dsimp only at h
        split at h
        · simp only [Option.bind_some] at h
          cases ha : link.attack with
          | none =>
            simp only [ha, Option.map_none, Option.getD_none, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have queued := queueArenaDepartures_preserves hwf hok hrb s []
            exact queued.trans
              (sameBoard_preserves queued.wf queued.ownerOk queued.rollbackOk rfl rfl rfl rfl rfl)
          | some attackId =>
            simp only [ha, Option.map_some, Option.getD_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨hw, ho, hp, hc, hr⟩ := destroyByPhantasm_inv hwf hok attackId
            have applied : StepPreserves s (destroyByPhantasm s attackId).1 :=
              ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
            have queued := queueArenaDepartures_preserves hw ho applied.rollbackOk s
              (destroyByPhantasm s attackId).2
            exact applied.trans (queued.trans
              (sameBoard_preserves queued.wf queued.ownerOk queued.rollbackOk rfl rfl rfl rfl rfl))
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- combatStep .damage
    rename_i atkId rest _
    dsimp only at h
    cases hl : s.combat.bind CombatChain.activeLink? with
    | none =>
      rw [hl] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact finishCombatDamage_preserves hwf hok hrb _ _ _
    | some link =>
      rw [hl] at h
      dsimp only at h
      split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
        exact closeWithInvalidAttack_preserves atkId rest hwf hok hrb
      · split at h
        · have state : _ = s' := congrArg Prod.fst (Option.some.inj h)
          rw [← state]
          exact startCombatDamageSequence_preserves hwf hok hrb _ _ _
        · split at h
          · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
            exact finishCombatDamage_preserves hwf hok hrb _ _ _
          · cases ht : link.attackRecipient.bind AttackTarget.permanent? with
            | some target =>
              rw [ht] at h
              dsimp only at h
              cases hliving : livingDamagePreventionFrame? s link.attacker atkId target .physical
                  (modifiedDamageAmount s atkId .physical (linkDamageBeforePrevention s link))
                  (linkDamagePreventable s link) (attack := some atkId) with
              | some prevention =>
                rw [hliving] at h
                obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
                exact pending_preserves hwf hok hrb _
              | none =>
                rw [hliving] at h
                let output := execPrim s link.attacker atkId [] (.dealDamageToLiving .physical (.declared target)
                  (.const (Int.ofNat (linkDamageBeforePrevention s link))) (linkDamagePreventable s link))
                have houtput := execPrim_inv hwf hok link.attacker atkId []
                  (.dealDamageToLiving .physical (.declared target)
                    (.const (Int.ofNat (linkDamageBeforePrevention s link))) (linkDamagePreventable s link))
                obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
                obtain ⟨hw, ho, hp, hcfg, hr⟩ := houtput
                have applied : StepPreserves s output.1 :=
                  ⟨hw, ho, GameState.RollbackOk.preserve hrb hcfg hr hp, hp, hcfg⟩
                let dealt := output.2.1.findSome? fun
                  | .damageDealtToLivingCard _ .physical n => some n
                  | _ => none
                have queued := queueRuleEventTriggers_preserves hw ho applied.rollbackOk output.2.1 (before := some s)
                exact applied.trans (queued.trans
                  (finishCombatDamage_preserves queued.wf queued.ownerOk queued.rollbackOk atkId (dealt.getD 0) rest))
            | none =>
              rw [ht] at h
              cases hp : damagePreventionFrame? s link.defender .physical
                  (linkDamageBeforePrevention s link) (some atkId)
                  (origin := some (link.attacker, atkId))
                  (preventable := linkDamagePreventable s link) with
              | some prevention =>
                rw [hp] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
              | none =>
                rw [hp] at h
                have hinv := applyDamageWithPrevention_inv hwf hok link.defender .physical
                  (linkDamageBeforePrevention s link) (origin := some (link.attacker, atkId))
                    (preventable := linkDamagePreventable s link)
                cases hdmg : applyDamageWithPrevention s link.defender .physical
                    (linkDamageBeforePrevention s link) (origin := some (link.attacker, atkId))
                    (preventable := linkDamagePreventable s link) with
                | mk settled events =>
                  rw [hdmg] at h hinv
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                  obtain ⟨hw, ho, hp, hc, hr⟩ := hinv
                  have applied : StepPreserves s settled :=
                    ⟨hw, ho, GameState.RollbackOk.preserve hrb hc hr hp, hp, hc⟩
                  let departures := queueArenaDepartures_preserves hw ho applied.rollbackOk s events
                  let firstDamage := firstDamageDealtTriggers s settled link.attacker events
                  have queued := queueFirstCombatDamageTriggers_preserves departures.wf departures.ownerOk
                    departures.rollbackOk s firstDamage
                  let amount := (events.reverse.findSome? fun
                    | .damageDealt _ .physical n => some n
                    | _ => none).getD 0
                  have palace := queuePalaceCombatEvents_preserves queued.wf queued.ownerOk queued.rollbackOk
                    s events (some (link.attacker, atkId))
                  exact applied.trans (departures.trans (queued.trans (palace.trans
                    (finishCombatDamage_preserves palace.wf palace.ownerOk palace.rollbackOk atkId amount rest))))
  · -- combatStep .resolution
    dsimp only at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        split <;> exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- combatStep .close
    dsimp only at h
    split at h
    · exact preservesOfOutput h (finishCombatClose_preserves hwf hok hrb _)
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      · split at h
        · exact preservesOfOutput h (finishCombatClose_preserves hwf hok hrb _)
        · exact preservesOfOutput h (beginCombatClose_preserves hwf hok hrb _ _ _)
  · -- finishCombatClose
    exact preservesOfOutput h (finishCombatClose_preserves hwf hok hrb _)
  · -- gameStateProcess
    exact preservesOfOutput h (processGameStateWithDeaths_preserves hwf hok hrb _)
  · -- run (L4!)
    rename_i ctrl src fromArsenal env todo rest _
    have hs' : (runEffectWithTriggers s ctrl src fromArsenal env todo rest).1 = s' :=
      congrArg Prod.fst (Option.some.inj h)
    exact hs' ▸ runEffectWithTriggers_preserves hwf hok hrb ctrl src fromArsenal env todo rest
  · -- optStep 0
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- optStep (n + 1)
    split at h <;>
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- endPhaseStart
    rename_i tp rest _
    split at h
    split at h
    · have queued : StepPreserves s (queueEndPhaseBloodDebt s tp) :=
        sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
      exact preservesOfOutput h (queued.trans
        (beginEndPhase_preserves queued.wf queued.ownerOk queued.rollbackOk tp rest []))
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- endPhaseArsenal
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- returnPitch
    split at h <;>
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- endTurnCleanup
    rename_i tp _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    have hwf0 := resetAlliesLife_wf hwf
    have hok0 := resetAlliesLife_ownerOk hok
    have hp0 : (resetAlliesLife s).physIds = s.physIds := resetAlliesLife_physIds s
    let skip := fun id =>
      (resetAlliesLife s).untapForbidden id || (resetAlliesLife s).skipsEndPhaseUntap id
    have hperm : (untapPlayer (resetAlliesLife s) tp skip).physIds.Perm s.physIds := by
      rw [untapPlayer_physIds (resetAlliesLife s) tp skip, hp0]
    exact ⟨GameState.WF.congr (untapPlayer_wf hwf0 tp skip) rfl rfl rfl rfl,
           GameState.OwnerOk.congr (untapPlayer_ownerOk hok0 tp skip) rfl rfl,
           GameState.RollbackOk.preserve hrb rfl rfl hperm,
           hperm, rfl⟩
  · -- endTurnFinish
    cases h
    exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · -- flushTriggers
    dsimp only at h
    split at h <;>
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
  · cases h

/-- `advance` preserves `StepPreserves`. -/
theorem advance_preserves :
    ∀ (n : Nat) {s s' : GameState} {es es' : List Event},
      s.WF → s.OwnerOk → s.RollbackOk →
      advance n s es = .ok (s', es') → StepPreserves s s'
  | 0, s, s', es, es', hwf, hok, hrb, h => by
    unfold advance at h
    cases hchoice : arsenalOverflowChoice? s with
    | some choice =>
      simp only [hchoice, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    | none =>
      simp only [hchoice] at h
      split at h
      · split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          exact StepPreserves.refl hwf hok hrb
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact StepPreserves.refl hwf hok hrb
  | n + 1, s, s', es, es', hwf, hok, hrb, h => by
    unfold advance at h
    cases hchoice : arsenalOverflowChoice? s with
    | some choice =>
      simp only [hchoice, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact sameBoard_preserves hwf hok hrb rfl rfl rfl rfl rfl
    | none =>
      simp only [hchoice] at h
      split at h
      · split at h
        · split at h
          · rename_i s1 es1 hm
            have h1 := microStep_preserves hwf hok hrb hm
            let settled := settleTemporaryBanishments s1
            have h2 := settleTemporaryBanishments_preserves h1.wf h1.ownerOk h1.rollbackOk
            have h3 : StepPreserves settled.1 (recordCombatStatGain s settled.1 (es1 ++ settled.2)) :=
              sameBoard_preserves h2.wf h2.ownerOk h2.rollbackOk rfl rfl rfl rfl rfl
            exact h1.trans (h2.trans (h3.trans (advance_preserves n h3.wf h3.ownerOk h3.rollbackOk h)))
          · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          exact StepPreserves.refl hwf hok hrb
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact StepPreserves.refl hwf hok hrb

/-- Full step preservation bundle (I1 + I3 + RollbackOk). -/
theorem step_preserves {fuel : Nat} {s s' : GameState} {a : Action} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : step fuel s a = .ok (s', es)) : StepPreserves s s' := by
  unfold step at h
  split at h
  · rename_i hl
    split at h
    · rename_i s1 es1 ha
      have h1 := applyAction_preserves hwf hok hrb hl ha
      let settled := settleTemporaryBanishments s1
      have h2 := settleTemporaryBanishments_preserves h1.wf h1.ownerOk h1.rollbackOk
      have h3 : StepPreserves settled.1 (recordCombatStatGain s settled.1 (es1 ++ settled.2)) :=
        sameBoard_preserves h2.wf h2.ownerOk h2.rollbackOk rfl rfl rfl rfl rfl
      exact h1.trans (h2.trans (h3.trans (advance_preserves fuel h3.wf h3.ownerOk h3.rollbackOk h)))
    · cases h
  · cases h

/-- **I3**: `step` preserves structural well-formedness `WF`. -/
theorem step_wf {fuel : Nat} {s s' : GameState} {a : Action} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : step fuel s a = .ok (s', es)) : s'.WF :=
  (step_preserves hwf hok hrb h).wf

/-- `step` preserves `OwnerOk`. -/
theorem step_ownerOk {fuel : Nat} {s s' : GameState} {a : Action} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : step fuel s a = .ok (s', es)) : s'.OwnerOk :=
  (step_preserves hwf hok hrb h).ownerOk

/-- **I1**: `step` preserves the multiset of all physical cards across the entire game. -/
theorem step_physIds {fuel : Nat} {s s' : GameState} {a : Action} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (hrb : s.RollbackOk)
    (h : step fuel s a = .ok (s', es)) : s'.physIds.Perm s.physIds :=
  (step_preserves hwf hok hrb h).physIds

/-- **I6** (completeness): `step` accepts an action only if it satisfies `Legal`. -/
theorem legal_of_step_ok {fuel : Nat} {s : GameState} {a : Action} {r : GameState × List Event}
    (h : step fuel s a = .ok r) : Legal s a := by
  unfold step at h
  split at h
  · assumption
  · cases h

/-- Illegal actions are always rejected with `.error .illegal`. -/
theorem step_illegal {fuel : Nat} {s : GameState} {a : Action} (h : ¬ Legal s a) :
    step fuel s a = .error .illegal := by
  simp [step, h]

/-- **I15** (automatic work): increasing `fuel` preserves a successful `advance` result. -/
theorem advance_mono :
    ∀ (n : Nat) {m : Nat} {s : GameState} {es : List Event} {r : GameState × List Event},
      advance n s es = .ok r → n ≤ m → advance m s es = .ok r
  | 0, m, s, es, r, h, _ => by
    cases m with
    | zero => exact h
    | succ k =>
      unfold advance at h ⊢
      cases hchoice : arsenalOverflowChoice? s with
      | some choice => simpa only [hchoice] using h
      | none =>
        simp only [hchoice] at h ⊢
        split at h
        · split at h
          · cases h
          · rename_i hf
            simpa [hf] using h
        · exact h
  | n + 1, m, s, es, r, h, hnm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold advance at h ⊢
    cases hchoice : arsenalOverflowChoice? s with
    | some choice => simpa only [hchoice] using h
    | none =>
      simp only [hchoice] at h ⊢
      split at h
      · split at h
        · rename_i hf
          simp only [hf, ite_true] at h ⊢
          split at h
          · exact advance_mono n h (by omega)
          · cases h
        · rename_i hf
          simpa [hf] using h
      · exact h

/-- **I15**: increasing `fuel` preserves a successful `step` result. -/
theorem step_mono {n m : Nat} {s : GameState} {a : Action} {r : GameState × List Event}
    (h : step n s a = .ok r) (hnm : n ≤ m) : step m s a = .ok r := by
  by_cases hl : Legal s a
  · cases ha : applyAction s a with
    | none => simp [step, hl, ha] at h
    | some r1 =>
      simp only [step, hl, ha, ite_true] at h ⊢
      exact advance_mono n h hnm
  · simp [step, hl] at h

set_option maxHeartbeats 800000 in
/-- **I6** (frame enumeration): `legalFrameActions` matches `LegalFrame` for player actions. -/
theorem legalFrameActions_iff (s : GameState) (a : Action) :
    a ∈ legalFrameActions s ↔ LegalFrame s a ∧ a.actor.isPlayer = true := by
  obtain ⟨actor, kind⟩ := a
  unfold legalFrameActions LegalFrame
  rcases hp : s.pending with _ | ⟨f, rest⟩
  · cases kind <;> cases actor <;> simp [Actor.isPlayer]
  · cases f with
    | chanceFirstPlayer =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer]
    | chooseFirstPlayer chooser =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer, mem_allPlayers_iff]
      grind
    | chooseLoadout p =>
      cases actor with
      | player q =>
        cases kind with
        | loadoutEquip id =>
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_map, List.mem_filter,
            Action.mk.injEq, Actor.player.injEq, ActionKind.loadoutEquip.injEq]
          constructor
          · rintro ((⟨x, ⟨_, hdest⟩, rfl, rfl⟩ | ⟨_, _, _, hcontra⟩) | hdone)
            · exact ⟨rfl, hdest⟩
            · cases hcontra
            · split at hdone <;> simp at hdone
          · rintro ⟨rfl, hdest⟩
            left; left
            cases hd : loadoutEquipDest? s q id with
            | none => rw [hd] at hdest; simp at hdest
            | some dst =>
              exact ⟨id, ⟨(loadoutEquipDest?_spec hd).1, hdest⟩, rfl, rfl⟩
        | loadoutToDeck id =>
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_map, List.mem_filter,
            Action.mk.injEq, Actor.player.injEq, ActionKind.loadoutToDeck.injEq]
          constructor
          · rintro ((⟨_, _, _, hcontra⟩ | ⟨x, ⟨_, hcan⟩, rfl, rfl⟩) | hdone)
            · cases hcontra
            · exact ⟨rfl, hcan⟩
            · split at hdone <;> simp at hdone
          · rintro ⟨rfl, hcan⟩
            left; right
            exact ⟨id, ⟨mem_inventory_of_loadoutCanAddDeck hcan, hcan⟩, rfl, rfl⟩
        | loadoutDone =>
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_map, List.mem_filter,
            Action.mk.injEq, Actor.player.injEq]
          constructor
          · rintro ((⟨_, _, _, hcontra⟩ | ⟨_, _, _, hcontra⟩) | hdone)
            · cases hcontra
            · cases hcontra
            · split at hdone
              · rename_i hfin
                simp only [List.mem_singleton, Action.mk.injEq, Actor.player.injEq,
                  and_true] at hdone
                exact ⟨hdone, hfin⟩
              · simp at hdone
          · rintro ⟨rfl, hfin⟩
            right
            simp [hfin]
        | chanceFirstChooser _ | pickFirstPlayer _ | shuffleOrder _ | pass | playCard _ _
        | attackWeapon _ | activateAbility _ _ _ _ | defendCard _ | defendDone
        | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _ | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _
        | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_map, List.mem_filter,
            Action.mk.injEq, Actor.player.injEq, iff_false]
          rintro ((⟨_, _, _, hcontra⟩ | ⟨_, _, _, hcontra⟩) | hdone)
          · cases hcontra
          · cases hcontra
          · split at hdone <;> simp at hdone
      | chance | clock | judge =>
        cases kind <;> simp only [Actor.isPlayer, Bool.false_eq_true, and_false, iff_false,
          List.mem_append, List.mem_map, List.mem_filter, Action.mk.injEq]
        all_goals
          rintro ((⟨_, _, hcontra, _⟩ | ⟨_, _, hcontra, _⟩) | hdone)
          · cases hcontra
          · cases hcontra
          · split at hdone <;> simp at hdone
    | priority p _ =>
      cases actor with
      | player q =>
        cases kind with
        | pass =>
          simp only [Actor.isPlayer, and_true, List.mem_cons, List.mem_append, List.mem_map,
            List.mem_filter, Action.mk.injEq, Actor.player.injEq, or_assoc]
          constructor
          · rintro (hq | ⟨_, _, _, hcontra⟩ | ⟨_, _, _, hcontra⟩ | ⟨_, _, _, hcontra⟩)
            · exact hq
            · cases hcontra
            · cases hcontra
            · cases hcontra
          · intro hq; left; exact hq
        | playCard id asInstant mode =>
          simp only [Actor.isPlayer, and_true, List.mem_cons, List.mem_append, List.mem_map,
            List.mem_filter, Action.mk.injEq, Actor.player.injEq, ActionKind.playCard.injEq, or_assoc]
          constructor
          · rintro (⟨_, hcontra⟩ | ⟨⟨_, _, _⟩, ⟨_, hcan⟩, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, hcontra⟩ |
              ⟨_, _, _, hcontra⟩)
            · cases hcontra
            · exact ⟨rfl, hcan⟩
            · cases hcontra
            · cases hcontra
          · rintro ⟨rfl, hcan⟩
            right; left
            refine ⟨(id, asInstant, mode), ⟨?_, hcan⟩, rfl, rfl, rfl, rfl⟩
            refine List.mem_flatMap.mpr ⟨id, mem_playCardCandidateIds_of_canPlayCard hcan, ?_⟩
            cases asInstant <;> cases mode <;> simp
        | attackWeapon wid =>
          simp only [Actor.isPlayer, and_true, List.mem_cons, List.mem_append, List.mem_map,
            List.mem_filter, Action.mk.injEq, Actor.player.injEq, ActionKind.attackWeapon.injEq, or_assoc]
          constructor
          · rintro (⟨_, hcontra⟩ | ⟨_, _, _, hcontra⟩ | ⟨x, ⟨_, hcan⟩, rfl, rfl⟩ |
              ⟨_, _, _, hcontra⟩)
            · cases hcontra
            · cases hcontra
            · exact ⟨rfl, hcan⟩
            · cases hcontra
          · rintro ⟨rfl, hcan⟩
            right; right; left
            exact ⟨wid, ⟨mem_weaponCandidates_of_canDeclareWeaponAttack hcan, hcan⟩, rfl, rfl⟩
        | activateAbility source index target secondTarget =>
          simp only [Actor.isPlayer, and_true, List.mem_cons, List.mem_append, List.mem_map,
            List.mem_filter, Action.mk.injEq, Actor.player.injEq, ActionKind.activateAbility.injEq, or_assoc]
          constructor
          · rintro (⟨_, hcontra⟩ | ⟨_, _, _, hcontra⟩ | ⟨_, _, _, hcontra⟩ |
              ⟨⟨_, _, _, _⟩, hmem, rfl, rfl, rfl, rfl, rfl⟩)
            · cases hcontra
            · cases hcontra
            · cases hcontra
            · exact ⟨rfl, hmem⟩
          · rintro ⟨rfl, hmem⟩
            right; right; right
            exact ⟨(source, index, target, secondTarget), hmem, rfl, rfl, rfl, rfl, rfl⟩
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | defendCard _ | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _
        | cancelPlay | pickMay _ | die6Roll _ | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | arsenalPut _
        | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          simp [Actor.isPlayer]
      | chance | clock | judge =>
        cases kind <;> simp [Actor.isPlayer]
    | defendPick defender =>
      cases actor <;> cases kind <;>
        simp [Actor.isPlayer, List.mem_map, List.mem_filter, Action.mk.injEq]
      exact ⟨fun ⟨hid, hq⟩ => ⟨hq.symm, hid⟩, fun ⟨hq, hid⟩ => ⟨hid, hq.symm⟩⟩
    | chooseMode p _ _ modeCount _ =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer, List.mem_filter]
      all_goals grind
    | chooseAttackRecipient p _ candidates canFinish =>
      cases actor with
      | player q =>
        cases canFinish <;>
          simp [Actor.isPlayer, List.mem_map, Action.mk.injEq, Actor.player.injEq]
        all_goals grind
      | chance | clock | judge =>
        cases canFinish <;> simp [Actor.isPlayer]
    | chooseCombatDamageOrder p candidates | chooseDefendingRecipient p candidates _ =>
      cases actor with
      | player q =>
        simp only [Actor.isPlayer, and_true, List.mem_map, Action.mk.injEq, Actor.player.injEq]
        constructor
        · rintro ⟨recipient, hmem, hp, hselection⟩
          exact ⟨hp.symm, recipient, hmem, hselection⟩
        · rintro ⟨hq, recipient, hmem, hselection⟩
          exact ⟨recipient, hmem, hq.symm, hselection⟩
      | chance | clock | judge => simp [Actor.isPlayer]
    | choosePlayHero p _ _ _ _ =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer]
      all_goals grind
    | chooseDamageOrder p _ _ _ _ | chooseAfflictionController p _ _ =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer]
      all_goals grind
    | choosePlayWeapon p _ _ _ _ candidates | choosePlayObject p _ _ _ _ candidates =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer] <;> first | exact eq_comm | grind
    | choosePitch p _ _ _ _ =>
      cases actor with
      | player q =>
        cases kind with
        | pitchCard id =>
          unfold paymentPitchableCards
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_map, List.mem_filter,
            List.mem_singleton, Action.mk.injEq, Actor.player.injEq, ActionKind.pitchCard.injEq]
          constructor
          · rintro (⟨x, ⟨_, hcan⟩, rfl, rfl⟩ | ⟨_, hcontra⟩)
            · exact ⟨rfl, hcan⟩
            · cases hcontra
          · rintro ⟨rfl, hcan⟩
            left
            exact ⟨id, ⟨mem_hand_of_canPitchCard (Bool.and_eq_true_iff.mp hcan).1, hcan⟩, rfl, rfl⟩
        | cancelPlay =>
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_map, List.mem_singleton,
            Action.mk.injEq, Actor.player.injEq, and_true]
          constructor
          · rintro (⟨_, _, _, hcontra⟩ | hq)
            · cases hcontra
            · exact hq
          · intro hq; right; exact hq
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pickMay _ | die6Roll _ | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _
        | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          simp [Actor.isPlayer]
      | chance | clock | judge =>
        cases kind <;> simp [Actor.isPlayer]
    | choosePreventionPitch p =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer, effectPitchableCards, List.mem_filter]
      constructor
      · rintro ⟨⟨_, hcan⟩, rfl⟩
        exact ⟨rfl, hcan⟩
      · rintro ⟨rfl, hcan⟩
        have eligibility := hcan
        simp only [canPitchForEffect, Bool.and_eq_true] at eligibility
        exact ⟨⟨mem_hand_of_canPitchCard eligibility.1, hcan⟩, rfl⟩
    | chooseOptionalPlayCost p _ _ _ _ _ =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer, eq_comm]
      rename_i choice
      cases choice <;> simp
    | chooseVariableResources p _ _ _ _ limit optional allowed =>
      cases optional <;> cases actor <;> cases kind <;> simp [Actor.isPlayer]
      all_goals
        first
        | exact eq_comm
        | rename_i amount
          cases amount <;> simp [validVariableResources, Nat.lt_succ_iff] <;> grind
    | choosePermanentCost p _ _ _ _ _ candidates _ =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer, eq_comm, and_comm]
      constructor
      · rintro ⟨_, ⟨rfl, same⟩, member⟩
        exact ⟨same, member⟩
      · rintro ⟨same, member⟩
        exact ⟨_, ⟨rfl, same⟩, member⟩
    | chooseGraveyardCost p _ _ _ _ candidates =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer]
      all_goals
        first
        | exact eq_comm
        | rename_i choice
          cases choice <;> simp <;> grind
    | chooseHandCardCost p _ _ _ cost =>
      have hmem (id : ObjId) (hcan : canPickHandCostCard s p cost id = true) :
          id ∈ s.zone (.player p cost.zoneKind) := by
        simp only [canPickHandCostCard, Bool.and_eq_true, List.contains_iff_mem] at hcan
        exact hcan.1
      cases actor with
      | player q =>
        cases kind with
        | pickHandCostCard id =>
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_map, List.mem_filter,
            List.mem_singleton, Action.mk.injEq, Actor.player.injEq, ActionKind.pickHandCostCard.injEq]
          constructor
          · rintro (⟨x, ⟨_, hcan⟩, rfl, rfl⟩ | ⟨_, hcontra⟩)
            · exact ⟨rfl, hcan⟩
            · cases hcontra
          · rintro ⟨rfl, hcan⟩
            exact Or.inl ⟨id, ⟨hmem id hcan, hcan⟩, rfl, rfl⟩
        | _ => simp [Actor.isPlayer]
      | chance | clock | judge =>
        cases kind <;> simp [Actor.isPlayer]
    | chooseMay ctrl _ _ _ _ _ =>
      cases actor with
      | player q =>
        cases kind with
        | pickMay b =>
          cases b <;> simp [Actor.isPlayer, eq_comm]
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | die6Roll _ | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _
        | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          simp [Actor.isPlayer]
      | chance | clock | judge =>
        cases kind <;> simp [Actor.isPlayer]
    | chooseEffectPayment payment =>
      have hdecline : canAnswerEffectPayment s payment false = true := rfl
      by_cases ha : canAnswerEffectPayment s payment true = true
      all_goals
        cases actor <;> cases kind <;> simp [Actor.isPlayer, ha]
        rename_i answer
        cases answer <;> simp [ha, hdecline, eq_comm]
    | chooseModal ctrl _ _ _ modes chooser =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer]
      grind
    | chooseHandToDeck p _ =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer]
      grind
    | chooseDiscard p remaining candidates _ _ =>
      by_cases hpos : 0 < remaining <;>
        cases actor <;> cases kind <;> simp [Actor.isPlayer, hpos] <;> grind
    | chooseShuffleCards p remaining candidates selected _ search =>
      cases remaining <;> cases actor <;> cases kind <;> simp [Actor.isPlayer]
      all_goals
        rename_i choice
        cases choice
        · cases hc : shuffleSelectionCanConfirm selected search <;> simp_all
        · simp <;> grind
    | chooseOpt p _ _ _ _ =>
      cases actor with
      | player q =>
        cases kind with
        | optPick b choice =>
          cases b <;> cases choice <;> simp [Actor.isPlayer, eq_comm] <;> exact and_comm
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          simp [Actor.isPlayer]
      | chance | clock | judge =>
        cases kind <;> simp [Actor.isPlayer]
    | chooseArsenal tp =>
      cases actor with
      | player q =>
        cases kind with
        | arsenalPut id =>
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_singleton,
            Action.mk.injEq, Actor.player.injEq]
          constructor
          · rintro (hput | ⟨_, hcontra⟩)
            · split at hput
              · rename_i hemp
                simp only [List.mem_map, Action.mk.injEq, Actor.player.injEq,
                  ActionKind.arsenalPut.injEq] at hput
                obtain ⟨x, hx, rfl, rfl⟩ := hput
                exact ⟨rfl, hemp, hx⟩
              · simp at hput
            · cases hcontra
          · rintro ⟨rfl, hemp, hx⟩
            left
            simp only [hemp, ↓reduceIte, List.mem_map, Action.mk.injEq,
              ActionKind.arsenalPut.injEq]
            exact ⟨id, hx, trivial, rfl⟩
        | arsenalSkip =>
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_singleton,
            Action.mk.injEq, Actor.player.injEq, and_true]
          constructor
          · rintro (hput | hskip)
            · split at hput
              · simp only [List.mem_map, Action.mk.injEq] at hput
                obtain ⟨_, _, _, hcontra⟩ := hput
                cases hcontra
              · simp at hput
            · exact hskip
          · intro hq
            right
            exact hq
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_singleton,
            Action.mk.injEq, iff_false]
          rintro (hput | ⟨_, hcontra⟩)
          · split at hput
            · simp only [List.mem_map, Action.mk.injEq] at hput
              obtain ⟨_, _, _, hcontra⟩ := hput
              cases hcontra
            · simp at hput
          · cases hcontra
      | chance | clock | judge =>
        cases kind <;> simp only [Actor.isPlayer, Bool.false_eq_true, and_false, iff_false,
          List.mem_append, List.mem_singleton, Action.mk.injEq]
        all_goals
          rintro (hput | ⟨hcontra, _⟩)
          · split at hput
            · simp only [List.mem_map, Action.mk.injEq] at hput
              obtain ⟨_, _, hcontra, _⟩ := hput
              cases hcontra
            · simp at hput
          · cases hcontra
    | choosePitchOrder p =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer]
      grind
    | chooseTriggerStart tp =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer]
      grind
    | chooseTriggerOrder p _ =>
      cases actor with
      | player q =>
        cases kind with
        | pickTrigger tid hero equipment secondTarget =>
          simp only [Actor.isPlayer, and_true, List.mem_flatMap, List.mem_map, List.mem_filter,
            Action.mk.injEq, Actor.player.injEq, ActionKind.pickTrigger.injEq, List.any_eq_true,
            PendingTrigger.matchesDeclaration, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
          constructor
          · rintro ⟨t, ⟨hmem, hctrl⟩, ⟨_, _, _⟩, htarget, rfl, rfl, rfl, rfl, rfl⟩
            exact ⟨rfl, t, hmem, ⟨rfl, hctrl⟩, htarget⟩
          · rintro ⟨rfl, t, hmem, ⟨rfl, hctrl⟩, htarget⟩
            exact ⟨t, ⟨hmem, hctrl⟩, (hero, equipment, secondTarget), htarget, rfl, rfl, rfl, rfl, rfl⟩
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _
        | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw
        | pickTriggerStart _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          simp [Actor.isPlayer]
      | chance | clock | judge =>
        cases kind <;> simp [Actor.isPlayer]
    | chooseTriggerMode p _ trig =>
      cases htarget : trig.selectedModeTarget <;>
        cases actor <;> cases kind <;>
        simp [Actor.isPlayer, htarget, PendingTrigger.canChooseMode, PendingTrigger.chosenModeTargets] <;> grind
    | chooseTriggerGraveyard p _ _ _ candidates _ =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer]
      grind
    | chooseReplacement aff _ cands canDecl =>
      cases actor with
      | player q =>
        cases kind with
        | pickReplacement choice =>
          cases choice with
          | some cid =>
            simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_map,
              Action.mk.injEq, Actor.player.injEq, ActionKind.pickReplacement.injEq,
              Option.some.injEq]
            constructor
            · rintro (⟨x, hx, rfl, rfl⟩ | hdecl)
              · exact ⟨rfl, hx⟩
              · split at hdecl <;> simp at hdecl
            · rintro ⟨rfl, hx⟩
              left; exact ⟨cid, hx, rfl, rfl⟩
          | none =>
            simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_map,
              Action.mk.injEq, Actor.player.injEq, ActionKind.pickReplacement.injEq]
            constructor
            · rintro (⟨_, _, _, hcontra⟩ | hdecl)
              · cases hcontra
              · split at hdecl
                · rename_i hd
                  simp only [List.mem_singleton, Action.mk.injEq, Actor.player.injEq,
                    and_true] at hdecl
                  exact ⟨hdecl, hd⟩
                · simp at hdecl
            · rintro ⟨rfl, hd⟩
              right; simp [hd]
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _
        | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw
        | pickTriggerStart _ | pickTrigger _ _ _ _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          simp only [Actor.isPlayer, and_true, List.mem_append, List.mem_map,
            Action.mk.injEq, iff_false]
          rintro (⟨_, _, _, hcontra⟩ | hdecl)
          · cases hcontra
          · split at hdecl <;> simp at hdecl
      | chance | clock | judge =>
        cases kind <;> simp only [Actor.isPlayer, Bool.false_eq_true, and_false, iff_false,
          List.mem_append, List.mem_map, Action.mk.injEq]
        all_goals
          rintro (⟨_, _, hcontra, _⟩ | hdecl)
          · cases hcontra
          · split at hdecl <;> simp at hdecl
    | choosePitchResourceReplacement p _ sources resume =>
      cases resume <;> cases actor <;> cases kind <;>
        simp [Actor.isPlayer, PitchReplacementResume.canCancel] <;> try exact eq_comm
      all_goals
        rename_i choice
        cases choice with
        | none => simp
        | some selected =>
          simp only [Option.some.injEq]
          constructor
          · rintro ⟨source, present, actorEq, rfl⟩
            exact ⟨actorEq.symm, by cases source; exact present⟩
          · rintro ⟨actorEq, present⟩
            exact ⟨⟨selected⟩, present, actorEq.symm, rfl⟩
    | revealLoadouts | chanceShuffle _ | chanceShufflePrefix _ _ | openingDraws | draw _ _ | beginTurn
    | startPhaseWork _ | actionPhaseStart _ | playPayCost _ _ _ _ _ | payRandomDiscard _ _ _ _ _ | payRandomBanish _ _ _ _ _ _
    | resolveStack
    | finishResolve _ | combatStep _ _ | finishCombatClose | gameStateProcess | run _ _ _ _ _
    | chanceEffect _ _ _ _ _ | chanceDie6 _ _ _ _ | optStep _ _ | endPhaseStart _ | endPhaseArsenal _ | returnPitch _
    | arcaneDamage _ _ _ _ _ | payEffectResources _ | endTurnCleanup _ | endTurnFinish | flushTriggers =>
      cases actor with
      | player _ => cases kind <;> simp only [List.not_mem_nil, false_and]
      | chance | clock | judge =>
        simp only [List.not_mem_nil, Actor.isPlayer, Bool.false_eq_true, and_false]
    | chooseDieRerollStart _ _ _ _ =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer]
      grind
    | chooseDieReroll _ _ _ _ _ =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer, List.mem_map]
      rename_i choice
      cases choice <;> simp
      constructor
      · rintro ⟨⟨id⟩, hmem, hq, hn⟩
        cases hn
        exact ⟨hq.symm, hmem⟩
      · rintro ⟨hq, hmem⟩
        exact ⟨⟨_⟩, hmem, hq.symm, rfl⟩

/-- **I6** (concession enumeration): `concedeActions` matches `LegalConcede` for player actions. -/
theorem concedeActions_iff (s : GameState) (a : Action) :
    a ∈ concedeActions s ↔ LegalConcede s a ∧ a.actor.isPlayer = true := by
  obtain ⟨actor, kind⟩ := a
  unfold concedeActions LegalConcede
  cases kind <;> cases actor <;> by_cases h : s.playerCount = 2 <;>
    simp [Actor.isPlayer, h, allPlayers]
  all_goals grind

/-- **I6** (tournament player action enumeration): `tournamentPlayerActions` matches
`LegalTournament` for player actions (Swiss Bo1 Intentional Draw). -/
theorem tournamentPlayerActions_iff (s : GameState) (a : Action) :
    a ∈ tournamentPlayerActions s ↔ LegalTournament s a ∧ a.actor.isPlayer = true := by
  obtain ⟨actor, kind⟩ := a
  unfold tournamentPlayerActions LegalTournament
  by_cases hcond : s.playerCount = 2 ∧ s.config.ruleSet.allowsIntentionalDraw = true
  · cases hoid : s.tournament.idOffer with
    | none =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer, hcond, allPlayers]
      all_goals grind
    | some q =>
      cases actor <;> cases kind <;> simp [Actor.isPlayer, hcond, allPlayers]
      all_goals grind
  · cases actor <;> cases kind <;> simp [Actor.isPlayer, hcond]
    all_goals (intro h1 _ h2 _; exact hcond ⟨h1, h2⟩)

/-- **I6** (enumeration): `legalActions` enumerates exactly the legal player actions. -/
theorem legalActions_iff (s : GameState) (a : Action) :
    a ∈ legalActions s ↔ Legal s a ∧ a.actor.isPlayer = true := by
  unfold legalActions Legal
  by_cases h : s.result = none
  · simp only [h, ite_true, true_and, List.mem_append]
    rw [legalFrameActions_iff, concedeActions_iff, tournamentPlayerActions_iff]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr (Or.inl h1), h2⟩
      · exact ⟨Or.inr (Or.inr h1), h2⟩
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
  · simp [h]

/-- Helper: `moveObj` always succeeds when `id` is in a valid `src`, `dst` is valid, and
`src ≠ Zone.normalize o.owner dst`. -/
theorem moveObj_isSome {s : GameState} (hwf : s.WF) {id : ObjId} {src dst : Zone} {pos : Pos}
    {fd : Bool} (hsrc : src ∈ allZones s.playerCount) (hid : id ∈ s.zone src)
    (hnorm_valid : ∀ o, s.obj? id = some o →
      (Zone.normalize o.owner dst).Valid s.playerCount ∧ src ≠ Zone.normalize o.owner dst) :
    (moveObj s id dst pos fd).isSome = true := by
  have hloc : s.locate id = some src := GameState.locate_eq hwf hsrc hid
  have hin : id.n ∈ s.objects := hwf.table_of_zone id (GameState.mem_zoneIds hsrc hid)
  obtain ⟨o, ho⟩ : ∃ o, s.obj? id = some o := by
    unfold GameState.obj?
    cases hg : s.objects[id.n]? with
    | none =>
      exfalso
      have := Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hin
      rw [hg] at this; simp at this
    | some o => exact ⟨o, rfl⟩
  obtain ⟨hval, hne⟩ := hnorm_valid o ho
  unfold moveObj
  rw [hloc, ho]
  simp only [hne, false_or, hval, not_true_eq_false, ↓reduceIte]
  split <;> rfl

private theorem startActivation_isSome {s : GameState} {p : PlayerId} {source : ObjId}
    {index : Nat} {target secondTarget : Option ObjId} {rest : List Frame}
    (h : (source, index, target, secondTarget) ∈ availableActivations s p) :
    (startActivation s p source index target rest secondTarget).isSome = true := by
  have hhas : (activationPlan? s p source index target secondTarget).isSome = true := (List.mem_filter.mp h).2
  obtain ⟨plan, hplan⟩ := Option.isSome_iff_exists.mp hhas
  unfold startActivation
  change ((activationPlan? s p source index target secondTarget).bind _).isSome = true
  rw [hplan]
  simp [bind, addObject, Zone.valid_stack, Zone.allowsOwner]

set_option maxHeartbeats 2600000 in
private theorem stackPendingTrigger_isSome {s : GameState} {p : PlayerId}
    {trig : PendingTrigger} {hero : Option PlayerId} {equipment secondTarget : Option ObjId}
    {targets : List ObjId} {rem : List PlayerId} {rest : List Frame} :
    (stackPendingTrigger s p trig hero equipment targets rem rest secondTarget).isSome = true := by
  simp [stackPendingTrigger, bind, addObject, Zone.valid_stack, Zone.allowsOwner]

set_option maxHeartbeats 2600000 in
/-- Under `WF` and `OwnerOk`, every legal frame action applies without failing. -/
theorem applyFrame_isSome {s : GameState} {a : Action}
    (hwf : s.WF) (hok : s.OwnerOk) (hlf : LegalFrame s a) :
    (applyFrame s a).isSome = true := by
  obtain ⟨actor, kind⟩ := a
  unfold applyFrame
  unfold LegalFrame at hlf
  cases hp : s.pending with
  | nil => rw [hp] at hlf; exact False.elim hlf
  | cons f rest =>
    rw [hp] at hlf
    cases f with
    | chanceFirstPlayer =>
      cases actor <;> cases kind <;> simp at hlf ⊢
    | chooseFirstPlayer chooser =>
      cases actor <;> cases kind <;> simp at hlf ⊢
      exact hlf.1
    | chooseLoadout p =>
      cases actor with
      | player q =>
        cases kind with
        | loadoutEquip id =>
          obtain ⟨rfl, hsome⟩ := hlf
          simp only [↓reduceIte]
          cases hd : loadoutEquipDest? s q id with
          | none => rw [hd] at hsome; simp at hsome
          | some dst =>
            dsimp only
            obtain ⟨hmem_inv, k, rfl, hk_ar⟩ := loadoutEquipDest?_spec hd
            have hq : q.n < s.playerCount := player_lt_of_mem_zone hwf hmem_inv
            have hm : (moveObj s id (.player q k) .top true).isSome = true := by
              apply moveObj_isSome hwf (Zone.valid_player hq .inventory) hmem_inv
              intro o _
              have hnorm : Zone.normalize o.owner (.player q k) = .player q k := by
                simp [Zone.normalize, hk_ar]
              rw [hnorm]
              refine ⟨Zone.valid_player hq k, ?_⟩
              intro heq; cases heq; simp [ZoneKind.isArena] at hk_ar
            cases hm' : moveObj s id (.player q k) .top true with
            | none => rw [hm'] at hm; simp at hm
            | some _ => rfl
        | loadoutToDeck id =>
          obtain ⟨rfl, hcan⟩ := hlf
          simp only [hcan, and_self, ↓reduceIte]
          have hmem_inv : id ∈ s.zone (.player q .inventory) :=
            mem_inventory_of_loadoutCanAddDeck hcan
          have hq : q.n < s.playerCount := player_lt_of_mem_zone hwf hmem_inv
          have hm : (moveObj s id (.player q .deck) .bottom false).isSome = true := by
            apply moveObj_isSome hwf (Zone.valid_player hq .inventory) hmem_inv
            intro o ho
            have hown : o.owner = q := hok.owner q .inventory rfl id hmem_inv o ho
            have hnorm : Zone.normalize o.owner (.player q .deck) = .player q .deck := by
              simp [Zone.normalize, ZoneKind.isArena, hown]
            rw [hnorm]
            exact ⟨Zone.valid_player hq .deck, by intro heq; cases heq⟩
          cases hm' : moveObj s id (.player q .deck) .bottom false with
          | none => rw [hm'] at hm; simp at hm
          | some _ => rfl
        | loadoutDone =>
          obtain ⟨rfl, hfin⟩ := hlf
          simp [hfin]
        | chanceFirstChooser _ | pickFirstPlayer _ | shuffleOrder _ | pass | playCard _ _
        | attackWeapon _ | activateAbility _ _ _ _ | defendCard _ | defendDone
        | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _ | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _
        | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chanceShuffle z | chanceShufflePrefix z _ =>
      cases actor <;> cases kind <;> simp at hlf ⊢
    | priority p passCount =>
      cases actor with
      | player q =>
        cases kind with
        | pass =>
          subst hlf
          simp only [↓reduceIte]
          split
          · rfl
          · split <;> rfl
        | playCard id asInstant mode =>
          obtain ⟨rfl, hcan⟩ := hlf
          simp only [hcan, and_self, ↓reduceIte]
          have hm : (moveObj s id .stack .top false).isSome = true := by
            have fromZone (owner : PlayerId) (kind : ZoneKind) (hmem : id ∈ s.zone (.player owner kind)) :
                (moveObj s id .stack .top false).isSome = true := by
              have howner : owner.n < s.playerCount := player_lt_of_mem_zone hwf hmem
              apply moveObj_isSome hwf (Zone.valid_player howner kind) hmem
              intro o _
              exact ⟨Zone.valid_stack s.playerCount, by intro heq; cases heq⟩
            have hmem := mem_playCardCandidateIds_of_canPlayCard hcan
            simp only [playCardCandidateIds, List.mem_append] at hmem
            rcases hmem with (((hh | ha) | hb) | hg) | hd
            · exact fromZone q .hand hh
            · obtain ⟨⟨owner, held⟩, origin, rfl⟩ := List.mem_map.mp ha
              simp only [arsenalPlayOrigins, List.mem_append] at origin
              rcases origin with own | foreign
              · obtain ⟨card, present, equal⟩ := List.mem_map.mp own
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
                exact fromZone q .arsenal (List.mem_filter.mp present).1
              · obtain ⟨seat, _, present⟩ := List.mem_flatMap.mp foreign
                obtain ⟨card, faceUp, equal⟩ := List.mem_map.mp present
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
                exact fromZone seat .arsenal (List.mem_filter.mp faceUp).1
            · simp only [banishedPlayCandidates, List.mem_eraseDups, List.mem_append] at hb
              rcases hb with publicCandidate | own
              · obtain ⟨owner, _, membership⟩ := List.mem_flatMap.mp publicCandidate
                exact fromZone owner .banished (List.mem_filter.mp membership).1
              · exact fromZone q .banished (List.mem_filter.mp own).1
            · have faceUp := (List.mem_filter.mp (show id ∈ graveyardPlayCandidates s q from hg)).1
              exact fromZone q .graveyard (List.mem_filter.mp faceUp).1
            · exact fromZone q .deck (mem_deck_of_deckTopInstantPlay hd)
          cases hm' : moveObj s id .stack .top false with
          | none => rw [hm'] at hm; simp at hm
          | some _ => rfl
        | attackWeapon wid =>
          obtain ⟨rfl, hcan⟩ := hlf
          simp only [hcan, and_self, ↓reduceIte]
          have hadd : (addObject s .stack
              { kind := .attackProxy wid (some (captureLki s wid q))
                owner := q
                controller := q
                timestamp := ⟨s.nextTimestamp⟩ } .top).isSome = true := by
            unfold addObject
            have hv : Zone.stack.Valid s.playerCount := Zone.valid_stack s.playerCount
            have ha : Zone.stack.allowsOwner q = true := rfl
            simp [hv, ha]
          cases ha' : addObject s .stack
              { kind := .attackProxy wid (some (captureLki s wid q))
                owner := q
                controller := q
                timestamp := ⟨s.nextTimestamp⟩ } .top with
          | none => rw [ha'] at hadd; simp at hadd
          | some _ => rfl
        | activateAbility source index target secondTarget =>
          obtain ⟨rfl, hmem⟩ := hlf
          change (if q = q then startActivation s q source index target rest secondTarget else none).isSome = true
          simpa only [↓reduceIte] using startActivation_isSome (rest := rest) hmem
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | defendCard _ | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _
        | cancelPlay | pickMay _ | die6Roll _ | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | arsenalPut _
        | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | defendPick defender =>
      cases actor with
      | player q =>
        cases kind with
        | defendCard id =>
          obtain ⟨rfl, hdef⟩ := hlf
          obtain ⟨link, hc, hcan⟩ := canDefendWith_of_mem_defendingOptions hdef
          rw [hc]
          simp only [hdef, and_self, ↓reduceIte]
          have hcand := mem_defendCandidates_of_canDefendWith hcan
          unfold defendCandidateIds equipZoneIds at hcand
          simp only [List.mem_append] at hcand
          have hloc_and_move :
              ∃ srcZ, s.locate id = some srcZ ∧ (moveObj s id .combatChain .top false).isSome = true := by
            have aux : ∀ k : ZoneKind, id ∈ s.zone (.player q k) →
                ∃ srcZ, s.locate id = some srcZ ∧ (moveObj s id .combatChain .top false).isSome = true := by
              intro k hmem
              have hq : q.n < s.playerCount := player_lt_of_mem_zone hwf hmem
              refine ⟨.player q k, GameState.locate_eq hwf (Zone.valid_player hq k) hmem, ?_⟩
              apply moveObj_isSome hwf (Zone.valid_player hq k) hmem
              intro o _
              exact ⟨Zone.valid_combatChain s.playerCount, by intro heq; cases heq⟩
            rcases hcand with (((hh | (((hhe | hch) | har) | hle)) | hoff) | hhero) | hars
            · exact aux .hand hh
            · exact aux .head hhe
            · exact aux .chest hch
            · exact aux .arms har
            · exact aux .legs hle
            · exact aux .weapon ((List.mem_filter.mp hoff).1)
            · exact aux .hero ((List.mem_filter.mp hhero).1)
            · exact aux .arsenal (List.mem_filter.mp hars).1
          obtain ⟨srcZ, hloc, hm⟩ := hloc_and_move
          rw [hloc]
          cases hm' : moveObj s id .combatChain .top false with
          | none => rw [hm'] at hm; simp at hm
          | some _ => rfl
        | defendDone =>
          obtain ⟨rfl, hdone⟩ := hlf
          simp [hdone]
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _
        | pitchCard _ | cancelPlay | pickMay _ | die6Roll _ | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _
        | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chooseMode p _ _ modeCount _ =>
      cases actor with
      | player q =>
        cases kind with
        | pickMode idx =>
          obtain ⟨rfl, hlt, hcan⟩ := hlf
          simp only [hlt, hcan, eq_self, and_self, ↓reduceIte] <;>
            repeat' first | rfl | split | (dsimp only; split)
        | cancelPlay =>
          subst hlf
          simp
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | pickMay _ | die6Roll _ | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _
        | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chooseAttackRecipient p layer candidates canFinish =>
      cases actor with
      | player q =>
        obtain ⟨rfl, choice⟩ := hlf
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · rename_i notCancel
          split
          · rfl
          · rename_i cannotFinish
            obtain picked | canceled | ⟨allowed, pass⟩ := choice
            · obtain ⟨recipient, hmem, selection⟩ := List.mem_map.mp picked
              cases found : candidates.find? (fun candidate => candidate.selection == kind) with
              | none =>
                exfalso
                have absent := List.find?_eq_none.mp found recipient hmem
                simp [selection] at absent
              | some _ => rfl
            · change kind = .cancelPlay at canceled
              exact (notCancel (by simp [canceled])).elim
            · change canFinish = true at allowed
              change kind = .pass at pass
              exact (cannotFinish (by simp [allowed, pass])).elim
      | chance | clock | judge =>
        exact False.elim hlf
    | chooseCombatDamageOrder p candidates | chooseDefendingRecipient p candidates _ =>
      cases actor with
      | player q =>
        obtain ⟨rfl, choice⟩ := hlf
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨recipient, hmem, selection⟩ := List.mem_map.mp choice
        cases found : candidates.find? (fun candidate => candidate.selection == kind) with
        | none =>
          exfalso
          have absent := List.find?_eq_none.mp found recipient hmem
          simp [selection] at absent
        | some _ => repeat' first | rfl | split
      | chance | clock | judge =>
        exact False.elim hlf
    | choosePlayHero p _ _ _ _ =>
      cases actor <;> cases kind <;> simp_all
    | chooseDamageOrder p _ _ _ _ | chooseAfflictionController p _ _ | choosePlayWeapon p _ _ _ _ _
    | choosePlayObject p _ _ _ _ _ =>
      cases actor <;> cases kind <;>
        first
        | exact False.elim hlf
        | obtain ⟨rfl, legal⟩ := hlf
          simp only [legal, eq_self, and_self, ↓reduceIte] <;>
            repeat' first | rfl | split | (dsimp only; split)
        | subst hlf
          simp
    | choosePitch p _ _ _ _ =>
      cases actor with
      | player q =>
        cases kind with
        | pitchCard id =>
          obtain ⟨rfl, hcan⟩ := hlf
          simp only [hcan, and_self, ↓reduceIte]
          exact startHandPitch_isSome s q id _ _ hwf hok (Bool.and_eq_true_iff.mp hcan).1 rfl
        | cancelPlay =>
          subst hlf
          simp
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pickMay _ | die6Roll _ | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _
        | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | choosePreventionPitch p =>
      cases actor <;> cases kind <;> try exact False.elim hlf
      obtain ⟨rfl, hcan⟩ := hlf
      simp only [hcan, and_self, ↓reduceIte]
      simp only [canPitchForEffect, Bool.and_eq_true] at hcan
      exact startHandPitch_isSome _ _ _ _ _ hwf hok hcan.1 rfl
    | chooseOptionalPlayCost p _ _ _ _ _ =>
      cases actor <;> cases kind <;> try exact False.elim hlf
      all_goals
        have same : _ = p := hlf
        subst same
        simp only [eq_self, ite_true, Option.isSome_some]
    | chooseVariableResources p _ _ _ _ _ _ _ =>
      cases actor <;> cases kind <;> simp at hlf ⊢
      all_goals first | exact hlf.symm | obtain ⟨rfl, h⟩ := hlf; simp [h]
    | choosePermanentCost p _ _ _ _ _ _ _ =>
      cases actor <;> cases kind <;> simp at hlf ⊢
      all_goals
        first
        | exact hlf.symm
        | obtain ⟨rfl, h⟩ := hlf
          simp only [h, and_self, ↓reduceIte]
          split <;> rfl
    | chooseGraveyardCost p _ _ _ _ _ =>
      cases actor <;> cases kind <;> simp_all
    | chooseHandCardCost p _ _ _ cost =>
      cases actor with
      | player q =>
        cases kind with
        | pickHandCostCard id =>
          obtain ⟨rfl, hcan⟩ := hlf
          simp only [hcan, and_self, ↓reduceIte]
          simp only [canPickHandCostCard, Bool.and_eq_true, List.contains_iff_mem] at hcan
          have hmem := hcan.1
          unfold paySelectedHandCardCost
          cases cost with
          | reserveForActivation _ _ => rfl
          | banish _ => dsimp only; split <;> rfl
          | putOnDeck position arsenalCost =>
            dsimp only
            let origin := (HandCardCost.putOnDeck position arsenalCost).zoneKind
            have hq : q.n < s.playerCount := player_lt_of_mem_zone hwf hmem
            have hm : (moveObj s id (.player q .deck) (deckInsertionPosition s (.player q .deck) position) false).isSome = true := by
              apply moveObj_isSome hwf (Zone.valid_player hq origin) hmem
              intro o ho
              have hnona : origin.isArena = false := by cases arsenalCost <;> rfl
              have hown : o.owner = q := hok.owner q origin hnona id hmem o ho
              have hnorm : Zone.normalize o.owner (.player q .deck) = .player q .deck := by
                simp [Zone.normalize, ZoneKind.isArena, hown]
              rw [hnorm]
              exact ⟨Zone.valid_player hq .deck, by
                intro heq
                cases arsenalCost <;> simp [origin, HandCardCost.zoneKind] at heq⟩
            cases heq : moveObj s id (.player q .deck) (deckInsertionPosition s (.player q .deck) position) false with
            | none => simp [heq] at hm
            | some pair => cases pair; rfl
          | charge =>
            dsimp only
            have hq : q.n < s.playerCount := player_lt_of_mem_zone hwf hmem
            have hm : (moveObj s id (soulEntryDestination s id q) .bottom false).isSome = true := by
              apply moveObj_isSome hwf (Zone.valid_player hq .hand) hmem
              intro o _
              unfold soulEntryDestination
              dsimp only
              split
              · change (.player q .permanent : Zone).Valid s.playerCount ∧
                  Zone.player q .hand ≠ Zone.player q .permanent
                exact ⟨Zone.valid_player hq .permanent, by intro heq; cases heq⟩
              · change (.player q .soul : Zone).Valid s.playerCount ∧ Zone.player q .hand ≠ Zone.player q .soul
                exact ⟨Zone.valid_player hq .soul, by intro heq; cases heq⟩
            cases heq : moveObj s id (soulEntryDestination s id q) .bottom false with
            | none => simp [heq] at hm
            | some pair => cases pair; rfl
          | discard _ => rfl
          | reveal filter =>
            dsimp only
            have hc : (revealCostCard? s id filter).isSome = true := hcan.2
            cases heq : revealCostCard? s id filter with
            | none => simp [heq] at hc
            | some _ => rfl
        | cancelPlay =>
          subst hlf
          simp
        | _ => exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chooseMay ctrl _ _ _ _ _ =>
      cases actor with
      | player q =>
        cases kind with
        | pickMay b =>
          subst hlf
          cases b <;> simp
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | die6Roll _ | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _
        | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chooseEffectPayment payment =>
      cases actor <;> cases kind <;> try exact False.elim hlf
      obtain ⟨rfl, ha⟩ := hlf
      simp [ha]
    | chooseModal ctrl _ _ _ modes chooser =>
      cases actor with
      | player q =>
        cases kind with
        | pickMode idx =>
          obtain ⟨rfl, hlt⟩ := hlf
          simp [hlt]
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _
        | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chanceEffect _ _ _ _ _ =>
      cases actor <;> cases kind <;> simp at hlf ⊢
      exact hlf
    | chanceDie6 _ _ _ _ =>
      cases actor <;> cases kind <;> simp at hlf ⊢
      exact hlf
    | chooseDieRerollStart _ _ _ _ =>
      cases actor <;> cases kind <;> try exact False.elim hlf
      obtain ⟨rfl, hmem⟩ := hlf
      simp [hmem]
    | chooseDieReroll _ _ _ _ _ =>
      cases actor <;> cases kind <;> try exact False.elim hlf
      obtain ⟨rfl, hchoice⟩ := hlf
      rename_i choice
      cases choice <;> simp_all
    | chooseHandToDeck p pos =>
      cases actor with
      | player q =>
        cases kind with
        | handToDeckPick id =>
          obtain ⟨rfl, hmem_hand⟩ := hlf
          simp only [hmem_hand, and_self, ↓reduceIte]
          have hq : q.n < s.playerCount := player_lt_of_mem_zone hwf hmem_hand
          have hm : ∀ (dp : Pos), (moveObj s id (.player q .deck) dp false).isSome = true := by
            intro dp
            apply moveObj_isSome hwf (Zone.valid_player hq .hand) hmem_hand
            intro o ho
            have hown : o.owner = q := hok.owner q .hand rfl id hmem_hand o ho
            have hnorm : Zone.normalize o.owner (.player q .deck) = .player q .deck := by
              simp [Zone.normalize, ZoneKind.isArena, hown]
            rw [hnorm]
            exact ⟨Zone.valid_player hq .deck, by intro heq; cases heq⟩
          split
          · rename_i hm'
            have hsome := hm (deckInsertionPosition s (.player q .deck) pos.toPos)
            rw [hm'] at hsome
            simp at hsome
          · rfl
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chooseDiscard p remaining candidates _ _ =>
      cases actor <;> cases kind <;> simp_all
      split <;> rfl
    | chooseShuffleCards p remaining candidates selected drawSame search =>
      cases actor <;> cases kind <;> try exact False.elim hlf
      rename_i q choice
      obtain ⟨rfl, hchoice⟩ := hlf
      simp only [↓reduceIte]
      cases choice with
      | none =>
        simp only [hchoice, ↓reduceIte]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · split
                · rfl
                · split <;> rfl
      | some id => simp [hchoice]
    | chooseOpt p _ others _ _ =>
      cases actor with
      | player q =>
        cases kind with
        | optPick _ choice =>
          have eligible : q = p ∧ choice.all others.contains = true := hlf
          dsimp only
          rw [ite_eq_left eligible]
          split <;> rfl
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | arsenalPut _ | arsenalSkip | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chooseArsenal tp =>
      cases actor with
      | player q =>
        cases kind with
        | arsenalPut id =>
          obtain ⟨rfl, hemp, hmem_hand⟩ := hlf
          simp only [hemp, hmem_hand, and_self, ↓reduceIte]
          have hq : q.n < s.playerCount := player_lt_of_mem_zone hwf hmem_hand
          have hm : (moveObj s id (.player q .arsenal) .top true).isSome = true := by
            apply moveObj_isSome hwf (Zone.valid_player hq .hand) hmem_hand
            intro o ho
            have hown : o.owner = q := hok.owner q .hand rfl id hmem_hand o ho
            have hnorm : Zone.normalize o.owner (.player q .arsenal) = .player q .arsenal := by
              simp [Zone.normalize, ZoneKind.isArena, hown]
            rw [hnorm]
            exact ⟨Zone.valid_player hq .arsenal, by intro heq; cases heq⟩
          cases hm' : moveObj s id (.player q .arsenal) .top true with
          | none => rw [hm'] at hm; simp at hm
          | some _ => rfl
        | arsenalSkip =>
          subst hlf
          simp
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | pitchReturnPick _ | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | choosePitchOrder p =>
      cases actor with
      | player q =>
        cases kind with
        | pitchReturnPick id =>
          obtain ⟨rfl, hmem_pitch⟩ := hlf
          simp only [hmem_pitch, and_self, ↓reduceIte]
          have hq : q.n < s.playerCount := player_lt_of_mem_zone hwf hmem_pitch
          have hm : (moveObj s id (.player q .deck) .bottom false).isSome = true := by
            apply moveObj_isSome hwf (Zone.valid_player hq .pitch) hmem_pitch
            intro o ho
            have hown : o.owner = q := hok.owner q .pitch rfl id hmem_pitch o ho
            have hnorm : Zone.normalize o.owner (.player q .deck) = .player q .deck := by
              simp [Zone.normalize, ZoneKind.isArena, hown]
            rw [hnorm]
            exact ⟨Zone.valid_player hq .deck, by intro heq; cases heq⟩
          cases hm' : moveObj s id (.player q .deck) .bottom false with
          | none => rw [hm'] at hm; simp at hm
          | some _ => rfl
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | arsenalPut _ | arsenalSkip | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw | pickTriggerStart _ | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chooseTriggerStart tp =>
      cases actor with
      | player q =>
        cases kind with
        | pickTriggerStart start =>
          obtain ⟨rfl, hmem⟩ := hlf
          simp [hmem]
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _
        | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw
        | pickTrigger _ _ _ _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chooseTriggerOrder p rem =>
      cases actor with
      | player q =>
        cases kind with
        | pickTrigger tid hero equipment secondTarget =>
          obtain ⟨rfl, hany⟩ := hlf
          simp only [↓reduceIte]
          cases hf : s.pendingTriggers.find? (fun t => t.matchesDeclaration s tid q hero equipment secondTarget) with
          | none =>
            exfalso
            rw [List.any_eq_true] at hany
            obtain ⟨t, hmem, hcond⟩ := hany
            have hnone := List.find?_eq_none.mp hf t hmem
            rw [hcond] at hnone
            exact hnone rfl
          | some trig =>
            dsimp only
            repeat' first
              | exact stackPendingTrigger_isSome
              | rfl
              | split
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _
        | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw
        | pickTriggerStart _ | pickReplacement _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | chooseTriggerMode _ _ _ =>
      cases actor <;> cases kind <;> try exact False.elim hlf
      · obtain ⟨actor, mode⟩ := hlf
        simp only [actor, mode, and_self, ↓reduceIte]
        split
        · rfl
        · exact stackPendingTrigger_isSome
      · obtain ⟨actor, target⟩ := hlf
        simp only [actor, target, and_self, ↓reduceIte]
        exact stackPendingTrigger_isSome
    | chooseTriggerGraveyard _ _ _ _ _ _ =>
      cases actor <;> cases kind <;> try exact False.elim hlf
      obtain ⟨rfl, hmem⟩ := hlf
      simp only [hmem, and_self, ↓reduceIte]
      split
      · rfl
      · exact stackPendingTrigger_isSome
    | chooseReplacement aff _ cands canDecl =>
      cases actor with
      | player q =>
        cases kind with
        | pickReplacement choice =>
          obtain ⟨rfl, hval⟩ := hlf
          cases choice with
          | none => simp [hval]
          | some cid =>
            dsimp only at hval
            simp [hval]
        | chanceFirstChooser _ | pickFirstPlayer _ | loadoutEquip _ | loadoutToDeck _
        | loadoutDone | shuffleOrder _ | pass | playCard _ _ | attackWeapon _ | activateAbility _ _ _ _ | defendCard _
        | defendDone | pickMode _ | pickHeroTarget _ | pickWeaponTarget _ | pickObjectTarget _ | pitchCard _ | cancelPlay | pickMay _ | die6Roll _
        | handToDeckPick _ | pickDiscardCard _ | pickShuffleCard _ | pickHandCostCard _ | pickGraveyardCost _ | optPick _ _ | arsenalPut _ | arsenalSkip | pitchReturnPick _
        | concede | timeExpired | offerDraw | acceptDraw | declineDraw | judgeLoopDraw
        | pickTriggerStart _ | pickTrigger _ _ _ _
        | pickVariableResources _ | pickTriggerGraveyardCard _ =>
          exact False.elim hlf
      | chance | clock | judge =>
        cases kind <;> exact False.elim hlf
    | choosePitchResourceReplacement p _ _ resume =>
      cases actor <;> cases kind <;> try exact False.elim hlf
      · obtain ⟨rfl, hcancel⟩ := hlf
        simp [hcancel]
      · rename_i choice
        cases choice with
        | none => exact False.elim hlf
        | some chosen =>
          obtain ⟨rfl, hchosen⟩ := hlf
          simp [hchosen]
    | revealLoadouts | openingDraws | draw _ _ | beginTurn | startPhaseWork _
    | actionPhaseStart _ | playPayCost _ _ _ _ _ | payRandomDiscard _ _ _ _ _ | payRandomBanish _ _ _ _ _ _
    | resolveStack | finishResolve _
    | combatStep _ _ | finishCombatClose | gameStateProcess | run _ _ _ _ _ | optStep _ _
    | endPhaseStart _ | endPhaseArsenal _ | returnPitch _ | arcaneDamage _ _ _ _ _ | payEffectResources _ | endTurnCleanup _ | endTurnFinish | flushTriggers =>
      exact False.elim hlf

/-- Under `WF` and `OwnerOk`, every legal action applies without failing. -/
theorem applyAction_isSome {s : GameState} {a : Action}
    (hwf : s.WF) (hok : s.OwnerOk) (hl : Legal s a) :
    (applyAction s a).isSome = true := by
  unfold applyAction
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i hnc hnt hnj hno hna hnd
    rcases hl.2 with hlf | hlc | hlt
    · exact applyFrame_isSome hwf hok hlf
    · unfold LegalConcede at hlc
      cases ha : a.actor <;> cases hk : a.kind <;> simp [ha, hk] at hlc
      exact False.elim (hnc _ ha hk)
    · unfold LegalTournament at hlt
      cases ha : a.actor <;> cases hk : a.kind <;> simp [ha, hk] at hlt
      · exact False.elim (hno _ ha hk)
      · exact False.elim (hna _ ha hk)
      · exact False.elim (hnd _ ha hk)
      · exact False.elim (hnt ha hk)
      · exact False.elim (hnj ha hk)

/-- Every work frame on top of `s.pending` succeeds under `microStep`. -/
theorem microStep_isSome {s : GameState} {f : Frame} {rest : List Frame}
    (hp : s.pending = f :: rest) (hw : f.isWork = true) :
    (microStep s).isSome = true := by
  unfold microStep
  rw [hp]
  cases f with
  | revealLoadouts => rfl
  | openingDraws => rfl
  | draw p n => cases n <;> rfl
  | beginTurn =>
    dsimp only
    split
    · split <;> rfl
    · rfl
  | startPhaseWork _ => rfl
  | actionPhaseStart _ => rfl
  | playPayCost _ _ _ _ _ =>
    dsimp only
    repeat' first | rfl | split
  | arcaneDamage _ _ _ _ _ | payRandomDiscard _ _ _ _ _ | payEffectResources _ => rfl
  | payRandomBanish _ _ _ _ _ _ =>
    dsimp only
    split <;> rfl
  | resolveStack =>
    dsimp only
    split
    · split <;> rfl
    · rfl
  | finishResolve _ =>
    dsimp only
    split
    · rfl
    · split <;> rfl
  | combatStep cs _ =>
    cases cs with
    | layer => rfl
    | attack | close | reaction | defend | damage | resolution =>
      dsimp only
      repeat' first | rfl | split
  | finishCombatClose | gameStateProcess => rfl
  | run _ _ _ _ _ => rfl
  | optStep _ n =>
    cases n
    · rfl
    · dsimp only; split <;> rfl
  | endPhaseStart _ => dsimp only; split <;> first | rfl | (split <;> rfl)
  | endPhaseArsenal _ => rfl
  | returnPitch _ => dsimp only; split <;> rfl
  | endTurnCleanup _ => rfl
  | endTurnFinish => rfl
  | flushTriggers => dsimp only; split <;> rfl
  | _ => simp [Frame.isWork] at hw

/-- `advance` never returns `.error (.internal _)` on any state. -/
theorem advance_not_internal :
    ∀ (n : Nat) (s : GameState) (es : List Event) (e : RuleError),
      advance n s es = .error e → e = .fuelExhausted
  | 0, s, es, e, h => by
    unfold advance at h
    cases hchoice : arsenalOverflowChoice? s with
    | some choice => simp [hchoice] at h
    | none =>
      simp only [hchoice] at h
      split at h
      · split at h
        · simp only [Except.error.injEq] at h; exact h.symm
        · cases h
      · cases h
  | n + 1, s, es, e, h => by
    unfold advance at h
    cases hchoice : arsenalOverflowChoice? s with
    | some choice => simp [hchoice] at h
    | none =>
      simp only [hchoice] at h
      split at h
      · rename_i f rest hp
        split at h
        · rename_i hw
          have hm := microStep_isSome hp hw
          cases hm' : microStep s with
          | none => rw [hm'] at hm; simp at hm
          | some res =>
            obtain ⟨s', es'⟩ := res
            rw [hm'] at h
            exact advance_not_internal n _ _ e h
        · cases h
      · cases h

/-- **I6** (soundness): under `WF` and `OwnerOk`, a legal action never fails for any reason
other than `fuelExhausted`. -/
theorem step_sound {fuel : Nat} {s : GameState} {a : Action} {e : RuleError}
    (hwf : s.WF) (hok : s.OwnerOk) (hl : Legal s a) (h : step fuel s a = .error e) :
    e = .fuelExhausted := by
  unfold step at h
  simp only [hl, ↓reduceIte] at h
  have ha := applyAction_isSome hwf hok hl
  cases ha' : applyAction s a with
  | none => rw [ha'] at ha; simp at ha
  | some res =>
    obtain ⟨s1, es1⟩ := res
    rw [ha'] at h
    exact advance_not_internal fuel _ _ e h

/-- **I4**: under `WF` and `OwnerOk`, `step` never returns `RuleError.internal`. -/
theorem step_not_internal {fuel : Nat} {s : GameState} {a : Action} {msg : String}
    (hwf : s.WF) (hok : s.OwnerOk) :
    step fuel s a ≠ .error (.internal msg) := by
  intro h
  by_cases hl : Legal s a
  · have := step_sound hwf hok hl h
    cases this
  · rw [step_illegal hl] at h
    cases h

/-- Reachable game states: any valid initial state, closed under successful `step` transitions
(independent of `fuel` choice by I15: design.md §8). -/
inductive Reachable : GameState → Prop where
  /-- Any state produced by `GameState.initial` is reachable. -/
  | initial {cfg : GameConfig} {db : CardDB} {decks : List DeckList} {s : GameState} :
      GameState.initial cfg db decks = some s → Reachable s
  /-- Any state reached by a successful `step` from a reachable state is reachable. -/
  | step {s s' : GameState} {fuel : Nat} {a : Action} {es : List Event} :
      Reachable s → Fab.step fuel s a = .ok (s', es) → Reachable s'

/-- Every reachable state satisfies `WF`, `OwnerOk`, and `RollbackOk` (I3). -/
theorem Reachable.inv {s : GameState} (hr : Reachable s) :
    s.WF ∧ s.OwnerOk ∧ s.RollbackOk := by
  induction hr with
  | initial h =>
    have h1 := GameState.initial_inv h
    exact ⟨h1.1, h1.2, GameState.initial_rollbackOk h⟩
  | step _ hstep ih =>
    have hp := step_preserves ih.1 ih.2.1 ih.2.2 hstep
    exact ⟨hp.wf, hp.ownerOk, hp.rollbackOk⟩

/-- **I4** (global): no reachable state can ever trigger an internal engine error. -/
theorem Reachable.not_internal {s : GameState} (hr : Reachable s) (fuel : Nat) (a : Action)
    (msg : String) :
    Fab.step fuel s a ≠ .error (.internal msg) :=
  step_not_internal hr.inv.1 hr.inv.2.1

end Fab

end
