module

public import Fab.Rules.Add
public import Fab.Rules.Move

/-!
# Destruction primitive

Destroy arena objects and retain the resulting movement and destruction events (CR 8.5.4).
-/

@[expose] public section

namespace Fab

/-- Helper: `moveObj` preserves `turn`, `tournament`, and `result`. -/
theorem moveObj_ttr_core {s s' : GameState} {id id' : ObjId} {dst : Zone} {pos : Pos}
    {fd : Bool} (h : moveObj s id dst pos fd = some (s', id')) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold moveObj at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- Check whether the physical card belongs to Smash Palace's shared event deck. -/
def isPalaceEvent (s : GameState) (id : ObjId) : Bool :=
  s.config.smashPalace && (s.cardDefOf? id).any (·.front.hasType .event)

/-- Destroyed shared events return face down to the bottom of the event deck. -/
def destroyedCardPlacement (s : GameState) (id : ObjId) (owner : PlayerId) : Zone × Pos × Bool :=
  if isPalaceEvent s id then (.eventDeck, .bottom, true) else (.player owner .graveyard, .top, false)

/-- Destroy one object and report the event if the destruction occurred (CR 8.5.4). -/
def destroyObject (s : GameState) (id : ObjId) : GameState × List Event :=
  match s.locate id, s.obj? id with
  | some srcZ, some o =>
    if !o.kind.isCard then (removeNonPhysObj s id, [.destroyed id])
    else
      let placement := destroyedCardPlacement s id o.owner
      let destination := placement.1
      match moveRuleObj s id destination placement.2.1 placement.2.2 with
      | some (moved, newId) =>
        let arrived := moved.locate newId == some destination
        let revealed := match srcZ with
          | .player _ .banished =>
            if o.faceDown && arrived && !placement.2.2 then replacementPublicEvent s id srcZ else []
          | _ => []
        let events := revealed ++ ruleMoveEvents s id newId srcZ destination
        (moved, events ++ (if arrived then [.destroyed id] else []))
      | none => (s, [])
  | _, _ => (s, [])

/-- Destroy a list of objects and retain their movement and destruction events. -/
def destroyManyObjs (s : GameState) : List ObjId → GameState × List Event
  | [] => (s, [])
  | id :: rest =>
    let (s1, es1) := destroyObject s id
    let (s2, es2) := destroyManyObjs s1 rest
    (s2, es1 ++ es2)


/-- `destroyManyObjs` preserves `WF`, `OwnerOk`, `physIds` (I1), `config`, and `playRollback`. -/
theorem destroyManyObjs_inv :
    ∀ (ids : List ObjId) {s : GameState}, s.WF → s.OwnerOk →
      (destroyManyObjs s ids).1.WF ∧
      (destroyManyObjs s ids).1.OwnerOk ∧
      (destroyManyObjs s ids).1.physIds.Perm s.physIds ∧
      (destroyManyObjs s ids).1.config = s.config ∧
      (destroyManyObjs s ids).1.playRollback = s.playRollback
  | [], _, hwf, hok => ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | id :: rest, s, hwf, hok => by
    unfold destroyManyObjs
    have h1 : let p1 := destroyObject s id
        p1.1.WF ∧ p1.1.OwnerOk ∧ p1.1.physIds.Perm s.physIds ∧
        p1.1.config = s.config ∧ p1.1.playRollback = s.playRollback := by
      unfold destroyObject
      cases s.locate id with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some srcZ =>
        cases s.obj? id with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some o =>
          dsimp only
          split
          · have hm := removeNonPhysObj_meta s id
            exact ⟨removeNonPhysObj_wf hwf id, removeNonPhysObj_ownerOk hok id,
                   removeNonPhysObj_physIds hwf id, hm.1, hm.2⟩
          · let placement := destroyedCardPlacement s id o.owner
            cases hm : moveRuleObj s id placement.1 placement.2.1 placement.2.2 with
            | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
            | some _ =>
              have hmeta := moveObj_config_rollback hm
              exact ⟨moveObj_wf hwf hm, moveObj_ownerOk hwf hok hm,
                     moveObj_physIds hwf hm, hmeta.1, hmeta.2⟩
    obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := h1
    obtain ⟨hwf2, hok2, hp2, hc2, hr2⟩ := destroyManyObjs_inv rest hwf1 hok1
    exact ⟨hwf2, hok2, hp2.trans hp1, hc2.trans hc1, hr2.trans hr1⟩

/-- `destroyManyObjs` preserves `turn`, `tournament`, and `result`. -/
theorem destroyManyObjs_ttr :
    ∀ (ids : List ObjId) (s : GameState),
      (destroyManyObjs s ids).1.turn = s.turn ∧
      (destroyManyObjs s ids).1.tournament = s.tournament ∧
      (destroyManyObjs s ids).1.result = s.result
  | [], _ => ⟨rfl, rfl, rfl⟩
  | id :: rest, s => by
    unfold destroyManyObjs
    let p1 := destroyObject s id
    have h1 : p1.1.turn = s.turn ∧ p1.1.tournament = s.tournament ∧ p1.1.result = s.result := by
      dsimp only [p1]
      unfold destroyObject
      cases s.locate id with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some _ =>
        cases s.obj? id with
        | none => exact ⟨rfl, rfl, rfl⟩
        | some o =>
          dsimp only
          split
          · unfold removeNonPhysObj
            cases s.locate id with
            | none => exact ⟨rfl, rfl, rfl⟩
            | some _ =>
              cases s.obj? id with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some _ => dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
          · let placement := destroyedCardPlacement s id o.owner
            cases hm : moveRuleObj s id placement.1 placement.2.1 placement.2.2 with
            | none => exact ⟨rfl, rfl, rfl⟩
            | some _ => exact moveObj_ttr_core hm
    have h2 := destroyManyObjs_ttr rest p1.1
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩


/-- Destruction leaves every player's resources unchanged. -/
theorem destroyObject_pools (s : GameState) (id : ObjId) :
    (destroyObject s id).1.pools = s.pools := by
  unfold destroyObject
  cases hloc : s.locate id with
  | none => rfl
  | some zone =>
    cases ho : s.obj? id with
    | none => rfl
    | some object =>
      dsimp only
      split
      · unfold removeNonPhysObj
        simp only [hloc, ho]
        split <;> rfl
      · let placement := destroyedCardPlacement s id object.owner
        cases hm : moveRuleObj s id placement.1 placement.2.1 placement.2.2 with
        | none => rfl
        | some _ =>
          obtain ⟨_, _, same⟩ := moveObj_spec hm
          exact same.pools

end Fab

end
