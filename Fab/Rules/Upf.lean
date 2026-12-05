module

public import Fab.Rules.CombatKeywords
public import Fab.Rules.Actions.Banish

/-!
# Ultimate Pit Fight (UPF) Multiplayer Rules (M9, CR Chapter 10)

Implements multiplayer (3+ player) Ultimate Pit Fight rules:
- Circular adjacency (`isAdjacentInOrder`, `adjacentOpponents`) enforcing the UPF adjacent-player
  attack restriction (`canAttackTargetUpf`).
- Eliminated player cleanup (`eliminatePlayer`): removes an eliminated player from `turnOrder`,
  removes their non-physical tokens/proxies, and returns their physical cards sitting in other
  zones cleanly to their banished zone while preserving `WF`, `OwnerOk`, and **I1** (`physIds`).
-/

@[expose] public section

namespace Fab

/-- Whether players `a` and `b` are adjacent (immediate clockwise or counter-clockwise neighbors)
in circular seating `order` (CR 10.1). -/
def isAdjacentInOrder (order : List PlayerId) (a b : PlayerId) : Bool :=
  if a == b then false
  else
    match order.idxOf? a, order.idxOf? b with
    | some ia, some ib =>
      let n := order.length
      if n == 0 then false
      else ((ia + 1) % n == ib) || ((ib + 1) % n == ia)
    | _, _ => false

/-- Adjacency in circular seating is irreflexive. -/
theorem isAdjacentInOrder_irrefl (order : List PlayerId) (a : PlayerId) :
    isAdjacentInOrder order a a = false := by
  unfold isAdjacentInOrder
  simp

/-- Adjacency in circular seating is symmetric (CR 10.1). -/
theorem isAdjacentInOrder_symm (order : List PlayerId) (a b : PlayerId) :
    isAdjacentInOrder order a b = isAdjacentInOrder order b a := by
  unfold isAdjacentInOrder
  by_cases hab : a = b
  · subst hab; simp
  · have h1 : (a == b) = false := by simp [hab]
    have h2 : (b == a) = false := by simp [Ne.symm hab]
    rw [h1, h2]
    dsimp only
    cases order.idxOf? a with
    | none =>
      cases order.idxOf? b <;> rfl
    | some ia =>
      cases order.idxOf? b with
      | none => rfl
      | some ib =>
        dsimp only
        cases (order.length == 0) with
        | true => rfl
        | false => exact Bool.or_comm _ _

/-- All players in `order` adjacent to `p` (valid UPF attack targets) (CR 10.1). -/
def adjacentOpponents (order : List PlayerId) (p : PlayerId) : List PlayerId :=
  order.filter fun q => isAdjacentInOrder order p q

/-- Whether `attacker` may legally target `target` with an attack under `s.config.mode`:
in 1v1 duel any distinct seated opponent is valid; in UPF only adjacent players in `s.turnOrder`
may be attacked (CR 10.1). -/
def canAttackTargetUpf (s : GameState) (attacker target : PlayerId) : Bool :=
  match s.config.mode with
  | .duel => attacker != target && s.turnOrder.contains target
  | .upf _ =>
    let order := if s.config.smashPalace then s.turnOrder.filter (fun player => s.lifeOf player > 0)
      else s.turnOrder
    isAdjacentInOrder order attacker target

/-- Clean up a single object `id` owned by eliminated player `p`: non-physical objects are removed;
physical cards sitting outside `p`'s banished zone are moved face-down into `p`'s banished zone so
no other player's zones or shared zones retain eliminated players' cards (CR 10.1). -/
def cleanupEliminatedObj (s : GameState) (p : PlayerId) (id : ObjId) : GameState :=
  match s.locate id, s.obj? id with
  | some srcZ, some o =>
    let sharedEvent := isPalaceEvent s id
    if sharedEvent && srcZ.isArena && o.controller == p then
      ((moveObj s id .eventDeck .bottom true).map Prod.fst).getD s
    else if o.owner == p && srcZ != .eventDeck && !sharedEvent then
      if o.kind.phys?.isNone then
        removeNonPhysObj s id
      else if srcZ == Zone.player p .banished then
        s
      else
        match moveObj s id (.player p .banished) .top true with
        | some (s1, _) => s1
        | none => s
    else
      s
  | _, _ => s

/-- `cleanupEliminatedObj` preserves `WF`, `OwnerOk`, `physIds` (I1), `config`, and `playRollback`. -/
theorem cleanupEliminatedObj_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (p : PlayerId) (id : ObjId) :
    (cleanupEliminatedObj s p id).WF ∧
    (cleanupEliminatedObj s p id).OwnerOk ∧
    (cleanupEliminatedObj s p id).physIds.Perm s.physIds ∧
    (cleanupEliminatedObj s p id).config = s.config ∧
    (cleanupEliminatedObj s p id).playRollback = s.playRollback := by
  unfold cleanupEliminatedObj
  cases s.locate id with
  | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | some srcZ =>
    cases s.obj? id with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some o =>
      dsimp only
      split
      · cases hm : moveObj s id .eventDeck .bottom true with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some result =>
          have fields := moveObj_config_rollback hm
          exact ⟨moveObj_wf hwf hm, moveObj_ownerOk hwf hok hm,
            moveObj_physIds hwf hm, fields.1, fields.2⟩
      · split
        · split
          · have hm := removeNonPhysObj_meta s id
            exact ⟨removeNonPhysObj_wf hwf id, removeNonPhysObj_ownerOk hok id,
                   removeNonPhysObj_physIds hwf id, hm.1, hm.2⟩
          · split
            · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
            · cases hm : moveObj s id (.player p .banished) .top true with
              | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
              | some res =>
                have hmeta := moveObj_config_rollback hm
                exact ⟨moveObj_wf hwf hm, moveObj_ownerOk hwf hok hm,
                       moveObj_physIds hwf hm, hmeta.1, hmeta.2⟩
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩

/-- Clean up a list of objects belonging to eliminated player `p`. -/
def cleanupEliminatedList (s : GameState) (p : PlayerId) : List ObjId → GameState
  | [] => s
  | id :: rest => cleanupEliminatedList (cleanupEliminatedObj s p id) p rest

/-- `cleanupEliminatedList` preserves `WF`, `OwnerOk`, `physIds` (I1), `config`, and `playRollback`. -/
theorem cleanupEliminatedList_inv (p : PlayerId) :
    ∀ (ids : List ObjId) {s : GameState}, s.WF → s.OwnerOk →
      (cleanupEliminatedList s p ids).WF ∧
      (cleanupEliminatedList s p ids).OwnerOk ∧
      (cleanupEliminatedList s p ids).physIds.Perm s.physIds ∧
      (cleanupEliminatedList s p ids).config = s.config ∧
      (cleanupEliminatedList s p ids).playRollback = s.playRollback
  | [], _, hwf, hok => ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | id :: rest, s, hwf, hok => by
    unfold cleanupEliminatedList
    obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := cleanupEliminatedObj_inv hwf hok p id
    obtain ⟨hwf2, hok2, hp2, hc2, hr2⟩ := cleanupEliminatedList_inv p rest hwf1 hok1
    exact ⟨hwf2, hok2, hp2.trans hp1, hc2.trans hc1, hr2.trans hr1⟩

/-- Eliminate player `p` from a multiplayer UPF game: removes `p`'s objects from shared and other
players' zones, removes `p` from `turnOrder`, sets `p`'s life to 0, and checks hero defeat
(CR 10.1). -/
def eliminatePlayer (s : GameState) (p : PlayerId) : GameState :=
  let s1 := cleanupEliminatedList s p s.zoneIds
  let s2 := { s1.setLife p 0 with
    turnOrder := s1.turnOrder.filter (· != p) }
  checkHeroDefeat s2

/-- `eliminatePlayer` preserves `WF`, `OwnerOk`, `physIds` (I1), `config`, and `playRollback`. -/
theorem eliminatePlayer_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (p : PlayerId) :
    (eliminatePlayer s p).WF ∧
    (eliminatePlayer s p).OwnerOk ∧
    (eliminatePlayer s p).physIds.Perm s.physIds ∧
    (eliminatePlayer s p).config = s.config ∧
    (eliminatePlayer s p).playRollback = s.playRollback := by
  unfold eliminatePlayer
  obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := cleanupEliminatedList_inv p s.zoneIds hwf hok
  let s1 := cleanupEliminatedList s p s.zoneIds
  let s2 : GameState := { s1.setLife p 0 with turnOrder := s1.turnOrder.filter (· != p) }
  have hwf2 : s2.WF := GameState.WF.congr hwf1 rfl rfl rfl rfl
  have hok2 : s2.OwnerOk := GameState.OwnerOk.congr hok1 rfl rfl
  have hp2 : s2.physIds = s1.physIds := rfl
  have hchk_meta : (checkHeroDefeat s2).config = s2.config ∧
      (checkHeroDefeat s2).playRollback = s2.playRollback := by
    unfold checkHeroDefeat
    split
    · exact ⟨rfl, rfl⟩
    · cases livingPlayers s2 with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ ws => cases ws <;> exact ⟨rfl, rfl⟩
  refine ⟨checkHeroDefeat_wf hwf2, checkHeroDefeat_ownerOk hok2, ?_,
          hchk_meta.1.trans hc1, hchk_meta.2.trans hr1⟩
  rw [checkHeroDefeat_physIds, hp2]
  exact hp1

/-- After `eliminatePlayer s p`, player `p` is no longer in `turnOrder` (CR 10.1). -/
theorem eliminatePlayer_removes_from_turnOrder (s : GameState) (p : PlayerId) :
    p ∉ (eliminatePlayer s p).turnOrder := by
  unfold eliminatePlayer
  dsimp only
  have hnot : p ∉ (cleanupEliminatedList s p s.zoneIds).turnOrder.filter (· != p) := by
    simp
  unfold checkHeroDefeat
  split
  · exact hnot
  · cases livingPlayers _ with
    | nil => exact hnot
    | cons _ ws => cases ws <;> exact hnot

private theorem cleanupEliminatedObj_wf {s : GameState} (hwf : s.WF)
    (p : PlayerId) (id : ObjId) : (cleanupEliminatedObj s p id).WF := by
  unfold cleanupEliminatedObj
  split
  · dsimp only
    split
    · cases moved : moveObj s id .eventDeck .bottom true with
      | none => exact hwf
      | some _ => exact moveObj_wf hwf moved
    · split
      · split
        · exact removeNonPhysObj_wf hwf _
        · split
          · exact hwf
          · split
            · exact moveObj_wf hwf (by assumption)
            · exact hwf
      · exact hwf
  · exact hwf

private theorem cleanupEliminatedList_wf (p : PlayerId) (ids : List ObjId) {s : GameState}
    (hwf : s.WF) : (cleanupEliminatedList s p ids).WF := by
  induction ids generalizing s with
  | nil => exact hwf
  | cons id rest ih => exact ih (cleanupEliminatedObj_wf hwf p id)

private theorem cleanupEliminatedObj_ttr (s : GameState) (p : PlayerId) (id : ObjId) :
    let after := cleanupEliminatedObj s p id
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  unfold cleanupEliminatedObj
  split
  · dsimp only
    split
    · cases moved : moveObj s id .eventDeck .bottom true with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some _ => exact moveObj_ttr_core moved
    · split
      · split
        · unfold removeNonPhysObj
          split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl, rfl⟩
          · split
            · exact moveObj_ttr_core (by assumption)
            · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem cleanupEliminatedList_ttr (p : PlayerId) (ids : List ObjId) (s : GameState) :
    let after := cleanupEliminatedList s p ids
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  induction ids generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons id rest ih =>
    have first := cleanupEliminatedObj_ttr s p id
    have remaining := ih (cleanupEliminatedObj s p id)
    exact ⟨remaining.1.trans first.1, remaining.2.1.trans first.2.1, remaining.2.2.trans first.2.2⟩

private theorem eliminatePlayer_ttr (s : GameState) (p : PlayerId) :
    let after := eliminatePlayer s p
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ (after.result = none → s.result = none) := by
  let cleaned := cleanupEliminatedList s p s.zoneIds
  let out := { cleaned.setLife p 0 with turnOrder := cleaned.turnOrder.filter (· != p) }
  have stable := cleanupEliminatedList_ttr p s.zoneIds s
  have defeat := checkHeroDefeat_ttr_core out
  exact ⟨defeat.1.trans stable.1, defeat.2.1.trans stable.2.1,
    fun empty => stable.2.2.symm.trans (defeat.2.2 empty)⟩

private theorem eliminatePlayers_inv (players : List PlayerId) {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) :
    let after := players.foldl eliminatePlayer s
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  induction players generalizing s with
  | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | cons p rest ih =>
    obtain ⟨wf, owner, ids, config, rollback⟩ := eliminatePlayer_inv hwf hok p
    obtain ⟨wf', owner', ids', config', rollback'⟩ := ih wf owner
    exact ⟨wf', owner', ids'.trans ids, config'.trans config, rollback'.trans rollback⟩

private theorem eliminatePlayers_ttr (players : List PlayerId) (s : GameState) :
    let after := players.foldl eliminatePlayer s
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ (after.result = none → s.result = none) := by
  induction players generalizing s with
  | nil => exact ⟨rfl, rfl, id⟩
  | cons p rest ih =>
    have first := eliminatePlayer_ttr s p
    have remaining := ih (eliminatePlayer s p)
    exact ⟨remaining.1.trans first.1, remaining.2.1.trans first.2.1,
      fun empty => first.2.2 (remaining.2.2 empty)⟩

/-- Remove defeated players before continuing an unfinished multiplayer game. -/
def settleDefeatedUpfPlayers (s : GameState) : GameState :=
  match s.config.mode with
  | .duel => s
  | .upf _ =>
    if s.result.isSome then s
    else (s.turnOrder.filter (fun p => !playerStillAlive s p)).foldl eliminatePlayer s

private theorem eliminatePlayers_wf (players : List PlayerId) {s : GameState} (hwf : s.WF) :
    (players.foldl eliminatePlayer s).WF := by
  induction players generalizing s with
  | nil => exact hwf
  | cons p rest ih =>
    apply ih
    unfold eliminatePlayer
    apply checkHeroDefeat_wf
    exact GameState.WF.congr (cleanupEliminatedList_wf p s.zoneIds hwf) rfl rfl rfl rfl

theorem settleDefeatedUpfPlayers_wf {s : GameState} (hwf : s.WF) :
    (settleDefeatedUpfPlayers s).WF := by
  unfold settleDefeatedUpfPlayers
  split
  · exact hwf
  · split
    · exact hwf
    · exact eliminatePlayers_wf _ hwf

theorem settleDefeatedUpfPlayers_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    let after := settleDefeatedUpfPlayers s
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  unfold settleDefeatedUpfPlayers
  split
  · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  · split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact eliminatePlayers_inv _ hwf hok

theorem settleDefeatedUpfPlayers_ttr (s : GameState) :
    let after := settleDefeatedUpfPlayers s
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ (after.result = none → s.result = none) := by
  unfold settleDefeatedUpfPlayers
  split
  · exact ⟨rfl, rfl, id⟩
  · split
    · exact ⟨rfl, rfl, id⟩
    · exact eliminatePlayers_ttr _ s

/-- In a 4-player UPF seating `[0, 1, 2, 3]`, player 0 is adjacent to players 1 and 3, and NOT
adjacent to opposite player 2 (CR 10.1). -/
theorem upf_4player_adjacency :
    let ord : List PlayerId := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩]
    isAdjacentInOrder ord ⟨0⟩ ⟨1⟩ = true ∧
    isAdjacentInOrder ord ⟨0⟩ ⟨3⟩ = true ∧
    isAdjacentInOrder ord ⟨0⟩ ⟨2⟩ = false ∧
    isAdjacentInOrder ord ⟨1⟩ ⟨3⟩ = false := by
  decide

end Fab

end
