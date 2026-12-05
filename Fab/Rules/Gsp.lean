module

public import Fab.Rules.Move
public import Fab.Rules.Add
public import Fab.Rules.Objects

/-!
# Game State Process (CR 1.10.2), termination (I12a), and `Settled` (I17)

Implements the Game State Process executed before granting priority:
1. Hero defeat / simultaneous draw check when hero life `≤ 0` (CR 1.10.2a, 4.5).
2. Clearing tokens and attack-proxies that sit in Non-Arena zones (CR 1.10.2).
3. Clearing dead living permanents (Allies with `life ≤ 0`) from Arena permanent zones (CR 1.10.2b).

Proves **I12a** (strictly decreasing measure `gspMeasure` guaranteeing termination) and
**I17** (the output of `gspRun` always satisfies `Settled`).
-/

@[expose] public section

namespace Fab

/-- Whether `id` must be removed from a Non-Arena zone (CR 1.4.3c, 1.10.2). -/
def isStrayNonPhys (s : GameState) (id : ObjId) : Bool :=
  match s.obj? id with
  | some o =>
    match o.kind with
    | .token _ => !(o.subCardOf.isSome && s.locate id == some (.player o.owner .subcards))
    | .attackProxy source _ => s.locate id != some .stack || (s.obj? source).isNone
    | .createdCard _ => s.locate id == some (.player o.owner .outside)
    | .card _ _ | .layer _ _ _ _ => false
  | none => false

/-- Non-Arena tokens and stray attack-proxies (CR 1.4.3c, 1.10.2). -/
def nonArenaNonPhys (s : GameState) : List ObjId :=
  ((allZones s.playerCount).filter fun z => !z.isArena).flatMap fun z =>
    (s.zone z).filter (isStrayNonPhys s)

/-- Whether `id` is a living non-hero permanent with life `≤ 0` (CR 1.10.2b). -/
def isDeadAlly (s : GameState) (id : ObjId) : Bool :=
  (s.obj? id).any fun o =>
    (o.animatedAlly.isNone || (o.animatedAllyFace? s.turn).isSome) &&
      o.life.any (fun hp => decide (hp ≤ 0))

/-- Zones where a living non-hero permanent can be, including while it attacks (CR 7.2.2b). -/
def permanentGspZones (playerCount : Nat) : List Zone :=
  (allZones playerCount).filter fun
    | .combatChain | .player _ .permanent => true
    | .player _ kind => ZoneKind.equipmentSlots.contains kind
    | _ => false

/-- Each of the zones inspected for dead living permanents is part of the arena. -/
theorem permanentGspZone_isArena {players : Nat} {z : Zone}
    (h : z ∈ permanentGspZones players) : z.isArena = true := by
  have condition := (List.mem_filter.mp h).2
  cases z with
  | stack | eventDeck => cases condition
  | combatChain => rfl
  | player p kind =>
    cases kind <;> first | rfl | cases condition

/-- All dead living permanents (`life ≤ 0`), including attacking Allies (CR 1.10.2b, 7.2.2b). -/
def deadAllies (s : GameState) : List ObjId :=
  (permanentGspZones s.playerCount).flatMap fun zone => (s.zone zone).filter (isDeadAlly s)

/-- Whether object `id` is a Landmark permanent (CR 1.10.2b, 2.16). -/
def isLandmarkObj (s : GameState) (id : ObjId) : Bool :=
  match s.cardDefOf? id with
  | some c => c.front.hasSubtype .landmark
  | none => false

/-- All Landmark permanents currently in Arena permanent zones across all players (CR 1.10.2b). -/
def arenaLandmarks (s : GameState) : List ObjId :=
  (allPlayers s.playerCount).flatMap fun p =>
    (s.zone (.player p .permanent)).filter (isLandmarkObj s)

/-- Timestamp numeric value of object `id` (0 if absent). -/
def objTimestampVal (s : GameState) (id : ObjId) : Nat :=
  match s.obj? id with
  | some o => o.timestamp.n
  | none => 0

/-- The newest Landmark in the Arena (latest timestamp, tie-broken by largest `ObjId.n`), or
`none` if no Landmarks are in the Arena (CR 1.10.2b). -/
def newestLandmark? (s : GameState) : Option ObjId :=
  (arenaLandmarks s).foldl (fun best cur =>
    match best with
    | none => some cur
    | some b =>
      let tb := objTimestampVal s b
      let tc := objTimestampVal s cur
      if tc > tb || (tc == tb && cur.n > b.n) then some cur else some b) none

/-- Older Landmarks that must be cleared by the Landmark uniqueness rule when `≥ 2` Landmarks
occupy the Arena simultaneously (CR 1.10.2b). -/
def olderLandmarks (s : GameState) : List ObjId :=
  match newestLandmark? s with
  | none => []
  | some keep => (arenaLandmarks s).filter (· != keep)

/-- A permanent with an active Bind ability must still be bound to an arena object (CR 8.3.44). -/
def isUnboundPermanent (s : GameState) (id : ObjId) : Bool :=
  (s.obj? id).any fun object =>
    match object.boundTo with
    | some host => !(s.locate host).any Zone.isArena
    | none => !object.faceDown && (s.copiableObjectFace? id).any fun face =>
      let chars := evalCharacteristics s.activeEffects object face id
      !chars.abilitiesLost && chars.keywords.contains .binds

/-- Permanents with Bind which lack a surviving host. -/
def unboundPermanents (s : GameState) : List ObjId :=
  (permanentGspZones s.playerCount).flatMap fun zone => (s.zone zone).filter (isUnboundPermanent s)

/-- Arena permanents removed by the rules of life, Landmark uniqueness, or Bind. -/
def gspPermanentsToClear (s : GameState) : List ObjId :=
  deadAllies s ++ (olderLandmarks s ++ unboundPermanents s)

/-- Every permanent that the GSP clears occupies one of its arena zones. -/
theorem mem_permanent_of_mem_gspPermanentsToClear {s : GameState} {id : ObjId}
    (hmem : id ∈ gspPermanentsToClear s) :
    ∃ zone ∈ permanentGspZones s.playerCount, id ∈ s.zone zone := by
  unfold gspPermanentsToClear at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with dead | landmark | unbound
  · unfold deadAllies at dead
    obtain ⟨zone, eligible, contains⟩ := List.mem_flatMap.mp dead
    exact ⟨zone, eligible, (List.mem_filter.mp contains).1⟩
  · unfold olderLandmarks at landmark
    cases newest : newestLandmark? s with
    | none => rw [newest] at landmark; cases landmark
    | some keep =>
      rw [newest] at landmark
      have saved := (List.mem_filter.mp landmark).1
      unfold arenaLandmarks at saved
      obtain ⟨player, seated, permanent⟩ := List.mem_flatMap.mp saved
      have valid := Zone.valid_player (mem_allPlayers_iff.mp seated) .permanent
      exact ⟨.player player .permanent, List.mem_filter.mpr ⟨valid, rfl⟩,
        (List.mem_filter.mp permanent).1⟩
  · unfold unboundPermanents at unbound
    obtain ⟨zone, eligible, contains⟩ := List.mem_flatMap.mp unbound
    exact ⟨zone, eligible, (List.mem_filter.mp contains).1⟩

/-- A game state is `Settled` (GSP fixed point: **I17**) when no hero defeat is pending, no stray
tokens or attack-proxies occupy Non-Arena zones, no dead living permanents remain in the Arena,
at most one Landmark exists, and all permanents with Bind have a host (CR 1.10.2, 8.3.44). -/
def Settled (s : GameState) : Prop :=
  (s.result = none → (checkHeroDefeat s).result = none) ∧
  nonArenaNonPhys s = [] ∧
  deadAllies s = [] ∧
  olderLandmarks s = [] ∧
  unboundPermanents s = []

instance decidableSettled (s : GameState) : Decidable (Settled s) := by
  unfold Settled
  infer_instance

/-- Total count of objects across all Non-Arena zones. -/
def nonArenaObjCount (s : GameState) : Nat :=
  (((allZones s.playerCount).filter fun z => !z.isArena).flatMap s.zone).length

/-- Total count of objects in the arena zones inspected for dead permanents. -/
def permanentObjCount (s : GameState) : Nat :=
  ((permanentGspZones s.playerCount).flatMap s.zone).length

/-- Weighted lexicographic measure strictly decreasing on every `gspStep` (**I12a**):
- Hero defeat drops `(if result.isNone then 1 else 0)` by 1.
- Removing a Non-Arena token/proxy drops `nonArenaObjCount` by 1.
- Clearing a dead Ally or older Landmark drops `permanentObjCount` by 1 and increases
  `nonArenaObjCount` by at most 1, so `nonArenaObjCount + 2 * permanentObjCount` strictly
  decreases by at least 1. -/
def gspMeasure (s : GameState) : Nat :=
  (if s.result.isNone then 1 else 0) + nonArenaObjCount s + 2 * permanentObjCount s

/-- Single Game State Process step returning `some s'` if any rule-based state action applied,
or `none` when `s` is already `Settled` (CR 1.10.2). -/
def gspStep (s : GameState) : Option GameState :=
  if s.result.isNone && (checkHeroDefeat s).result.isSome then
    some (checkHeroDefeat s)
  else
    match nonArenaNonPhys s with
    | id :: _ => some (removeNonPhysObj s id)
    | [] =>
      match gspPermanentsToClear s with
      | id :: _ =>
        match s.obj? id with
        | some o =>
          if !o.kind.isCard then
            some (removeNonPhysObj s id)
          else
            match moveRuleObj s id (.player o.owner .graveyard) .top false with
            | some (s', _) => some s'
            | none => none
        | none => none
      | [] => none

/-- Helper: `flatMap` length equals sum of lengths over mapped list. -/
theorem length_flatMap_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

/-- Helper: if `f` and `g` agree everywhere except `a` (which appears once in `l`), where
`g a < f a`, then `(l.map g).sum < (l.map f).sum`. -/
theorem sum_map_lt_of_one {α : Type} {l : List α} {f g : α → Nat} {a : α}
    (hnd : l.Nodup) (hmem : a ∈ l) (hlt : g a < f a) (hother : ∀ x ∈ l, x ≠ a → g x = f x) :
    (l.map g).sum < (l.map f).sum := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hrest : xs.map g = xs.map f := by
        apply List.map_congr_left
        intro y hy
        exact hother y (List.mem_cons_of_mem _ hy) (fun heq => hnd.1 (heq ▸ hy))
      simp only [List.map_cons, List.sum_cons, hrest]
      omega
    · have hne : x ≠ a := fun heq => hnd.1 (heq ▸ htail)
      have hx := hother x List.mem_cons_self hne
      have hsub := ih hnd.2 htail (fun y hy hya => hother y (List.mem_cons_of_mem _ hy) hya)
      simp only [List.map_cons, List.sum_cons, hx]
      omega

/-- Helper: if `f` and `g` agree everywhere except `a` (which appears once in `l`), where
`g a ≤ f a + 1`, then `(l.map g).sum ≤ (l.map f).sum + 1`. -/
theorem sum_map_le_add_one {α : Type} {l : List α} {f g : α → Nat} {a : α}
    (hnd : l.Nodup) (hmem : a ∈ l) (hle : g a ≤ f a + 1) (hother : ∀ x ∈ l, x ≠ a → g x = f x) :
    (l.map g).sum ≤ (l.map f).sum + 1 := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hrest : xs.map g = xs.map f := by
        apply List.map_congr_left
        intro y hy
        exact hother y (List.mem_cons_of_mem _ hy) (fun heq => hnd.1 (heq ▸ hy))
      simp only [List.map_cons, List.sum_cons, hrest]
      omega
    · have hne : x ≠ a := fun heq => hnd.1 (heq ▸ htail)
      have hx := hother x List.mem_cons_self hne
      have hsub := ih hnd.2 htail (fun y hy hya => hother y (List.mem_cons_of_mem _ hy) hya)
      simp only [List.map_cons, List.sum_cons, hx]
      omega

/-- Helper: mapping an injective function over a `Nodup` list preserves `Nodup`. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hfy⟩ := hmem
    exact hnd.1 ((hinj y x hfy) ▸ hy)

/-- Helper: `flatMap` congruence on list elements. -/
theorem gsp_flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Helper: `allPlayers n` has no duplicates. -/
theorem allPlayers_nodup (n : Nat) : (allPlayers n).Nodup := by
  unfold allPlayers
  exact nodup_map_of_inj (fun a b h => by cases h; rfl) List.nodup_range

/-- Helper: `removeNonPhysObj` preserves `result`. -/
theorem removeNonPhysObj_result (s : GameState) (id : ObjId) :
    (removeNonPhysObj s id).result = s.result := by
  unfold removeNonPhysObj
  cases s.locate id with
  | none => rfl
  | some _ =>
    cases s.obj? id with
    | none => rfl
    | some _ => dsimp only; split <;> rfl

/-- Helper: erasing a member strictly decreases list length. -/
theorem length_erase_lt {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} (h : x ∈ l) :
    (l.erase x).length < l.length := by
  have h1 := (List.perm_cons_erase h).length_eq
  simp only [List.length_cons] at h1
  omega

/-- **I12a** (GSP termination measure): every `gspStep` strictly decreases `gspMeasure` on any
`WF` state (CR 1.10.2). -/
theorem gspStep_measure_lt {s s' : GameState} (hwf : s.WF) (h : gspStep s = some s') :
    gspMeasure s' < gspMeasure s := by
  unfold gspStep at h
  split at h
  · rename_i hdef
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at hdef
    obtain ⟨hnone, hsome⟩ := hdef
    have hnone' : (checkHeroDefeat s).result.isNone = false := by
      cases hr : (checkHeroDefeat s).result with
      | none => exact False.elim (hsome hr)
      | some _ => rfl
    have hna : nonArenaObjCount (checkHeroDefeat s) = nonArenaObjCount s := by
      unfold checkHeroDefeat
      split
      · rfl
      · cases livingPlayers s with
        | nil => rfl
        | cons _ ws => cases ws <;> rfl
    have hp : permanentObjCount (checkHeroDefeat s) = permanentObjCount s := by
      unfold checkHeroDefeat
      split
      · rfl
      · cases livingPlayers s with
        | nil => rfl
        | cons _ ws => cases ws <;> rfl
    unfold gspMeasure
    rw [hna, hp, hnone']
    simp [hnone]
  · cases hna_list : nonArenaNonPhys s with
    | cons id rest =>
      rw [hna_list] at h
      simp only [Option.some.injEq] at h
      subst h
      have hmem_all : id ∈ nonArenaNonPhys s := by rw [hna_list]; exact List.mem_cons_self
      unfold nonArenaNonPhys at hmem_all
      rw [List.mem_flatMap] at hmem_all
      obtain ⟨z, hz_filt, hid_filt⟩ := hmem_all
      rw [List.mem_filter] at hz_filt hid_filt
      obtain ⟨hz_valid, hz_na⟩ := hz_filt
      obtain ⟨hid_z, hstray⟩ := hid_filt
      have hloc : s.locate id = some z := GameState.locate_eq hwf hz_valid hid_z
      have hin : id.n ∈ s.objects := hwf.table_of_zone id (GameState.mem_zoneIds hz_valid hid_z)
      obtain ⟨o, ho⟩ : ∃ o, s.obj? id = some o := by
        unfold GameState.obj?
        cases hg : s.objects[id.n]? with
        | none =>
          exfalso; have := Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hin; rw [hg] at this; simp at this
        | some o => exact ⟨o, rfl⟩
      have hnp : o.kind.phys?.isNone = true := by
        unfold isStrayNonPhys at hstray
        rw [ho] at hstray
        dsimp only at hstray
        cases hk : o.kind <;> rw [hk] at hstray <;> simp [ObjectKind.phys?] at hstray ⊢
      have hrem_eq : removeNonPhysObj s id =
          { s.setZone z ((s.zone z).erase id) with objects := s.objects.erase id.n } := by
        unfold removeNonPhysObj
        rw [hloc, ho]
        simp [hnp]
      have hres : (removeNonPhysObj s id).result = s.result := removeNonPhysObj_result s id
      have hperm_eq : permanentObjCount (removeNonPhysObj s id) = permanentObjCount s := by
        rw [hrem_eq]
        unfold permanentObjCount
        congr 1
        apply gsp_flatMap_congr
        intro arena belongs
        have hne : arena ≠ z := by
          intro same
          have live := permanentGspZone_isArena belongs
          rw [same] at live
          simp [live] at hz_na
        exact GameState.zone_setZone_ne s hne _
      have hna_lt : nonArenaObjCount (removeNonPhysObj s id) < nonArenaObjCount s := by
        rw [hrem_eq]
        unfold nonArenaObjCount
        rw [length_flatMap_sum, length_flatMap_sum]
        have hnd : ((allZones s.playerCount).filter fun z => !z.isArena).Nodup :=
          (allZones_nodup s.playerCount).filter _
        have hz_in : z ∈ (allZones s.playerCount).filter fun z => !z.isArena :=
          List.mem_filter.mpr ⟨hz_valid, hz_na⟩
        apply sum_map_lt_of_one hnd hz_in
        · change ((s.setZone z ((s.zone z).erase id)).zone z).length < (s.zone z).length
          rw [GameState.zone_setZone_self]
          exact length_erase_lt hid_z
        · intro x _ hxz
          change ((s.setZone z ((s.zone z).erase id)).zone x).length = (s.zone x).length
          rw [GameState.zone_setZone_ne s hxz]
      unfold gspMeasure
      rw [hres, hperm_eq]
      omega
    | nil =>
      rw [hna_list] at h
      cases hda_list : gspPermanentsToClear s with
      | nil => rw [hda_list] at h; cases h
      | cons id rest =>
        rw [hda_list] at h
        dsimp only at h
        have hmem_da : id ∈ gspPermanentsToClear s := by rw [hda_list]; exact List.mem_cons_self
        obtain ⟨home, hp_in, hid_perm⟩ := mem_permanent_of_mem_gspPermanentsToClear hmem_da
        have hz_perm : home.Valid s.playerCount := (List.mem_filter.mp hp_in).1
        have hloc : s.locate id = some home :=
          GameState.locate_eq hwf hz_perm hid_perm
        cases ho : s.obj? id with
        | none => rw [ho] at h; cases h
        | some o =>
          rw [ho] at h
          dsimp only at h
          split at h
          · rename_i hnp
            simp only [Option.some.injEq] at h
            subst h
            have hrem_eq : removeNonPhysObj s id =
                { s.setZone home ((s.zone home).erase id) with
                  objects := s.objects.erase id.n } := by
              unfold removeNonPhysObj
              rw [hloc, ho]
              have hnoPhys : o.kind.phys?.isNone = true := by
                cases hkind : o.kind <;> simp_all [ObjectKind.isCard, ObjectKind.phys?]
              simp [hnoPhys]
            have hres : (removeNonPhysObj s id).result = s.result := removeNonPhysObj_result s id
            have hna_eq : nonArenaObjCount (removeNonPhysObj s id) = nonArenaObjCount s := by
              rw [hrem_eq]
              unfold nonArenaObjCount
              congr 1
              apply gsp_flatMap_congr
              intro z hz
              rw [List.mem_filter] at hz
              have hne : z ≠ home := by
                intro same; simp [same, permanentGspZone_isArena hp_in] at hz
              exact GameState.zone_setZone_ne s hne _
            have hp_lt_cnt : permanentObjCount (removeNonPhysObj s id) < permanentObjCount s := by
              rw [hrem_eq]
              unfold permanentObjCount
              rw [length_flatMap_sum, length_flatMap_sum]
              apply sum_map_lt_of_one ((allZones_nodup s.playerCount).filter _) hp_in
              · change ((s.setZone home _).zone home).length < _
                rw [GameState.zone_setZone_self]
                exact length_erase_lt hid_perm
              · intro other _ different
                change ((s.setZone home _).zone other).length = _
                rw [GameState.zone_setZone_ne s different]
            unfold gspMeasure
            rw [hres, hna_eq]
            omega
          · cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => rw [hm] at h; cases h
            | some res =>
              obtain ⟨s1, id1⟩ := res
              rw [hm] at h
              simp only [Option.some.injEq] at h
              subst h
              obtain ⟨source, dst, move, movedObj, hobj, hdst⟩ := moveObj_spec_dst hm
              have hsource : source = home :=
                Option.some.inj (move.locate.symm.trans hloc)
              subst source
              have hsame : movedObj = o := Option.some.inj (hobj.symm.trans ho)
              subst movedObj
              have hchoice := graveyardRuleDestination s id o.owner .top false o ho
              have hnon : dst.isArena = false := by
                rw [hdst, hchoice.1]
                rcases hchoice.2 with hdest | hdest | hdest | hdest <;> simp [hdest, Zone.isArena, ZoneKind.isArena]
              have hp_ne (zone : Zone) (eligible : zone ∈ permanentGspZones s.playerCount) : zone ≠ dst := by
                intro same
                have live := permanentGspZone_isArena eligible
                simp [same, hnon] at live
              have hcount : s1.playerCount = s.playerCount := by
                simp [GameState.playerCount, move.config]
              let pos := (ruleMoveParameters s id (.player o.owner .graveyard) .top false).2.1
              have hzones : ∀ z, s1.zone z =
                  if z = dst then pos.insert id1 (s.zone dst)
                  else if z = home then (s.zone home).erase id
                  else s.zone z := by
                intro z
                have hz : s1.zone z = ((s.setZone home
                    ((s.zone home).erase id)).setZone dst
                    (pos.insert id1 (s.zone dst))).zone z := by
                  unfold GameState.zone
                  rw [move.zones]
                  rfl
                rw [hz, GameState.zone_move (hp_ne home hp_in)]
              have hp_lt_cnt : permanentObjCount s1 < permanentObjCount s := by
                unfold permanentObjCount
                rw [hcount, length_flatMap_sum, length_flatMap_sum]
                apply sum_map_lt_of_one ((allZones_nodup s.playerCount).filter _) hp_in
                · rw [hzones home]
                  simp only [hp_ne home hp_in, ↓reduceIte]
                  exact length_erase_lt hid_perm
                · intro other eligible different
                  rw [hzones other]
                  simp [hp_ne other eligible, different]
              have hna_le : nonArenaObjCount s1 ≤ nonArenaObjCount s + 1 := by
                unfold nonArenaObjCount
                rw [hcount, length_flatMap_sum, length_flatMap_sum]
                have hnd : ((allZones s.playerCount).filter fun z => !z.isArena).Nodup :=
                  (allZones_nodup s.playerCount).filter _
                have hd_in : dst ∈ (allZones s.playerCount).filter (fun z => !z.isArena) :=
                  List.mem_filter.mpr ⟨move.dst_mem, by simp [hnon]⟩
                apply sum_map_le_add_one hnd hd_in
                · simpa only [hzones dst, ↓reduceIte, Pos.insert_length] using
                    Nat.le_refl ((s.zone dst).length + 1)
                · intro z hz hzne
                  rw [hzones z]
                  rw [List.mem_filter] at hz
                  have hnep : z ≠ home := by
                    intro same; simp [same, permanentGspZone_isArena hp_in] at hz
                  simp [hzne, hnep]
              unfold gspMeasure
              rw [move.other.result]
              omega

/-- `gspStep` preserves `WF`. -/
theorem gspStep_wf {s s' : GameState} (hwf : s.WF) (h : gspStep s = some s') : s'.WF := by
  unfold gspStep at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact checkHeroDefeat_wf hwf
  · cases h1 : nonArenaNonPhys s with
    | cons id _ =>
      rw [h1] at h; simp only [Option.some.injEq] at h; subst h
      exact removeNonPhysObj_wf hwf id
    | nil =>
      rw [h1] at h
      cases h2 : gspPermanentsToClear s with
      | nil => rw [h2] at h; cases h
      | cons id _ =>
        rw [h2] at h; dsimp only at h
        cases ho : s.obj? id with
        | none => rw [ho] at h; cases h
        | some o =>
          rw [ho] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq] at h; subst h; exact removeNonPhysObj_wf hwf id
          · cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => rw [hm] at h; cases h
            | some res =>
              rw [hm] at h; simp only [Option.some.injEq] at h; subst h
              exact moveObj_wf hwf hm

/-- `gspStep` preserves `OwnerOk`. -/
theorem gspStep_ownerOk {s s' : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (h : gspStep s = some s') : s'.OwnerOk := by
  unfold gspStep at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact checkHeroDefeat_ownerOk hok
  · cases h1 : nonArenaNonPhys s with
    | cons id _ =>
      rw [h1] at h; simp only [Option.some.injEq] at h; subst h
      exact removeNonPhysObj_ownerOk hok id
    | nil =>
      rw [h1] at h
      cases h2 : gspPermanentsToClear s with
      | nil => rw [h2] at h; cases h
      | cons id _ =>
        rw [h2] at h; dsimp only at h
        cases ho : s.obj? id with
        | none => rw [ho] at h; cases h
        | some o =>
          rw [ho] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq] at h; subst h; exact removeNonPhysObj_ownerOk hok id
          · cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => rw [hm] at h; cases h
            | some res =>
              rw [hm] at h; simp only [Option.some.injEq] at h; subst h
              exact moveObj_ownerOk hwf hok hm

/-- `gspStep` preserves `physIds` (I1). -/
theorem gspStep_physIds {s s' : GameState} (hwf : s.WF) (h : gspStep s = some s') :
    s'.physIds.Perm s.physIds := by
  unfold gspStep at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rw [checkHeroDefeat_physIds]
  · cases h1 : nonArenaNonPhys s with
    | cons id _ =>
      rw [h1] at h; simp only [Option.some.injEq] at h; subst h
      exact removeNonPhysObj_physIds hwf id
    | nil =>
      rw [h1] at h
      cases h2 : gspPermanentsToClear s with
      | nil => rw [h2] at h; cases h
      | cons id _ =>
        rw [h2] at h; dsimp only at h
        cases ho : s.obj? id with
        | none => rw [ho] at h; cases h
        | some o =>
          rw [ho] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq] at h; subst h; exact removeNonPhysObj_physIds hwf id
          · cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => rw [hm] at h; cases h
            | some res =>
              rw [hm] at h; simp only [Option.some.injEq] at h; subst h
              exact moveObj_physIds hwf hm

/-- `gspStep` preserves `config` and `playRollback`. -/
theorem gspStep_meta {s s' : GameState} (h : gspStep s = some s') :
    s'.config = s.config ∧ s'.playRollback = s.playRollback := by
  unfold gspStep at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    unfold checkHeroDefeat
    split
    · exact ⟨rfl, rfl⟩
    · cases livingPlayers s with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ ws => cases ws <;> exact ⟨rfl, rfl⟩
  · cases h1 : nonArenaNonPhys s with
    | cons id _ =>
      rw [h1] at h; simp only [Option.some.injEq] at h; subst h
      exact removeNonPhysObj_meta s id
    | nil =>
      rw [h1] at h
      cases h2 : gspPermanentsToClear s with
      | nil => rw [h2] at h; cases h
      | cons id _ =>
        rw [h2] at h; dsimp only at h
        cases ho : s.obj? id with
        | none => rw [ho] at h; cases h
        | some o =>
          rw [ho] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq] at h; subst h; exact removeNonPhysObj_meta s id
          · cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => rw [hm] at h; cases h
            | some res =>
              rw [hm] at h; simp only [Option.some.injEq] at h; subst h
              unfold moveRuleObj moveObj at hm
              split at hm
              · dsimp only at hm
                split at hm
                · cases hm
                · split at hm <;>
                  · simp only [Option.some.injEq] at hm
                    obtain ⟨rfl, rfl⟩ := hm; exact ⟨rfl, rfl⟩
              · cases hm

/-- When `gspStep` returns `none` on a `WF` state where every dead Ally is owned by a seated
player, the state is `Settled` (**I17**). -/
theorem settled_of_gspStep_none {s : GameState} (hwf : s.WF)
    (hown_seated : ∀ id o, s.obj? id = some o → o.owner.n < s.playerCount)
    (h : gspStep s = none) : Settled s := by
  unfold gspStep at h
  split at h
  · cases h
  · rename_i hno_def
    cases h1 : nonArenaNonPhys s with
    | cons _ _ => rw [h1] at h; cases h
    | nil =>
      rw [h1] at h
      refine ⟨?_, h1, ?_⟩
      · intro hres
        cases hcd : (checkHeroDefeat s).result with
        | none => rfl
        | some _ =>
          exfalso
          apply hno_def
          simp [hres, hcd]
      · cases h2 : gspPermanentsToClear s with
        | nil =>
          unfold gspPermanentsToClear at h2
          simpa only [List.append_eq_nil_iff] using h2
        | cons id _ =>
          exfalso
          rw [h2] at h
          dsimp only at h
          have hmem_da : id ∈ gspPermanentsToClear s := by rw [h2]; exact List.mem_cons_self
          obtain ⟨home, hp_in, hid_perm⟩ := mem_permanent_of_mem_gspPermanentsToClear hmem_da
          have hz_perm : home.Valid s.playerCount := (List.mem_filter.mp hp_in).1
          have hin : id.n ∈ s.objects := hwf.table_of_zone id (GameState.mem_zoneIds hz_perm hid_perm)
          cases ho : s.obj? id with
          | none =>
            have := Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hin
            unfold GameState.obj? at ho
            rw [ho] at this; simp at this
          | some o =>
            rw [ho] at h
            dsimp only at h
            split at h
            · cases h
            · have hloc : s.locate id = some home :=
                GameState.locate_eq hwf hz_perm hid_perm
              have hmove_some :
                  (moveRuleObj s id (.player o.owner .graveyard) .top false).isSome = true := by
                have hchoice := graveyardRuleDestination s id o.owner .top false o ho
                unfold moveRuleObj moveObj
                rw [hloc, ho]
                dsimp only
                rw [hchoice.1]
                have different (destination : ZoneKind) (privateZone : destination.isArena = false) :
                    home ≠ .player o.owner destination := by
                  intro same
                  have live := permanentGspZone_isArena hp_in
                  rw [same] at live
                  change destination.isArena = true at live
                  simp [privateZone] at live
                rcases hchoice.2 with hdst | hdst | hdst | hdst
                · rw [hdst]
                  have hvalid := Zone.valid_player (hown_seated id o ho) .graveyard
                  have hne := different .graveyard rfl
                  simp [hne, hvalid, Zone.crosses, Zone.isArena, ZoneKind.isArena]
                · rw [hdst]
                  have hvalid := Zone.valid_player (hown_seated id o ho) .deck
                  have hne := different .deck rfl
                  simp [hne, hvalid, Zone.crosses, Zone.isArena, ZoneKind.isArena]
                · rw [hdst]
                  have hvalid := Zone.valid_player (hown_seated id o ho) .outside
                  have hne := different .outside rfl
                  simp [hne, hvalid, Zone.crosses, Zone.isArena, ZoneKind.isArena]
                · rw [hdst]
                  have hvalid := Zone.valid_player (hown_seated id o ho) .banished
                  have hne := different .banished rfl
                  simp [hne, hvalid, Zone.crosses, Zone.isArena, ZoneKind.isArena]
              cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
              | none => rw [hm] at hmove_some; simp at hmove_some
              | some _ => rw [hm] at h; cases h

/-- Fuel-bounded GSP fixed-point loop (structural recursion on `n`). -/
def gspLoop : Nat → GameState → GameState
  | 0, s => s
  | n + 1, s =>
    match gspStep s with
    | some s' => gspLoop n s'
    | none => s

/-- Run the Game State Process to its fixed point using the exact termination bound `gspMeasure s`
(CR 1.10.2) (**I12a**). -/
def gspRun (s : GameState) : GameState :=
  gspLoop (gspMeasure s) s

/-- Identify the permanent and exact new object when a GSP step performs a zone move. -/
def gspPermanentMove (before after : GameState) : Option Event := do
  if after.nextId != before.nextId + 1 then none else
  let id ← (gspPermanentsToClear before).head?
  let origin ← before.locate id
  let moved : ObjId := ⟨before.nextId⟩
  let destination ← after.locate moved
  if (after.locate id).isSome then none
  else some (.moved id moved origin destination)

/-- Run the same GSP loop while preserving the exact identities created by its zone moves. -/
def gspLoopWithMoves : Nat → GameState → GameState × List Event
  | 0, s => (s, [])
  | n + 1, s =>
    match gspStep s with
    | none => (s, [])
    | some next =>
      let (finished, moves) := gspLoopWithMoves n next
      (finished, (gspPermanentMove s next).toList ++ moves)

/-- Record each zone change while settling the board to its GSP fixed point. -/
def gspRunWithMoves (s : GameState) : GameState × List Event :=
  gspLoopWithMoves (gspMeasure s) s

private theorem gspLoopWithMoves_state (n : Nat) (s : GameState) :
    (gspLoopWithMoves n s).1 = gspLoop n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases step : gspStep s with
    | none => simp only [gspLoopWithMoves, gspLoop, step]
    | some next => simpa only [gspLoopWithMoves, gspLoop, step] using ih next

/-- Recording zone moves does not change the GSP fixed point. -/
theorem gspRunWithMoves_state (s : GameState) : (gspRunWithMoves s).1 = gspRun s :=
  gspLoopWithMoves_state (gspMeasure s) s

/-- `gspLoop` preserves `WF`. -/
theorem gspLoop_wf : ∀ (n : Nat) {s : GameState}, s.WF → (gspLoop n s).WF
  | 0, _, hwf => hwf
  | n + 1, s, hwf => by
    unfold gspLoop
    cases hs : gspStep s with
    | none => exact hwf
    | some s' => exact gspLoop_wf n (gspStep_wf hwf hs)

/-- `gspLoop` preserves `OwnerOk`. -/
theorem gspLoop_ownerOk : ∀ (n : Nat) {s : GameState}, s.WF → s.OwnerOk → (gspLoop n s).OwnerOk
  | 0, _, _, hok => hok
  | n + 1, s, hwf, hok => by
    unfold gspLoop
    cases hs : gspStep s with
    | none => exact hok
    | some s' => exact gspLoop_ownerOk n (gspStep_wf hwf hs) (gspStep_ownerOk hwf hok hs)

/-- `gspLoop` preserves `physIds` (I1). -/
theorem gspLoop_physIds : ∀ (n : Nat) {s : GameState}, s.WF → (gspLoop n s).physIds.Perm s.physIds
  | 0, _, _ => List.Perm.refl _
  | n + 1, s, hwf => by
    unfold gspLoop
    cases hs : gspStep s with
    | none => exact List.Perm.refl _
    | some s' =>
      exact (gspLoop_physIds n (gspStep_wf hwf hs)).trans (gspStep_physIds hwf hs)

/-- `gspLoop` preserves `config` and `playRollback`. -/
theorem gspLoop_meta : ∀ (n : Nat) (s : GameState),
    (gspLoop n s).config = s.config ∧ (gspLoop n s).playRollback = s.playRollback
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, s => by
    unfold gspLoop
    cases hs : gspStep s with
    | none => exact ⟨rfl, rfl⟩
    | some s' =>
      have h1 := gspStep_meta hs
      have h2 := gspLoop_meta n s'
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- `gspRun` preserves `WF`. -/
theorem gspRun_wf {s : GameState} (hwf : s.WF) : (gspRun s).WF :=
  gspLoop_wf (gspMeasure s) hwf

/-- `gspRun` preserves `OwnerOk`. -/
theorem gspRun_ownerOk {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) : (gspRun s).OwnerOk :=
  gspLoop_ownerOk (gspMeasure s) hwf hok

/-- `gspRun` preserves `physIds` (I1). -/
theorem gspRun_physIds {s : GameState} (hwf : s.WF) : (gspRun s).physIds.Perm s.physIds :=
  gspLoop_physIds (gspMeasure s) hwf

/-- `gspRun` preserves `config` and `playRollback`. -/
theorem gspRun_meta (s : GameState) :
    (gspRun s).config = s.config ∧ (gspRun s).playRollback = s.playRollback :=
  gspLoop_meta (gspMeasure s) s

/-- **I12a** (fixed point reached within `gspMeasure s` steps): once `gspLoop n s` finishes with
`gspMeasure s ≤ n`, no further `gspStep` is possible. -/
theorem gspLoop_fixed_point :
    ∀ (n : Nat) {s : GameState}, s.WF → gspMeasure s ≤ n → gspStep (gspLoop n s) = none
  | 0, s, hwf, hle => by
    unfold gspLoop
    cases hs : gspStep s with
    | none => rfl
    | some s' =>
      have hlt := gspStep_measure_lt hwf hs
      omega
  | n + 1, s, hwf, hle => by
    unfold gspLoop
    cases hs : gspStep s with
    | none => exact hs
    | some s' =>
      have hlt := gspStep_measure_lt hwf hs
      exact gspLoop_fixed_point n (gspStep_wf hwf hs) (by omega)

/-- **I12a + I17**: `gspRun s` always reaches a GSP fixed point (`gspStep (gspRun s) = none`). -/
theorem gspRun_fixed_point {s : GameState} (hwf : s.WF) : gspStep (gspRun s) = none :=
  gspLoop_fixed_point (gspMeasure s) hwf (Nat.le_refl _)

end Fab

end
