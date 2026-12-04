module

public import Fab.Rules.Move

/-!
# Object-table updates and hero defeat checks

Pure object-table transformations for untapping a player's permanents at End Phase (CR 4.4.3d) and
hero life defeat / simultaneous draw checks (CR 1.10.2a, 4.5).
-/

@[expose] public section

namespace Fab

/-- Capture an immutable `LkiSnapshot` of object `id` in state `s` (CR 1.2.3).
For an `attackProxy` carrying `sourceLki`, uses that snapshot directly. -/
def captureLki (s : GameState) (id : ObjId) (fallbackOwner : PlayerId) : LkiSnapshot :=
  match s.obj? id with
  | none =>
    { cardId := none, name := "", owner := fallbackOwner, controller := fallbackOwner }
  | some o =>
    match o.kind with
    | .attackProxy _ (some lki) => lki
    | _ =>
      match s.objectFace? id with
      | some face =>
        let snapshot := LkiSnapshot.ofFace o.owner o.controller o.kind.cardId? face
          o.minusDefenseCounters o.plusPowerCounters o.extraCounters
        match s.characteristics id with
        | none => snapshot
        | some chars =>
          { snapshot with
            name := chars.name
            names := chars.names
            color := chars.color
            extraColors := chars.extraColors }
      | none =>
        { cardId := o.kind.cardId?, name := "", owner := o.owner, controller := o.controller,
          minusDefenseCounters := o.minusDefenseCounters,
          plusPowerCounters := o.plusPowerCounters, extraCounters := o.extraCounters }

/-- Whether the source is an Attack Reaction card, including its last-known types if it left play. -/
def attackReactionEffectSource (s : GameState) (id : ObjId) : Bool :=
  match s.obj? id with
  | some obj => obj.kind.isCard && (s.characteristics id).any (·.types.contains .attackReaction)
  | none => (s.zone .stack).any fun layer =>
    match (s.obj? layer).map Object.kind with
    | some (ObjectKind.layer source (some lki) _ _) =>
      source == id && lki.cardId.isSome && lki.types.contains .attackReaction
    | _ => false

/-- Untap a single object if it is controlled by player `p` (CR 4.4.3d). -/
def untapIfControlled (p : PlayerId) (o : Object) : Object :=
  if o.controller == p then { o with tapped := false } else o

/-- `untapIfControlled` is idempotent. -/
theorem untapIfControlled_idem (p : PlayerId) (o : Object) :
    untapIfControlled p (untapIfControlled p o) = untapIfControlled p o := by
  unfold untapIfControlled
  by_cases h : (o.controller == p) = true
  · simp [h]
  · simp [h]

/-- `untapIfControlled` preserves `kind`. -/
theorem untapIfControlled_kind (p : PlayerId) (o : Object) :
    (untapIfControlled p o).kind = o.kind := by
  unfold untapIfControlled
  split <;> rfl

/-- `untapIfControlled` preserves `owner`. -/
theorem untapIfControlled_owner (p : PlayerId) (o : Object) :
    (untapIfControlled p o).owner = o.owner := by
  unfold untapIfControlled
  split <;> rfl

/-- Map a pure object update across entries other than those excluded by their identity. -/
def GameState.mapObjects (s : GameState) (f : Object → Object) (skip : ObjId → Bool := fun _ => false) :
    GameState :=
  { s with objects := s.objects.map fun id o => if skip ⟨id⟩ then o else f o }

/-- Check an untap restriction against the object's current supertypes. -/
def GameState.untapForbidden (s : GameState) (id : ObjId) : Bool :=
  s.activeEffects.any fun effect =>
    match effect.target, effect.op with
    | .obj target, .cantUntap =>
      target == id && effect.duration == .whileSourceInArena &&
        ((activationArenaZones s).flatMap s.zone).contains effect.source
    | .objects ids, .cantUntapUnless supertype =>
      ids.contains id && !effect.waitsForNextTurn &&
        !(s.characteristics id).any (·.supertypes.contains supertype)
    | _, _ => false

/-- Untap all permanents controlled by player `p` (CR 4.4.3d). -/
def untapPlayer (s : GameState) (p : PlayerId) (skip : ObjId → Bool := fun _ => false) : GameState :=
  s.mapObjects (untapIfControlled p) skip

/-- `mapObjects` preserves `WF`. -/
theorem GameState.mapObjects_wf {s : GameState} (hwf : s.WF) (f : Object → Object)
    (skip : ObjId → Bool := fun _ => false) : (s.mapObjects f skip).WF := by
  refine GameState.WF.congr_mem hwf rfl ?_ rfl rfl
  intro k
  simp [GameState.mapObjects]

/-- `mapObjects` preserves `OwnerOk` whenever `f` preserves `owner`. -/
theorem GameState.mapObjects_ownerOk {s : GameState} (hok : s.OwnerOk) {f : Object → Object}
    (hf : ∀ o, (f o).owner = o.owner) (skip : ObjId → Bool := fun _ => false) :
    (s.mapObjects f skip).OwnerOk := by
  refine ⟨fun p k hk id hid o hobj => ?_⟩
  have hzone : (s.mapObjects f skip).zone (.player p k) = s.zone (.player p k) := rfl
  rw [hzone] at hid
  simp only [GameState.obj?, GameState.mapObjects, Std.ExtTreeMap.getElem?_map] at hobj
  cases hg : s.objects[id.n]? with
  | none => rw [hg] at hobj; simp at hobj
  | some o0 =>
    rw [hg] at hobj
    simp only [Option.map_some, Option.some.injEq] at hobj
    subst hobj
    have original := hok.owner p k hk id hid o0 hg
    split <;> simp only [hf, original]

/-- `mapObjects` preserves `physIds` whenever `f` preserves `kind`. -/
theorem GameState.mapObjects_physIds (s : GameState) {f : Object → Object}
    (hf : ∀ o, (f o).kind = o.kind) (skip : ObjId → Bool := fun _ => false) :
    (s.mapObjects f skip).physIds = s.physIds := by
  unfold GameState.physIds
  have hids : (s.mapObjects f skip).zoneIds = s.zoneIds := rfl
  rw [hids]
  apply filterMap_congr_mem
  intro id _
  simp only [GameState.obj?, GameState.mapObjects, Std.ExtTreeMap.getElem?_map]
  cases hg : s.objects[id.n]? with
  | none => rfl
  | some o0 => by_cases h : skip id <;> simp [h, hf o0]

/-- `untapPlayer` preserves `WF`. -/
theorem untapPlayer_wf {s : GameState} (hwf : s.WF) (p : PlayerId)
    (skip : ObjId → Bool := fun _ => false) : (untapPlayer s p skip).WF :=
  GameState.mapObjects_wf hwf (untapIfControlled p) skip

/-- `untapPlayer` preserves `OwnerOk`. -/
theorem untapPlayer_ownerOk {s : GameState} (hok : s.OwnerOk) (p : PlayerId)
    (skip : ObjId → Bool := fun _ => false) : (untapPlayer s p skip).OwnerOk :=
  GameState.mapObjects_ownerOk hok (untapIfControlled_owner p) skip

/-- `untapPlayer` preserves `physIds` (I1). -/
theorem untapPlayer_physIds (s : GameState) (p : PlayerId) (skip : ObjId → Bool := fun _ => false) :
    (untapPlayer s p skip).physIds = s.physIds :=
  GameState.mapObjects_physIds s (untapIfControlled_kind p) skip

/-- `untapPlayer` is idempotent (CR 4.4.3d). -/
theorem untapPlayer_idem (s : GameState) (p : PlayerId) :
    untapPlayer (untapPlayer s p) p = untapPlayer s p := by
  unfold untapPlayer GameState.mapObjects
  congr 1
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp only [Std.ExtTreeMap.getElem?_map]
  cases s.objects[k]? with
  | none => rfl
  | some o => simp [untapIfControlled_idem]

/-- The Decay counter lowers the base life of an ally for as long as it remains on the object. -/
def decayLifeCounter : CounterKind := .named "minus-one-life"

/-- Apply one persistent life counter and the corresponding change to the current total. -/
def Object.addDecayCounter (obj : Object) (current : Int) : Object :=
  let countered := obj.addCounterVal decayLifeCounter 1
  { countered with life := some (max 0 (current - 1)) }

/-- Reset an Ally permanent's life total to its base life after counters at End Phase (CR 4.4.3a). -/
def resetAllyLife (db : CardDB) (o : Object) : Object :=
  match o.kind.cardId? with
  | some cid =>
    match db.find? cid with
    | some c =>
      let face := match o.faceState with
        | .front => c.front
        | .back => c.back.getD c.front
      if face.hasSubtype .ally then
        match face.life with
        | some baseHp => { o with life := some (max 0 (baseHp - Int.ofNat (o.counterCount decayLifeCounter))) }
        | none => o
      else o
    | none => o
  | none => o

/-- `resetAllyLife` preserves `kind`. -/
theorem resetAllyLife_kind (db : CardDB) (o : Object) :
    (resetAllyLife db o).kind = o.kind := by
  unfold resetAllyLife
  cases o.kind.cardId? with
  | none => rfl
  | some cid =>
    dsimp only
    cases db.find? cid with
    | none => rfl
    | some c =>
      dsimp only
      cases o.faceState <;> dsimp only <;> split <;> (try split) <;> rfl

/-- `resetAllyLife` preserves `owner`. -/
theorem resetAllyLife_owner (db : CardDB) (o : Object) :
    (resetAllyLife db o).owner = o.owner := by
  unfold resetAllyLife
  cases o.kind.cardId? with
  | none => rfl
  | some cid =>
    dsimp only
    cases db.find? cid with
    | none => rfl
    | some c =>
      dsimp only
      cases o.faceState <;> dsimp only <;> split <;> (try split) <;> rfl

/-- Reset every Ally permanent's life total to its printed base life at End Phase (CR 4.4.3a). -/
def resetAlliesLife (s : GameState) : GameState :=
  s.mapObjects (resetAllyLife s.cards)

/-- `resetAlliesLife` preserves `WF`. -/
theorem resetAlliesLife_wf {s : GameState} (hwf : s.WF) :
    (resetAlliesLife s).WF :=
  GameState.mapObjects_wf hwf (resetAllyLife s.cards)

/-- `resetAlliesLife` preserves `OwnerOk`. -/
theorem resetAlliesLife_ownerOk {s : GameState} (hok : s.OwnerOk) :
    (resetAlliesLife s).OwnerOk :=
  GameState.mapObjects_ownerOk hok (resetAllyLife_owner s.cards)

/-- `resetAlliesLife` preserves `physIds` (I1). -/
theorem resetAlliesLife_physIds (s : GameState) :
    (resetAlliesLife s).physIds = s.physIds :=
  GameState.mapObjects_physIds s (resetAllyLife_kind s.cards)

/-- A player with positive life whose replacement hero, if any, still exists (CR 1.10.2a, 8.1.11b). -/
def playerStillAlive (s : GameState) (p : PlayerId) : Bool :=
  decide (0 < s.lifeOf p) && (!s.replacedHeroes.contains p || (s.heroTargetObject? p).isSome)

/-- The players whose heroes have not been defeated. -/
def livingPlayers (s : GameState) : List PlayerId :=
  (allPlayers s.playerCount).filter (playerStillAlive s)

/-- Check for hero defeat (life ≤ 0): if no heroes survive, the game is a simultaneous draw; if
exactly one hero survives, that player wins (CR 1.10.2a, 4.5). -/
def checkHeroDefeat (s : GameState) : GameState :=
  if s.result.isSome then s
  else
    match livingPlayers s with
    | [] => { s with result := some (.draw .simultaneousHeroDeath), pending := [] }
    | [w] => { s with result := some (.won [w]), pending := [] }
    | _ :: _ :: _ => s

/-- `checkHeroDefeat` preserves `WF`. -/
theorem checkHeroDefeat_wf {s : GameState} (hwf : s.WF) :
    (checkHeroDefeat s).WF := by
  unfold checkHeroDefeat
  split
  · exact hwf
  · split <;> exact GameState.WF.congr hwf rfl rfl rfl rfl

/-- `checkHeroDefeat` preserves `OwnerOk`. -/
theorem checkHeroDefeat_ownerOk {s : GameState} (hok : s.OwnerOk) :
    (checkHeroDefeat s).OwnerOk := by
  unfold checkHeroDefeat
  split
  · exact hok
  · split <;> exact GameState.OwnerOk.congr hok rfl rfl

/-- `checkHeroDefeat` preserves `physIds` (I1). -/
theorem checkHeroDefeat_physIds (s : GameState) :
    (checkHeroDefeat s).physIds = s.physIds := by
  unfold checkHeroDefeat
  split
  · rfl
  · split <;> rfl

/-- **I7** (1v1 win/draw uniqueness): in an ongoing 2-player game, `checkHeroDefeat` yields:
- `none` when both players survive
- `some (.won [⟨0⟩])` when only player 0 survives
- `some (.won [⟨1⟩])` when only player 1 survives
- `some (.draw .simultaneousHeroDeath)` when neither player survives (CR 1.10.2a, 4.5). -/
theorem checkHeroDefeat_1v1 {s : GameState} (hp : s.playerCount = 2) (hr : s.result = none) :
    (playerStillAlive s ⟨0⟩ = true ∧ playerStillAlive s ⟨1⟩ = true → (checkHeroDefeat s).result = none) ∧
    (playerStillAlive s ⟨0⟩ = true ∧ playerStillAlive s ⟨1⟩ = false →
      (checkHeroDefeat s).result = some (.won [⟨0⟩])) ∧
    (playerStillAlive s ⟨0⟩ = false ∧ playerStillAlive s ⟨1⟩ = true →
      (checkHeroDefeat s).result = some (.won [⟨1⟩])) ∧
    (playerStillAlive s ⟨0⟩ = false ∧ playerStillAlive s ⟨1⟩ = false →
      (checkHeroDefeat s).result = some (.draw .simultaneousHeroDeath)) := by
  have hlp : livingPlayers s =
      ([⟨0⟩, ⟨1⟩] : List PlayerId).filter (playerStillAlive s) := by
    unfold livingPlayers allPlayers
    rw [hp]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h0, h1⟩
    unfold checkHeroDefeat
    rw [hr, hlp]
    simp [h0, h1, hr]
  · rintro ⟨h0, h1⟩
    unfold checkHeroDefeat
    rw [hr, hlp]
    simp [h0, h1]
  · rintro ⟨h0, h1⟩
    unfold checkHeroDefeat
    rw [hr, hlp]
    simp [h0, h1]
  · rintro ⟨h0, h1⟩
    unfold checkHeroDefeat
    rw [hr, hlp]
    simp [h0, h1]

end Fab

end
