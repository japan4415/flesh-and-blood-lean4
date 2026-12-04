module

public import Fab.Rules.Actions.Destroy

/-!
# Pitch primitive

Pitching moves a pitchable card from a player's hand to their pitch zone and generates resource
points `{r}` or chi points `{c}` equal to its printed pitch value (CR 1.14.3, 2.8, 3.14).
-/

@[expose] public section

namespace Fab

/-- Look up the currently active `CardFace` of an object in `s.cards` (respecting `faceState`
for double-faced cards such as Transcend). -/
def GameState.activeFace? (s : GameState) (o : Object) : Option CardFace :=
  match o.kind.cardId? with
  | none => none
  | some cid =>
    match s.cards.find? cid with
    | none => none
    | some def_ =>
      match o.faceState with
      | .front => some def_.front
      | .back => def_.back

/-- Applicable resource replacements from the player's functional arena sources. -/
def pitchResourceBonusSources (s : GameState) (p : PlayerId) (id : ObjId) : List (ObjId × Nat) :=
  if !s.cardsEnteredSoulThisTurn.contains p then [] else
  match s.characteristics id with
  | none => []
  | some pitched =>
    ((activationArenaZones s).flatMap s.zone).flatMap fun source =>
      if (s.obj? source).any (fun obj => !obj.faceDown) &&
          (s.characteristics source).any (fun card => card.controller == p && !card.abilitiesLost) then
        ((s.objectFace? source).map (·.abilities)).getD [] |>.filterMap fun
          | .static_ (some .cardEnteredSoulThisTurn) .self_ (.replacePitchWithResources filter bonus) =>
            if (.matchingAllCards filter : EffectTarget).matches pitched id then some (source, bonus) else none
          | _ => none
      else []

/-- Resource and chi yield of one pitch, including replacements (CR 1.14.3, 2.8.2). -/
def pitchYield (s : GameState) (p : PlayerId) (id : ObjId) (asset : PitchAsset) (value : Nat) : Nat × Nat :=
  match pitchResourceBonusSources s p id with
  | [] => if asset == .chi then (0, value) else (value, 0)
  | bonuses => (value + (bonuses.map Prod.snd).sum, 0)

/-- Sources whose self-destruction replaces an exact one-resource pitch. -/
def oneResourcePitchSources (s : GameState) (p : PlayerId) : List ObjId :=
  ((activationArenaZones s).flatMap s.zone).eraseDups.filter fun source =>
    (s.obj? source).any (!·.faceDown) &&
      (s.characteristics source).any (fun card => card.controller == p && !card.abilitiesLost) &&
      (s.objectFace? source).any
        (·.abilities.contains (.static_ none .self_ .replaceOneResourcePitch))

/-- Select the source used by an exact one-resource pitch replacement. -/
def oneResourcePitchSource? (s : GameState) (p : PlayerId) (resources : Nat) : Option ObjId :=
  if resources == 1 then (oneResourcePitchSources s p).head? else none

/-- Whether a card generates exactly one resource before pitch replacements. -/
def baseOneResourcePitch (s : GameState) (id : ObjId) : Bool :=
  ((s.obj? id).bind s.activeFace?).any fun face => face.pitchAsset == .resource && face.pitch == some 1

/-- Pitching a card worth one resource can invoke competing replacements. -/
def orderedPitchResourceSources (s : GameState) (p : PlayerId) (id : ObjId) : List ObjId :=
  if !baseOneResourcePitch s id then [] else
    let talismans := oneResourcePitchSources s p
    if talismans.isEmpty then [] else
      let bonuses := (pitchResourceBonusSources s p id).filter (·.2 > 0)
      (talismans ++ bonuses.map Prod.fst).eraseDups

/-- The yield and any Talisman used by one completed pitch replacement. -/
structure PitchResourceOutcome where
  /-- Resources added to the pitching player's pool. -/
  resources : Nat
  /-- Chi added to the pitching player's pool. -/
  chi : Nat
  /-- The Talisman spent to replace this pitch, if one applied. -/
  destroyedSource : Option ObjId

/-- Resolve the replacements with the observed first choice, preserving the default for single choices. -/
def resolvePitchResources (s : GameState) (p : PlayerId) (id : ObjId)
    (asset : PitchAsset) (value : Nat) (first : Option ObjId) : PitchResourceOutcome :=
  let (resources, chi) := pitchYield s p id asset value
  let used := match first with
    | none => oneResourcePitchSource? s p resources
    | some source =>
      if asset == .resource && value == 1 && (oneResourcePitchSources s p).contains source then some source
      else none
  let bonus := if first.isSome then ((pitchResourceBonusSources s p id).map Prod.snd).sum else 0
  { resources := if used.isSome then 3 + bonus else resources, chi, destroyedSource := used }

/-- Settle the source destruction meaningfully as part of the replaced event. -/
def payPitchReplacement (s : GameState) (source : Option ObjId) : GameState × List Event :=
  match source with
  | none => (s, [])
  | some id => destroyObject s id

theorem payPitchReplacement_inv (s : GameState) (source : Option ObjId) (hwf : s.WF) (hok : s.OwnerOk) :
    let next := (payPitchReplacement s source).1
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧
      next.config = s.config ∧ next.playRollback = s.playRollback := by
  cases source with
  | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | some source => exact destroyManyObjs_inv [source] hwf hok

theorem payPitchReplacement_fields (s : GameState) (source : Option ObjId) :
    let next := (payPitchReplacement s source).1
    next.pools = s.pools ∧ next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  cases source with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some source =>
    exact ⟨destroyObject_pools s source, destroyManyObjs_ttr [source] s⟩

/-- Read the current face's normal resource and chi yields without spending a one-use permanent. -/
def pitchCardYield (s : GameState) (p : PlayerId) (id : ObjId) : Nat × Nat :=
  (do
    let object ← s.obj? id
    let face ← s.activeFace? object
    let value ← face.pitch
    pure (pitchYield s p id face.pitchAsset value)).getD (0, 0)

/-- Energy available by pitching the active face, including ordinary resource replacements. -/
def pitchEnergy (s : GameState) (p : PlayerId) (id : ObjId) : Nat :=
  let (resources, chi) := pitchCardYield s p id
  resources + chi

/-- Pitch a card from the indicated zone and credit its actual asset yield (CR 1.14.3, 8.5.44). -/
def pitchOne (s : GameState) (p : PlayerId) (id : ObjId) (origin : ZoneKind := .hand)
    (firstResourceReplacement : Option ObjId := none) : Option (GameState × ObjId × List Event) :=
  if id ∈ s.zone (.player p origin) then
    match s.obj? id with
    | none => none
    | some o =>
      match s.activeFace? o with
      | none => none
      | some face =>
        match face.pitch with
        | none => none
        | some v =>
          match moveObj s id (.player p .pitch) .top false with
          | none => none
          | some (s1, id') =>
            let assets := resolvePitchResources s p id face.pitchAsset v firstResourceReplacement
            let paid := payPitchReplacement s1 assets.destroyedSource
            let pool := ((paid.1.poolOf p).addResources assets.resources).addChi assets.chi
            let pitchedFace := (s.revealedObjectFace? id).getD face
            let next := { paid.1.setPool p pool with
              pitchedCardFacesThisTurn := (p, pitchedFace) :: paid.1.pitchedCardFacesThisTurn }
            some (next, id', [.moved id id' (.player p origin) (.player p .pitch)] ++
              paid.2 ++ [.pitched p id' assets.resources assets.chi])
  else
    none

/-- `pitchOne` preserves `WF`. -/
theorem pitchOne_wf {s s' : GameState} {p : PlayerId} {id id' : ObjId} {es : List Event}
    (hwf : s.WF) {origin : ZoneKind} {first : Option ObjId} (h : pitchOne s p id origin first = some (s', id', es)) : s'.WF := by
  unfold pitchOne at h
  split at h
  · cases ho : s.obj? id with
    | none => simp only [ho] at h; cases h
    | some o =>
      simp only [ho] at h
      cases hf : s.activeFace? o with
      | none => simp only [hf] at h; cases h
      | some face =>
        simp only [hf] at h
        cases hp : face.pitch with
        | none => simp only [hp] at h; cases h
        | some v =>
          simp only [hp] at h
          cases hm : moveObj s id (.player p .pitch) .top false with
          | none => simp only [hm] at h; cases h
          | some res =>
            obtain ⟨s1, id1⟩ := res
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            let replacement := (resolvePitchResources s p id face.pitchAsset v first).destroyedSource
            have moved := moveObj_wf hwf hm
            have paid : (payPitchReplacement s1 replacement).1.WF := by
              cases replacement with
              | none => exact moved
              | some source =>
                change (destroyObject s1 source).1.WF
                unfold destroyObject
                cases s1.locate source with
                | none => exact moved
                | some _ =>
                  cases s1.obj? source with
                  | none => exact moved
                  | some object =>
                    dsimp only
                    split
                    · exact removeNonPhysObj_wf moved source
                    · let placement := destroyedCardPlacement s1 source object.owner
                      cases movedSource : moveRuleObj s1 source placement.1 placement.2.1 placement.2.2 with
                      | none => exact moved
                      | some _ => exact moveObj_wf moved movedSource
            exact GameState.WF.congr paid rfl rfl rfl rfl
  · cases h

/-- `pitchOne` preserves the multiset of physical card identifiers (I1). -/
theorem pitchOne_physIds {s s' : GameState} {p : PlayerId} {id id' : ObjId} {es : List Event}
    (hwf : s.WF) {origin : ZoneKind} {first : Option ObjId} (h : pitchOne s p id origin first = some (s', id', es)) : s'.physIds.Perm s.physIds := by
  unfold pitchOne at h
  split at h
  · cases ho : s.obj? id with
    | none => simp only [ho] at h; cases h
    | some o =>
      simp only [ho] at h
      cases hf : s.activeFace? o with
      | none => simp only [hf] at h; cases h
      | some face =>
        simp only [hf] at h
        cases hp : face.pitch with
        | none => simp only [hp] at h; cases h
        | some v =>
          simp only [hp] at h
          cases hm : moveObj s id (.player p .pitch) .top false with
          | none => simp only [hm] at h; cases h
          | some res =>
            obtain ⟨s1, id1⟩ := res
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            let replacement := (resolvePitchResources s p id face.pitchAsset v first).destroyedSource
            have moved := moveObj_wf hwf hm
            have paid : (payPitchReplacement s1 replacement).1.physIds.Perm s1.physIds := by
              cases replacement with
              | none => exact List.Perm.refl _
              | some source =>
                change (destroyObject s1 source).1.physIds.Perm s1.physIds
                unfold destroyObject
                cases s1.locate source with
                | none => exact List.Perm.refl _
                | some _ =>
                  cases s1.obj? source with
                  | none => exact List.Perm.refl _
                  | some object =>
                    dsimp only
                    split
                    · exact removeNonPhysObj_physIds moved source
                    · let placement := destroyedCardPlacement s1 source object.owner
                      cases movedSource : moveRuleObj s1 source placement.1 placement.2.1 placement.2.2 with
                      | none => exact List.Perm.refl _
                      | some _ => exact moveObj_physIds moved movedSource
            exact paid.trans (moveObj_physIds hwf hm)
  · cases h

/-- `pitchOne` preserves `OwnerOk`. -/
theorem pitchOne_ownerOk {s s' : GameState} {p : PlayerId} {id id' : ObjId} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) {origin : ZoneKind} {first : Option ObjId} (h : pitchOne s p id origin first = some (s', id', es)) : s'.OwnerOk := by
  unfold pitchOne at h
  split at h
  · cases ho : s.obj? id with
    | none => simp only [ho] at h; cases h
    | some o =>
      simp only [ho] at h
      cases hf : s.activeFace? o with
      | none => simp only [hf] at h; cases h
      | some face =>
        simp only [hf] at h
        cases hp : face.pitch with
        | none => simp only [hp] at h; cases h
        | some v =>
          simp only [hp] at h
          cases hm : moveObj s id (.player p .pitch) .top false with
          | none => simp only [hm] at h; cases h
          | some res =>
            obtain ⟨s1, id1⟩ := res
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            let replacement := (resolvePitchResources s p id face.pitchAsset v first).destroyedSource
            have paid := payPitchReplacement_inv s1 replacement (moveObj_wf hwf hm) (moveObj_ownerOk hwf hok hm)
            exact GameState.OwnerOk.congr paid.2.1 rfl rfl
  · cases h

/-- Pitching adds the card's actual yield to player `p`'s total energy and leaves
every other player's asset pool unchanged, I8 one step (CR 1.14.3, 2.8). -/
theorem pitchOne_adds_assets {s s' : GameState} {p : PlayerId} {id id' : ObjId}
    {o : Object} {face : CardFace} {v : Nat} {es : List Event}
    (ho : s.obj? id = some o) (hf : s.activeFace? o = some face) (hp : face.pitch = some v)
    {origin : ZoneKind} {first : Option ObjId} (h : pitchOne s p id origin first = some (s', id', es)) :
    let assets := resolvePitchResources s p id face.pitchAsset v first
    (s'.poolOf p).totalEnergy = (s.poolOf p).totalEnergy + assets.resources + assets.chi ∧
    (∀ q, q ≠ p → s'.poolOf q = s.poolOf q) := by
  unfold pitchOne at h
  split at h
  · simp only [ho, hf, hp] at h
    cases hm : moveObj s id (.player p .pitch) .top false with
    | none => simp only [hm] at h; cases h
    | some res =>
      obtain ⟨s1, id1⟩ := res
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hs⟩ := moveObj_spec hm
      obtain ⟨rfl, rfl, rfl⟩ := h
      let assets := resolvePitchResources s p id face.pitchAsset v first
      let replacement := assets.destroyedSource
      let board := (payPitchReplacement s1 replacement).1
      have hpool1 : ∀ q, board.poolOf q = s.poolOf q := fun q => by
        simp only [GameState.poolOf, board, (payPitchReplacement_fields s1 replacement).1, hs.pools]
      let pool := ((board.poolOf p).addResources assets.resources).addChi assets.chi
      constructor
      · change ((board.setPool p pool).poolOf p).totalEnergy = (s.poolOf p).totalEnergy + assets.resources + assets.chi
        rw [GameState.poolOf_setPool_self]
        dsimp only [pool]
        rw [hpool1 p]
        simp only [AssetPool.totalEnergy, AssetPool.addResources, AssetPool.addChi]
        omega
      · intro q hqp
        change (board.setPool p pool).poolOf q = s.poolOf q
        rw [GameState.poolOf_setPool_ne _ hqp, hpool1 q]
  · cases h

/-- `pitchOne` preserves `config` and `playRollback`. -/
theorem pitchOne_config_rollback {s s' : GameState} {p : PlayerId} {id id' : ObjId}
    {es : List Event} {origin : ZoneKind} {first : Option ObjId} (h : pitchOne s p id origin first = some (s', id', es)) :
    s'.config = s.config ∧ s'.playRollback = s.playRollback := by
  unfold pitchOne at h
  split at h
  · cases ho : s.obj? id with
    | none => simp only [ho] at h; cases h
    | some o =>
      simp only [ho] at h
      cases hf : s.activeFace? o with
      | none => simp only [hf] at h; cases h
      | some face =>
        simp only [hf] at h
        cases hp : face.pitch with
        | none => simp only [hp] at h; cases h
        | some v =>
          simp only [hp] at h
          cases hm : moveObj s id (.player p .pitch) .top false with
          | none => simp only [hm] at h; cases h
          | some res =>
            obtain ⟨s1, id1⟩ := res
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            let replacement := (resolvePitchResources s p id face.pitchAsset v first).destroyedSource
            have moved := moveObj_config_rollback hm
            have paid : (payPitchReplacement s1 replacement).1.config = s1.config ∧
                (payPitchReplacement s1 replacement).1.playRollback = s1.playRollback := by
              cases replacement with
              | none => exact ⟨rfl, rfl⟩
              | some source =>
                change (destroyObject s1 source).1.config = s1.config ∧
                  (destroyObject s1 source).1.playRollback = s1.playRollback
                unfold destroyObject
                cases s1.locate source with
                | none => exact ⟨rfl, rfl⟩
                | some _ =>
                  cases s1.obj? source with
                  | none => exact ⟨rfl, rfl⟩
                  | some object =>
                    dsimp only
                    split
                    · exact removeNonPhysObj_meta s1 source
                    · let placement := destroyedCardPlacement s1 source object.owner
                      cases movedSource : moveRuleObj s1 source placement.1 placement.2.1 placement.2.2 with
                      | none => exact ⟨rfl, rfl⟩
                      | some _ => exact moveObj_config_rollback movedSource
            exact ⟨paid.1.trans moved.1, paid.2.trans moved.2⟩
  · cases h

/-- Whether a card in the given zone can be pitched under current restrictions (CR 1.14.3, 8.5.44). -/
def canPitchCard (s : GameState) (p : PlayerId) (id : ObjId) (origin : ZoneKind := .hand) : Bool :=
  if id ∈ s.zone (.player p origin) then
    match s.obj? id with
    | none => false
    | some o =>
      match s.activeFace? o with
      | none => false
      | some face => face.pitch.isSome && !s.isCardNameRestricted id (fromHand := origin == .hand) (forPitch := true) &&
          !(face.cost.any (s.prohibitsPitchOrPlayCost p)) &&
          !((s.characteristics id).bind (·.color)).any (fun color =>
            s.activeEffects.any (fun e => e.target == .player p && e.op == .cantPitchColor color))
  else
    false

/-- All pitchable cards currently in player `p`'s hand (CR 1.14.3). -/
def pitchableCards (s : GameState) (p : PlayerId) : List ObjId :=
  (s.zone (.player p .hand)).filter (canPitchCard s p)

/-- Resource-equivalent assets available from pitching are private to the payer (CR 1.14.3). -/
def potentialResourceEnergy (s : GameState) (p : PlayerId) (reserved : Option ObjId := none) : Nat :=
  let available := (pitchableCards s p).filter (fun id => reserved != some id)
  let yields := available.map (pitchCardYield s p)
  let raw := yields.foldl (fun total (resources, chi) => total + resources + chi) (s.poolOf p).totalEnergy
  let candidates := available.countP fun id => baseOneResourcePitch s id || (pitchCardYield s p id).1 == 1
  let replaced := min (oneResourcePitchSources s p).length candidates
  raw + 2 * replaced

/-- Under `WF` and `OwnerOk`, pitching any card satisfying `canPitchCard` succeeds. -/
theorem pitchOne_isSome {s : GameState} {p : PlayerId} {id : ObjId} {first : Option ObjId}
    (hwf : s.WF) (hok : s.OwnerOk) (hp_valid : p.n < s.playerCount)
    (hc : canPitchCard s p id = true) :
    (pitchOne s p id .hand first).isSome = true := by
  unfold canPitchCard at hc
  unfold pitchOne
  split at hc
  · rename_i hmem
    simp only [hmem, ↓reduceIte]
    cases ho : s.obj? id with
    | none => simp only [ho] at hc; cases hc
    | some o =>
      simp only [ho] at hc ⊢
      cases hf : s.activeFace? o with
      | none => simp only [hf] at hc; cases hc
      | some face =>
        simp only [hf] at hc ⊢
        cases hp : face.pitch with
        | none => simp only [hp] at hc; cases hc
        | some v =>
          have hloc : s.locate id = some (.player p .hand) :=
            GameState.locate_eq hwf (Zone.valid_player hp_valid .hand) hmem
          have hown : o.owner = p := hok.owner p .hand rfl id hmem o ho
          have hnorm : Zone.normalize o.owner (.player p .pitch) = .player p .pitch := by
            simp [Zone.normalize, ZoneKind.isArena, hown]
          have hval : (Zone.player p .pitch).Valid s.playerCount := Zone.valid_player hp_valid .pitch
          have hm : (moveObj s id (.player p .pitch) .top false).isSome = true := by
            unfold moveObj
            rw [hloc, ho]
            dsimp only
            rw [hnorm]
            have hne : Zone.player p .hand ≠ Zone.player p .pitch := by intro heq; cases heq
            simp only [hne, false_or, hval, not_true_eq_false, ↓reduceIte]
            split <;> rfl
          cases hm' : moveObj s id (.player p .pitch) .top false with
          | none => rw [hm'] at hm; simp at hm
          | some _ => rfl
  · cases hc

end Fab

end
