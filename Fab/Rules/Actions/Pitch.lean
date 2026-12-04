module

public import Fab.Rules.Move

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
def pitchResourceReplacements (s : GameState) (p : PlayerId) (id : ObjId) : List Nat :=
  if !s.cardsEnteredSoulThisTurn.contains p then [] else
  match s.characteristics id with
  | none => []
  | some pitched =>
    ((activationArenaZones s).flatMap s.zone).flatMap fun source =>
      if (s.obj? source).any (fun obj => !obj.faceDown) &&
          (s.characteristics source).any (fun card => card.controller == p && !card.abilitiesLost) then
        ((s.objectFace? source).map (·.abilities)).getD [] |>.filterMap fun
          | .static_ (some .cardEnteredSoulThisTurn) .self_ (.replacePitchWithResources filter bonus) =>
            if (.matchingAllCards filter : EffectTarget).matches pitched id then some bonus else none
          | _ => none
      else []

/-- Resource and chi yield of one pitch, including replacements (CR 1.14.3, 2.8.2). -/
def pitchYield (s : GameState) (p : PlayerId) (id : ObjId) (asset : PitchAsset) (value : Nat) : Nat × Nat :=
  match pitchResourceReplacements s p id with
  | [] => if asset == .chi then (0, value) else (value, 0)
  | bonuses => (value + bonuses.sum, 0)

/-- Energy available by pitching the active face, including resource replacements. -/
def pitchEnergy (s : GameState) (p : PlayerId) (id : ObjId) : Nat :=
  (do
    let object ← s.obj? id
    let face ← s.activeFace? object
    let value ← face.pitch
    let (resources, chi) := pitchYield s p id face.pitchAsset value
    pure (resources + chi)).getD 0

/-- Pitch a card from the indicated zone and credit its actual asset yield (CR 1.14.3, 8.5.44). -/
def pitchOne (s : GameState) (p : PlayerId) (id : ObjId) (origin : ZoneKind := .hand) :
    Option (GameState × ObjId × List Event) :=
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
            let (r, c) := pitchYield s p id face.pitchAsset v
            let pool' := ((s1.poolOf p).addResources r).addChi c
            let pitchedFace := (s.revealedObjectFace? id).getD face
            let s2 := { s1.setPool p pool' with
              pitchedCardFacesThisTurn := (p, pitchedFace) :: s1.pitchedCardFacesThisTurn }
            some (s2, id', [.moved id id' (.player p origin) (.player p .pitch),
                            .pitched p id' r c])
  else
    none

/-- `pitchOne` preserves `WF`. -/
theorem pitchOne_wf {s s' : GameState} {p : PlayerId} {id id' : ObjId} {es : List Event}
    (hwf : s.WF) {origin : ZoneKind} (h : pitchOne s p id origin = some (s', id', es)) : s'.WF := by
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
            exact GameState.WF.congr (moveObj_wf hwf hm) rfl rfl rfl rfl
  · cases h

/-- `pitchOne` preserves the multiset of physical card identifiers (I1). -/
theorem pitchOne_physIds {s s' : GameState} {p : PlayerId} {id id' : ObjId} {es : List Event}
    (hwf : s.WF) {origin : ZoneKind} (h : pitchOne s p id origin = some (s', id', es)) : s'.physIds.Perm s.physIds := by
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
            change s1.physIds.Perm s.physIds
            exact moveObj_physIds hwf hm
  · cases h

/-- `pitchOne` preserves `OwnerOk`. -/
theorem pitchOne_ownerOk {s s' : GameState} {p : PlayerId} {id id' : ObjId} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) {origin : ZoneKind} (h : pitchOne s p id origin = some (s', id', es)) : s'.OwnerOk := by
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
            exact GameState.OwnerOk.congr (moveObj_ownerOk hwf hok hm) rfl rfl
  · cases h

/-- Pitching adds the card's actual yield to player `p`'s total energy and leaves
every other player's asset pool unchanged, I8 one step (CR 1.14.3, 2.8). -/
theorem pitchOne_adds_assets {s s' : GameState} {p : PlayerId} {id id' : ObjId}
    {o : Object} {face : CardFace} {v : Nat} {es : List Event}
    (ho : s.obj? id = some o) (hf : s.activeFace? o = some face) (hp : face.pitch = some v)
    {origin : ZoneKind} (h : pitchOne s p id origin = some (s', id', es)) :
    (s'.poolOf p).totalEnergy =
      (s.poolOf p).totalEnergy + (pitchYield s p id face.pitchAsset v).1 + (pitchYield s p id face.pitchAsset v).2 ∧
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
      have hpool1 : ∀ q, s1.poolOf q = s.poolOf q := fun q => by
        simp [GameState.poolOf, hs.pools]
      let assets := pitchYield s p id face.pitchAsset v
      let pool := ((s1.poolOf p).addResources assets.1).addChi assets.2
      constructor
      · change ((s1.setPool p pool).poolOf p).totalEnergy = (s.poolOf p).totalEnergy + assets.1 + assets.2
        rw [GameState.poolOf_setPool_self]
        dsimp only [pool]
        rw [hpool1 p]
        simp only [AssetPool.totalEnergy, AssetPool.addResources, AssetPool.addChi]
        omega
      · intro q hqp
        change (s1.setPool p pool).poolOf q = s.poolOf q
        rw [GameState.poolOf_setPool_ne _ hqp, hpool1 q]
  · cases h

/-- `pitchOne` preserves `config` and `playRollback`. -/
theorem pitchOne_config_rollback {s s' : GameState} {p : PlayerId} {id id' : ObjId}
    {es : List Event} {origin : ZoneKind} (h : pitchOne s p id origin = some (s', id', es)) :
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
            unfold moveObj at hm
            split at hm
            · dsimp only at hm
              split at hm
              · cases hm
              · split at hm <;>
                · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                  obtain ⟨rfl, rfl⟩ := hm
                  exact ⟨rfl, rfl⟩
            · cases hm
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
  ((pitchableCards s p).filter (fun id => reserved != some id)).foldl
    (fun amount id => amount + pitchEnergy s p id)
    (s.poolOf p).totalEnergy

/-- Under `WF` and `OwnerOk`, pitching any card satisfying `canPitchCard` succeeds. -/
theorem pitchOne_isSome {s : GameState} {p : PlayerId} {id : ObjId}
    (hwf : s.WF) (hok : s.OwnerOk) (hp_valid : p.n < s.playerCount)
    (hc : canPitchCard s p id = true) :
    (pitchOne s p id).isSome = true := by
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
