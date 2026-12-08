module

public import Fab.Invariant.Step
public import Fab.Tournament.Match

/-!
# Tournament Rules and Policy invariants (M5b)

Proves M5b theorems from `docs/roadmap.md` and `docs/tournament-model.md`:
- **I14** (End-of-Round time limit termination bound): once `Actor.clock` signals `timeExpired`
  at turn `T`, every subsequent ongoing state across any trace of `step`s satisfies
  `s'.turn ≤ T + 1` (current turn finishes + at most 1 additional turn), and reaching `beginTurn`
  after the additional turn (`timeLimitTurnsLeft = some 0`) immediately ends the game in
  `GameResult.draw .timeLimit` (TRP 4):
  `timeExpired_sets_bound`, `microStep_preserves_timeLimit`, `advance_preserves_timeLimit`,
  `step_preserves_timeLimit`, `timeLimit_at_most_two_turns`, `beginTurn_zero_ends_timeLimit`
- **Top Cut Intentional Draw Prohibition**: under `RuleSet.tournament .topCut`, none of
  `offerDraw`, `acceptDraw`, `declineDraw` is `Legal` or present in `legalActions` (TRP 4):
  `topCut_forbids_intentional_draw`, `topCut_legalActions_no_draw`
- **Swiss Bo1 Intentional Draw & Clock/Judge Ruleset Guards**:
  `swiss_offer_accept_draws`, `swiss_self_accept_forbidden`, `topCut_forbids_timeExpired`,
  `coreOnly_forbids_timeExpired`, `clock_second_timeExpired_forbidden`,
  `judgeLoopDraw_legal_iff`, `judgeLoopDraw_ends_in_loop_draw`, `coreOnly_forbids_judgeLoopDraw`
-/

@[expose] public section

namespace Fab

/-- Invariant asserting that whenever `s` is still ongoing (`s.result = none`), a tournament
time-limit countdown `k` is active and `s.turn + k ≤ deadline` (**I14**) (TRP 4). -/
def TimeLimitBounded (deadline : Nat) (s : GameState) : Prop :=
  s.result = none → ∃ k, s.tournament.timeLimitTurnsLeft = some k ∧ s.turn + k ≤ deadline

/-- Helper: `removeNonPhysObj` preserves `turn`, `tournament`, and `result`. -/
theorem removeNonPhysObj_turn_tournament_result (s : GameState) (id : ObjId) :
    (removeNonPhysObj s id).turn = s.turn ∧ (removeNonPhysObj s id).tournament = s.tournament ∧
    (removeNonPhysObj s id).result = s.result := by
  unfold removeNonPhysObj
  cases s.locate id with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some _ =>
    cases s.obj? id with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some _ => dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

/-- Helper: `moveObj` preserves `turn`, `tournament`, and `result`. -/
theorem moveObj_turn_tournament_result {s s' : GameState} {id id' : ObjId} {dst : Zone}
    {pos : Pos} {fd : Bool} (h : moveObj s id dst pos fd = some (s', id')) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold moveObj at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- Helper: `gspStep` preserves `turn` and `tournament`. -/
theorem gspStep_turn_tournament {s s' : GameState} (h : gspStep s = some s') :
    s'.turn = s.turn ∧ s'.tournament = s.tournament := by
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
      have hr := removeNonPhysObj_turn_tournament_result s id
      exact ⟨hr.1, hr.2.1⟩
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
          · simp only [Option.some.injEq] at h; subst h
            have hr := removeNonPhysObj_turn_tournament_result s id
            exact ⟨hr.1, hr.2.1⟩
          · cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => rw [hm] at h; cases h
            | some _ =>
              rw [hm] at h; simp only [Option.some.injEq] at h; subst h
              have hm' := moveObj_turn_tournament_result hm
              exact ⟨hm'.1, hm'.2.1⟩

/-- Helper: `gspLoop` preserves `turn` and `tournament`. -/
theorem gspLoop_turn_tournament :
    ∀ (n : Nat) (s : GameState),
      (gspLoop n s).turn = s.turn ∧ (gspLoop n s).tournament = s.tournament
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, s => by
    unfold gspLoop
    cases hs : gspStep s with
    | none => exact ⟨rfl, rfl⟩
    | some s' =>
      have h1 := gspStep_turn_tournament hs
      have h2 := gspLoop_turn_tournament n s'
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Helper: `gspRun` preserves `turn` and `tournament`. -/
theorem gspRun_turn_tournament (s : GameState) :
    (gspRun s).turn = s.turn ∧ (gspRun s).tournament = s.tournament :=
  gspLoop_turn_tournament (gspMeasure s) s

/-- Helper: `addObject` preserves `turn`, `tournament`, and `result`. -/
theorem addObject_turn_tournament_result {s s' : GameState} {z : Zone} {o : Object} {pos : Pos}
    {id' : ObjId} (h : addObject s z o pos = some (s', id')) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold addObject at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- Helper: `updateSingleObject` preserves `turn`, `tournament`, and `result`. -/
theorem updateSingleObject_turn_tournament_result (s : GameState) (id : ObjId)
    (f : Object → Object) :
    (updateSingleObject s id f).turn = s.turn ∧ (updateSingleObject s id f).tournament = s.tournament ∧
    (updateSingleObject s id f).result = s.result := by
  unfold updateSingleObject
  cases s.objects[id.n]? <;> exact ⟨rfl, rfl, rfl⟩

/-- Helper: `applyEquipmentWear` preserves `turn`, `tournament`, and `result`. -/
theorem applyEquipmentWear_turn_tournament_result (s : GameState) (id : ObjId) :
    (applyEquipmentWear s id).1.turn = s.turn ∧ (applyEquipmentWear s id).1.tournament = s.tournament ∧
    (applyEquipmentWear s id).1.result = s.result := by
  unfold applyEquipmentWear
  cases s.obj? id with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some object =>
    cases s.cardDefOf? id with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some _ =>
      dsimp only
      let placement := destroyedCardPlacement s id object.owner
      split
      · cases hm : moveRuleObj s id placement.1 placement.2.1 placement.2.2 with
        | none => exact ⟨rfl, rfl, rfl⟩
        | some _ => exact moveObj_turn_tournament_result hm
      · split
        · have hu := updateSingleObject_turn_tournament_result s id
            (fun obj => obj.addCounterVal .minusOneDefense 1)
          split
          · cases hm : moveRuleObj _ id placement.1 placement.2.1 placement.2.2 with
            | none => exact hu
            | some _ =>
              have hm' := moveObj_turn_tournament_result hm
              exact ⟨hm'.1.trans hu.1, hm'.2.1.trans hu.2.1, hm'.2.2.trans hu.2.2⟩
          · cases hm : moveRuleObj _ id _ .top false with
            | none => exact hu
            | some _ =>
              have hm' := moveObj_turn_tournament_result hm
              exact ⟨hm'.1.trans hu.1, hm'.2.1.trans hu.2.1, hm'.2.2.trans hu.2.2⟩
        · split
          · have hu := updateSingleObject_turn_tournament_result s id
              (fun obj => obj.addCounterVal .minusOneDefense 1)
            cases hm : moveRuleObj _ id _ .top false with
            | none => exact hu
            | some _ =>
              have hm' := moveObj_turn_tournament_result hm
              exact ⟨hm'.1.trans hu.1, hm'.2.1.trans hu.2.1, hm'.2.2.trans hu.2.2⟩
          · split
            · have hu := updateSingleObject_turn_tournament_result s id
                (fun obj => obj.addCounterVal .minusOneDefense (clampNonNeg ((objEffectiveDefense s id).getD 0)))
              cases hm : moveRuleObj _ id _ .top false with
              | none => exact hu
              | some _ =>
                have hm' := moveObj_turn_tournament_result hm
                exact ⟨hm'.1.trans hu.1, hm'.2.1.trans hu.2.1, hm'.2.2.trans hu.2.2⟩
            · cases hm : moveRuleObj s id _ .top false with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some _ => exact moveObj_turn_tournament_result hm

/-- Helper: `closeChainObj` preserves `turn`, `tournament`, and `result`. -/
theorem closeChainObj_turn_tournament_result (s : GameState) (id : ObjId) :
    (closeChainObj s id).1.turn = s.turn ∧ (closeChainObj s id).1.tournament = s.tournament ∧
    (closeChainObj s id).1.result = s.result := by
  unfold closeChainObj
  split
  · cases hm : moveObj s id .eventDeck .bottom true with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some _ => exact moveObj_turn_tournament_result hm
  · cases returningAttackPermanent s id with
    | some origin =>
      dsimp only
      cases hm : moveObj s id origin .top false with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some _ => exact moveObj_turn_tournament_result hm
    | none =>
      cases s.obj? id with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some o =>
        dsimp only
        cases o.kind with
        | attackProxy _ _ | token _ | layer _ _ _ _ =>
          exact removeNonPhysObj_turn_tournament_result s id
        | card _ _ | createdCard _ =>
          dsimp only
          cases s.cardDefOf? id with
          | none =>
            dsimp only
            cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => exact ⟨rfl, rfl, rfl⟩
            | some _ => exact moveObj_turn_tournament_result hm
          | some _ =>
            dsimp only
            split
            · cases hm : moveRuleObj s id _ .top false with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some _ => exact moveObj_turn_tournament_result hm
            · split
              · exact applyEquipmentWear_turn_tournament_result s id
              · cases hm : moveRuleObj s id _ .top false with
                | none => exact ⟨rfl, rfl, rfl⟩
                | some _ => exact moveObj_turn_tournament_result hm

/-- Helper: `closeChainList` preserves `turn`, `tournament`, and `result`. -/
theorem closeChainList_turn_tournament_result (s : GameState) :
    ∀ ids, (closeChainList s ids).1.turn = s.turn ∧
      (closeChainList s ids).1.tournament = s.tournament ∧
      (closeChainList s ids).1.result = s.result
  | [] => ⟨rfl, rfl, rfl⟩
  | id :: rest => by
    unfold closeChainList
    have h1 := closeChainObj_turn_tournament_result s id
    have h2 := closeChainList_turn_tournament_result (closeChainObj s id).1 rest
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Helper: `removeStaleProxies` preserves `turn`, `tournament`, and `result`. -/
theorem removeStaleProxies_turn_tournament_result (wid : ObjId) :
    ∀ ids (s : GameState),
      (removeStaleProxies s wid ids).turn = s.turn ∧
      (removeStaleProxies s wid ids).tournament = s.tournament ∧
      (removeStaleProxies s wid ids).result = s.result
  | [], _ => ⟨rfl, rfl, rfl⟩
  | id :: rest, s => by
    unfold removeStaleProxies
    let s1 :=
      match s.obj? id with
      | some o =>
        match o.kind with
        | .attackProxy src _ => if src == wid then removeNonPhysObj s id else s
        | _ => s
      | none => s
    have h1 : s1.turn = s.turn ∧ s1.tournament = s.tournament ∧ s1.result = s.result := by
      dsimp only [s1]
      cases s.obj? id with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some o =>
        dsimp only
        cases o.kind with
        | attackProxy src _ =>
          dsimp only
          by_cases he : (src == wid) = true
          · simp only [he, ↓reduceIte]
            exact removeNonPhysObj_turn_tournament_result s id
          · simp only [he]
            exact ⟨rfl, rfl, rfl⟩
        | _ => exact ⟨rfl, rfl, rfl⟩
    have h2 := removeStaleProxies_turn_tournament_result wid rest s1
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

private theorem enterAttackSource_ttr (s : GameState) (p : PlayerId) (source : Option ObjId) :
    let entered := (enterAttackSource s p source).1
    entered.turn = s.turn ∧ entered.tournament = s.tournament ∧ entered.result = s.result := by
  cases source with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some id =>
    unfold enterAttackSource
    dsimp only
    cases attackSourceEntryZone s p id with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some origin =>
      cases hm : moveObj s id .combatChain .top false with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some _ => exact moveObj_turn_tournament_result hm

/-- Helper: `enterAttackStep` preserves `turn`, `tournament`, and `result`. -/
theorem enterAttackStep_turn_tournament_result (s : GameState) (layerId : ObjId) (atk : PlayerId) :
    (enterAttackStep s layerId atk).1.turn = s.turn ∧
    (enterAttackStep s layerId atk).1.tournament = s.tournament ∧
    (enterAttackStep s layerId atk).1.result = s.result := by
  unfold enterAttackStep
  dsimp only
  let srcW : Option ObjId :=
    match s.obj? layerId with
    | some o => match o.kind with | .attackProxy wid _ => some wid | _ => none
    | none => none
  let s0 := match srcW with | some wid => removeStaleProxies s wid (s.zone .combatChain) | none => s
  have h0 : s0.turn = s.turn ∧ s0.tournament = s.tournament ∧ s0.result = s.result := by
    dsimp only [s0]
    cases srcW with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some wid => exact removeStaleProxies_turn_tournament_result wid (s.zone .combatChain) s
  let p1 := enterAttackSource s0 atk srcW
  have h1 := enterAttackSource_ttr s0 atk srcW
  let p2 :=
    match moveObj p1.1 layerId .combatChain .top false with
    | some (sa, aid) => (sa, aid, [Event.moved layerId aid .stack .combatChain])
    | none => (p1.1, layerId, [])
  have h2 : p2.1.turn = p1.1.turn ∧ p2.1.tournament = p1.1.tournament ∧ p2.1.result = p1.1.result := by
    dsimp only [p2]
    cases hm : moveObj p1.1 layerId .combatChain .top false with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some _ => exact moveObj_turn_tournament_result hm
  exact ⟨(h2.1.trans h1.1).trans h0.1,
         (h2.2.1.trans h1.2.1).trans h0.2.1,
         (h2.2.2.trans h1.2.2).trans h0.2.2⟩

/-- Helper: `checkHeroDefeat` preserves `turn` and `tournament`, and never clears a set `result`. -/
theorem checkHeroDefeat_ttr (s : GameState) :
    (checkHeroDefeat s).turn = s.turn ∧ (checkHeroDefeat s).tournament = s.tournament ∧
    ((checkHeroDefeat s).result = none → s.result = none) := by
  unfold checkHeroDefeat
  split
  · exact ⟨rfl, rfl, id⟩
  · cases livingPlayers s with
    | nil => exact ⟨rfl, rfl, fun h => by cases h⟩
    | cons _ ws =>
      cases ws with
      | nil => exact ⟨rfl, rfl, fun h => by cases h⟩
      | cons _ _ => exact ⟨rfl, rfl, id⟩

/-- Helper: `execPrim` preserves `turn` and `tournament`, and never clears a set `result`. -/
theorem execPrim_ttr (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (p : Prim) :
    (execPrim s ctrl src env p).1.turn = s.turn ∧
    (execPrim s ctrl src env p).1.tournament = s.tournament ∧
    ((execPrim s ctrl src env p).1.result = none → s.result = none) :=
  execPrim_ttr_core s ctrl src env p

/-- Helper: `interpRunStep` preserves `turn` and `tournament`, and never clears a set `result`. -/
theorem interpRunStep_ttr (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (fa : Bool) (env : List (VarId × Int)) (todo : List Effect) (rest : List Frame) :
    (interpRunStep s ctrl src fa env todo rest).1.turn = s.turn ∧
    (interpRunStep s ctrl src fa env todo rest).1.tournament = s.tournament ∧
    ((interpRunStep s ctrl src fa env todo rest).1.result = none → s.result = none) := by
  cases todo with
  | nil => exact ⟨rfl, rfl, id⟩
  | cons eff more =>
    cases eff with
    | nop | seq _ | randomOne _ | ifThen _ _ _ | may _ _ | rollDie6 _ _ _ | bindRevealTopCount _ _ _ _ _
    | bindRevealTopPitch _ _ _ _ | bindNumber _ _ _
    | onBoostThisTurn _ | installNextBoostBanishThisTurn _ | onAttackHitThisTurn _ _ | onNextActionCardThisTurn _ _ | onNextInstantCardThisLink _ _ | onNextBanishedCardThisTurn _ _ | discardChosen _ _ _ _ _ _
    | banishChosen _ _ _ _ _ _ _ _ | decompose _ | destroyPermanentChoice _ _ _ _ _ _ | opponentsDestroyPermanent _ | damageOpposingHeroes _ _ | chooseGraveyardSplit _ _ | mayDestroyPermanentsToPay _ _ _ _ | mayTapPermanent _ _ | custom _ _
    | onContractCompletedThisTurn _ _ | unlessPayResources _ _ _ | mayPayResources _ _ _ | onCombatClose _ | destroyAttackSourceOnCombatClose _ | onGoAgainThisTurn _ _ | chooseArenaOpponent _ _ _
    | onAttackActionHitsThisChain _ | onHeroDamageThisTurn _ _ | onWeaponAttackThisTurn _ _ _ | onAttackMarkedHeroThisTurn _ _
    | onPlayCardThisTurn _ _ | mayForPlayer _ _ _ | opponentsChoosePermanentToSteal _ | onPlayerEndPhase _ _
    | onNextTalentFusionThisTurn _ _ | onNextHeroArcaneDamageCreate _ | onNextArcaneDamageCreate _ | ampOnAuraDepartureThisTurn _ _ | heave _ _ | defendWithSourceEquipment _ | banishSubcardForAttack _ _ =>
      exact ⟨rfl, rfl, id⟩
    | banishChosenHandUntilEndPhase _ =>
      unfold interpRunStep
      try dsimp only
      split <;> exact ⟨rfl, rfl, id⟩
    | pitchGraveyardCard filter selected =>
      unfold interpRunStep
      dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · obtain ⟨turn, tournament, result⟩ := pitchGraveyardEffectStep_ttr s ctrl src filter selected
        exact ⟨turn, tournament, fun ongoing => result.symm.trans ongoing⟩
    | bindBanishTopCount pref n _ _ _ _ =>
      let target := evalPlayerRef s ctrl pref
      have h := banishManyObjs_ttr ctrl false ((s.zone (.player target .deck)).take n) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
    | payDestroyedPermanents player filter count selected _ =>
      simp only [interpRunStep]
      cases paid : destroySelectedCostPermanents s player filter count selected with
      | none => exact ⟨rfl, rfl, id⟩
      | some _ =>
        have h := destroySelectedCostPermanents_turn_result paid
        exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
    | finishDestroyPermanentChoice player filter selected _ _ _ =>
      obtain ⟨ht, hm, hr⟩ := destroyManyObjsByEffect_ttr ctrl (chosenDestruction s player filter selected) s
      exact ⟨ht, hm, fun h => hr.symm.trans h⟩
    | destroyThen object _ =>
      obtain ⟨ht, hm, hr⟩ := destroyManyObjsByEffect_ttr ctrl (evalObjRef src object).toList s
      exact ⟨ht, hm, fun h => hr.symm.trans h⟩
    | destroyDeckTop player filter _ onlyIfMatching =>
      let top := destructionDeckTop s (evalPlayerRef s ctrl player) filter onlyIfMatching
      obtain ⟨ht, hm, hr⟩ := destroyManyObjsByEffect_ttr ctrl top s
      exact ⟨ht, hm, fun h => hr.symm.trans h⟩
    | pitchTopOfHand pref _ _ =>
      unfold interpRunStep
      dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · have h := pitchSampledHandCard_ttr s (evalPlayerRef s ctrl pref)
        exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
    | discardTopOfHand pref _ _ _ =>
      have h := discardManyObjs_ttr (evalPlayerRef s ctrl pref) ((s.zone (.player (evalPlayerRef s ctrl pref) .hand)).take 1) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
    | grant _ mod dur =>
      unfold interpRunStep
      dsimp only
      unfold grantEffectBoard
      split
      · exact ⟨rfl, rfl, id⟩
      · unfold applyChainLinkMod
        split
        · exact ⟨rfl, rfl, id⟩
        · split
          · exact ⟨rfl, rfl, id⟩
          · split
            · exact ⟨rfl, rfl, id⟩
            · cases dur <;> cases s.combat <;>
              first
              | exact ⟨rfl, rfl, id⟩
              | (dsimp only; split <;> first
                | exact ⟨rfl, rfl, id⟩
                | split <;> exact ⟨rfl, rfl, id⟩)
    | chooseOne _ _ =>
      unfold interpRunStep; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
    | prim p =>
      cases planned : primitivePitchReplacement s ctrl src fa env p with
      | none =>
        simp only [interpRunStep, planned]
        exact execPrim_ttr s ctrl src env p
      | some value =>
        obtain ⟨choice, events⟩ := value
        rw [interpRunStep, planned]
        exact ⟨rfl, rfl, id⟩

/-- Helper: `TimeLimitBounded` is preserved whenever `turn` and `tournament` are unchanged and
`s'.result = none → s.result = none`. -/
theorem timeLimitBounded_of_eq {deadline : Nat} {s s' : GameState}
    (hb : TimeLimitBounded deadline s)
    (ht : s'.turn = s.turn) (htourn : s'.tournament = s.tournament)
    (hres : s'.result = none → s.result = none) :
    TimeLimitBounded deadline s' := by
  intro hr'
  obtain ⟨k, hk, hle⟩ := hb (hres hr')
  exact ⟨k, by rw [htourn]; exact hk, by rw [ht]; exact hle⟩

private theorem updateSingleObject_ttr (s : GameState) (id : ObjId) (f : Object → Object) :
    let next := updateSingleObject s id f
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold updateSingleObject
  cases s.objects[id.n]? <;> exact ⟨rfl, rfl, rfl⟩

private theorem afterPermanentEntry_turn_tournament_result (s : GameState)
    (triggers : List PendingTrigger) (rest : List Frame) :
    (afterPermanentEntry s triggers rest).turn = s.turn ∧
    (afterPermanentEntry s triggers rest).tournament = s.tournament ∧
    (afterPermanentEntry s triggers rest).result = s.result :=
  ⟨rfl, rfl, rfl⟩

private theorem beginEndPhase_turn_tournament_result (s : GameState)
    (player : PlayerId) (rest : List Frame) (lifeLossEvents : List Event) :
    (beginEndPhase s player rest lifeLossEvents).turn = s.turn ∧
    (beginEndPhase s player rest lifeLossEvents).tournament = s.tournament ∧
    (beginEndPhase s player rest lifeLossEvents).result = s.result := by
  simp [beginEndPhase, GameState.expireEffects, GameState.startEndPhaseEffects]

/-- Helper: `gspRun` only ever sets `result` from `none` to `some`, never back to `none`. -/
theorem gspStep_result_none {s s' : GameState} (h : gspStep s = some s') (hr : s'.result = none) :
    s.result = none := by
  unfold gspStep at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    rename_i hdef
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at hdef
    exact hdef.1
  · cases h1 : nonArenaNonPhys s with
    | cons id _ =>
      rw [h1] at h; simp only [Option.some.injEq] at h; subst h
      rw [← (removeNonPhysObj_turn_tournament_result s id).2.2]; exact hr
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
          · simp only [Option.some.injEq] at h; subst h
            rw [← (removeNonPhysObj_turn_tournament_result s id).2.2]; exact hr
          · cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => rw [hm] at h; cases h
            | some _ =>
              rw [hm] at h; simp only [Option.some.injEq] at h; subst h
              rw [← (moveObj_turn_tournament_result hm).2.2]; exact hr

/-- Helper: `gspLoop` never clears a set `result`. -/
theorem gspLoop_result_none :
    ∀ (n : Nat) {s : GameState}, (gspLoop n s).result = none → s.result = none
  | 0, _, hr => hr
  | n + 1, s, hr => by
    unfold gspLoop at hr
    cases hs : gspStep s with
    | none => rw [hs] at hr; exact hr
    | some s' =>
      rw [hs] at hr
      exact gspStep_result_none hs (gspLoop_result_none n hr)

/-- Helper: `gspRun` never clears a set `result`. -/
theorem gspRun_result_none {s : GameState} (hr : (gspRun s).result = none) : s.result = none :=
  gspLoop_result_none (gspMeasure s) hr

/-- Helper: `closeCombatChainStep` preserves `turn`, `tournament`, and `result`. -/
theorem closeCombatChainStep_ttr (s : GameState) :
    (closeCombatChainStep s).1.turn = s.turn ∧
    (closeCombatChainStep s).1.tournament = s.tournament ∧
    (closeCombatChainStep s).1.result = s.result := by
  unfold closeCombatChainStep
  exact closeChainList_turn_tournament_result (snapshotClosingAttackPower s) (combatCloseOrder s)

/-- Helper: `applyPhantasmClose` preserves `turn`, `tournament`, and `result`. -/
theorem applyPhantasmClose_ttr (s : GameState) :
    (applyPhantasmClose s).1.turn = s.turn ∧
    (applyPhantasmClose s).1.tournament = s.tournament ∧
    (applyPhantasmClose s).1.result = s.result := by
  unfold applyPhantasmClose
  cases s.combat.bind CombatChain.activeLink? with
  | none =>
    dsimp only
    exact closeCombatChainStep_ttr s
  | some link =>
    dsimp only
    cases link.attack with
    | none =>
      dsimp only
      exact closeCombatChainStep_ttr s
    | some atkId =>
      dsimp only
      have hd := destroyObjToGraveyard_ttr s atkId
      have hcl := closeCombatChainStep_ttr (destroyObjToGraveyard s atkId).1
      exact ⟨hcl.1.trans hd.1, hcl.2.1.trans hd.2.1, hcl.2.2.trans hd.2.2⟩

/-- Helper: `spendAssetCost` preserves `turn`, `tournament`, and `result`. -/
theorem spendAssetCost_ttr {s s1 : GameState} {p : PlayerId} {cost : AssetCost}
    (h : spendAssetCost s p cost = some s1) :
    s1.turn = s.turn ∧ s1.tournament = s.tournament ∧ s1.result = s.result := by
  unfold spendAssetCost at h
  dsimp only at h
  cases hp : (s.poolOf p).spend cost (cost.resources - (s.poolOf p).resources) with
  | none => rw [hp] at h; cases h
  | some _ => rw [hp] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩

/-- Helper: `rollbackPlay` preserves `turn`, `tournament`, and `result`. -/
theorem rollbackPlay_ttr (s : GameState) (fallback : List Frame) :
    (rollbackPlay s fallback).turn = s.turn ∧
    (rollbackPlay s fallback).tournament = s.tournament ∧
    (rollbackPlay s fallback).result = s.result := by
  unfold rollbackPlay
  cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩

/-- Helper: `gspRun` followed by updating `pending` preserves `TimeLimitBounded`. -/
theorem timeLimitBounded_gspRun_pending {deadline : Nat} {s s1 : GameState}
    (hb : TimeLimitBounded deadline s)
    (ht : s1.turn = s.turn) (htourn : s1.tournament = s.tournament)
    (hres : s1.result = none → s.result = none) (newPending : List Frame) :
    TimeLimitBounded deadline { gspRun s1 with pending := newPending } := by
  have hg := gspRun_turn_tournament s1
  exact timeLimitBounded_of_eq hb (hg.1.trans ht) (hg.2.trans htourn)
    (fun hr => hres (gspRun_result_none hr))

private theorem queueRuleEventTriggers_fields (s : GameState) (events : List Event)
    (fromActionOrActivation : Bool := false) (before : Option GameState := none)
    (source : Option (PlayerId × ObjId) := none) (drawFromActionCard : Bool := false)
    (destroyer : Option PlayerId := none) :
    let queued := queueRuleEventTriggers s events fromActionOrActivation before source drawFromActionCard destroyer
    queued.turn = s.turn ∧ queued.tournament = s.tournament ∧ queued.result = s.result := by
  unfold queueRuleEventTriggers
  exact ⟨rfl, rfl, rfl⟩

private theorem returnLinkedBanished_fields (s : GameState) (effect : ContinuousEffect) :
    let returned := (returnLinkedBanished s effect).1
    returned.turn = s.turn ∧ returned.tournament = s.tournament ∧ returned.result = s.result := by
  unfold returnLinkedBanished
  split
  · rename_i id _
    split
    · rename_i owner _
      dsimp only
      split
      · rename_i moved newId hm
        have hmove := moveObj_turn_tournament_result hm
        have hqueue := queueRuleEventTriggers_fields moved
          (ruleMoveEvents s id newId (.player owner .banished) (.player owner .permanent)) (before := some s)
        exact ⟨hqueue.1.trans hmove.1, hqueue.2.1.trans hmove.2.1, hqueue.2.2.trans hmove.2.2⟩
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem returnLinkedBanishments_fields : ∀ (effects : List ContinuousEffect) (s : GameState),
    let returned := (returnLinkedBanishments s effects).1
    returned.turn = s.turn ∧ returned.tournament = s.tournament ∧ returned.result = s.result
  | [], _ => ⟨rfl, rfl, rfl⟩
  | effect :: rest, s =>
    let first := returnLinkedBanished_fields s effect
    let later := returnLinkedBanishments_fields rest (returnLinkedBanished s effect).1
    ⟨later.1.trans first.1, later.2.1.trans first.2.1, later.2.2.trans first.2.2⟩

private theorem settleTemporaryBanishments_timeLimit {deadline : Nat} {s : GameState}
    (hb : TimeLimitBounded deadline s) : TimeLimitBounded deadline (settleTemporaryBanishments s).1 := by
  unfold settleTemporaryBanishments
  split
  · exact hb
  · let pending := s.activeEffects.partition fun effect =>
      effect.op == .returnBanishedWhenSourceLeaves && !(s.locate effect.source).any Zone.isArena
    have fields := returnLinkedBanishments_fields pending.1 { s with activeEffects := pending.2 }
    exact timeLimitBounded_of_eq hb fields.1 fields.2.1 (fun h => fields.2.2 ▸ h)

private theorem queueArenaDepartures_fields (before after : GameState) (events : List Event) :
    let queued := queueArenaDepartures before after events
    queued.turn = after.turn ∧ queued.tournament = after.tournament ∧ queued.result = after.result := by
  unfold queueArenaDepartures
  exact ⟨rfl, rfl, rfl⟩

attribute [local irreducible] processGameStateWithDeaths

private theorem processGameStateWithDeaths_ttr (s : GameState) :
    let next := processGameStateWithDeaths s
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  unfold processGameStateWithDeaths
  simp only [gspRunWithMoves_state]
  let surviving := settleDefeatedUpfPlayers s
  let cleared := (clearOrphanedSubcards surviving).1
  have elimination := settleDefeatedUpfPlayers_ttr s
  have move := moveManyObjs_ttr (.player ⟨0⟩ .graveyard) .top false (orphanedSubcards surviving) surviving
  have fields := gspRun_turn_tournament cleared
  exact ⟨fields.1.trans (move.1.trans elimination.1), fields.2.trans (move.2.1.trans elimination.2.1),
    fun empty => elimination.2.2 (move.2.2.symm.trans (gspRun_result_none empty))⟩

set_option maxHeartbeats 800000 in
private theorem timeLimitBounded_processGameStateWithDeaths {deadline : Nat} {s s1 : GameState}
    (hb : TimeLimitBounded deadline s)
    (ht : s1.turn = s.turn) (htourn : s1.tournament = s.tournament)
    (hres : s1.result = none → s.result = none) (pending : List Frame) :
    TimeLimitBounded deadline { processGameStateWithDeaths s1 with pending } := by
  let settled := processGameStateWithDeaths s1
  have fields := processGameStateWithDeaths_ttr s1
  have withPending (state : GameState) (frames : List Frame)
      (hturn : state.turn = s.turn) (htournament : state.tournament = s.tournament)
      (hresult : state.result = none → s.result = none) :
      TimeLimitBounded deadline { state with pending := frames } :=
    timeLimitBounded_of_eq hb hturn htournament hresult
  exact withPending settled pending (fields.1.trans ht) (fields.2.1.trans htourn)
    (hres ∘ fields.2.2)

set_option maxHeartbeats 1200000 in
private theorem payActivationCostsAfterArsenal_ttr {s paid : GameState}
    {payment : ActivationPayment} {events : List Event}
    (h : payActivationCostsAfterArsenal s payment = some (paid, events)) :
    paid.turn = s.turn ∧ paid.tournament = s.tournament ∧ paid.result = s.result := by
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
      have created := createTokens_ttr controller token count s
      have queued := queueRuleEventTriggers_fields (createTokens s controller token count) costEvents (before := some s)
      exact ⟨queued.1.trans created.1, queued.2.1.trans created.2.1, queued.2.2.trans created.2.2⟩
  · split at h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        unfold updateSingleObject
        split <;> exact ⟨rfl, rfl, rfl⟩
      · cases h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · cases h
        · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          exact updateSingleObject_turn_tournament_result s payment.source (fun obj => { obj with faceDown := false })
      · split at h
        · rename_i player _
          let banished := banishManyObjs s player false [payment.source]
          change (if banished.2.isEmpty then none else
            some (queueRuleEventTriggers banished.1 banished.2 (before := some s), banished.2)) =
              some (paid, events) at h
          split at h
          · cases h
          · cases h
            have moved := banishManyObjs_ttr player false [payment.source] s
            have queued := queueRuleEventTriggers_fields banished.1 banished.2 (before := some s)
            exact ⟨queued.1.trans moved.1, queued.2.1.trans moved.2.1, queued.2.2.trans moved.2.2⟩
        · split at h
          · rename_i p _
            let movedFromHand := payHandSource s p payment.source payment.banishHandSource
            change (if movedFromHand.2.isEmpty then none else some (queueRuleEventTriggers movedFromHand.1 movedFromHand.2
              (before := some s),
              movedFromHand.2)) = some (paid, events) at h
            split at h
            · cases h
            · cases h
              have hpaid : movedFromHand.1.turn = s.turn ∧ movedFromHand.1.tournament = s.tournament ∧
                  movedFromHand.1.result = s.result := by
                let selected := (s.zone (.player p .hand)).filter (· == payment.source)
                dsimp only [movedFromHand]
                unfold payHandSource
                split
                · exact banishManyObjs_ttr p false selected s
                · exact discardManyObjs_ttr p selected s
              have queued := queueRuleEventTriggers_fields movedFromHand.1 movedFromHand.2 (before := some s)
              exact ⟨queued.1.trans hpaid.1, queued.2.1.trans hpaid.2.1, queued.2.2.trans hpaid.2.2⟩
          · split at h
            · cases hrem : payment.counterRemoval with
              | none =>
                simp only [hrem] at h
                split at h
                · cases h
                  exact ⟨rfl, rfl, rfl⟩
                · rename_i kind n _
                  cases h
                  exact updateSingleObject_turn_tournament_result s payment.source (·.addCounterVal kind n)
              | some removal =>
                obtain ⟨id, kind, n⟩ := removal
                simp only [hrem] at h
                split at h
                · cases h
                  let remove := fun obj : Object => obj.removeCounterVal kind n
                  let paid := updateSingleObject s id remove
                  have counted := updateSingleObject_turn_tournament_result s id remove
                  have queued := queueRuleEventTriggers_fields paid (counterRemovalEvents s id kind n)
                  exact ⟨queued.1.trans counted.1, queued.2.1.trans counted.2.1,
                    queued.2.2.trans counted.2.2⟩
                · cases h
            · obtain ⟨⟨moved, spent⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
              cases h
              have fields := moveObj_turn_tournament_result hm
              let destination := (activationSourcePlacement s payment).1
              let destroyed := if !payment.bottomSource && moved.locate spent == some destination then
                [Event.destroyed payment.source] else []
              let shown := if (s.obj? payment.source).any (·.faceDown) then
                (s.cardDefOf? payment.source).toList.map (fun card => Event.madePublic payment.owner payment.source card.id)
                else []
              let events := shown ++ ruleMoveEvents s payment.source spent payment.origin destination ++ destroyed
              have queued := queueArenaDepartures_fields s moved events
              exact ⟨queued.1.trans fields.1, queued.2.1.trans fields.2.1, queued.2.2.trans fields.2.2⟩

private theorem payActivationSourceCosts_turn_tournament_result {s paid : GameState}
    {payment : ActivationPayment} {events : List Event}
    (h : payActivationSourceCosts s payment = some (paid, events)) :
    paid.turn = s.turn ∧ paid.tournament = s.tournament ∧ paid.result = s.result := by
  unfold payActivationSourceCosts at h
  split at h
  · split at h
    · cases h
    · obtain ⟨⟨_, _⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨_, _⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have moved := moveObj_turn_tournament_result hm
      have after := payActivationCostsAfterArsenal_ttr hs
      exact ⟨after.1.trans moved.1, after.2.1.trans moved.2.1, after.2.2.trans moved.2.2⟩
  · exact payActivationCostsAfterArsenal_ttr h

private theorem payActivationTaps_turn_tournament_result (taps : List (PlayerId × ObjId × Bool))
    {s paid : GameState} {events : List Event}
    (h : payActivationTaps s taps = some (paid, events)) :
    paid.turn = s.turn ∧ paid.tournament = s.tournament ∧ paid.result = s.result := by
  induction taps generalizing s paid events with
  | nil =>
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | cons tap rest ih =>
    obtain ⟨player, id, tapped⟩ := tap
    simp only [payActivationTaps] at h
    obtain ⟨changed, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨spent, spentEvents⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold payActivationTapCost at ht
    split at ht
    · cases ht
      obtain ⟨hTurn, hTournament, hResult⟩ := ih hs
      let updated := updateSingleObject s id fun object => { object with tapped }
      have hTap : updated.turn = s.turn ∧ updated.tournament = s.tournament ∧ updated.result = s.result := by
        unfold updated updateSingleObject
        split <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨hTurn.trans hTap.1, hTournament.trans hTap.2.1, hResult.trans hTap.2.2⟩
    · cases ht

private theorem payActivationSource_turn_tournament_result {s paid : GameState}
    {payment : ActivationPayment} {events : List Event}
    (h : payActivationSource s payment = some (paid, events)) :
    paid.turn = s.turn ∧ paid.tournament = s.tournament ∧ paid.result = s.result := by
  unfold payActivationSource at h
  obtain ⟨⟨changed, tapEvents⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨spent, paidEvents⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨beforeTurn, beforeTournament, beforeResult⟩ :=
    payActivationTaps_turn_tournament_result payment.tapTargets ht
  obtain ⟨afterTurn, afterTournament, afterResult⟩ := payActivationSourceCosts_turn_tournament_result hs
  exact ⟨afterTurn.trans beforeTurn, afterTournament.trans beforeTournament, afterResult.trans beforeResult⟩

set_option maxHeartbeats 18000000 in
private theorem finishPaidPlay_ttr (s : GameState) (p : PlayerId) (layerId : ObjId)
    (fromArsenal : Bool) (modeIdx : Option Nat) (rest : List Frame) (discarded : Option CardFace := none)
    (revealedHandCost : Bool := false) (discardEvents : List Event := [])
    (boostPaid : Option Bool := none) (boostBanished : List CardFace := []) :
    let paid := finishPaidPlay s p layerId fromArsenal modeIdx rest discarded boostPaid boostBanished
      (revealedHandCost := revealedHandCost) (discardEvents := discardEvents)
    paid.turn = s.turn ∧ paid.tournament = s.tournament ∧ paid.result = s.result :=
  ⟨rfl, rfl, rfl⟩

private theorem finishBoostedPlay_ttr {s s' : GameState} {p : PlayerId} {layerId : ObjId}
    {fa : Bool} {modeIdx : Option Nat} {rest : List Frame} {es : List Event}
    (h : finishBoostedPlay s p layerId fa modeIdx rest = (s', es)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  have heq : (finishBoostedPlay s p layerId fa modeIdx rest).1 = s' := congrArg Prod.fst h
  let count := ((s.layerMeta.get? layerId.n).map (·.boostsChosen)).getD 0
  let state := (payDeclaredBoosts p layerId count s).state
  have fields := payDeclaredBoosts_ttr p layerId count s
  have paid := finishPaidPlay_ttr state p layerId fa modeIdx rest
    (boostPaid := (payDeclaredBoosts p layerId count s).paid)
    (boostBanished := (payDeclaredBoosts p layerId count s).faces)
  rw [← heq]
  exact ⟨paid.1.trans fields.1, paid.2.1.trans fields.2.1, paid.2.2.trans fields.2.2⟩

set_option maxHeartbeats 800000 in
private theorem destroySelectedCostPermanents_ttr {s s' : GameState} {p : PlayerId}
    {filter : CardFilter} {count : Nat} {selected : List ObjId} {events : List Event}
    {allowReplaced : Bool}
    (h : destroySelectedCostPermanents s p filter count selected allowReplaced = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  exact destroySelectedCostPermanents_turn_result h

set_option maxHeartbeats 800000 in
private theorem payActivationPermanents_ttr {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (h : payActivationPermanents s p layerId payment = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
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
        have paid : spent.1.turn = s.turn ∧ spent.1.tournament = s.tournament ∧ spent.1.result = s.result := by
          unfold spent
          split
          · exact banishManyObjs_ttr p false [id] s
          · exact destroyManyObjs_ttr [id] s
        have queued := queueRuleEventTriggers_fields spent.1 spent.2 (before := some s) (destroyer := some p)
        exact ⟨queued.1.trans paid.1, queued.2.1.trans paid.2.1, queued.2.2.trans paid.2.2⟩
  ·
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨selected, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨destroyed, spent⟩, paid, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      have done := destroySelectedCostPermanents_ttr (s := s) (s' := destroyed) (events := spent) paid
      let recorded := spent ++ if payment.cureController.isSome then curedEvents s destroyed selected else []
      have queued := queueRuleEventTriggers_fields destroyed recorded (before := some s) (destroyer := some p)
      exact ⟨queued.1.trans done.1, queued.2.1.trans done.2.1, queued.2.2.trans done.2.2⟩

private theorem payActivationSingleHand_ttr {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (h : payActivationSingleHand s p layerId payment = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  cases hdestination : payment.handDestination with
  | none =>
    unfold payActivationSingleHand at h
    rw [hdestination] at h
    dsimp only at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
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
        let paid := discardManyObjs s p [id]
        let recorded := { paid.1 with
          layerMeta := paid.1.layerMeta.insert layerId.n { info with activationHandCard := none } }
        obtain ⟨ht, htn, hr⟩ := discardManyObjs_ttr p [id] s
        obtain ⟨hqt, hqtn, hqr⟩ := queueRuleEventTriggers_fields recorded paid.2 (before := some s)
        exact ⟨hqt.trans ht, hqtn.trans htn, hqr.trans hr⟩
      · split at h
        · obtain ⟨⟨moved, current⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
          have eq := congrArg Prod.fst (Option.some.inj h)
          dsimp only at eq
          subst s'
          let paid := { moved with
            layerMeta := moved.layerMeta.insert layerId.n { info with activationHandCard := none }
            chargedThisTurn := p :: moved.chargedThisTurn }
          let chargeEvents := [Event.moved id current (.player p .hand) (soulEntryDestination s id p), .charged p current]
          obtain ⟨ht, htn, hr⟩ := moveObj_turn_tournament_result (s' := moved) hm
          obtain ⟨hqt, hqtn, hqr⟩ := queueRuleEventTriggers_fields paid chargeEvents (before := some s)
          exact ⟨hqt.trans ht, hqtn.trans htn, hqr.trans hr⟩
        · obtain ⟨⟨moved, current⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
          have eq := congrArg Prod.fst (Option.some.inj h)
          dsimp only at eq
          subst s'
          exact moveObj_turn_tournament_result (s' := moved) hm

private theorem payActivationHand_ttr {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (h : payActivationHand s p layerId payment = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold payActivationHand at h
  cases hc : payment.discardHandCost with
  | none => exact payActivationSingleHand_ttr (by simpa only [hc] using h)
  | some cost =>
    obtain ⟨filter, count⟩ := cost
    simp only [hc] at h
    split at h
    · cases h
    · have heq := congrArg Prod.fst (Option.some.inj h)
      dsimp only at heq
      subst s'
      let paid := discardManyObjs s p (selectedActivationCostCards s p layerId)
      obtain ⟨ht, htn, hr⟩ := discardManyObjs_ttr p (selectedActivationCostCards s p layerId) s
      obtain ⟨hqt, hqtn, hqr⟩ := queueRuleEventTriggers_fields paid.1 paid.2 (before := some s)
      exact ⟨hqt.trans ht, hqtn.trans htn, hqr.trans hr⟩

private theorem payActivationHeldCards_ttr {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (h : payActivationHeldCards s p layerId payment = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold payActivationHeldCards at h
  cases hc : payment.bottomHeldCardCost with
  | none => exact payActivationHand_ttr (by simpa only [hc] using h)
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
        obtain ⟨ht, htn, hr⟩ := moveManyObjs_ttr deck .bottom true selected s
        obtain ⟨hqt, hqtn, hqr⟩ := queueRuleEventTriggers_fields paid.1 paid.2 (before := some s)
        exact ⟨hqt.trans ht, hqtn.trans htn, hqr.trans hr⟩

private theorem payActivationCards_ttr {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (h : payActivationCards s p layerId payment = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold payActivationCards at h
  cases hc : activationBanishGroups s p payment with
  | none => exact payActivationHeldCards_ttr (by simpa only [hc] using h)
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
        obtain ⟨ht, htn, hr⟩ := banishManyObjs_ttr p false selected s
        obtain ⟨hqt, hqtn, hqr⟩ := queueRuleEventTriggers_fields paid.1 paid.2 (before := some s)
        exact ⟨hqt.trans ht, hqtn.trans htn, hqr.trans hr⟩

private theorem payActivationPermanentBanishment_ttr {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {payment : ActivationPayment} {events : List Event}
    (h : payActivationPermanentBanishment s p layerId payment = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold payActivationPermanentBanishment at h
  cases reservation : payment.banishPermanent with
  | none =>
    simp only [reservation, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | some selected =>
    simp only [reservation] at h
    split at h
    · cases h
    · obtain ⟨current, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      let paid := banishManyObjs s p false [selected.object]
      have moved := banishManyObjs_ttr p false [selected.object] s
      let retained := (s.obj? selected.object).any (·.kind.isCard)
      let state := if retained then paid.1 else removeNonPhysObj paid.1 current
      have cleaned : state.turn = paid.1.turn ∧ state.tournament = paid.1.tournament ∧
          state.result = paid.1.result := by
        unfold state
        split
        · exact ⟨rfl, rfl, rfl⟩
        · unfold removeNonPhysObj
          split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl⟩
      let events := if retained then paid.2 else paid.2.filter fun
        | .banished .. => false
        | _ => true
      let metadata := state.layerMeta.getD layerId.n { controller := p }
      let body : Option Effect := match metadata.triggerEffect with
        | some (.prim (.transform (.returnActivationBanishedPermanent counter))) =>
          some (if retained then .prim (.putCrankPermanent current p (some counter)) else .nop)
        | other => other
      let bound := { state with layerMeta := state.layerMeta.insert layerId.n { metadata with triggerEffect := body } }
      have queued := queueRuleEventTriggers_fields bound events (before := some s)
      exact ⟨queued.1.trans (cleaned.1.trans moved.1),
        queued.2.1.trans (cleaned.2.1.trans moved.2.1), queued.2.2.trans (cleaned.2.2.trans moved.2.2)⟩

set_option maxHeartbeats 16000000 in
private theorem finishPaidActivation_ttr {s s' : GameState} {p : PlayerId} {layerId : ObjId}
    {payment : ActivationPayment} {rest : List Frame} {es : List Event}
    (h : finishPaidActivation s p layerId payment rest = some (s', es)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold finishPaidActivation at h
  obtain ⟨⟨handPaid, handEvents⟩, hhand, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨sourcePaid, sourceEvents⟩, hsource, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨destroyed, spent⟩, hpay, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨committed, _⟩, hbanish, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h, -⟩ := h
  obtain ⟨ht, htn, hr⟩ := payActivationSource_turn_tournament_result hsource
  obtain ⟨ht', htn', hr'⟩ := payActivationPermanents_ttr hpay
  obtain ⟨htBanish, htnBanish, hrBanish⟩ := payActivationPermanentBanishment_ttr hbanish
  let concealed := concealActivationBanishment committed p payment
  have hconceal : concealed.turn = committed.turn ∧ concealed.tournament = committed.tournament ∧
      concealed.result = committed.result := by
    unfold concealed concealActivationBanishment
    split
    · exact concealCards_ttr (committed.faceUpBanishedContents p) committed
    · exact ⟨rfl, rfl, rfl⟩
  let paid := recordPaidActivationUse s concealed p payment sourceEvents
  let uses := if payment.tracksTurnUsage then (payment.source, payment.index) :: paid.activatedThisTurn
    else paid.activatedThisTurn
  let base := { paid with activatedThisTurn := uses }
  have hand := payActivationCards_ttr hhand
  have fields : paid.turn = s.turn ∧ paid.tournament = s.tournament ∧ paid.result = s.result :=
    ⟨hconceal.1.trans (htBanish.trans (ht'.trans (ht.trans hand.1))),
      hconceal.2.1.trans (htnBanish.trans (htn'.trans (htn.trans hand.2.1))),
      hconceal.2.2.trans (hrBanish.trans (hr'.trans (hr.trans hand.2.2)))⟩
  have finished (state : GameState) (next : List Frame) :
      let done := finishPaidPlay state p layerId false none next
      done.turn = state.turn ∧ done.tournament = state.tournament ∧ done.result = state.result := by
    exact ⟨rfl, rfl, rfl⟩
  change finalizePaidActivation s sourcePaid paid p layerId payment rest = s' at h
  simp only [finalizePaidActivation] at h
  split at h
  · have attack := finished base (dropPendingClose rest)
    split at h <;> subst s' <;>
      exact ⟨attack.1.trans fields.1, attack.2.1.trans fields.2.1, attack.2.2.trans fields.2.2⟩
  · split at h
    · subst s'
      have attack := finished paid rest
      exact ⟨attack.1.trans fields.1, attack.2.1.trans fields.2.1, attack.2.2.trans fields.2.2⟩
    · subst s'
      exact fields

private theorem queueCardTriggers_fields (s : GameState) (triggers : List (PendingTrigger × Bool)) :
    let queued := queueCardTriggers s triggers
    queued.turn = s.turn ∧ queued.tournament = s.tournament ∧ queued.result = s.result := by
  unfold queueCardTriggers
  exact ⟨rfl, rfl, rfl⟩

private theorem queuePalaceCombatEvents_fields (before after : GameState) (events : List Event)
    (source : Option (PlayerId × ObjId)) :
    let next := queuePalaceCombatEvents before after events source
    next.turn = after.turn ∧ next.tournament = after.tournament ∧ next.result = after.result := by
  unfold queuePalaceCombatEvents
  exact queueCardTriggers_fields after _

private theorem queueFirstCombatDamageTriggers_fields (before s : GameState)
    (triggers : List (PendingTrigger × Bool)) :
    let next := queueFirstCombatDamageTriggers before s triggers
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold queueFirstCombatDamageTriggers
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact queueCardTriggers_fields s triggers

set_option maxHeartbeats 3000000 in
private theorem finishCombatDamage_ttr (s : GameState) (attack : ObjId) (amount : Nat)
    (rest : List Frame) (processDeaths : Bool := true) :
    let next := finishCombatDamage s attack amount rest processDeaths
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  unfold finishCombatDamage
  split
  · exact ⟨rfl, rfl, id⟩
  · dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · cases processDeaths
      · exact ⟨rfl, rfl, id⟩
      · have settled (queued : GameState) (pending : List Frame)
            (ht : queued.turn = s.turn) (htn : queued.tournament = s.tournament)
            (hr : queued.result = s.result) :
            let next : GameState := { processGameStateWithDeaths queued with pending }
            next.turn = s.turn ∧ next.tournament = s.tournament ∧
              (next.result = none → s.result = none) := by
          have fields := processGameStateWithDeaths_ttr queued
          exact ⟨fields.1.trans ht, fields.2.1.trans htn, fun noneResult =>
            hr.symm.trans (fields.2.2 noneResult)⟩
        exact settled _ _ rfl rfl rfl

private theorem finishCombatDamageSequence_ttr (s : GameState) (attack : ObjId)
    (dealt : List (AttackTarget × Nat)) (rest : List Frame) :
    let next := finishCombatDamageSequence s attack dealt rest
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  let firstHit := dealt.find? (fun entry => entry.2 > 0)
  let wager := firstHit.orElse fun _ => dealt.head?
  have each (state : GameState) (packets : List (AttackTarget × Nat)) :
      let next := packets.foldl (recordCombatDamagePacket s.combat attack wager) state
      next.turn = state.turn ∧ next.tournament = state.tournament ∧
        (next.result = none → state.result = none) := by
    induction packets generalizing state with
    | nil => exact ⟨rfl, rfl, id⟩
    | cons packet remaining ih =>
      let focused := focusCombatDamage { state with combat := s.combat } packet.1 packet.2 (wager == some packet)
      let finished := finishCombatDamage focused attack packet.2 [] false
      obtain ⟨ht, htn, hr⟩ := finishCombatDamage_ttr focused attack packet.2 [] false
      obtain ⟨hft, hftn, hfr⟩ := ih { finished with pending := state.pending ++ finished.pending }
      exact ⟨hft.trans ht, hftn.trans htn, fun unchanged => hr (hfr unchanged)⟩
  exact each { s with pending := [] } dealt

private theorem continueCombatDamageSequence_ttr (s : GameState) (controller : PlayerId)
    (attack : ObjId) (preventable : Bool) (dealt : List (AttackTarget × Nat)) (rest : List Frame)
    (packets : List (AttackTarget × Nat)) :
    let next := (continueCombatDamageSequence s controller attack preventable dealt rest packets).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  induction packets generalizing s dealt with
  | nil => exact finishCombatDamageSequence_ttr s attack dealt rest
  | cons packet remaining ih =>
    obtain ⟨target, amount⟩ := packet
    have living (id : ObjId) (recipient : AttackTarget) :
        let batch : DamageBatch := {
          controller, source := attack, kind := .physical, remaining := []
          combatSequence := some { remaining, dealt, preventable } }
        let output : GameState × List Event :=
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
              (dealt ++ [(recipient, actual)]) rest remaining
            (later.1, events ++ later.2)
        output.1.turn = s.turn ∧ output.1.tournament = s.tournament ∧
          (output.1.result = none → s.result = none) := by
      dsimp only
      split
      · exact ⟨rfl, rfl, fun h => h⟩
      · let primitive := Prim.dealDamageToLiving .physical (.declared id) (.const (Int.ofNat amount)) preventable
        let damage := execPrim s controller attack [] primitive
        obtain ⟨ht, htn, hr⟩ := execPrim_ttr_core s controller attack [] primitive
        let queued := queueRuleEventTriggers damage.1 damage.2.1 (before := some s)
        obtain ⟨hqt, hqtn, hqr⟩ := queueRuleEventTriggers_fields damage.1 damage.2.1 (before := some s)
        let actual := (damage.2.1.findSome? fun
          | .damageDealtToLivingCard _ .physical value => some value
          | _ => none).getD 0
        obtain ⟨hct, hctn, hcr⟩ := ih queued (dealt ++ [(recipient, actual)])
        exact ⟨hct.trans (hqt.trans ht), hctn.trans (hqtn.trans htn),
          fun unchanged => hr (hqr ▸ hcr unchanged)⟩
    cases target with
    | hero player =>
      simp only [continueCombatDamageSequence]
      split
      · exact ih s _
      · split
        · exact ⟨rfl, rfl, id⟩
        · exact ih s _
    | ally id =>
      simp only [continueCombatDamageSequence]
      split
      · exact ih s _
      · exact living id (.ally id)
    | spectra id =>
      simp only [continueCombatDamageSequence]
      split
      · exact ih s _
      · exact living id (.spectra id)

private theorem startCombatDamageSequence_ttr (s : GameState) (link : ChainLink)
    (attack : ObjId) (rest : List Frame) :
    let next := (startCombatDamageSequence s link attack rest).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  unfold startCombatDamageSequence
  dsimp only
  split
  · exact ⟨rfl, rfl, id⟩
  · exact continueCombatDamageSequence_ttr s _ attack _ _ rest _

private theorem applyDamageBatch_fields (s : GameState) (batch : DamageBatch) :
    let next := (applyDamageBatch s batch).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result :=
  applyDamageBatch_ttr batch s

set_option maxHeartbeats 2000000 in
private theorem completedArcaneBatch_ttr (state : GameState) (completed : DamageBatch)
    (rest : List Frame) :
    let losses := (applyDamageBatch state completed).1
    let damaged := checkHeroDefeat losses
    let events := (applyDamageBatch state completed).2
    let recorded := queueRuleEventTriggers damaged events (before := some state)
      (source := some (completed.controller, completed.source))
    let next := { recorded with pending := if damaged.result.isSome then [] else rest }
    next.turn = state.turn ∧ next.tournament = state.tournament ∧
      (next.result = none → state.result = none) := by
  intro losses damaged events recorded next
  dsimp only [next]
  obtain ⟨ht, htn, hr⟩ := queueRuleEventTriggers_fields damaged events
    (before := some state) (source := some (completed.controller, completed.source))
  obtain ⟨hd, hdn, hdr⟩ := checkHeroDefeat_ttr_core losses
  obtain ⟨hl, hln, hlr⟩ := applyDamageBatch_fields state completed
  exact ⟨ht.trans (hd.trans hl), htn.trans (hdn.trans hln),
    fun noneResult => hlr.symm.trans (hdr (hr.symm.trans noneResult))⟩

private theorem advanceOrCommitDamageBatch_ttr (s : GameState) (batch : DamageBatch)
    (rest : List Frame) :
    let next := (advanceOrCommitDamageBatch s batch rest).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  unfold advanceOrCommitDamageBatch
  dsimp only
  split
  · exact completedArcaneBatch_ttr s batch rest
  · exact ⟨rfl, rfl, id⟩

private theorem settleObservedDamagePrevention_fields (s : GameState) (result : ReplacementState) :
    let next := (settleObservedDamagePrevention s result).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  let prevention := settleDamagePrevention s result
  have costs := settleDamagePrevention_ttr s result
  have queued := queueRuleEventTriggers_fields prevention.1 prevention.2 (before := some s)
  exact ⟨queued.1.trans costs.1, queued.2.1.trans costs.2.1, queued.2.2.trans costs.2.2⟩

private theorem observeCombatDamagePacket_fields (before prepared damaged : GameState) (batch : DamageBatch)
    (original recipient : PlayerId) (events : List Event) :
    let observed := observeCombatDamagePacket before prepared damaged batch original recipient events
    observed.turn = damaged.turn ∧ observed.tournament = damaged.tournament ∧ observed.result = damaged.result := by
  unfold observeCombatDamagePacket
  dsimp only
  split
  · exact queueRuleEventTriggers_fields damaged events (before := some prepared) (source := _)
  · have departures := queueArenaDepartures_fields prepared damaged events
    split
    · exact departures
    · have watched := queueFirstCombatDamageTriggers_fields (focusCombatDamage before (.hero original) 0 false)
        (queueArenaDepartures prepared damaged events) (firstDamageDealtTriggers prepared damaged batch.controller events)
      exact ⟨watched.1.trans departures.1, watched.2.1.trans departures.2.1,
        watched.2.2.trans departures.2.2⟩

set_option maxHeartbeats 1200000 in
private theorem finishDamageBatch_ttr (s : GameState) (p : PlayerId)
    (result : ReplacementState) (batch : DamageBatch) (rest : List Frame) :
    let next := (finishDamageBatch s p result batch rest).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  have beforeDamage := settleObservedDamagePrevention_fields s result
  unfold finishDamageBatch
  generalize settleObservedDamagePrevention s result = preparation at beforeDamage ⊢
  obtain ⟨prepared, _⟩ := preparation
  dsimp only
  split
  · rename_i sequence _
    let actual := remainingDamage result.event
    let original := (batch.remaining.head?.map Prod.fst).getD p
    let recipient := combatPacketDamagedHero result p
    let losses := applyDamageBatchLosses prepared { batch with settled := [(recipient, actual)] }
    let events := if actual == 0 then [] else [Event.damageDealt recipient .physical actual]
    let observed := observeCombatDamagePacket s prepared losses batch original recipient events
    have lossFields : losses.turn = prepared.turn ∧ losses.tournament = prepared.tournament ∧
        losses.result = prepared.result := ⟨rfl, rfl, rfl⟩
    have observation := observeCombatDamagePacket_fields s prepared losses batch original recipient events
    let hit := if original == recipient && result.damageSource == some (batch.controller, batch.source)
      then actual else 0
    obtain ⟨ht, htn, hr⟩ := continueCombatDamageSequence_ttr observed batch.controller batch.source
      sequence.preventable (sequence.dealt ++ [(.hero original, hit)]) rest sequence.remaining
    exact ⟨ht.trans (observation.1.trans (lossFields.1.trans beforeDamage.1)),
      htn.trans (observation.2.1.trans (lossFields.2.1.trans beforeDamage.2.1)),
      fun unchanged => beforeDamage.2.2.symm.trans
        (lossFields.2.2.symm.trans (observation.2.2.symm.trans (hr unchanged)))⟩
  · let recipient := combatPacketDamagedHero result p
    let completed := { batch with settled := (recipient, remainingDamage result.event) :: batch.settled }
    change (advanceOrCommitDamageBatch prepared completed rest).1.turn = s.turn ∧
      (advanceOrCommitDamageBatch prepared completed rest).1.tournament = s.tournament ∧
      ((advanceOrCommitDamageBatch prepared completed rest).1.result = none → s.result = none)
    have completedFields := advanceOrCommitDamageBatch_ttr prepared completed rest
    generalize advanceOrCommitDamageBatch prepared completed rest = outcome at completedFields ⊢
    obtain ⟨_, _⟩ := outcome
    obtain ⟨ht, htn, hr⟩ := completedFields
    exact ⟨ht.trans beforeDamage.1, htn.trans beforeDamage.2.1, fun hn => beforeDamage.2.2.symm.trans (hr hn)⟩

private theorem settleChosenLivingDamage_ttr (s : GameState) (target : ObjId)
    (result : ReplacementState) :
    let next := (settleChosenLivingDamage s target result).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold settleChosenLivingDamage
  split
  · exact commitLivingDamage_ttr s _ _ _ _ _ _ _
  · exact ⟨rfl, rfl, rfl⟩

section

attribute [local irreducible] queueRuleEventTriggers

set_option maxHeartbeats 1200000 in
private theorem finishLivingDamagePrevention_ttr (s : GameState) (p : PlayerId) (target : ObjId)
    (result : ReplacementState) (rest : List Frame) (attack : Option ObjId) :
    let next := (finishLivingDamagePrevention s p target result rest attack).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  unfold finishLivingDamagePrevention
  split
  · rename_i sequence _
    have formed := settleChosenLivingDamage_ttr s target result
    generalize settleChosenLivingDamage s target result = output at formed ⊢
    obtain ⟨settled, events, amount⟩ := output
    have observation := queueRuleEventTriggers_fields settled events (before := some s)
    dsimp only
    generalize queueRuleEventTriggers settled events (before := some s) = queued at observation ⊢
    let original := (s.combat.bind CombatChain.activeLink?).bind fun link =>
      link.attackRecipients.find? (fun candidate => candidate.permanent? == some target)
    obtain ⟨ht, htn, hr⟩ := continueCombatDamageSequence_ttr queued
      (result.damageSource.map Prod.fst |>.getD p) (result.damageSource.map Prod.snd |>.getD target)
      sequence.preventable (sequence.dealt ++ [(original.getD (.ally target), amount)]) rest sequence.remaining
    exact ⟨ht.trans (observation.1.trans formed.1), htn.trans (observation.2.1.trans formed.2.1),
      fun hn => formed.2.2.symm.trans (observation.2.2.symm.trans (hr hn))⟩
  · rename_i batch _ _
    have paid := settleObservedDamagePrevention_fields s result
    generalize settleObservedDamagePrevention s result = preparation at paid ⊢
    obtain ⟨prepared, _⟩ := preparation
    let damage : PreparedLivingDamage := { target, controller := p, amount := remainingDamage result.event }
    let completed := { batch with livingSettled := batch.livingSettled ++ [damage] }
    dsimp only
    have completedFields := advanceOrCommitDamageBatch_ttr prepared completed rest
    generalize advanceOrCommitDamageBatch prepared completed rest = outcome at completedFields ⊢
    obtain ⟨_, _⟩ := outcome
    obtain ⟨ht, htn, hr⟩ := completedFields
    exact ⟨ht.trans paid.1, htn.trans paid.2.1, fun hn => paid.2.2.symm.trans (hr hn)⟩
  · have formed := settleChosenLivingDamage_ttr s target result
    generalize settleChosenLivingDamage s target result = output at formed ⊢
    obtain ⟨settled, events, amount⟩ := output
    let attributed := if attack.isNone then result.damageSource else none
    have observation := queueRuleEventTriggers_fields settled events (before := some s) (source := attributed)
    dsimp only
    generalize queueRuleEventTriggers settled events (before := some s) (source := attributed) =
      queued at observation ⊢
    cases attack with
    | none =>
      exact ⟨observation.1.trans formed.1, observation.2.1.trans formed.2.1,
        fun hn => formed.2.2.symm.trans (observation.2.2.symm.trans hn)⟩
    | some id =>
      obtain ⟨ht, htn, hr⟩ := finishCombatDamage_ttr queued id amount rest
      exact ⟨ht.trans (observation.1.trans formed.1), htn.trans (observation.2.1.trans formed.2.1),
        fun hn => formed.2.2.symm.trans (observation.2.2.symm.trans (hr hn))⟩

end

private theorem redirectedCombatDamage_fields (settled prior : GameState) (events : List Event)
    (damage : ReplacementState) :
    let next := redirectedCombatDamage settled prior events damage
    next.turn = settled.turn ∧ next.tournament = settled.tournament ∧ next.result = settled.result := by
  unfold redirectedCombatDamage queueRuleEventTriggers
  exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
private theorem finishArcaneDamage_ttr (s : GameState) (p : PlayerId)
    (effects : List ReplacementEffect) (damage : ReplacementState) (rest : List Frame)
    (attack : Option ObjId) :
    let next := (finishArcaneDamage s p effects damage rest attack).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  unfold finishArcaneDamage
  dsimp only
  generalize applyReplacementStage .outcome [] effects damage = result
  cases result.livingTarget with
  | some target => exact finishLivingDamagePrevention_ttr s p target result rest attack
  | none =>
    cases result.batch with
    | some value => exact finishDamageBatch_ttr s p result value rest
    | none =>
      have preserved := settleDamage_ttr s p (preventionDamageKind damage) result
      generalize settleDamage s p (preventionDamageKind damage) result = outcome at preserved ⊢
      rcases outcome with ⟨settled, events⟩
      obtain ⟨ht, htn, hr⟩ := preserved
      cases attack with
      | none => exact ⟨ht, htn, hr⟩
      | some id =>
        dsimp only
        by_cases differentRecipient : (s.combat.bind CombatChain.activeLink?).any (·.defender != p) = true
        · simp only [ite_eq_left differentRecipient]
          let redirected := redirectedCombatDamage settled s events result
          let finished := finishCombatDamage redirected id 0 rest
          change finished.turn = s.turn ∧ finished.tournament = s.tournament ∧
            (finished.result = none → s.result = none)
          have hredirect := redirectedCombatDamage_fields settled s events result
          obtain ⟨ft, ftn, fr⟩ := finishCombatDamage_ttr redirected id 0 rest
          exact ⟨ft.trans (hredirect.1.trans ht), ftn.trans (hredirect.2.1.trans htn),
            fun hn => hr (hredirect.2.2.symm.trans (fr hn))⟩
        · simp only [ite_eq_right differentRecipient]
          let departures := queueArenaDepartures s settled events
          let firstDamage := result.damageSource.toList.flatMap fun (player, _) =>
            firstDamageDealtTriggers s settled player events
          let queued := queueFirstCombatDamageTriggers s departures firstDamage
          let palace := queuePalaceCombatEvents s queued events result.damageSource
          obtain ⟨ft, ftn, fr⟩ := finishCombatDamage_ttr palace id (remainingDamage result.event) rest
          obtain ⟨qt, qtn, qr⟩ := queueFirstCombatDamageTriggers_fields s departures firstDamage
          obtain ⟨dt, dtn, dr⟩ := queueArenaDepartures_fields s settled events
          have observed := queuePalaceCombatEvents_fields s queued events result.damageSource
          exact ⟨ft.trans (observed.1.trans (qt.trans (dt.trans ht))),
            ftn.trans (observed.2.1.trans (qtn.trans (dtn.trans htn))),
            fun hn => hr (dr.symm.trans (qr.symm.trans (observed.2.2.symm.trans (fr hn))))⟩

private theorem finishOrOrderDamageRewards_ttr (s : GameState) (p : PlayerId)
    (effects : List ReplacementEffect) (damage : ReplacementState) (rest : List Frame)
    (attack : Option ObjId) :
    let next := (finishOrOrderDamageRewards s p effects damage rest attack).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  unfold finishOrOrderDamageRewards
  dsimp only
  split
  · exact finishArcaneDamage_ttr s p effects (expireLethalDamageShields damage effects) rest attack
  · exact ⟨rfl, rfl, id⟩

private theorem advanceArcaneDamage_ttr (s : GameState) (p : PlayerId)
    (effects : List ReplacementEffect) (damage : ReplacementState) (stage : ArcaneDamageStep)
    (rest : List Frame) (attack : Option ObjId) :
    (advanceArcaneDamage s p effects damage stage rest attack).1.turn = s.turn ∧
    (advanceArcaneDamage s p effects damage stage rest attack).1.tournament = s.tournament ∧
    ((advanceArcaneDamage s p effects damage stage rest attack).1.result = none → s.result = none) := by
  have hfinish := finishArcaneDamage_ttr s p effects (expireLethalDamageShields damage effects) rest attack
  cases stage with
  | startStandard | readStandardStarter | standardGroup _ _ _ _ | chooseShatter _ _ _ _ _ =>
    exact ⟨rfl, rfl, id⟩
  | readRewardStarter _ _ _ | rewardGroup _ _ _ | readRewardAmount _ _ _ => exact ⟨rfl, rfl, id⟩
  | finishRewardOrdering => exact finishOrOrderDamageRewards_ttr s p effects damage rest attack
  | offer =>
    unfold advanceArcaneDamage
    dsimp only
    split
    · exact finishOrOrderDamageRewards_ttr s p _ damage rest attack
    · split <;> exact ⟨rfl, rfl, id⟩
    · exact ⟨rfl, rfl, id⟩
  | readChoice =>
    unfold advanceArcaneDamage
    dsimp only
    split
    · exact finishOrOrderDamageRewards_ttr s p effects damage rest attack
    · exact ⟨rfl, rfl, id⟩
  | pay effect =>
    unfold advanceArcaneDamage
    dsimp only
    split
    · rename_i board hpay
      obtain ⟨ht, htn, hr⟩ := spendAssetCost_ttr hpay
      exact ⟨ht, htn, fun hn => hr ▸ hn⟩
    · split <;> exact ⟨rfl, rfl, id⟩
  | chooseBarrierAmount _ | selectPermanent _ _ => exact ⟨rfl, rfl, id⟩

set_option maxHeartbeats 1200000 in
private theorem finishResolvedLayer_ttr (s : GameState) (layer : ObjId)
    (info : LayerInfo) (events : List Event) (rest : List Frame) :
    let next := finishResolvedLayer s layer info events rest
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  let queued := queueCardTriggers s (resolvedLayerEventTriggers s info events)
  let cleared : GameState := { queued with
    layerMeta := queued.layerMeta.erase layer.n
    activeEffects := followRebanishingPermanent queued.activeEffects layer events }
  let triggers := permanentEntryTriggers s info.fromArsenal events
  let finished := afterPermanentEntry (processGameStateWithDeaths cleared) triggers rest
  have hg := processGameStateWithDeaths_ttr cleared
  have ha := afterPermanentEntry_turn_tournament_result (processGameStateWithDeaths cleared) triggers rest
  change finished.turn = s.turn ∧ finished.tournament = s.tournament ∧
    (finished.result = none → s.result = none)
  exact ⟨ha.1.trans hg.1, ha.2.1.trans hg.2.1,
    fun noneResult => hg.2.2 (ha.2.2.symm.trans noneResult)⟩

private theorem selectedCounterCost_ttr {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {fromArsenal : Bool} {modeIdx : Option Nat}
    {selected : List ObjId} {rest : List Frame} {events : List Event}
    {filter : CardFilter} {kind : CounterKind} {count : Nat}
    (h : paySelectedPlayCounters s p layerId fromArsenal modeIdx selected rest filter kind count = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold paySelectedPlayCounters at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    let removals := selected.eraseDups.map fun donor => (donor, kind, selected.count donor)
    let paid := removeCountersFromObjects s removals
    let queued := queueRuleEventTriggers paid.1 paid.2 (before := some s)
    obtain ⟨ht, htn, hr⟩ := removeCountersFromObjects_ttr s removals
    obtain ⟨hqt, hqtn, hqr⟩ := queueRuleEventTriggers_fields paid.1 paid.2 (before := some s)
    obtain ⟨hft, hftn, hfr⟩ := finishPaidPlay_ttr queued p layerId fromArsenal modeIdx rest
    exact ⟨hft.trans (hqt.trans ht), hftn.trans (hqtn.trans htn), hfr.trans (hqr.trans hr)⟩

set_option maxHeartbeats 2000000 in
private theorem spendMixedPlayMaterials_ttr (p : PlayerId) (hand selected : List ObjId) (s : GameState) :
    let finished := (spendMixedPlayMaterials s p hand selected).1
    finished.turn = s.turn ∧ finished.tournament = s.tournament ∧ finished.result = s.result := by
  induction selected generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons id remaining ih =>
    let first := if hand.contains id then discardManyObjs s p [id] else destroyObject s id
    have spent : first.1.turn = s.turn ∧ first.1.tournament = s.tournament ∧ first.1.result = s.result := by
      unfold first
      split
      · exact discardManyObjs_ttr p [id] s
      · exact destroyManyObjs_ttr [id] s
    obtain ⟨turn, tournament, result⟩ := ih first.1
    exact ⟨turn.trans spent.1, tournament.trans spent.2.1, result.trans spent.2.2⟩

private theorem mixedPlayCost_ttr {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {fromArsenal : Bool} {modeIdx : Option Nat} {selected : List ObjId}
    {rest : List Frame} {filter : CardFilter} {limit modeCap : Nat} {optional : Bool} {events : List Event}
    (h : payMixedPlayCost s p layerId fromArsenal modeIdx selected rest filter limit modeCap optional =
      some (s', events)) : s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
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
    let queued := queueRuleEventTriggers paid spent.2 (before := some s)
    have fields := spendMixedPlayMaterials_ttr p materials.1 selected s
    have eventFields := queueRuleEventTriggers_fields paid spent.2 (before := some s)
    have finished := finishPaidPlay_ttr queued p layerId fromArsenal modeIdx rest (discardEvents := spent.2)
    exact ⟨finished.1.trans (eventFields.1.trans fields.1),
      finished.2.1.trans (eventFields.2.1.trans fields.2.1),
      finished.2.2.trans (eventFields.2.2.trans fields.2.2)⟩

set_option maxHeartbeats 2000000 in
private theorem selectedPermanentCost_ttr {s s' : GameState} {p : PlayerId}
    {layerId : ObjId} {fromArsenal : Bool} {modeIdx : Option Nat}
    {selected : List ObjId} {rest : List Frame} {events : List Event}
    (h : paySelectedPlayPermanents s p layerId fromArsenal modeIdx selected rest = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold paySelectedPlayPermanents at h
  dsimp only at h
  split at h
  · rename_i spec _
    split at h
    · cases h
    · have preserveFinished (paid : GameState) (spent : List Event)
          (fields : paid.turn = s.turn ∧ paid.tournament = s.tournament ∧ paid.result = s.result)
          (finished : some (finishPaidPlay (queueRuleEventTriggers paid spent (before := some s))
            p layerId fromArsenal modeIdx rest, spent) = some (s', events)) :
          s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
        let queued := queueRuleEventTriggers paid spent (before := some s)
        have same : _ = s' := congrArg Prod.fst (Option.some.inj finished)
        rw [← same]
        have eventFields := queueRuleEventTriggers_fields paid spent (before := some s)
        have result := finishPaidPlay_ttr queued p layerId fromArsenal modeIdx rest
        exact ⟨result.1.trans (eventFields.1.trans fields.1),
          result.2.1.trans (eventFields.2.1.trans fields.2.1),
          result.2.2.trans (eventFields.2.2.trans fields.2.2)⟩
      cases method : spec.payment with
      | destroyPermanents _ =>
        simp only [method] at h
        obtain ⟨⟨paid, spent⟩, payment, finished⟩ := Option.bind_eq_some_iff.mp h
        exact preserveFinished paid spent (destroySelectedCostPermanents_ttr payment) finished
      | banishSoul =>
        simp only [method] at h
        split at h
        · exact preserveFinished _ _ (banishManyObjs_ttr p false selected s) h
        · cases h
  split at h
  · exact selectedCounterCost_ttr h
  split at h
  · split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      let tapped := changeTapStates s selected true
      let info := s.layerMeta.getD layerId.n { controller := p }
      let paid := { tapped.1 with
        layerMeta := tapped.1.layerMeta.insert layerId.n { info with additionalCostPaid := true } }
      let queued := queueRuleEventTriggers paid tapped.2 (before := some s)
      obtain ⟨ht, htn, hr⟩ := changeTapStates_ttr s selected true
      obtain ⟨hqt, hqtn, hqr⟩ := queueRuleEventTriggers_fields paid tapped.2 (before := some s)
      obtain ⟨hft, hftn, hfr⟩ := finishPaidPlay_ttr queued p layerId fromArsenal modeIdx rest
      exact ⟨hft.trans (hqt.trans ht), hftn.trans (hqtn.trans htn), hfr.trans (hqr.trans hr)⟩
  split at h
  · exact mixedPlayCost_ttr h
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
  let queued := queueRuleEventTriggers paid spentEvents (before := some s) (destroyer := some p)
  have finished := finishPaidPlay_ttr queued p layerId fromArsenal modeIdx rest
  have eventFields := queueRuleEventTriggers_fields paid spentEvents (before := some s) (destroyer := some p)
  have fields := destroySelectedCostPermanents_ttr (s' := destroyed) hpay
  exact ⟨finished.1.trans (eventFields.1.trans fields.1),
    finished.2.1.trans (eventFields.2.1.trans fields.2.1),
    finished.2.2.trans (eventFields.2.2.trans fields.2.2)⟩

private theorem clearCombatStackLayer_ttr (s : GameState) (id : ObjId) :
    (clearCombatStackLayer s id).1.turn = s.turn ∧
    (clearCombatStackLayer s id).1.tournament = s.tournament ∧
    (clearCombatStackLayer s id).1.result = s.result := by
  unfold clearCombatStackLayer
  dsimp only
  generalize empty : ({ s with layerMeta := s.layerMeta.erase id.n } : GameState) = emptied
  have fields : emptied.turn = s.turn ∧ emptied.tournament = s.tournament ∧ emptied.result = s.result := by
    rw [← empty]
    exact ⟨rfl, rfl, rfl⟩
  have preserveMove (target : Zone) (pos : Pos) (faceDown : Bool) (events : ObjId → List Event) :
      let next : GameState × List Event := match moveObj emptied id target pos faceDown with
        | some (moved, current) => (moved, events current)
        | none => (emptied, [])
      next.1.turn = s.turn ∧ next.1.tournament = s.tournament ∧ next.1.result = s.result := by
    dsimp only
    cases moved : moveObj emptied id target pos faceDown with
    | none => exact fields
    | some result =>
      obtain ⟨board, current⟩ := result
      obtain ⟨turnEq, timeEq, resultEq⟩ := moveObj_ttr_core moved
      exact ⟨turnEq.trans fields.1, timeEq.trans fields.2.1, resultEq.trans fields.2.2⟩
  split
  · exact fields
  · rename_i obj _
    split
    · split
      · exact preserveMove .eventDeck .bottom true (fun current => [.moved id current .stack .eventDeck])
      · let dst := Zone.player obj.owner .graveyard
        let route := ruleMoveParameters emptied id dst .top false
        exact preserveMove route.1 route.2.1 route.2.2 (fun current => ruleMoveEvents s id current .stack dst)
    · obtain ⟨ht, htn, hr⟩ := removeNonPhysObj_turn_tournament_result emptied id
      exact ⟨ht.trans fields.1, htn.trans fields.2.1, hr.trans fields.2.2⟩

private theorem clearCombatStack_ttr (layers : List ObjId) (s : GameState) :
    (clearCombatStack layers s).1.turn = s.turn ∧
    (clearCombatStack layers s).1.tournament = s.tournament ∧
    (clearCombatStack layers s).1.result = s.result := by
  induction layers generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons id rest ih =>
    obtain ⟨ht, hc, hr⟩ := clearCombatStackLayer_ttr s id
    obtain ⟨ht', hc', hr'⟩ := ih (clearCombatStackLayer s id).1
    exact ⟨ht'.trans ht, hc'.trans hc, hr'.trans hr⟩

private theorem beginCombatClose_ttr (s : GameState) (chain : CombatChain)
    (triggers : List (PendingTrigger × Bool)) (rest : List Frame) :
    (beginCombatClose s chain triggers rest).1.turn = s.turn ∧
    (beginCombatClose s chain triggers rest).1.tournament = s.tournament ∧
    (beginCombatClose s chain triggers rest).1.result = s.result := by
  unfold beginCombatClose
  dsimp only
  let started := { s with
    combat := some { chain with step := .close }
    delayedTriggers := s.delayedTriggers.filter (fun trigger => trigger.watch != DelayedTriggerWatch.combatClose) }
  let layers := (s.zone .stack).filter (isCombatLayerToClear s)
  let cleared := clearCombatStack layers started
  let candidate := queueCardTriggers cleared.1 triggers
  have hp := clearCombatStack_ttr layers started
  have hq := queueArenaDepartures_fields s candidate cleared.2
  exact ⟨hq.1.trans hp.1, hq.2.1.trans hp.2.1, hq.2.2.trans hp.2.2⟩

private theorem finishCombatClose_ttr (s : GameState) (rest : List Frame) :
    (finishCombatClose s rest).1.turn = s.turn ∧
    (finishCombatClose s rest).1.tournament = s.tournament ∧
    ((finishCombatClose s rest).1.result = none → s.result = none) := by
  have hc := closeCombatChainStep_ttr s
  unfold finishCombatClose
  generalize closeCombatChainStep s = outcome at hc ⊢
  rcases outcome with ⟨closed, events⟩
  dsimp only at hc ⊢
  have hg := processGameStateWithDeaths_ttr (queueArenaDepartures s closed events)
  dsimp only at hg
  generalize processGameStateWithDeaths (queueArenaDepartures s closed events) = ready at hg ⊢
  have hq := queueArenaDepartures_fields s closed events
  exact ⟨hg.1.trans (hq.1.trans hc.1), hg.2.1.trans (hq.2.1.trans hc.2.1),
    fun hr => hc.2.2.symm.trans (hq.2.2.symm.trans (hg.2.2 hr))⟩

private theorem closeWithInvalidAttack_ttr {s : GameState} {deadline : Nat} (attack : ObjId)
    (rest : List Frame) (hb : TimeLimitBounded deadline s) :
    TimeLimitBounded deadline (closeWithInvalidAttack s attack rest).1 := by
  let moved := if s.locate attack == some .stack then clearCombatStackLayer s attack else (s, [])
  have fields : moved.1.turn = s.turn ∧ moved.1.tournament = s.tournament ∧ moved.1.result = s.result := by
    dsimp only [moved]
    split
    · exact clearCombatStackLayer_ttr s attack
    · exact ⟨rfl, rfl, rfl⟩
  let queued := queueRuleEventTriggers moved.1 moved.2 (before := some s)
  have projected := queueRuleEventTriggers_fields moved.1 moved.2 (before := some s)
  let markClose (state : GameState) : GameState :=
    let chain := state.combat.getD { step := .attack, links := [] }
    { state with combat := some chain, pending := .combatStep .close attack :: rest }
  have closed (state : GameState) :
      (markClose state).turn = state.turn ∧ (markClose state).tournament = state.tournament ∧
        (markClose state).result = state.result := ⟨rfl, rfl, rfl⟩
  change TimeLimitBounded deadline (markClose queued)
  have final := closed queued
  exact timeLimitBounded_of_eq hb (final.1.trans (projected.1.trans fields.1))
    (final.2.1.trans (projected.2.1.trans fields.2.1))
    (fun h => fields.2.2.symm.trans (projected.2.2.symm.trans (final.2.2.symm.trans h)))

private theorem placeEquipmentDefender_fields {s moved : GameState} {src id : ObjId}
    {origin : Zone} {events : List Event}
    (h : placeEquipmentDefender s src origin = some (moved, id, events)) :
    moved.turn = s.turn ∧ moved.tournament = s.tournament ∧ moved.result = s.result := by
  unfold placeEquipmentDefender at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · cases hm : moveObj s src .combatChain .top false with
    | none => simp [hm] at h
    | some placed =>
      obtain ⟨board, current⟩ := placed
      simp only [hm] at h
      cases h
      exact moveObj_turn_tournament_result hm

set_option maxHeartbeats 1000000 in
private theorem placeSourceEquipmentDefense_ttr (s : GameState) (ctrl : PlayerId) (source : ObjId)
    (recipient : Option AttackTarget) (rest : List Frame) :
    let next := (placeSourceEquipmentDefense s ctrl source recipient rest).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold placeSourceEquipmentDefense
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · rename_i hplace
      have placed := placeEquipmentDefender_fields hplace
      exact ⟨placed.1, placed.2.1, placed.2.2⟩

private theorem applySelectionEntryCounter_ttr (s : GameState) (events : List Event)
    (search : Option DeckSearchChoice) :
    let counted := applySelectionEntryCounter s events search
    counted.turn = s.turn ∧ counted.tournament = s.tournament ∧ counted.result = s.result := by
  unfold applySelectionEntryCounter
  split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i kind _
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl⟩
    · rename_i id _
      exact updateSingleObject_turn_tournament_result s id (fun obj => obj.addCounterVal kind 1)

private theorem finishShuffleSelection_ttr (s board : GameState) (events : List Event)
    (p : PlayerId) (selected : List ObjId) (drawSame : Bool) (search : Option DeckSearchChoice)
    (rest : List Frame) :
    let finished := (finishShuffleSelection s board events p selected drawSame search rest).1
    finished.turn = board.turn ∧ finished.tournament = board.tournament ∧ finished.result = board.result := by
  unfold finishShuffleSelection queueRuleEventTriggers
  exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
private theorem confirmShuffleCards_ttr (s : GameState) (p : PlayerId) (selected : List ObjId)
    (drawSame : Bool) (search : Option DeckSearchChoice) (rest : List Frame) :
    let moved := (confirmShuffleCards s p selected drawSame search rest).1
    moved.turn = s.turn ∧ moved.tournament = s.tournament ∧ moved.result = s.result := by
  let movers := allowedShuffleMovers s p search selected
  let destination := (search.map (·.destination)).getD (.player p .deck)
  let position := shuffleSelectionPosition search
  let faceDown := search.any (·.moveFaceDown)
  let moved := moveManyObjs s movers destination position faceDown
  let counted := applySelectionEntryCounter moved.1 moved.2 search
  obtain ⟨ht, htour, hr⟩ := moveManyObjs_ttr destination position faceDown movers s
  obtain ⟨ht', htour', hr'⟩ := applySelectionEntryCounter_ttr moved.1 moved.2 search
  obtain ⟨hTurn, hTournament, hResult⟩ :=
    finishShuffleSelection_ttr s counted moved.2 p selected drawSame search rest
  exact ⟨hTurn.trans (ht'.trans ht), hTournament.trans (htour'.trans htour), hResult.trans (hr'.trans hr)⟩

private theorem finishOrChooseDefendingRecipients_ttr (s : GameState) (p : PlayerId)
    (selected : List ObjId) (drawSame : Bool) (search : Option DeckSearchChoice) (rest : List Frame) :
    let next := (finishOrChooseDefendingRecipients s p selected drawSame search rest).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold finishOrChooseDefendingRecipients
  split
  · rename_i link _
    split
    · exact confirmShuffleCards_ttr s _ _ _ _ _
    · dsimp only
      cases defendingRecipientCandidates s link with
      | nil => exact confirmShuffleCards_ttr s _ _ _ _ _
      | cons target remaining =>
        cases remaining with
        | nil => exact confirmShuffleCards_ttr s _ _ _ _ _
        | cons next others => exact ⟨rfl, rfl, rfl⟩
  · exact confirmShuffleCards_ttr s _ _ _ _ _

private theorem runResolvedEffectStep_ttr (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (fa : Bool) (env : List (VarId × Int)) (todo : List Effect) (rest : List Frame) :
    (runResolvedEffectStep s ctrl src fa env todo rest).1.turn = s.turn ∧
    (runResolvedEffectStep s ctrl src fa env todo rest).1.tournament = s.tournament ∧
    ((runResolvedEffectStep s ctrl src fa env todo rest).1.result = none → s.result = none) := by
  unfold runResolvedEffectStep
  split
  · dsimp only
    split
    · split <;> exact ⟨rfl, rfl, id⟩
    · split
      · obtain ⟨ht, htn, hr⟩ := placeSourceEquipmentDefense_ttr s ctrl src none _
        exact ⟨ht, htn, fun ongoing => hr.symm.trans ongoing⟩
      · obtain ⟨ht, htn, hr⟩ := placeSourceEquipmentDefense_ttr s ctrl src (some _) _
        exact ⟨ht, htn, fun ongoing => hr.symm.trans ongoing⟩
      · exact ⟨rfl, rfl, id⟩
  · split
    · exact ⟨rfl, rfl, id⟩
    · split
      · exact ⟨rfl, rfl, id⟩
      · dsimp only
        split
        · exact ⟨rfl, rfl, id⟩
        · split
          · exact ⟨rfl, rfl, id⟩
          · rename_i hplace
            obtain ⟨ht, htn, hr⟩ := placeEquipmentDefender_fields hplace
            exact ⟨ht, htn, fun ongoing => hr.symm.trans ongoing⟩
  · obtain ⟨ht, htn, hr⟩ := finishOrChooseDefendingRecipients_ttr s _ _ _ _ _
    exact ⟨ht, htn, fun noneResult => hr.symm.trans noneResult⟩
  · exact interpRunStep_ttr s ctrl src fa env todo rest

set_option maxHeartbeats 1000000 in

private theorem runEffectWithTriggers_preserves_timeLimit {deadline : Nat} {s : GameState}
    (hb : TimeLimitBounded deadline s) (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool)
    (env : List (VarId × Int)) (todo : List Effect) (rest : List Frame) :
    TimeLimitBounded deadline (runEffectWithTriggers s ctrl src fromArsenal env todo rest).1 := by
  let todo := resolveCombatEffectConditions s ctrl src todo
  let ran := runResolvedEffectStep s ctrl src fromArsenal env todo rest
  let effectController := (todo.head?.map (effectSourceController ctrl)).getD ctrl
  let actionDraw := (ran.2.any fun | .drawn _ _ => true | _ => false) && effectFromActionCard s src rest
  let cleared := clearOrphanedSubcards ran.1
  let events := if cleared.2.isEmpty then ran.2 else ran.2 ++ cleared.2
  let triggerEvents := ruleTriggerEventsForEffect s.phase events
  let queued := queueRuleEventTriggers cleared.1 triggerEvents (resolvingActionOrActivation s rest)
    (before := some s) (source := some (effectController, src)) (drawFromActionCard := actionDraw)
    (destroyer := todo.head?.bind (effectDestroyer ctrl))
  have hi := runResolvedEffectStep_ttr s ctrl src fromArsenal env todo rest
  have hc := moveManyObjs_ttr (.player ⟨0⟩ .graveyard) .top false (orphanedSubcards ran.1) ran.1
  have hq := queueRuleEventTriggers_fields cleared.1 triggerEvents (resolvingActionOrActivation s rest)
    (some s) (some (effectController, src)) actionDraw (todo.head?.bind (effectDestroyer ctrl))
  exact timeLimitBounded_of_eq (s' := queued) hb
    (hq.1.trans (hc.1.trans hi.1)) (hq.2.1.trans (hc.2.1.trans hi.2.1))
    (fun hr => hi.2.2 (hc.2.2.symm.trans (hq.2.2.symm.trans hr)))

private theorem timeLimitBounded_of_output {deadline : Nat} {s : GameState}
    {events : List Event} {output : GameState × List Event}
    (h : some output = some (s, events)) (bounded : TimeLimitBounded deadline output.1) :
    TimeLimitBounded deadline s := by
  have hs : output.1 = s := congrArg Prod.fst (Option.some.inj h)
  exact hs ▸ bounded

set_option maxHeartbeats 45000000 in
/-- **I14** (microStep preservation): every `microStep` preserves `TimeLimitBounded deadline`.
In particular, `beginTurn` either terminates in `.draw .timeLimit` (when `k = 0`) or increments
`turn` by 1 while decrementing `timeLimitTurnsLeft` by 1, preserving `turn + k ≤ deadline` (TRP 4). -/
theorem microStep_preserves_timeLimit {deadline : Nat} {s s' : GameState} {es : List Event}
    (hb : TimeLimitBounded deadline s) (h : microStep s = some (s', es)) :
    TimeLimitBounded deadline s' := by
  unfold microStep at h
  split at h
  · -- payEffectResources
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    unfold payEffectResources
    dsimp only
    split
    · rename_i paid hpaid
      obtain ⟨ht, htn, hr⟩ := spendAssetCost_ttr hpaid
      exact timeLimitBounded_of_eq hb ht htn (fun hnone => hr ▸ hnone)
    · split <;> exact timeLimitBounded_of_eq hb rfl rfl id
  · -- revealLoadouts
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact timeLimitBounded_of_eq hb rfl rfl id
  · -- openingDraws
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact timeLimitBounded_of_eq hb rfl rfl id
  · -- draw 0
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact timeLimitBounded_of_eq hb rfl rfl id
  · -- draw (n + 1)
    rename_i p _ _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    have hd := drawOne_turn_tournament_result s p
    exact timeLimitBounded_of_eq hb hd.1 hd.2.1 (fun hr => hd.2.2 ▸ hr)
  · -- beginTurn
    cases htick : s.tournament.tickAtTurnStart with
    | none =>
      rw [htick] at h
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        intro hr; cases hr
      · rename_i hnn
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        intro hr
        exfalso
        rw [hr] at hnn
        exact hnn rfl
    | some ts' =>
      rw [htick] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      intro hr
      obtain ⟨k, hk, hle⟩ := hb hr
      unfold TournamentState.tickAtTurnStart at htick
      rw [hk] at htick
      cases k with
      | zero => cases htick
      | succ k' =>
        simp only [Option.some.injEq] at htick
        subst htick
        exact ⟨k', rfl, by
          change s.turn + 1 + k' ≤ deadline
          omega⟩
  · -- startPhaseWork
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact timeLimitBounded_of_eq hb rfl rfl id
  · -- actionPhaseStart
    rename_i player _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    let begun := { s.startActionPhaseEffects player with phase := .actionPhase }
    let every := begun.turnOrder.flatMap fun controller =>
      (installedCardTriggers begun controller (· == .onEachActionPhase)).map fun (trigger, once) =>
        ({ trigger with effect := (trigger.effect.bindHeroTarget player).getD trigger.effect }, once)
    let queued := queueCardTriggers begun (installedCardTriggers begun player (· == .onStartOfActionPhase) ++ every)
    let ready := queued.setPool player ((s.poolOf player).addActionPoints 1)
    have hflip : (revealPalaceEvent ready player).1.turn = s.turn ∧
        (revealPalaceEvent ready player).1.tournament = s.tournament ∧
        (revealPalaceEvent ready player).1.result = s.result := revealPalaceEvent_ttr ready player
    exact timeLimitBounded_of_eq hb hflip.1 hflip.2.1 (fun h => hflip.2.2.symm.trans h)
  · -- playPayCost
    rename_i p layerId _ _ cost _ _
    dsimp only at h
    generalize hspend : spendAssetCost s p (attackRecipientPaymentCost s p layerId cost) = outcome at h
    cases outcome with
    | some s1 =>
      have hs1 := spendAssetCost_ttr hspend
      dsimp only at h
      split at h
      · obtain ⟨ht, htn, hr⟩ := finishBoostedPlay_ttr (Option.some.inj h)
        exact timeLimitBounded_of_eq hb (ht.trans hs1.1) (htn.trans hs1.2.1)
          (fun heq => (hr.trans hs1.2.2) ▸ heq)
      · split at h
        · split at h
          · rename_i _ hfinish
            cases h
            obtain ⟨ht, htn, hr⟩ := finishPaidActivation_ttr hfinish
            exact timeLimitBounded_of_eq hb (ht.trans hs1.1) (htn.trans hs1.2.1)
              (fun heq => (hr.trans hs1.2.2) ▸ heq)
          · cases h
            unfold rollbackPlay
            cases s.playRollback <;> exact timeLimitBounded_of_eq hb rfl rfl id
        · split at h
          · cases h
            exact timeLimitBounded_of_eq hb hs1.1 hs1.2.1 (fun hr => hs1.2.2 ▸ hr)
          · split at h
            · split at h
              · rename_i outcome hpaid
                cases h
                obtain ⟨ht, htn, hr⟩ := selectedPermanentCost_ttr hpaid
                exact timeLimitBounded_of_eq hb (ht.trans hs1.1) (htn.trans hs1.2.1)
                  (fun eq => (hr.trans hs1.2.2) ▸ eq)
              · cases h
                unfold rollbackPlay
                cases s.playRollback <;> exact timeLimitBounded_of_eq hb rfl rfl id
            · split at h
              · split at h
                · split at h
                  · rename_i moved id hm
                    cases h
                    have hmove := moveObj_ttr_core hm
                    exact timeLimitBounded_of_eq hb (hmove.1.trans hs1.1) (hmove.2.1.trans hs1.2.1)
                      (fun hr => (hmove.2.2.trans hs1.2.2) ▸ hr)
                  · cases h
                    unfold rollbackPlay
                    cases s.playRollback <;> exact timeLimitBounded_of_eq hb rfl rfl id
                · cases h
                  unfold rollbackPlay
                  cases s.playRollback <;> exact timeLimitBounded_of_eq hb rfl rfl id
              · split at h
                · split at h
                  · cases h
                    exact timeLimitBounded_of_eq hb hs1.1 hs1.2.1 (fun hr => hs1.2.2 ▸ hr)
                  · cases h
                    unfold rollbackPlay
                    cases s.playRollback <;> exact timeLimitBounded_of_eq hb rfl rfl id
                · split at h
                  · split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                      exact timeLimitBounded_of_eq hb hs1.1 hs1.2.1 (fun hr => hs1.2.2 ▸ hr)
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                      unfold rollbackPlay
                      cases s.playRollback <;> exact timeLimitBounded_of_eq hb rfl rfl id
                  · split at h
                    · split at h
                      · have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
                        rw [← heq]
                        exact timeLimitBounded_of_eq hb hs1.1 hs1.2.1 (fun hr => hs1.2.2 ▸ hr)
                      · have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
                        rw [← heq]
                        unfold rollbackPlay
                        cases s.playRollback <;> exact timeLimitBounded_of_eq hb rfl rfl id
                    · split at h
                      · unfold finishPaidPlayWithLife at h
                        split at h
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                          exact timeLimitBounded_of_eq hb hs1.1 hs1.2.1 (fun hr => hs1.2.2 ▸ hr)
                        · split at h
                          · cases h
                            unfold rollbackPlay
                            cases s.playRollback <;> exact timeLimitBounded_of_eq hb rfl rfl id
                          · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                            exact timeLimitBounded_of_eq hb hs1.1 hs1.2.1 (fun hr => hs1.2.2 ▸ hr)
                      · split at h
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                          exact timeLimitBounded_of_eq hb hs1.1 hs1.2.1 (fun hr => hs1.2.2 ▸ hr)
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                          unfold rollbackPlay
                          cases s.playRollback <;> exact timeLimitBounded_of_eq hb rfl rfl id
    | none =>
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact timeLimitBounded_of_eq hb rfl rfl id
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        unfold rollbackPlay
        cases s.playRollback <;> exact timeLimitBounded_of_eq hb rfl rfl id
  · -- arcaneDamage
    have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
    rw [← heq]
    obtain ⟨ht, htn, hr⟩ := advanceArcaneDamage_ttr _ _ _ _ _ _ _
    exact timeLimitBounded_of_eq hb ht htn hr
  · -- payRandomDiscard
    rename_i p layerId fromArsenal modeIdx count rest _
    let ids := (s.zone (.player p .hand)).take count
    have hinv := discardManyObjs_ttr p ids s
    dsimp only at h
    generalize discardManyObjs s p ids = paid at h hinv
    rcases paid with ⟨paidState, events⟩
    let marked := markRandomDiscards events
    let discarded := marked.reverse.findSome? fun
      | .discarded _ id => paidState.objectFaceWithLivePower? id
      | _ => none
    let queued := queueRuleEventTriggers paidState marked
    have finished : finishPaidPlay queued p layerId fromArsenal modeIdx rest discarded
          (discardEvents := marked) = s' :=
      congrArg Prod.fst (Option.some.inj h)
    rw [← finished]
    have observed := queueRuleEventTriggers_fields paidState marked
    have fields := finishPaidPlay_ttr queued p layerId fromArsenal modeIdx rest discarded (discardEvents := marked)
    exact timeLimitBounded_of_eq hb (fields.1.trans (observed.1.trans hinv.1))
      (fields.2.1.trans (observed.2.1.trans hinv.2.1))
      (fun hr => hinv.2.2.symm.trans (observed.2.2.symm.trans (fields.2.2.symm.trans hr)))
  · -- payRandomBanish
    rename_i p layerId fromArsenal modeIdx count fromHand rest _
    let ids := (randomBanishCostCards s p fromHand).take count
    have hinv := banishManyObjs_ttr p false ids s
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact timeLimitBounded_of_eq hb rfl rfl id
    · generalize banishManyObjs s p false ids = paid at h hinv
      rcases paid with ⟨paidState, events⟩
      let recorded := recordBanishPayment paidState p layerId events
      let queued := queueRuleEventTriggers recorded events (before := some s)
      have heq : finishPaidPlay queued p layerId fromArsenal modeIdx rest = s' :=
        congrArg Prod.fst (Option.some.inj h)
      rw [← heq]
      have hturn : recorded.turn = s.turn := hinv.1
      have htournament : recorded.tournament = s.tournament := hinv.2.1
      have hresult : recorded.result = s.result := hinv.2.2
      have hq := queueRuleEventTriggers_fields recorded events (before := some s)
      have hf := finishPaidPlay_ttr queued p layerId fromArsenal modeIdx rest
      exact timeLimitBounded_of_eq hb (hf.1.trans (hq.1.trans hturn))
        (hf.2.1.trans (hq.2.1.trans htournament))
        (fun hr => (hf.2.2.trans (hq.2.2.trans hresult)) ▸ hr)
  · -- resolveStack
    split at h
    · split at h <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact timeLimitBounded_of_eq hb rfl rfl id
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact timeLimitBounded_of_eq hb rfl rfl id
  · -- finishResolve
    rename_i layerId rest _
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      let info := s.layerMeta.getD layerId.n { controller := s.active.getD ⟨0⟩ }
      let marked := { s with layerMeta := s.layerMeta.insert layerId.n { info with meldRightResolved := true } }
      have hSettled := processGameStateWithDeaths_ttr marked
      have hNext := afterPermanentEntry_turn_tournament_result (processGameStateWithDeaths marked) [] rest
      exact timeLimitBounded_of_eq hb (hNext.1.trans hSettled.1) (hNext.2.1.trans hSettled.2.1)
        (fun noneResult => hSettled.2.2 (hNext.2.2.symm.trans noneResult))
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact timeLimitBounded_of_eq hb rfl rfl id
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    let info := s.layerMeta.getD layerId.n { controller := s.active.getD ⟨0⟩ }
    let isDefReact := isDefenseReactionLayer s layerId
    let joinsDefense := isDefReact && canResolveDefenseReaction s layerId info
    let s1 := if resolvedLayerGoAgain s layerId info && (!isDefReact || joinsDefense) then
      s.setPool info.controller ((s.poolOf info.controller).addActionPoints 1) else s
    have h1 : s1.turn = s.turn ∧ s1.tournament = s.tournament ∧ s1.result = s.result := by
      dsimp only [s1]; split <;> exact ⟨rfl, rfl, rfl⟩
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
      else (s1, [])
    have h2 : p2.1.turn = s1.turn ∧ p2.1.tournament = s1.tournament ∧ p2.1.result = s1.result := by
      dsimp only [p2]
      split
      · split
        · cases hm : moveObj s1 layerId .combatChain .top false with
          | none => exact ⟨rfl, rfl, rfl⟩
          | some _ =>
            have hm' := moveObj_turn_tournament_result hm
            exact ⟨hm'.1, hm'.2.1, hm'.2.2⟩
        · cases s1.obj? layerId with
          | none => exact ⟨rfl, rfl, rfl⟩
          | some o =>
            dsimp only
            cases o.kind with
            | layer _ _ _ _ => exact removeNonPhysObj_turn_tournament_result s1 layerId
            | card _ _ | createdCard _ | token _ | attackProxy _ _ =>
              dsimp only
              cases hm : moveRuleObj s1 layerId _ _ _ with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some res =>
                obtain ⟨mt, mn, mr⟩ := moveObj_turn_tournament_result hm
                let receiver := resolvedPermanentController s1 layerId info
                let payCrank := receiver.isSome && info.crankOnEntry
                obtain ⟨ct, cn, cr⟩ := settleCardCrank_ttr res.1 info.controller res.2 payCrank
                exact ⟨ct.trans mt, cn.trans mn, cr.trans mr⟩
      · exact ⟨rfl, rfl, rfl⟩
    let goAgain := if resolvedLayerGoAgain s layerId info && (!isDefReact || joinsDefense) then
      goAgainResolutionTriggers s info.controller else []
    let queued := queueCardTriggers p2.1 (goAgain ++ weaponAttackKeywordGainTriggers s p2.1)
    have hq : queued.turn = p2.1.turn ∧ queued.tournament = p2.1.tournament ∧
        queued.result = p2.1.result := ⟨rfl, rfl, rfl⟩
    obtain ⟨ht, htn, hr⟩ := finishResolvedLayer_ttr queued layerId info p2.2 rest
    exact timeLimitBounded_of_eq hb (ht.trans (hq.1.trans (h2.1.trans h1.1)))
      (htn.trans (hq.2.1.trans (h2.2.1.trans h1.2.1)))
      (fun noneResult => h1.2.2.symm.trans (h2.2.2.symm.trans (hq.2.2.symm.trans (hr noneResult))))
  · -- combatStep .layer
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact timeLimitBounded_of_eq hb rfl rfl id
  · -- combatStep .attack
    rename_i layerId rest _
    dsimp only at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact closeWithInvalidAttack_ttr layerId rest hb
    · let info := s.layerMeta.getD layerId.n { controller := s.active.getD ⟨0⟩ }
      let ready := normalizeLayerAttackRecipients s layerId info
      obtain ⟨-, -, -, -, -, ht, htn, hr⟩ := normalizeLayerAttackRecipients_fields s layerId info
      have fields := enterAttackStep_turn_tournament_result ready layerId info.controller
      generalize enterAttackStep ready layerId info.controller = entered at h fields
      obtain ⟨entered, attack, events⟩ := entered
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact timeLimitBounded_of_eq hb (fields.1.trans ht) (fields.2.1.trans htn)
        (fun unchanged => (fields.2.2.trans hr).symm ▸ unchanged)
  · -- combatStep .defend
    rename_i atkId rest _
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    obtain ⟨-, -, -, -, -, ht, htn, hr⟩ := startDefending_fields s atkId rest
    exact timeLimitBounded_of_eq hb ht htn (fun unchanged => hr.symm ▸ unchanged)
  · -- combatStep .reaction
    rename_i atkId rest _
    dsimp only at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact closeWithInvalidAttack_ttr atkId rest hb
    · cases hact : s.combat.bind CombatChain.activeLink? with
      | none =>
        rw [hact] at h; dsimp only at h
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact timeLimitBounded_of_eq hb rfl rfl id
      | some link =>
        rw [hact] at h; dsimp only at h
        split at h
        · simp only [Option.bind_some] at h
          cases ha : link.attack with
          | none =>
            simp only [ha, Option.map_none, Option.getD_none, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact timeLimitBounded_of_eq hb rfl rfl id
          | some attackId =>
            simp only [ha, Option.map_some, Option.getD_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨ht, hc, hr⟩ := destroyByPhantasm_ttr s attackId
            exact timeLimitBounded_of_eq hb ht hc (fun he => hr ▸ he)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          exact timeLimitBounded_of_eq hb rfl rfl id
  · -- combatStep .damage
    rename_i atkId rest _
    dsimp only at h
    cases hl : s.combat.bind CombatChain.activeLink? with
    | none =>
      rw [hl] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      obtain ⟨ht, htn, hr⟩ := finishCombatDamage_ttr s atkId 0 rest
      exact timeLimitBounded_of_eq hb ht htn hr
    | some link =>
      rw [hl] at h
      dsimp only at h
      split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
        exact closeWithInvalidAttack_ttr atkId rest hb
      · split at h
        · have state : _ = s' := congrArg Prod.fst (Option.some.inj h)
          rw [← state]
          obtain ⟨ht, htn, hr⟩ := startCombatDamageSequence_ttr s link atkId rest
          exact timeLimitBounded_of_eq hb ht htn hr
        · split at h
          · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
            obtain ⟨ht, htn, hr⟩ := finishCombatDamage_ttr s atkId 0 rest
            exact timeLimitBounded_of_eq hb ht htn hr
          · cases ht : link.attackRecipient.bind AttackTarget.permanent? with
            | some target =>
              rw [ht] at h
              try dsimp only at h
              let damage := linkDamageBeforePrevention s link
              let preventable := linkDamagePreventable s link
              cases hp : livingDamagePreventionFrame? s link.attacker atkId target .physical
                  (modifiedDamageAmount s atkId .physical damage) preventable (attack := some atkId) with
              | some prevention =>
                rw [hp] at h
                obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
                exact timeLimitBounded_of_eq hb rfl rfl id
              | none =>
                rw [hp] at h
                let primitive := Prim.dealDamageToLiving .physical (.declared target)
                  (.const (Int.ofNat damage)) preventable
                let output := execPrim s link.attacker atkId [] primitive
                obtain ⟨turnEq, timeEq, resultEq⟩ := execPrim_ttr_core s link.attacker atkId [] primitive
                let queued := queueRuleEventTriggers output.1 output.2.1 (before := some s)
                let amount := (output.2.1.findSome? fun
                  | .damageDealtToLivingCard _ .physical n => some n
                  | _ => none).getD 0
                have finished : finishCombatDamage queued atkId amount rest = s' :=
                  congrArg Prod.fst (Option.some.inj h)
                rw [← finished]
                obtain ⟨ht', htn', hr'⟩ := finishCombatDamage_ttr queued atkId amount rest
                have fields := queueRuleEventTriggers_fields output.1 output.2.1 (before := some s)
                exact timeLimitBounded_of_eq hb (ht'.trans (fields.1.trans turnEq))
                  (htn'.trans (fields.2.1.trans timeEq))
                  (fun hn => resultEq (fields.2.2.symm.trans (hr' hn)))
            | none =>
              rw [ht] at h
              cases hp : damagePreventionFrame? s link.defender .physical
                  (linkDamageBeforePrevention s link) (some atkId)
                  (origin := some (link.attacker, atkId))
                  (preventable := linkDamagePreventable s link) with
              | some prevention =>
                rw [hp] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
                exact timeLimitBounded_of_eq hb rfl rfl id
              | none =>
                rw [hp] at h
                have httr := applyDamageWithPrevention_ttr s link.defender .physical
                  (linkDamageBeforePrevention s link) (origin := some (link.attacker, atkId))
                    (preventable := linkDamagePreventable s link)
                cases hd : applyDamageWithPrevention s link.defender .physical
                    (linkDamageBeforePrevention s link) (origin := some (link.attacker, atkId))
                    (preventable := linkDamagePreventable s link) with
                | mk settled events =>
                  rw [hd] at h httr
                  let departures := queueArenaDepartures s settled events
                  let queued := queueFirstCombatDamageTriggers s departures
                    (firstDamageDealtTriggers s settled link.attacker events)
                  let amount := (events.reverse.findSome? fun
                    | .damageDealt _ .physical n => some n
                    | _ => none).getD 0
                  let palace := queuePalaceCombatEvents s queued events (some (link.attacker, atkId))
                  have finished : finishCombatDamage palace atkId amount rest = s' :=
                    congrArg Prod.fst (Option.some.inj h)
                  rw [← finished]
                  obtain ⟨ht, htn, hr⟩ := httr
                  obtain ⟨ht', htn', hr'⟩ := finishCombatDamage_ttr palace atkId amount rest
                  obtain ⟨qt, qtn, qr⟩ := queueFirstCombatDamageTriggers_fields s departures
                    (firstDamageDealtTriggers s settled link.attacker events)
                  obtain ⟨dt, dtn, dr⟩ := queueArenaDepartures_fields s settled events
                  obtain ⟨pt, ptn, pr⟩ :=
                    queuePalaceCombatEvents_fields s queued events (some (link.attacker, atkId))
                  exact timeLimitBounded_of_eq hb (ht'.trans (pt.trans (qt.trans (dt.trans ht))))
                    (htn'.trans (ptn.trans (qtn.trans (dtn.trans htn))))
                    (fun hn => hr (dr.symm.trans (qr.symm.trans (pr.symm.trans (hr' hn)))))
  · -- combatStep .resolution
    dsimp only at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        split <;> exact timeLimitBounded_of_eq hb rfl rfl id
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact timeLimitBounded_of_eq hb rfl rfl id
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact timeLimitBounded_of_eq hb rfl rfl id
  · -- combatStep .close
    rename_i attack rest _
    dsimp only at h
    split at h
    · obtain ⟨ht, hc, hr⟩ := finishCombatClose_ttr s _
      exact timeLimitBounded_of_output h (timeLimitBounded_of_eq hb ht hc hr)
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact timeLimitBounded_of_eq hb rfl rfl id
      · split at h
        · obtain ⟨ht, hc, hr⟩ := finishCombatClose_ttr s _
          exact timeLimitBounded_of_output h (timeLimitBounded_of_eq hb ht hc hr)
        · obtain ⟨ht, hc, hr⟩ := beginCombatClose_ttr s _ _ _
          exact timeLimitBounded_of_output h (timeLimitBounded_of_eq hb ht hc (fun he => hr ▸ he))
  · -- finishCombatClose
    rename_i rest _
    obtain ⟨ht, hc, hr⟩ := finishCombatClose_ttr s rest
    exact timeLimitBounded_of_output h (timeLimitBounded_of_eq hb ht hc hr)
  · -- gameStateProcess
    exact timeLimitBounded_of_output h (timeLimitBounded_processGameStateWithDeaths hb rfl rfl id _)
  · -- run
    rename_i ctrl src fa env todo rest _
    have hs' : (runEffectWithTriggers s ctrl src fa env todo rest).1 = s' :=
      congrArg Prod.fst (Option.some.inj h)
    exact hs' ▸ runEffectWithTriggers_preserves_timeLimit hb ctrl src fa env todo rest
  · -- optStep 0
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact timeLimitBounded_of_eq hb rfl rfl id
  · -- optStep (n + 1)
    split at h <;>
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact timeLimitBounded_of_eq hb rfl rfl id
  · -- endPhaseStart
    rename_i tp rest _
    split at h
    split at h
    · let queued := queueEndPhaseBloodDebt s tp
      have hstate : s' = beginEndPhase queued tp rest := congrArg Prod.fst (Option.some.inj h).symm
      subst s'
      obtain ⟨ht, htn, hr⟩ := beginEndPhase_turn_tournament_result queued tp rest []
      have projected : queued.turn = s.turn ∧ queued.tournament = s.tournament ∧ queued.result = s.result := by
        unfold queued queueEndPhaseBloodDebt queueCardTriggers
        exact ⟨rfl, rfl, rfl⟩
      exact timeLimitBounded_of_eq hb (ht.trans projected.1) (htn.trans projected.2.1)
        (fun hn => (hr.trans projected.2.2).symm.trans hn)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact timeLimitBounded_of_eq hb rfl rfl id
  · -- endPhaseArsenal
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact timeLimitBounded_of_eq hb rfl rfl id
  · -- returnPitch
    split at h <;>
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact timeLimitBounded_of_eq hb rfl rfl id
  · -- endTurnCleanup
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact timeLimitBounded_of_eq hb rfl rfl id
  · -- endTurnFinish
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact timeLimitBounded_of_eq hb rfl rfl id
  · -- flushTriggers
    dsimp only at h
    split at h <;>
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact timeLimitBounded_of_eq hb rfl rfl id
  · cases h

/-- **I14** (`advance` preservation): `advance` preserves `TimeLimitBounded deadline`. -/
theorem advance_preserves_timeLimit {deadline : Nat} :
    ∀ (n : Nat) {s s' : GameState} {es es' : List Event},
      TimeLimitBounded deadline s → advance n s es = .ok (s', es') → TimeLimitBounded deadline s'
  | 0, s, s', es, es', hb, h => by
    unfold advance at h
    cases hchoice : arsenalOverflowChoice? s with
    | some choice =>
      simp only [hchoice, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hb
    | none =>
      simp only [hchoice] at h
      split at h
      · split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hb
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hb
  | n + 1, s, s', es, es', hb, h => by
    unfold advance at h
    cases hchoice : arsenalOverflowChoice? s with
    | some choice =>
      simp only [hchoice, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hb
    | none =>
      simp only [hchoice] at h
      split at h
      · split at h
        · cases hm : microStep s with
          | none => rw [hm] at h; cases h
          | some res =>
            obtain ⟨s1, es1⟩ := res
            rw [hm] at h
            have hb1 : TimeLimitBounded deadline s1 := microStep_preserves_timeLimit hb hm
            exact advance_preserves_timeLimit n
              (s := recordCombatStatGain s (settleTemporaryBanishments s1).1 (es1 ++ (settleTemporaryBanishments s1).2))
              (settleTemporaryBanishments_timeLimit hb1) h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hb
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hb

set_option maxHeartbeats 4000000 in
private theorem selectedHandCardCost_ttr {s s' : GameState} {p : PlayerId}
    {layerId id : ObjId} {fromArsenal : Bool} {modeIdx : Option Nat}
    {cost : HandCardCost} {rest : List Frame} {es : List Event}
    (h : paySelectedHandCardCost s p layerId id fromArsenal modeIdx cost rest = some (s', es)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  cases cost with
  | reserveForActivation _ _ =>
    unfold paySelectedHandCardCost at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl, rfl⟩
  | putOnDeck position arsenalCost =>
    unfold paySelectedHandCardCost at h
    cases hm : moveObj s id (.player p .deck) (deckInsertionPosition s (.player p .deck) position) false with
    | none => simp [hm] at h
    | some outcome =>
      rcases outcome with ⟨moved, newId⟩
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have paid := finishPaidPlay_ttr (recordTopDeckAdditionalCost moved p layerId arsenalCost)
        p layerId fromArsenal modeIdx rest
      obtain ⟨ht, htn, hr⟩ := moveObj_turn_tournament_result hm
      exact ⟨paid.1.trans ht, paid.2.1.trans htn, paid.2.2.trans hr⟩
  | charge =>
    unfold paySelectedHandCardCost at h
    cases hm : moveObj s id (soulEntryDestination s id p) .bottom false with
    | none => simp [hm] at h
    | some outcome =>
      rcases outcome with ⟨moved, newId⟩
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      let events := [Event.moved id newId (.player p .hand) (soulEntryDestination s id p), .charged p newId]
      let info := moved.layerMeta.getD layerId.n { controller := p }
      let outcome := { info with
        additionalCostPaid := true
        chargedForPlay := true
        chargedColor := (s.objectFace? id).bind (·.color)
        chargedCards := (moved.objectFace? newId).toList }
      let players := p :: moved.chargedThisTurn
      let charged := { moved with chargedThisTurn := players, layerMeta := moved.layerMeta.insert layerId.n outcome }
      let queued := queueRuleEventTriggers charged events
      have hstate : finishPaidPlay queued p layerId fromArsenal modeIdx rest = s' := h.1
      have paid := finishPaidPlay_ttr queued p layerId fromArsenal modeIdx rest
      have same := queueRuleEventTriggers_fields charged events
      obtain ⟨ht, htn, hr⟩ := moveObj_turn_tournament_result hm
      rw [← hstate]
      exact ⟨paid.1.trans (same.1.trans ht), paid.2.1.trans (same.2.1.trans htn),
        paid.2.2.trans (same.2.2.trans hr)⟩
  | discard _ =>
    unfold paySelectedHandCardCost at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨ht, htn, hr⟩ := discardManyObjs_ttr p [id] s
    let discarded := discardManyObjs s p [id]
    let recorded := recordBeatChestPayment s discarded.1 p layerId discarded.2
    let events := if beatChestCompleted s p layerId discarded.2
      then discarded.2 ++ [Event.beatChest p] else discarded.2
    let queued := queueRuleEventTriggers recorded events (before := some s)
    have paid := finishPaidPlay_ttr queued p layerId fromArsenal modeIdx rest (s.objectFaceWithLivePower? id)
      (discardEvents := events)
    have hq := queueRuleEventTriggers_fields recorded events (before := some s)
    have hturn : recorded.turn = s.turn := ht
    have htournament : recorded.tournament = s.tournament := htn
    have hresult : recorded.result = s.result := hr
    exact ⟨paid.1.trans (hq.1.trans hturn), paid.2.1.trans (hq.2.1.trans htournament),
      paid.2.2.trans (hq.2.2.trans hresult)⟩
  | banish _ =>
    unfold paySelectedHandCardCost at h
    dsimp only at h
    split at h
    · cases h
      exact rollbackPlay_ttr s rest
    · cases h
      let moved := banishManyObjs s p false [id]
      let recorded := recordBanishPayment moved.1 p layerId moved.2
      let queued := queueRuleEventTriggers recorded moved.2 (before := some s)
      have paid := finishPaidPlay_ttr queued p layerId fromArsenal modeIdx rest
      have hq := queueRuleEventTriggers_fields recorded moved.2 (before := some s)
      obtain ⟨ht, htn, hr⟩ := banishManyObjs_ttr p false [id] s
      exact ⟨paid.1.trans (hq.1.trans ht), paid.2.1.trans (hq.2.1.trans htn),
        paid.2.2.trans (hq.2.2.trans hr)⟩
  | reveal filter =>
    unfold paySelectedHandCardCost at h
    cases hm : revealCostCard? s id filter with
    | none => simp [hm] at h
    | some card =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact finishPaidPlay_ttr (queueCardTriggers s (compoundRevealTriggers s [.revealed p id card]))
        p layerId fromArsenal modeIdx rest (revealedHandCost := true)

private theorem startActivation_turn_tournament_result {s s' : GameState} {p : PlayerId}
    {source : ObjId} {index : Nat} {target secondTarget : Option ObjId} {rest : List Frame} {es : List Event}
    (h : startActivation s p source index target rest secondTarget = some (s', es)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold startActivation at h
  obtain ⟨plan, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨stacked, layerId⟩, hadd, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨ht, htn, hr⟩ := addObject_turn_tournament_result hadd
  exact ⟨ht, htn, hr⟩

set_option maxHeartbeats 600000 in
private theorem finishBanishPlayPayment_ttr (s : GameState) (p : PlayerId)
    (payment : BanishPlaySelection) (selected : List ObjId) (rest : List Frame) :
    let next := (finishBanishPlayPayment s p payment selected rest).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold finishBanishPlayPayment
  split
  · unfold rollbackPlay
    cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
  · have hinv := banishManyObjs_ttr p false selected.reverse s
    generalize banishManyObjs s p false selected.reverse = banished at hinv ⊢
    rcases banished with ⟨paid, events⟩
    dsimp only at hinv ⊢
    split
    · unfold rollbackPlay
      cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · let handOrder := if payment.source == .hand then some (s, selected.reverse) else none
      let recorded := recordBanishPayment paid p payment.layer events
        (!s.handBanishAlternativeForPlay payment.layer) payment.scrap handOrder
      let marked := markScrapPayments payment.scrap p events
      let queued := queueRuleEventTriggers recorded marked (before := some s)
      obtain ⟨ht, htn, hr⟩ := queueRuleEventTriggers_fields recorded marked (before := some s)
      obtain ⟨pt, ptn, pr⟩ := finishPaidPlay_ttr queued p payment.layer payment.fromArsenal payment.modeIndex rest
      exact ⟨pt.trans (ht.trans hinv.1), ptn.trans (htn.trans hinv.2.1), pr.trans (hr.trans hinv.2.2)⟩

private theorem finishRepeatedChargePayment_ttr (s : GameState) (p : PlayerId) (layer : ObjId)
    (fromArsenal : Bool) (mode : Option Nat) (selected : List ObjId) (rest : List Frame) :
    let next := (finishRepeatedChargePayment s p layer fromArsenal mode selected rest).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold finishRepeatedChargePayment
  split
  · unfold rollbackPlay
    cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
  · have hinv := moveManyObjs_ttr (.player p .soul) .bottom false selected.reverse s
    generalize moveManyObjs s selected.reverse (.player p .soul) .bottom false = moved at hinv ⊢
    rcases moved with ⟨paid, moves⟩
    dsimp only at hinv ⊢
    split
    · unfold rollbackPlay
      cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · let recorded := recordRepeatedCharge paid p layer (cardsMovedForSoul p moves)
      let events := chargeEventsForMoves p moves
      obtain ⟨ht, htn, hr⟩ := queueRuleEventTriggers_fields recorded events
      obtain ⟨pt, ptn, pr⟩ := finishPaidPlay_ttr (queueRuleEventTriggers recorded events) p layer fromArsenal mode rest
      exact ⟨pt.trans (ht.trans hinv.1), ptn.trans (htn.trans hinv.2.1), pr.trans (hr.trans hinv.2.2)⟩

private theorem stackPendingTrigger_turn_tournament_result
    {s s' : GameState} {p : PlayerId} {trig : PendingTrigger} {hero : Option PlayerId}
    {equipment secondTarget : Option ObjId} {targets : List ObjId} {rem : List PlayerId}
    {rest : List Frame} {es : List Event}
    (h : stackPendingTrigger s p trig hero equipment targets rem rest secondTarget = some (s', es)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold stackPendingTrigger at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  · rename_i added ha
    rcases added with ⟨stacked, lid⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨hturn, htournament, hresult⟩ := addObject_turn_tournament_result ha
    exact ⟨hturn, htournament, hresult⟩

set_option maxHeartbeats 1500000 in
private theorem finishQueuedDefenseTriggers_turn_tournament_result (s : GameState)
    (rest : List Frame) :
    (finishQueuedDefenseTriggers s rest).turn = s.turn ∧
      (finishQueuedDefenseTriggers s rest).tournament = s.tournament ∧
      (finishQueuedDefenseTriggers s rest).result = s.result := by
  unfold finishQueuedDefenseTriggers
  dsimp only
  cases implicitDefenseTrigger? s with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some trigger =>
    cases h : stackPendingTrigger s trigger.controller trigger none none [] [] rest with
    | none => simp [h]
    | some result =>
      rcases result with ⟨next, events⟩
      simp only [h, Option.map, Option.getD]
      exact stackPendingTrigger_turn_tournament_result h

private theorem queueDeclaredDefenseEvents_ttr (s : GameState) :
    (queueDeclaredDefenseEvents s).turn = s.turn ∧
      (queueDeclaredDefenseEvents s).tournament = s.tournament ∧
      (queueDeclaredDefenseEvents s).result = s.result := by
  unfold queueDeclaredDefenseEvents queueCombatStateTriggers
  exact ⟨rfl, rfl, rfl⟩

private theorem finishDefendDeclarations_turn_tournament_result (s : GameState)
    (rest : List Frame) :
    (finishDefendDeclarations s rest).turn = s.turn ∧
      (finishDefendDeclarations s rest).tournament = s.tournament ∧
      (finishDefendDeclarations s rest).result = s.result := by
  let declared := queueDeclaredDefenseEvents s
  have fired := queueDeclaredDefenseEvents_ttr s
  obtain ⟨ht, htn, hr⟩ := finishQueuedDefenseTriggers_turn_tournament_result declared
    (.gameStateProcess :: .priority (s.active.getD ⟨0⟩) 0 :: rest)
  exact ⟨ht.trans fired.1, htn.trans fired.2.1, hr.trans fired.2.2⟩

private theorem useDieReroll_turn_tournament_result
    {s s' : GameState} {batch : Die6Roll} {rolled : List Nat} {source : ObjId}
    {remaining : List (PlayerId × ObjId)} {rest : List Frame} {events : List Event}
    (h : some (useDieReroll s batch rolled source remaining rest) = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  have stable := destroyManyObjs_ttr [source] s
  unfold useDieReroll at h
  generalize destroyManyObjs s [source] = outcome at h stable
  rcases outcome with ⟨board, removedEvents⟩
  dsimp only at stable h
  let controller := (dieRerollController? s source).getD batch.controller
  have fields := queueRuleEventTriggers_fields board removedEvents (before := some s)
    (source := some (controller, source))
  generalize queueRuleEventTriggers board removedEvents (before := some s)
    (source := some (controller, source)) = queued at h fields
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨fields.1.trans stable.1, fields.2.1.trans stable.2.1, fields.2.2.trans stable.2.2⟩

set_option maxHeartbeats 1500000 in
private theorem finishChosenDiscard_ttr (s : GameState) (p : PlayerId) (chosen : List ObjId)
    (resume : Option SelectionContinuation) (rest : List Frame) :
    let next := (finishChosenDiscard s p chosen resume rest).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  have moved := discardManyObjs_ttr p chosen s
  unfold finishChosenDiscard
  generalize discardManyObjs s p chosen = outcome at moved ⊢
  rcases outcome with ⟨board, events⟩
  dsimp only at moved ⊢
  have fields := queueRuleEventTriggers_fields board events (before := some s) (source := selectionEffectSource? rest)
  generalize queueRuleEventTriggers board events
    (before := some s) (source := selectionEffectSource? rest) = queued at fields ⊢
  exact ⟨fields.1.trans moved.1, fields.2.1.trans moved.2.1, fields.2.2.trans moved.2.2⟩

private theorem continueAfterResolvedPitch_fields (s pitched : GameState) (p : PlayerId) (id : ObjId)
    (resume : PitchReplacementResume) (rest : List Frame) :
    let after := continueAfterResolvedPitch s pitched p id resume rest
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  cases resume <;> exact ⟨rfl, rfl, rfl⟩

private theorem finishPitchWithReplacement_ttr {s s' : GameState} {p : PlayerId} {card : ObjId}
    {resume : PitchReplacementResume} {rest : List Frame} {first : Option ObjId} {events : List Event}
    (h : finishPitchWithReplacement s p card resume rest first = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold finishPitchWithReplacement at h
  cases hpitch : pitchOne s p card resume.origin first with
  | none =>
    rw [hpitch] at h
    cases h
  | some value =>
    obtain ⟨pitched, id, es⟩ := value
    rw [hpitch] at h
    let fromEffect := match resume with
      | .effect plan => some (plan.controller, plan.source)
      | _ => none
    let fromAction := fromEffect.isSome && resolvingActionOrActivation s rest
    let observed := queueRuleEventTriggers pitched es fromAction (before := some s) (source := fromEffect)
    let queued := if fromEffect.isSome then observed else queuePitchTriggers observed p id
    have resumed : queued.turn = observed.turn ∧
        queued.tournament = observed.tournament ∧ queued.result = observed.result := by
      unfold queued
      split
      · exact ⟨rfl, rfl, rfl⟩
      · exact queueCardTriggers_fields observed (pitchEventTriggers observed p id)
    obtain ⟨pt, ptn, pr⟩ := pitchOne_ttr hpitch
    obtain ⟨ot, otn, ores⟩ := queueRuleEventTriggers_fields pitched es fromAction
      (before := some s) (source := fromEffect)
    have finished : queued.turn = s.turn ∧ queued.tournament = s.tournament ∧ queued.result = s.result :=
      ⟨resumed.1.trans (ot.trans pt),
      resumed.2.1.trans (otn.trans ptn), resumed.2.2.trans (ores.trans pr)⟩
    have result : (continueAfterResolvedPitch queued pitched p id resume rest, es) = (s', events) :=
      Option.some.inj h
    have updated : continueAfterResolvedPitch queued pitched p id resume rest = s' := congrArg Prod.fst result
    rw [← updated]
    obtain ⟨turn, tournament, status⟩ := continueAfterResolvedPitch_fields queued pitched p id resume rest
    exact ⟨turn.trans finished.1, tournament.trans finished.2.1, status.trans finished.2.2⟩

private theorem startHandPitch_ttr {s s' : GameState} {p : PlayerId} {card : ObjId}
    {resume : PitchReplacementResume} {rest : List Frame} {events : List Event}
    (h : startHandPitch s p card resume rest = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  by_cases multiple : 1 < (orderedPitchResourceSources s p card).length
  · rw [startHandPitch, ite_eq_left multiple] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  · rw [startHandPitch, ite_eq_right multiple] at h
    exact finishPitchWithReplacement_ttr h

private theorem settlePitchWithReplacement_ttr (s : GameState) (p : PlayerId) (card : ObjId)
    (resume : PitchReplacementResume) (rest : List Frame) (first : ObjId) :
    let settled := (settlePitchWithReplacement s p card resume rest first).1
    settled.turn = s.turn ∧ settled.tournament = s.tournament ∧ settled.result = s.result := by
  unfold settlePitchWithReplacement
  split
  · rename_i result completed
    exact finishPitchWithReplacement_ttr completed
  · exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 8500000 in
/-- Helper: `applyFrame` preserves `turn`, `tournament`, and `result`. -/
theorem applyFrame_turn_tournament_result {s s' : GameState} {a : Action} {es : List Event}
    (h : applyFrame s a = some (s', es)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold applyFrame at h
  split at h
  · -- chanceFirstPlayer
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
  · -- chooseFirstPlayer
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseLoadout loadoutEquip
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hm
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          have hm' := moveObj_turn_tournament_result hm
          exact ⟨hm'.1, hm'.2.1, hm'.2.2⟩
    · cases h
  · -- chooseLoadout loadoutToDeck
    split at h
    · split at h
      · cases h
      · rename_i hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hm' := moveObj_turn_tournament_result hm
        exact ⟨hm'.1, hm'.2.1, hm'.2.2⟩
    · cases h
  · -- chooseLoadout loadoutDone
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chanceShuffle
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
  · -- chanceShufflePrefix
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
  · -- priority pass
    split at h
    · dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
      · split at h <;>
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- priority playCard
    split at h
    · rename_i p passCount tail q id instant mode hpending hactor hkind hplay
      dsimp only at h
      split at h
      · cases h
      · rename_i moved layerId hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        let declaration := if (s.baseCardDefOf? id).any (·.splitRight.isSome) then some mode else none
        let select (obj : Object) := { obj with controller := p, splitPlay := declaration }
        have hm' := moveObj_turn_tournament_result hm
        have ht := updateSingleObject_ttr moved layerId select
        exact ⟨ht.1.trans hm'.1, ht.2.1.trans hm'.2.1, ht.2.2.trans hm'.2.2⟩
    · cases h
  · -- priority attackWeapon
    split at h
    · dsimp only at h
      split at h
      · cases h
      · rename_i _ _ ha
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have ha' := addObject_turn_tournament_result ha
        exact ⟨ha'.1, ha'.2.1, ha'.2.2⟩
    · cases h
  · -- priority activateAbility
    split at h
    · exact startActivation_turn_tournament_result h
    · cases h
  · -- defendPick defendCard
    split at h
    · split at h
      · dsimp only at h
        split at h
        · rename_i _ _ _ _ hm
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          have hm' := moveObj_turn_tournament_result hm
          exact ⟨hm'.1, hm'.2.1, hm'.2.2⟩
        · cases h
      · cases h
    · cases h
  · -- defendPick defendDone
    split at h
    · dsimp only at h
      split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h)
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
      · exact finishDefendDeclarations_turn_tournament_result _ _
    · cases h
  · -- chooseAttackRecipient
    split at h
    · cases h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        unfold rollbackPlay
        cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨target, _, h⟩ := Option.bind_eq_some_iff.mp h
          have fields (selected : GameState) (next : List Frame) :
              let queued := queueAttackTargetTrigger selected target next
              queued.turn = selected.turn ∧ queued.tournament = selected.tournament ∧
                queued.result = selected.result := by
            unfold queueAttackTargetTrigger
            cases target with
            | spectra id =>
              cases hcard : selected.characteristics id <;> simp [hcard, queueCardTriggers]
            | _ => exact ⟨rfl, rfl, rfl⟩
          try dsimp only at h
          split at h <;>
            (try dsimp only at h
             split at h <;>
               (have selected : _ = s' := congrArg Prod.fst (Option.some.inj h)
                rw [← selected]))
          · exact ⟨rfl, rfl, rfl⟩
          · exact fields _ _
          · exact ⟨rfl, rfl, rfl⟩
          · exact fields _ _
  · -- chooseCombatDamageOrder
    split at h
    · cases h
    · obtain ⟨target, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, rfl, rfl⟩
  · -- chooseDefendingRecipient
    split at h
    · cases h
    · obtain ⟨target, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · split at h
        · have he : _ = s' := congrArg Prod.fst (Option.some.inj h)
          rw [← he]
          exact confirmShuffleCards_ttr s _ _ _ _ _
        · split at h <;>
            (have he : _ = s' := congrArg Prod.fst (Option.some.inj h)
             rw [← he]
             first | exact confirmShuffleCards_ttr s _ _ _ _ _ | exact ⟨rfl, rfl, rfl⟩)
      · have he : _ = s' := congrArg Prod.fst (Option.some.inj h)
        rw [← he]
        exact placeSourceEquipmentDefense_ttr s _ _ _ _
  · -- chooseMode pickMode
    split at h
    · split at h
      · try dsimp only at h
        split at h <;>
          (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
           exact ⟨rfl, rfl, rfl⟩)
      · split at h <;>
          (have selected : _ = s' := congrArg Prod.fst (Option.some.inj h)
           rw [← selected]
           exact ⟨rfl, rfl, rfl⟩)
    · cases h
  · -- chooseMode cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      unfold rollbackPlay; cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- choosePlayHero pickHeroTarget
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- choosePlayHero cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      unfold rollbackPlay; cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseAfflictionController pickHeroTarget
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseDamageOrder pickHeroTarget
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- choosePlayWeapon pickWeaponTarget
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- choosePlayWeapon cancelPlay
    split at h
    · cases h
      unfold rollbackPlay
      cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- choosePlayObject pickObjectTarget
    split at h
    · try dsimp only at h
      split at h <;>
        (have selected : _ = s' := congrArg Prod.fst (Option.some.inj h)
         rw [← selected]
         exact ⟨rfl, rfl, rfl⟩)
    · cases h
  · -- choosePlayObject cancelPlay
    split at h
    · cases h
      unfold rollbackPlay
      cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- choosePitch pitchCard
    split at h
    · exact startHandPitch_ttr h
    · cases h
  · -- choosePitch cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      unfold rollbackPlay; cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseOptionalPlayCost pickMay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseOptionalPlayCost cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      unfold rollbackPlay; cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseVariableResources pickVariableResources
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseVariableResources cancelPlay
    split at h
    · cases h
      unfold rollbackPlay
      cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- choosePermanentCost pickObjectTarget
    split at h
    · split at h <;>
      · cases h
        exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- choosePermanentCost cancelPlay
    split at h
    · cases h
      unfold rollbackPlay
      cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseGraveyardCost pickGraveyardCost
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseGraveyardCost cancelPlay
    split at h
    · cases h
      unfold rollbackPlay
      cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseHandCardCost pickHandCostCard
    split at h
    · exact selectedHandCardCost_ttr h
    · cases h
  · -- chooseHandCardCost cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      unfold rollbackPlay; cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseMay pickMay
    split at h
    · split at h <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseEffectPayment pickMay
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseModal pickMode
    split at h
    · dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chanceEffect pickMode
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chanceDie6 die6Roll
    split at h
    · dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseDieRerollStart
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseDieReroll
    split at h
    · split at h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
      · dsimp only at h
        split at h
        · exact useDieReroll_turn_tournament_result h
        · cases h
    · cases h
  · -- chooseHandToDeck handToDeckPick
    split at h
    · dsimp only at h
      split at h
      · cases h
      · rename_i hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hm' := moveObj_turn_tournament_result hm
        exact ⟨hm'.1, hm'.2.1, hm'.2.2⟩
    · cases h
  · -- chooseDiscard pickDiscardCard
    split at h
    · split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
        exact finishChosenDiscard_ttr s _ _ _ _
      · cases h
        exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseShuffleCards pickShuffleCard
    split at h
    · split at h
      · split at h
        · cases h
          exact ⟨rfl, rfl, rfl⟩
        · cases h
      · split at h
        · split at h
          · cases h
            exact ⟨rfl, rfl, rfl⟩
          · split at h
            · have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
              rw [← heq]
              unfold finishPowerRevealPayment
              exact finishPaidPlay_ttr _ _ _ _ _ _
            · split at h
              · cases h
                exact ⟨rfl, rfl, rfl⟩
              · split at h
                · have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
                  rw [← heq]
                  exact finishBanishPlayPayment_ttr s _ _ _ _
                · split at h
                  · have heq : _ = s' := congrArg Prod.fst (Option.some.inj h)
                    rw [← heq]
                    exact finishRepeatedChargePayment_ttr s _ _ _ _ _ _
                  · split at h
                    · cases h
                      exact ⟨rfl, rfl, rfl⟩
                    · have selected : _ = s' := congrArg Prod.fst (Option.some.inj h)
                      rw [← selected]
                      exact finishOrChooseDefendingRecipients_ttr s _ _ _ _ _
        · cases h
    · cases h
  · -- chooseOpt optPick
    split at h
    · dsimp only at h
      split at h <;>
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseArsenal arsenalPut
    split at h
    · split at h
      · cases h
      · rename_i hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hm' := moveObj_turn_tournament_result hm
        exact ⟨hm'.1, hm'.2.1, hm'.2.2⟩
    · cases h
  · -- chooseArsenal arsenalSkip
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- choosePitchOrder pitchReturnPick
    split at h
    · split at h
      · cases h
      · rename_i hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        have hm' := moveObj_turn_tournament_result hm
        exact ⟨hm'.1, hm'.2.1, hm'.2.2⟩
    · cases h
  · -- chooseTriggerStart
    split at h
    · dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · -- chooseTriggerOrder
    dsimp only at h
    repeat' first
      | exact stackPendingTrigger_turn_tournament_result h
      | (cases h; exact ⟨rfl, rfl, rfl⟩)
      | contradiction
      | split at h
  · -- chooseTriggerMode pickMode
    split at h
    · try dsimp only at h
      split at h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
      · exact stackPendingTrigger_turn_tournament_result h
    · cases h
  · -- chooseTriggerMode pickObjectTarget
    split at h
    · exact stackPendingTrigger_turn_tournament_result h
    · cases h
  · -- chooseTriggerGraveyard
    split at h
    · split at h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
      · exact stackPendingTrigger_turn_tournament_result h
    · cases h
  · -- choosePreventionPitch
    split at h
    · exact startHandPitch_ttr h
    · cases h
  · -- chooseReplacement
    dsimp only at h
    split at h <;>
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl⟩
      · cases h
  · -- choosePitchResourceReplacement pickReplacement
    split at h
    · have updated : _ = s' := congrArg Prod.fst (Option.some.inj h)
      rw [← updated]
      exact settlePitchWithReplacement_ttr _ _ _ _ _ _
    · cases h
  · -- choosePitchResourceReplacement cancelPlay
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      unfold rollbackPlay
      cases s.playRollback <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- Helper: none of the tournament `ActionKind`s ever satisfies `LegalFrame`. -/
theorem legalFrame_not_tournament {s : GameState} {actor : Actor} {kind : ActionKind}
    (hk : kind = .timeExpired ∨ kind = .offerDraw ∨ kind = .acceptDraw ∨
          kind = .declineDraw ∨ kind = .judgeLoopDraw) :
    ¬ LegalFrame s ⟨actor, kind⟩ := by
  intro hlf
  unfold LegalFrame at hlf
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    (cases hp : s.pending with
     | nil => rw [hp] at hlf; exact hlf
     | cons f _ =>
       rw [hp] at hlf
       cases f <;> cases actor <;>
         first
         | exact hlf
         | obtain ⟨_, picked⟩ := hlf
           obtain ⟨target, _, selection⟩ := List.mem_map.mp picked
           cases target <;> cases selection
         | obtain ⟨_, choice⟩ := hlf
           rcases choice with picked | canceled | ⟨_, passed⟩
           · obtain ⟨target, _, selection⟩ := List.mem_map.mp picked
             cases target <;> cases selection
           · cases canceled
           · cases passed)

/-- **I14** (`step` preservation): every legal `step` preserves `TimeLimitBounded deadline`.
Crucially, `timeExpired` cannot fire a second time because `LegalTournament` requires
`timeLimitTurnsLeft = none` (TRP 4). -/
theorem step_preserves_timeLimit {deadline fuel : Nat} {s s' : GameState} {a : Action}
    {es : List Event}
    (hb : TimeLimitBounded deadline s) (h : step fuel s a = .ok (s', es)) :
    TimeLimitBounded deadline s' := by
  unfold step at h
  split at h
  · rename_i hleg
    cases ha : applyAction s a with
    | none => rw [ha] at h; cases h
    | some res =>
      obtain ⟨s1, es1⟩ := res
      rw [ha] at h
      have hb1 : TimeLimitBounded deadline s1 := by
        unfold applyAction at ha
        split at ha
        · -- concede
          simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, -⟩ := ha
          intro hr; cases hr
        · -- timeExpired: impossible since timeLimitTurnsLeft is already `some k`
          rename_i hact hkind
          obtain ⟨k, hk, _⟩ := hb hleg.1
          rcases hleg.2 with hlf | hlc | hlt
          · have ha_eq : a = ⟨.clock, .timeExpired⟩ := by cases a; simp_all
            rw [ha_eq] at hlf
            exact False.elim (legalFrame_not_tournament (Or.inl rfl) hlf)
          · unfold LegalConcede at hlc; simp [hact, hkind] at hlc
          · unfold LegalTournament at hlt
            simp [hact, hkind] at hlt
            rw [hk] at hlt
            cases hlt.2
        · -- judgeLoopDraw
          simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, -⟩ := ha
          intro hr; cases hr
        · -- offerDraw
          simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, -⟩ := ha
          intro hr
          obtain ⟨k, hk, hle⟩ := hb hr
          exact ⟨k, hk, hle⟩
        · -- acceptDraw
          simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, -⟩ := ha
          intro hr; cases hr
        · -- declineDraw
          simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, -⟩ := ha
          intro hr
          obtain ⟨k, hk, hle⟩ := hb hr
          exact ⟨k, hk, hle⟩
        · -- applyFrame
          have hf := applyFrame_turn_tournament_result ha
          exact timeLimitBounded_of_eq hb hf.1 hf.2.1 (fun hr => hf.2.2 ▸ hr)
      exact advance_preserves_timeLimit fuel
        (s := recordCombatStatGain s (settleTemporaryBanishments s1).1 (es1 ++ (settleTemporaryBanishments s1).2))
        (settleTemporaryBanishments_timeLimit hb1) h
  · cases h

/-- Multi-step reachability relation starting from an arbitrary state `s0`. -/
inductive ReachableFrom (s0 : GameState) : GameState → Prop where
  /-- Zero steps from `s0`. -/
  | refl : ReachableFrom s0 s0
  /-- One additional successful `step`. -/
  | step {s s' : GameState} {fuel : Nat} {a : Action} {es : List Event} :
      ReachableFrom s0 s → Fab.step fuel s a = .ok (s', es) → ReachableFrom s0 s'

/-- **I14** (clock activation): firing `⟨.clock, .timeExpired⟩` on state `s` establishes
`TimeLimitBounded (s.turn + 1)` on the resulting state (TRP 4). -/
theorem timeExpired_sets_bound {fuel : Nat} {s s1 : GameState} {es : List Event}
    (h : step fuel s ⟨.clock, .timeExpired⟩ = .ok (s1, es)) :
    TimeLimitBounded (s.turn + 1) s1 := by
  unfold step at h
  split at h
  · unfold applyAction at h
    dsimp only at h
    have hb0 : TimeLimitBounded (s.turn + 1) (applyTimeExpired s) := by
      intro _
      exact ⟨1, rfl, Nat.le_refl _⟩
    let settled := settleTemporaryBanishments (applyTimeExpired s)
    exact advance_preserves_timeLimit fuel (s := recordCombatStatGain s settled.1 settled.2)
      (settleTemporaryBanishments_timeLimit hb0) h
  · cases h

/-- **I14** (at most 2 turns after time limit — current turn + 1 additional turn):
after `Actor.clock` signals `timeExpired` at turn `T = s.turn`, EVERY subsequent ongoing state
`s'` reachable by any sequence of `step`s satisfies `s'.turn ≤ T + 1` (the game can never enter
turn `T + 2` undecided) (TRP 4). -/
theorem timeLimit_at_most_two_turns {fuel : Nat} {s s1 s' : GameState} {es : List Event}
    (hclk : step fuel s ⟨.clock, .timeExpired⟩ = .ok (s1, es))
    (hreach : ReachableFrom s1 s')
    (hongoing : s'.result = none) :
    s'.turn ≤ s.turn + 1 := by
  have hb1 : TimeLimitBounded (s.turn + 1) s1 := timeExpired_sets_bound hclk
  have hb' : TimeLimitBounded (s.turn + 1) s' := by
    clear hongoing
    induction hreach with
    | refl => exact hb1
    | step _ hstep ih => exact step_preserves_timeLimit ih hstep
  obtain ⟨k, _, hle⟩ := hb' hongoing
  omega

/-- **I14** (exact termination at end of additional turn): when `timeLimitTurnsLeft = some 0`
(the additional turn has just ended) and the game is still undecided, `microStep` on `.beginTurn`
immediately terminates the game with `GameResult.draw .timeLimit` (TRP 4). -/
theorem beginTurn_zero_ends_timeLimit {s : GameState} {rest : List Frame}
    (hp : s.pending = .beginTurn :: rest)
    (hzero : s.tournament.timeLimitTurnsLeft = some 0)
    (hres : s.result = none) :
    microStep s = some ({ s with result := some (.draw .timeLimit), pending := [], playRollback := none }, []) := by
  unfold microStep
  rw [hp]
  dsimp only
  rw [TournamentState.tickAtTurnStart_zero s.tournament hzero]
  simp [hres]

/-- **Top Cut Intentional Draw Prohibition**: under `RuleSet.tournament .topCut`, none of
`offerDraw`, `acceptDraw`, or `declineDraw` is `Legal` for any actor (TRP 4). -/
theorem topCut_forbids_intentional_draw {s : GameState}
    (htc : s.config.ruleSet = .tournament .topCut) (actor : Actor) :
    ¬ Legal s ⟨actor, .offerDraw⟩ ∧
    ¬ Legal s ⟨actor, .acceptDraw⟩ ∧
    ¬ Legal s ⟨actor, .declineDraw⟩ := by
  have hno : s.config.ruleSet.allowsIntentionalDraw = false := by
    rw [htc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, hlf | hlc | hlt⟩
    · exact legalFrame_not_tournament (Or.inr (Or.inl rfl)) hlf
    · unfold LegalConcede at hlc; cases actor <;> simp at hlc
    · unfold LegalTournament at hlt; cases actor <;> simp [hno] at hlt
  · rintro ⟨_, hlf | hlc | hlt⟩
    · exact legalFrame_not_tournament (Or.inr (Or.inr (Or.inl rfl))) hlf
    · unfold LegalConcede at hlc; cases actor <;> simp at hlc
    · unfold LegalTournament at hlt; cases actor <;> simp [hno] at hlt
  · rintro ⟨_, hlf | hlc | hlt⟩
    · exact legalFrame_not_tournament (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hlf
    · unfold LegalConcede at hlc; cases actor <;> simp at hlc
    · unfold LegalTournament at hlt; cases actor <;> simp [hno] at hlt

/-- **Top Cut Intentional Draw Enumeration**: under `RuleSet.tournament .topCut`, `legalActions s`
never contains `offerDraw`, `acceptDraw`, or `declineDraw` (TRP 4). -/
theorem topCut_legalActions_no_draw {s : GameState}
    (htc : s.config.ruleSet = .tournament .topCut) (p : PlayerId) :
    ⟨.player p, .offerDraw⟩ ∉ legalActions s ∧
    ⟨.player p, .acceptDraw⟩ ∉ legalActions s ∧
    ⟨.player p, .declineDraw⟩ ∉ legalActions s := by
  obtain ⟨h1, h2, h3⟩ := topCut_forbids_intentional_draw htc (.player p)
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact h1 (legalActions_iff s _ |>.mp h).1
  · intro h; exact h2 (legalActions_iff s _ |>.mp h).1
  · intro h; exact h3 (legalActions_iff s _ |>.mp h).1

/-- In Swiss 1v1, the player who offered an Intentional Draw cannot accept their own offer (TRP 4). -/
theorem swiss_self_accept_forbidden {s : GameState} {p : PlayerId}
    (hoff : s.tournament.idOffer = some p) :
    ¬ Legal s ⟨.player p, .acceptDraw⟩ := by
  rintro ⟨_, hlf | hlc | hlt⟩
  · exact legalFrame_not_tournament (Or.inr (Or.inr (Or.inl rfl))) hlf
  · unfold LegalConcede at hlc; simp at hlc
  · unfold LegalTournament at hlt
    simp [hoff] at hlt

/-- In Swiss 1v1, once `p` offers an Intentional Draw and opponent `q ≠ p` accepts, the game ends
immediately with `result = some (.draw .agreed)` (TRP 4). -/
theorem swiss_accept_draw_ends_game {fuel : Nat} {s : GameState} {p q : PlayerId}
    (hres : s.result = none)
    (h2 : s.playerCount = 2)
    (hq : q.n < 2)
    (hsw : s.config.ruleSet = .tournament .swiss)
    (hoff : s.tournament.idOffer = some p)
    (hne : p ≠ q) :
    step fuel s ⟨.player q, .acceptDraw⟩ = .ok (applyAcceptDraw s, []) ∧
    (applyAcceptDraw s).result = some (.draw .agreed) := by
  have hleg : Legal s ⟨.player q, .acceptDraw⟩ := by
    refine ⟨hres, Or.inr (Or.inr ?_)⟩
    unfold LegalTournament
    simp [h2, hq, hsw, RuleSet.allowsIntentionalDraw, hoff, hne]
  constructor
  · unfold step
    simp only [hleg, ↓reduceIte, applyAction]
    cases fuel <;> simp [advance, arsenalOverflowChoice?, applyAcceptDraw, recordCombatStatGain, settleTemporaryBanishments, flushQueuedBeforePriority, queueCardTriggers]
  · rfl

/-- `Actor.clock` time-expired signal is forbidden in Top Cut and Core-only games (TRP 4). -/
theorem nonSwiss_forbids_timeExpired {s : GameState}
    (hno : s.config.ruleSet.hasTimeLimit = false) :
    ¬ Legal s ⟨.clock, .timeExpired⟩ := by
  rintro ⟨_, hlf | hlc | hlt⟩
  · exact legalFrame_not_tournament (Or.inl rfl) hlf
  · unfold LegalConcede at hlc; simp at hlc
  · unfold LegalTournament at hlt; simp [hno] at hlt

/-- `Actor.clock` cannot fire `timeExpired` a second time once a countdown is active (TRP 4). -/
theorem clock_second_timeExpired_forbidden {s : GameState} {k : Nat}
    (hact : s.tournament.timeLimitTurnsLeft = some k) :
    ¬ Legal s ⟨.clock, .timeExpired⟩ := by
  rintro ⟨_, hlf | hlc | hlt⟩
  · exact legalFrame_not_tournament (Or.inl rfl) hlf
  · unfold LegalConcede at hlc; simp at hlc
  · unfold LegalTournament at hlt; simp [hact] at hlt

/-- `Actor.judge` loop draw is legal iff the game is ongoing under a tournament ruleset (TRP 4). -/
theorem judgeLoopDraw_legal_iff (s : GameState) :
    Legal s ⟨.judge, .judgeLoopDraw⟩ ↔
      s.result = none ∧ s.config.ruleSet.isTournament = true := by
  unfold Legal
  constructor
  · rintro ⟨hres, hlf | hlc | hlt⟩
    · exact False.elim (legalFrame_not_tournament (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hlf)
    · unfold LegalConcede at hlc; simp at hlc
    · exact ⟨hres, hlt⟩
  · rintro ⟨hres, ht⟩
    exact ⟨hres, Or.inr (Or.inr ht)⟩

/-- `Actor.judge` loop draw immediately ends any ongoing tournament game in `.draw .loop` (TRP 4). -/
theorem judgeLoopDraw_ends_in_loop_draw {fuel : Nat} {s : GameState}
    (hres : s.result = none) (ht : s.config.ruleSet.isTournament = true) :
    step fuel s ⟨.judge, .judgeLoopDraw⟩ = .ok (applyJudgeLoopDraw s, []) ∧
    (applyJudgeLoopDraw s).result = some (.draw .loop) := by
  have hleg : Legal s ⟨.judge, .judgeLoopDraw⟩ :=
    (judgeLoopDraw_legal_iff s).mpr ⟨hres, ht⟩
  constructor
  · unfold step
    simp only [hleg, ↓reduceIte, applyAction]
    cases fuel <;> simp [advance, arsenalOverflowChoice?, applyJudgeLoopDraw, recordCombatStatGain, settleTemporaryBanishments, flushQueuedBeforePriority, queueCardTriggers]
  · rfl

/-- In a `coreOnly` game, `Actor.judge` cannot invoke `judgeLoopDraw` (TRP 4). -/
theorem coreOnly_forbids_judgeLoopDraw {s : GameState} (h : s.config.ruleSet = .coreOnly) :
    ¬ Legal s ⟨.judge, .judgeLoopDraw⟩ := by
  rw [judgeLoopDraw_legal_iff, h]
  simp [RuleSet.isTournament]

end Fab

end
