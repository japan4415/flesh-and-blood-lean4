module

public import Fab.Invariant.Step

/-!
# Combat Chain, LKI, Equipment Wear, and GSP invariants (M5)

Proves M5 theorems from `docs/roadmap.md`:
- **I11** (Combat Chain 7-step progression, Go Again +1 AP via live/LKI, Battleworn identical
  `ObjId` return & counter, Blade Break destruction, Dominate/Overpower hooks):
  `combatStep_chain_order`, `resolutionStep_grants_goAgain_lki`, `battleworn_preserves_objId`,
  `bladeBreak_destroys`, `dominate_blocks_second_hand_card`, `overpower_blocks_second_action`
- **I12a & I17** (GSP termination and fixed-point `Settled` before priority):
  `gameStateProcess_fixed_point`
- **I5** (Progress on `defendPick`): `progress_defendPick`
-/

@[expose] public section

namespace Fab

/-- **I11** (7-step progression): `CombatStep.next?` traverses strictly through all 7 steps
Layer → Attack → Defend → Reaction → Damage → Resolution → Close (CR 7.1-7.7). -/
theorem combatStep_chain_order :
    CombatStep.layer.next? = some .attack ∧
    CombatStep.attack.next? = some .defend ∧
    CombatStep.defend.next? = some .reaction ∧
    CombatStep.reaction.next? = some .damage ∧
    CombatStep.damage.next? = some .resolution ∧
    CombatStep.resolution.next? = some .close ∧
    CombatStep.close.next? = none := by
  decide

/-- **I11** (Go Again via LKI at Resolution Step) (CR 3.5.4b, 7.6.2): even when `link.attack = none`
(for example, after *Endless Arrow* or *Hurricane Technique* left the combat chain), if
`link.attackLki` had `Go Again`, it is allowed, and `goAgainGranted = false`, Resolution Step grants the attacker
exact +1 AP during their action phase. -/
theorem resolutionStep_grants_goAgain_lki {s s' : GameState} {atkId : ObjId} {rest : List Frame}
    {cc : CombatChain} {link : ChainLink} {older : List ChainLink} {es : List Event}
    (hp : s.pending = .combatStep .resolution atkId :: rest)
    (hcc : s.combat = some cc)
    (hlinks : cc.links = link :: older)
    (hga : link.attackLki.keywords.contains .goAgain = true)
    (habsent : link.attack.bind s.characteristics = none)
    (habilities : link.attack.any (attackAbilitiesLost s) = false)
    (hallowed : attackCannotGainGoAgain s link = false)
    (hnot : link.goAgainGranted = false)
    (hturn : s.active = some link.attacker)
    (hphase : s.phase = .actionPhase)
    (hm : microStep s = some (s', es)) :
    (s'.poolOf link.attacker).actionPoints = (s.poolOf link.attacker).actionPoints + 1 := by
  have hhas : linkHasKeyword s link .goAgain = true := by
    unfold linkHasKeyword linkHasKeywordBeforePowerComparison
    simp only [habsent, Option.map_none, Option.getD_none]
    rw [hga]
    simp [hallowed, habilities]
  unfold microStep at hm
  rw [hp] at hm
  dsimp only at hm
  rw [hcc] at hm
  simp only [CombatChain.activeLink?, hlinks, List.head?_cons, hhas, hnot, hturn, hphase, Bool.not_false,
    beq_self_eq_true, Bool.true_and, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, -⟩ := hm
  simp only [GameState.poolOf, GameState.setPool, Std.ExtTreeMap.getD_insert_self,
    AssetPool.addActionPoints]

/-- Conditional static Go Again recorded at chain entry remains available once the live attack
is absent, subject to current ability loss and restrictions on gaining Go Again (CR 3.5.4b, 7.6.2). -/
theorem linkHasGoAgain_of_conditionalEntry {s : GameState} {link : ChainLink}
    (hentry : link.conditionalGoAgainAtEntry = true)
    (habsent : link.attack.bind s.characteristics = none)
    (habilities : link.attack.any (attackAbilitiesLost s) = false)
    (hallowed : attackCannotGainGoAgain s link = false) :
    linkHasKeyword s link .goAgain = true := by
  simp [linkHasKeyword, linkHasKeywordBeforePowerComparison, hentry, habsent, habilities, hallowed]

/-- **I11** (Battleworn identical `ObjId` return and `-1{d}` counter) (CR 3.0.9, 7.7, 8.3.2):
a Battleworn equipment card on `Zone.combatChain` (without Blade Break or Temper) returns to its
armor zone on Close Step with the **exact same `ObjId`** and `minusDefenseCounters + 1`. -/
theorem battleworn_preserves_objId {s : GameState} {id : ObjId} {o : Object} {c : CardDef}
    {slot : EquipSlot}
    (hloc : s.locate id = some .combatChain)
    (ho : s.obj? id = some o)
    (hc : s.cardDefOf? id = some c)
    (hslot : c.equipSlot? = some slot)
    (hown : o.owner.n < s.playerCount)
    (hshared : isPalaceEvent s id = false)
    (hnbb : (equipmentWearKeywords s id c.front.keywords).contains .bladeBreak = false)
    (hntemp : (equipmentWearKeywords s id c.front.keywords).contains .temper = false)
    (hbw : (equipmentWearKeywords s id c.front.keywords).contains .battleworn = true) :
    let dst : Zone :=
      match slot with
      | .head => .player o.owner .head
      | .chest => .player o.owner .chest
      | .arms => .player o.owner .arms
      | .legs => .player o.owner .legs
    let (s', es) := applyEquipmentWear s id
    id ∈ s'.zone dst ∧
    es = [.moved id id .combatChain dst] ∧
    (s'.obj? id).map (·.minusDefenseCounters) = some (o.minusDefenseCounters + 1) := by
  unfold applyEquipmentWear
  rw [ho, hc]
  dsimp only
  simp only [hshared, hslot, hnbb, hntemp, hbw, Bool.false_eq_true, ↓reduceIte]
  let dst : Zone :=
    match slot with
    | .head => .player o.owner .head
    | .chest => .player o.owner .chest
    | .arms => .player o.owner .arms
    | .legs => .player o.owner .legs
  let s1 := updateSingleObject s id fun obj => obj.addCounterVal .minusOneDefense 1
  have ho_raw : s.objects[id.n]? = some o := ho
  have hs1_eq : s1 = { s with objects := s.objects.insert id.n (o.addCounterVal .minusOneDefense 1) } := by
    unfold s1 updateSingleObject
    rw [ho_raw]
  have hloc1 : s1.locate id = some .combatChain := by
    rw [hs1_eq]; exact hloc
  have ho1 : s1.obj? id = some (o.addCounterVal .minusOneDefense 1) := by
    rw [hs1_eq]
    simp [GameState.obj?]
  have hdst_arena : dst.isArena = true := by cases slot <;> rfl
  have hdst_valid : dst.Valid s1.playerCount := by
    have hc1 : s1.playerCount = s.playerCount := by rw [hs1_eq]; rfl
    rw [hc1]
    cases slot <;> exact Zone.valid_player hown _
  have hnorm : Zone.normalize (o.addCounterVal .minusOneDefense 1).owner dst = dst := by
    cases slot <;> rfl
  have hne : Zone.combatChain ≠ dst := by
    dsimp only [dst]
    cases slot <;> (intro h; cases h)
  have hnot_cross : Zone.crosses .combatChain dst = false := by
    unfold Zone.crosses
    rw [hdst_arena]
    rfl
  have hmove : moveObj s1 id dst .top false =
      some ((s1.setZone .combatChain ((s1.zone .combatChain).erase id)).setZone dst
        (id :: s1.zone dst), id) := by
    unfold moveObj
    rw [hloc1, ho1]
    dsimp only
    rw [hnorm]
    simp only [hne, false_or, hdst_valid, not_true_eq_false, ↓reduceIte, hnot_cross,
      Bool.false_eq_true, Pos.insert]
    cases slot <;> rfl
  have hremoval : replacesMoveWithRemoval s1 id dst = false := by
    unfold replacesMoveWithRemoval
    cases slot <;> cases s1.characteristics id <;> simp [dst, Zone.isArena, ZoneKind.isArena, Option.any]
  have hparams : ruleMoveParameters s1 id dst .top false = (dst, .top, false) := by
    cases slot <;> simp [dst, ruleMoveParameters, ho1, hremoval]
  cases slot <;> (
    dsimp only [dst]
    change
      let returned := match moveRuleObj s1 id dst .top false with
        | some (next, id') => (next, [Event.moved id id' .combatChain dst])
        | none => (s1, [])
      id ∈ returned.1.zone dst ∧
        returned.2 = [.moved id id .combatChain dst] ∧
        (returned.1.obj? id).map (·.minusDefenseCounters) = some (o.minusDefenseCounters + 1)
    dsimp only
    simp only [moveRuleObj, hparams]
    rw [hmove]
    dsimp only
    refine ⟨by simp [GameState.zone_setZone_self], rfl, ?_⟩
    change (s1.obj? id).map (·.minusDefenseCounters) = some (o.minusDefenseCounters + 1)
    rw [ho1]
    rfl
  )

/-- **I11** (Blade Break destruction) (CR 7.7, 8.3.3): a Blade Break equipment card on
`Zone.combatChain` moves to its owner's graveyard on Close Step if no effect redirects it. -/
theorem bladeBreak_destroys {s : GameState} {id : ObjId} {o : Object} {c : CardDef}
    (hloc : s.locate id = some .combatChain)
    (ho : s.obj? id = some o)
    (hc : s.cardDefOf? id = some c)
    (hown : o.owner.n < s.playerCount)
    (hshared : isPalaceEvent s id = false)
    (hbb : (equipmentWearKeywords s id c.front.keywords).contains .bladeBreak = true)
    (hnoReplacement : replacesGraveyardWithDeckBottom s id = false)
    (hnoBanishment : replacesGraveyardWithBanishment s id = false)
    (hnoRemoval : replacesMoveWithRemoval s id (.player o.owner .graveyard) = false) :
    let (s', _) := applyEquipmentWear s id
    (s'.zone (.player o.owner .graveyard)).length = (s.zone (.player o.owner .graveyard)).length + 1 := by
  unfold applyEquipmentWear
  rw [ho, hc]
  dsimp only
  rw [hbb]
  simp only [destroyedCardPlacement, hshared, Bool.false_eq_true, ↓reduceIte]
  have hval : (Zone.player o.owner .graveyard).Valid s.playerCount :=
    Zone.valid_player hown .graveyard
  have hnorm : Zone.normalize o.owner (.player o.owner .graveyard) = .player o.owner .graveyard := by
    simp [Zone.normalize, ZoneKind.isArena]
  have hne : Zone.combatChain ≠ .player o.owner .graveyard := by intro h; cases h
  have available : (moveObj s id (.player o.owner .graveyard) .top false).isSome = true := by
    unfold moveObj
    rw [hloc, ho]
    dsimp only
    rw [hnorm]
    simp only [hne, false_or, hval, not_true_eq_false, ↓reduceIte]
    split <;> rfl
  obtain ⟨⟨moved, movedId⟩, hm⟩ := Option.isSome_iff_exists.mp available
  obtain ⟨_, destination, spec, original, hobj, hdest⟩ := moveObj_spec_dst hm
  have owner := Option.some.inj (hobj.symm.trans ho)
  subst original
  rw [hnorm] at hdest
  subst destination
  have hmove : moveRuleObj s id (.player o.owner .graveyard) .top false =
      moveObj s id (.player o.owner .graveyard) .top false := by
    simp [moveRuleObj, ruleMoveParameters, ho, hnoReplacement, hnoBanishment, hnoRemoval]
  rw [hmove, hm]
  change (moved.zone (.player o.owner .graveyard)).length = _
  simpa only [Pos.insert, List.length_cons] using congrArg List.length spec.zone_dst

/-- **I11** (Dominate defense hook) (CR 8.3.4): while at least one card from hand is defending a
Dominate attack, no further card from hand may be declared in Defend Step. -/
theorem dominate_blocks_second_hand_card {s : GameState} {link : ChainLink}
    {p : PlayerId} {id : ObjId}
    (hhand : id ∈ s.zone (.player p .hand))
    (hdom : linkHasKeyword s link .dominate = true)
    (hcnt : 1 ≤ link.defendingFromHand.length) :
    canDefendWith s link p id = false := by
  have hc : id ∈ defendCandidateIds s p := by simp [defendCandidateIds, hhand]
  cases hf : s.objectFace? id <;> simp [canDefendWith, hc, hf, hhand, hdom, hcnt]

/-- **I11** (Overpower defense hook) (CR 8.3.26): once an Overpower attack has been defended by at
least 1 action card, no further action card may be declared in Defend Step. -/
theorem overpower_blocks_second_action {s : GameState} {link : ChainLink}
    {p : PlayerId} {id : ObjId} {face : CardFace}
    (hface : s.objectFace? id = some face)
    (hact : face.hasType .action = true)
    (hov : linkHasKeyword s link .overpower = true)
    (hcnt : 1 ≤ link.defendedActionCount) :
    canDefendWith s link p id = false := by
  simp [canDefendWith, hface, hact, hov, hcnt]

set_option maxHeartbeats 1800000 in
private theorem ruleMoveParameters_queueBookkeeping (s : GameState) (combat : Option CombatChain)
    (mirage : List ObjId) (thresholds : List (ObjId × Nat)) (phantasms : List (ObjId × ObjId))
    (pending : List Frame) (triggers : List PendingTrigger) (used : List (ObjId × Nat))
    (timestamp : Nat) (id : ObjId) (destination : Zone) :
    ruleMoveParameters
        { s with
          combat := combat.map (fun chain =>
            { chain with
              mirageDefenders := mirage
              defendedThresholds := thresholds
              phantasmDefenses := phantasms })
          pending := pending, pendingTriggers := triggers, triggeredThisTurn := used
          nextTimestamp := timestamp } id destination .top false =
      ruleMoveParameters { s with combat } id destination .top false := by
  let base := { s with combat }
  let queued : GameState := { base with
    combat := combat.map (fun (chain : CombatChain) =>
      { chain with
        mirageDefenders := mirage
        defendedThresholds := thresholds
        phantasmDefenses := phantasms })
    pending := pending, pendingTriggers := triggers, triggeredThisTurn := used
    nextTimestamp := timestamp }
  change ruleMoveParameters queued id destination .top false =
    ruleMoveParameters base id destination .top false
  have hobj : queued.obj? id = base.obj? id := rfl
  have hzone : queued.locate id = base.locate id := rfl
  have hface : queued.objectFace? id = base.objectFace? id := by
    cases combat <;> rfl
  have hfaceAll : ∀ other, queued.objectFace? other = base.objectFace? other := by
    intro other
    cases combat <;> rfl
  have hcore : queued.characteristicsBeforeAttackKeywordDenial id =
      base.characteristicsBeforeAttackKeywordDenial id := by
    cases combat <;>
      (have declared : queued.declaredCardDefOf? = base.declaredCardDefOf? := rfl
       have copied : queued.copiedObjectFace? = base.copiedObjectFace? := rfl
       have talents : queued.withPublicFaceUpTalents = base.withPublicFaceUpTalents := rfl
       have modular : queued.withModularSubtype = base.withModularSubtype := rfl
       have baseProperties : queued.withOwnedBasePropertyLoss = base.withOwnedBasePropertyLoss := rfl
       have staticFace : queued.propertyStaticFace = base.propertyStaticFace := rfl
       have keywords : queued.materialKeywords = base.materialKeywords := rfl
       have classes : queued.ownedCardHeroClassGrants = base.ownedCardHeroClassGrants := rfl
       have owned : queued.installedOwnedCardEffects = base.installedOwnedCardEffects := rfl
       have damageSource : queued.isAttackDamageSource = base.isAttackDamageSource := rfl
       have attacking : queued.isSourceAttacking = base.isSourceAttacking := rfl
       have defending : queued.isSourceDefending = base.isSourceDefending := rfl
       have arenaEffects : queued.arenaCombatEffects = base.arenaCombatEffects := rfl
       have boundPower : queued.boundPermanentPowerEffects = base.boundPermanentPowerEffects := rfl
       have basePower : queued.otherAttackBasePowerEffects = base.otherAttackBasePowerEffects := rfl
       have materials : queued.physicalMaterialEffects = base.physicalMaterialEffects := rfl
       have conditional : queued.conditionalSelfStaticEffects = base.conditionalSelfStaticEffects := rfl
       have supertypes : queued.chainAttackSupertypes = base.chainAttackSupertypes := rfl
       have names : queued.losesOwnedNames = base.losesOwnedNames := rfl
       have equipment : queued.installedEquipmentDefenseKeywords = base.installedEquipmentDefenseKeywords := rfl
       have endPhase : queued.ownedEndPhaseKeywordLosses = base.ownedEndPhaseKeywordLosses := rfl
       have goAgain : queued.ownedCardGoAgainDenied = base.ownedCardGoAgainDenied := rfl
       have actionPhase : queued.hasActionPhaseEffect = base.hasActionPhaseEffect := rfl
       have gained : queued.gainedChainAbilities = base.gainedChainAbilities := rfl
       have defenseRestrictions : queued.defendingDefenseRestrictions = base.defendingDefenseRestrictions := rfl
       have publicFace : queued.hasPublicFace = base.hasPublicFace := rfl
       have printedPower : queued.printedPowerGainBonus = base.printedPowerGainBonus := rfl
       have suppressed : queued.suppressesOwnedNonEquipmentAbilities = base.suppressesOwnedNonEquipmentAbilities := rfl
       have noActionGoAgain : queued.nonAttackActionGoAgainDenied = base.nonAttackActionGoAgainDenied := rfl
       have arena : activationArenaZones queued = activationArenaZones base := rfl
       have zones : queued.zone = base.zone := rfl
       have effects : queued.activeEffects = base.activeEffects := rfl
       have turn : queued.turn = base.turn := rfl
       have phase : queued.phase = base.phase := rfl
       have active : queued.active = base.active := rfl
       have config : queued.config = base.config := rfl
       have powerBonuses : queued.continuousPowerGainBonuses = base.continuousPowerGainBonuses := rfl
       have activeLink : queued.combat.bind CombatChain.activeLink? = base.combat.bind CombatChain.activeLink? := rfl
       have attackLink (attack : ObjId) :
           (queued.combat.bind fun chain => chain.links.find? (fun link => link.attack == some attack)) =
             (base.combat.bind fun chain => chain.links.find? (fun link => link.attack == some attack)) := rfl
       unfold GameState.characteristicsBeforeAttackKeywordDenial
       simp only [hobj, declared, copied, talents, modular, baseProperties, staticFace, keywords, classes,
         owned, damageSource, attacking, defending, arenaEffects, boundPower, basePower, materials,
         conditional, supertypes, names, equipment, endPhase, goAgain, actionPhase, gained,
         defenseRestrictions, publicFace, printedPower, suppressed, noActionGoAgain, arena, zones, effects,
         turn, phase, active, config, powerBonuses, activeLink, attackLink])
  have hactive : queued.combat.any (fun chain => chain.links.any (·.attack == some id)) =
      base.combat.any (fun chain => chain.links.any (·.attack == some id)) := by
    cases combat <;> rfl
  have hdenied : queued.attackKeywordDenied = base.attackKeywordDenied := rfl
  have hchars : queued.characteristics id = base.characteristics id := by
    unfold GameState.characteristics
    rw [hcore, hactive, hdenied, show queued.attackObjectKeywordDenials id =
      base.attackObjectKeywordDenials id from rfl]
  simp only [ruleMoveParameters, replacesMoveWithRemoval, replacesGraveyardWithDeckBottom,
    replacesGraveyardWithBanishment, soulEntryDestination, hobj, hzone, hface, hfaceAll, hchars] <;> rfl

private theorem moveObj_isNone_congr {a b : GameState} (id : ObjId) (dst : Zone) (pos : Pos)
    (fd : Bool) (location : a.locate id = b.locate id) (object : a.obj? id = b.obj? id)
    (players : a.playerCount = b.playerCount) :
    (moveObj a id dst pos fd).isNone = (moveObj b id dst pos fd).isNone := by
  unfold moveObj
  rw [location, object]
  cases b.locate id with
  | none => rfl
  | some src =>
    cases b.obj? id with
    | none => rfl
    | some obj =>
      dsimp only
      rw [players]
      split
      · rfl
      · split <;> rfl

set_option maxHeartbeats 1600000 in
private theorem gameStateProcess_bookkeeping_fixedPoint (before t : GameState)
    (events : List Event) (rest : List Frame) (hfp : gspStep t = none) :
    let deaths := queueCardTriggers t (allyDeathTriggers before t events ++ events.flatMap (graveyardEntryTriggers t none))
    let queued := queueCombatStateTriggers deaths
    let flush := if before.pendingTriggers.length < queued.pendingTriggers.length then [Frame.flushTriggers] else []
    let pending := if t.result.isSome then [] else flush ++ rest
    gspStep { t with
      combat := queued.combat
      pendingTriggers := queued.pendingTriggers
      triggeredThisTurn := queued.triggeredThisTurn
      nextTimestamp := queued.nextTimestamp
      pending } = none := by
  intro deaths queued flush pending
  let mirage := (t.combat.map (mirageDefenders deaths)).getD []
  let active := (t.combat.map (defendedThresholdTriggers deaths)).getD []
  let thresholds := active.map (fun candidate => (candidate.1.source, candidate.1.abilityIdx))
  let phantasms := (t.combat.map (phantasmDefenses deaths)).getD []
  let ready : GameState := { t with
    combat := t.combat.map (fun (chain : CombatChain) =>
      { chain with
        mirageDefenders := mirage
        defendedThresholds := thresholds
        phantasmDefenses := phantasms })
    pendingTriggers := queued.pendingTriggers
    triggeredThisTurn := queued.triggeredThisTurn
    nextTimestamp := queued.nextTimestamp
    pending := pending }
  change gspStep ready = none
  have hcd : (checkHeroDefeat ready).result = (checkHeroDefeat t).result := by
    have samePlayers (combat : Option CombatChain) :
        livingPlayers { ready with combat := combat.map (fun chain =>
          { chain with
            mirageDefenders := mirage
            defendedThresholds := thresholds
            phantasmDefenses := phantasms }) } =
        livingPlayers { t with combat } := by
      cases combat <;> rfl
    have hlp : livingPlayers ready = livingPlayers t := samePlayers t.combat
    have hresult : ready.result = t.result := rfl
    unfold checkHeroDefeat
    rw [hresult, hlp]
    cases existing : t.result with
    | some result => simp only [Option.isSome_some, ↓reduceIte, hresult, existing]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases livingPlayers t with
      | nil => rfl
      | cons player others =>
        cases others with
        | nil => rfl
        | cons _ _ => simp only [hresult, existing]
  have hresult : ready.result = t.result := rfl
  unfold gspStep at hfp ⊢
  rw [hresult, hcd]
  split at hfp
  · cases hfp
  · rename_i hnd
    have hnonArena : nonArenaNonPhys ready = nonArenaNonPhys t := rfl
    have clearBookkeeping (combat : Option CombatChain) :
        gspPermanentsToClear { ready with combat := combat.map (fun chain =>
          { chain with
            mirageDefenders := mirage
            defendedThresholds := thresholds
            phantasmDefenses := phantasms }) } =
        gspPermanentsToClear { t with combat } := by
      cases combat <;> rfl
    have hclear : gspPermanentsToClear ready = gspPermanentsToClear t := clearBookkeeping t.combat
    simp only [hnd, Bool.false_eq_true, ↓reduceIte, hnonArena, hclear]
    change (match nonArenaNonPhys t with
      | id :: _ => some (removeNonPhysObj ready id)
      | [] =>
        match gspPermanentsToClear t with
        | id :: _ =>
          match t.obj? id with
          | some o =>
            if !o.kind.isCard then some (removeNonPhysObj ready id)
            else
              match moveRuleObj ready id (.player o.owner .graveyard) .top false with
              | some (s', _) => some s'
              | none => none
          | none => none
        | [] => none) = none
    cases hna : nonArenaNonPhys t with
    | cons _ _ => rw [hna] at hfp; cases hfp
    | nil =>
      rw [hna] at hfp
      dsimp only at hfp ⊢
      cases hda : gspPermanentsToClear t with
      | nil => rfl
      | cons id _ =>
        rw [hda] at hfp
        dsimp only at hfp ⊢
        cases ho : t.obj? id with
        | none => rfl
        | some o =>
          rw [ho] at hfp
          dsimp only at hfp ⊢
          split at hfp
          · cases hfp
          · rename_i hphys
            simp only [hphys]
            have hm_none : moveRuleObj t id (.player o.owner .graveyard) .top false = none := by
              cases hmt : moveRuleObj t id (.player o.owner .graveyard) .top false with
              | none => rfl
              | some _ => rw [hmt] at hfp; cases hfp
            have hm_eq : (moveRuleObj ready id (.player o.owner .graveyard) .top false).isNone =
                (moveRuleObj t id (.player o.owner .graveyard) .top false).isNone := by
              have hargs : ruleMoveParameters ready id (.player o.owner .graveyard) .top false =
                  ruleMoveParameters t id (.player o.owner .graveyard) .top false :=
                ruleMoveParameters_queueBookkeeping t t.combat mirage thresholds phantasms pending
                  queued.pendingTriggers queued.triggeredThisTurn queued.nextTimestamp id
                  (.player o.owner .graveyard)
              have hloc' : ready.locate id = t.locate id := rfl
              have ho' : ready.obj? id = t.obj? id := rfl
              have hpc' : ready.playerCount = t.playerCount := rfl
              unfold moveRuleObj
              rw [hargs]
              exact moveObj_isNone_congr id _ _ _ hloc' ho' hpc'
            rw [hm_none] at hm_eq
            cases hm : moveRuleObj ready id (.player o.owner .graveyard) .top false with
            | none => rfl
            | some _ => rw [hm] at hm_eq; simp at hm_eq

attribute [local irreducible] gspRun clearOrphanedSubcards processGameStateWithDeaths

set_option maxHeartbeats 2000000 in
/-- **I12a + I17**: stepping a `.gameStateProcess` frame always reaches a GSP fixed point
(`gspStep s' = none`). -/
theorem gameStateProcess_fixed_point {s s' : GameState} {rest : List Frame} {es : List Event}
    (hwf : s.WF)
    (hp : s.pending = .gameStateProcess :: rest)
    (hm : microStep s = some (s', es)) :
    gspStep s' = none := by
  unfold microStep at hm
  rw [hp] at hm
  let processed := processGameStateWithDeaths s
  let flush := if s.pendingTriggers.length < processed.pendingTriggers.length then [Frame.flushTriggers] else []
  let final : GameState := { processed with pending := if processed.result.isSome then [] else flush ++ rest }
  have hfinal : final = s' := congrArg Prod.fst (Option.some.inj hm)
  rw [← hfinal]
  let surviving := settleDefeatedUpfPlayers s
  let cleared := clearOrphanedSubcards surviving
  have hClear : cleared.1.WF := by
    unfold cleared clearOrphanedSubcards
    exact moveManyObjs_wf (.player ⟨0⟩ .graveyard) .top false (orphanedSubcards surviving)
      (settleDefeatedUpfPlayers_wf hwf)
  let settled := gspRun cleared.1
  let events := cleared.2 ++ (gspRunWithMoves cleared.1).2
  let deaths := queueCardTriggers settled (allyDeathTriggers s settled events ++
    events.flatMap (graveyardEntryTriggers settled none))
  let queued := queueCombatStateTriggers deaths
  have hprocessed : processed = { settled with
    combat := queued.combat
    pendingTriggers := queued.pendingTriggers
    triggeredThisTurn := queued.triggeredThisTurn
    nextTimestamp := queued.nextTimestamp } := by
    unfold processed processGameStateWithDeaths
    simp only [gspRunWithMoves_state] <;> rfl
  have hFixed : gspStep settled = none := gspRun_fixed_point (s := cleared.1) hClear
  dsimp only [final, flush]
  rw [hprocessed]
  exact gameStateProcess_bookkeeping_fixedPoint s settled events rest hFixed

attribute [local semireducible] gspRun clearOrphanedSubcards processGameStateWithDeaths

/-- **I5** (Progress on `defendPick`): the defender can either declare a defender or finish. -/
theorem progress_defendPick {s : GameState} {defender : PlayerId} {rest : List Frame}
    (hres : s.result = none)
    (hp : s.pending = .defendPick defender :: rest) :
    ∃ a ∈ legalActions s, a.kind ≠ .concede := by
  cases hdone : (defendingOptions s defender).2 with
  | true =>
    refine ⟨⟨.player defender, .defendDone⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp, hdone])⟩, rfl⟩
  | false =>
    obtain ⟨id, hid⟩ := defendingOptions_has_choice hdone
    refine ⟨⟨.player defender, .defendCard id⟩, ?_, by simp⟩
    rw [legalActions_iff]
    exact ⟨⟨hres, Or.inl (by simp [LegalFrame, hp, hid])⟩, rfl⟩

end Fab

end
