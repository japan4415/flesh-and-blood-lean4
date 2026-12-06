module

public import Fab.Core.Property
public import Fab.Core.Ids
public import Fab.State.Zone
public import Fab.State.Combat
public import Fab.Core.Keyword
public import Fab.Card.IR.Filter

/-!
# 4-Stage Replacement Effects & Arcane Prevention (CR 6.4-6.5, 8.3)

Implements the Comprehensive Rules 4-stage replacement-effect pipeline and damage prevention
mechanics:
1. **Stage A (`selfOrIdentity`)**: Self-replacement and identity-replacement (CR 6.4.10a, 6.4.10b).
2. **Stage B (`standard`)**: Standard replacement effects such as moving to deck bottom instead of
   graveyard or draw replacements (CR 6.4.10c).
3. **Stage C (`prevention`)**: Damage prevention effects — **Ward X** (mandatory self-destruction)
   (CR 8.3.21), **Arcane Barrier X** (optional arcane-only resource payment) (CR 8.3.1),
   **Spellvoid X** (optional arcane-only self-destruction) (CR 8.3.11), **Quell X** (optional
   resource payment + end-of-chain destruction) (CR 8.3.19), and **Shielding Prevention**
   (CR 6.4.10d).
4. **Stage D (`outcome`)**: Outcome-replacement effects applied after event resolution (CR 6.4.10e).

Enforces:
- **At-most-once rule (CR 6.4.5)**: no replacement effect applies more than once to the same event.
- **Affected-player ordering (CR 6.5.1)**: when multiple effects compete within a stage, the
  affected player's choice order determines which applies first.
- **L5**: independent relational specification `ReplacementStageSpec`, soundness
  (`applyReplacementPipeline_matches_spec`), and uniqueness (`ReplacementStageSpec.unique`).
-/

@[expose] public section

namespace Fab

/-- A proposed event passing through the 4-stage replacement pipeline (CR 1.9, 6.4). -/
inductive ProposedEvent where
  /-- Proposed damage of `kind` to `target` for `amount` points (CR 8.5.3). -/
  | damage (target : PlayerId) (kind : DamageKind) (amount : Nat) (outcomeTag : Nat := 0)
  /-- Proposed zone movement of `obj` owned by `owner` from `src` to `dst`. -/
  | moveToZone (obj : ObjId) (owner : PlayerId) (src dst : Zone) (faceDown : Bool := false)
  /-- Proposed draw of `count` cards by `player`. -/
  | drawCard (player : PlayerId) (count : Nat)
  /-- Proposed outcome of a Clash or comparable contest (CR 6.4.10e). -/
  | clashOutcome (winner : Option PlayerId) (outcomeTag : Nat := 0)
deriving DecidableEq, Repr

/-- What transformation a replacement or prevention effect performs on a matching event (CR 6.4). -/
inductive ReplacementAction where
  /-- Stage A: modify damage amount by `delta` (clamped at 0). -/
  | modifyDamage (delta : Int)
  /-- Stage B: increase the next arcane damage event controlled by the effect's player (CR 8.5.47). -/
  | ampDamage (amount : Nat)
  /-- Stage B: increase an arcane damage event produced by one specific card (CR 6.4.8). -/
  | increaseCardArcaneDamage (card : ObjId) (amount : Nat)
  /-- Stage B: replace this controller's next positive, smaller damage amount. -/
  | raiseSmallDamage (minimum : Nat)
  /-- Replace physical damage with destroying one selected defending equipment. -/
  | shatterEquipment (equipment : Option ObjId := none)
  /-- Stage B: redirect a zone move destined for `watchDst` to `newDst` with facing `faceDown`. -/
  | redirectZone (watchDst newDst : Zone) (faceDown : Bool)
  /-- Stage B: replace a draw event with gaining `gain` life instead. -/
  | replaceDrawWithLife (gain : Nat)
  /-- Stage C (mandatory): Ward X — destroy source permanent and prevent up to `amt` damage of
  any kind (CR 8.3.21). -/
  | wardPrevent (amt : Nat)
  /-- Stage C (optional): banish the source to prevent part of this damage event. -/
  | banishPrevent (amt : Nat)
  /-- Stage C (optional): discard one of `candidates` to prevent up to `amount` damage and draw. -/
  | discardInstantPrevent (amount : Nat) (candidates : List ObjId := [])
  /-- Stage C (optional): Arcane Barrier X — pay `amt` `{r}` to prevent up to `amt` arcane
  damage (CR 8.3.1). -/
  | arcaneBarrierPrevent (amt : Nat)
  /-- Optional Arcane Barrier whose resource cost is declared when applying it. -/
  | variableArcaneBarrierPrevent
  /-- Stage C (optional): Spellvoid X — destroy source equipment to prevent up to `amt` arcane
  damage (CR 8.3.11). -/
  | spellvoidPrevent (amt : Nat)
  /-- Spellvoid whose amount is determined from controlled equipment when applied. -/
  | spellvoidByEquipmentNamePrevent (words : String)
  /-- Stage C (optional): destroy a Resist source to prevent damage from the matching hero (CR 8.3.47). -/
  | resistPrevent (amt : Nat)
  /-- Stage C (optional): Quell X — pay `amt` `{r}` to prevent up to `amt` damage of any kind and
  mark source for destruction (CR 8.3.19). -/
  | quellPrevent (amt : Nat)
  /-- Stage C: prevent the next `amt` points of damage (CR 6.4.10a). -/
  | shieldPrevent (amt : Nat) (onlyKind : Option DamageKind := none)
  /-- Stage C: prevent up to `amt` damage from one eligible event (CR 6.4.10i). -/
  | fixedPrevent (amt : Nat) (onlyKind : Option DamageKind := none)
  /-- Prevent all remaining damage of this event (CR 6.4.10b). -/
  | fixedPreventAll
  /-- Prevent lethal damage by banishing one candidate from the affected hero's hand or arsenal. -/
  | lethalDamageHeldCardShield (name : String) (life : Int := 0) (candidates : List ObjId := [])
  /-- Redirect this event to another hero and prevent part of the redirected damage. -/
  | redirectDamageToHero (hero : PlayerId) (prevent : Nat)
  /-- Prevent damage from an exact Ally for the turn. Positive prevention banishes a Shadow Ally. -/
  | preventAllFromAlly (ally : ObjId)
  /-- Fixed prevention with an application limit for the source's current turn. -/
  | firstDamagePrevent (amt : Nat)
  /-- Mandatory prevention of an exact amount of damage. -/
  | exactPrevent (amount : Nat)
  /-- Prevent all damage from the next event that is no larger than this amount. -/
  | boundedPrevent (maximum : Nat)
  /-- Remove up to the incoming damage amount of one kind of counter from the source. -/
  | counterPrevent (kind : CounterKind) (available : Nat)
  /-- Remove one counter from this exact permanent to prevent one point of arcane damage. -/
  | controlledCounterPrevent (card : ObjId) (kind : CounterKind) (available : Nat) (abilityIndex : Nat)
  /-- Banish a soul card for one prevention and mark the equipment to be destroyed. -/
  | soulCardPrevent (card : ObjId) (abilityIndex : Nat)
  /-- The soul payment is required even when the resulting prevention is forbidden. -/
  | mandatorySoulCardPrevent (card : ObjId) (abilityIndex : Nat)
  /-- Destroy one eligible permanent per point of incoming damage. -/
  | permanentPrevent (candidates : List ObjId)
  /-- Reduce the capacity of the next prevention effect applied to physical damage. -/
  | reduceNextPhysicalPrevention (amount : Nat)
  /-- Stage D: replace an event's outcome tag (CR 6.4.10e). -/
  | replaceOutcome (newTag : Nat)
deriving DecidableEq, Repr

/-- An active replacement or prevention effect watching proposed events (CR 6.4). -/
structure ReplacementEffect where
  /-- Unique effect identifier enforcing the at-most-once rule (CR 6.4.5). -/
  id : Nat
  /-- Source object generating this replacement/prevention effect. -/
  source : ObjId
  /-- Controller of this replacement/prevention effect. -/
  controller : PlayerId
  /-- Which of the 4 stages this effect applies in (CR 6.4.10). -/
  stage : ReplacementStage
  /-- The replacement or prevention action performed. -/
  action : ReplacementAction
  /-- Whether the affected player may decline this effect; Ward is always mandatory (CR 8.3.21). -/
  optional : Bool := false
  /-- For a shield, the maximum it can prevent on any one damage event. -/
  shieldMaximumPerEvent : Option Nat := none
  /-- For a source-specific shield, the exact card whose damage it can prevent. -/
  onlyDamageSource : Option ObjId := none
  /-- Source characteristics required by a prevention effect. -/
  onlyMatchingDamageSource : Option CardFilter := none
  /-- Additional living recipients protected by the same one-use effect as the hero. -/
  additionalLivingRecipients : Option CardFilter := none
  /-- A Ward amount that follows the controller's pitch history while prevention is in progress. -/
  wardPitchCount : Option (CardFilter × Nat) := none
  /-- One token for the controller of the effect after its first positive prevention. -/
  rewardToken : Option (PlayerId × CardId) := none
  /-- The fixed counter payment, when one counter can prevent multiple points of damage. -/
  counterPayment : Option Nat := none
  /-- The effect that will award this token was generated by an action card. -/
  rewardFromActionCard : Bool := false
deriving DecidableEq, Repr

/-- Whether `e` is mandatory; Ward is always mandatory even if `optional` were set (CR 8.3.21). -/
def ReplacementEffect.isMandatory (e : ReplacementEffect) : Bool :=
  match e.action with
  | .wardPrevent _ => true
  | _ => !e.optional

/-- Prepared arcane damage and the counter shield, if any, used by a living arena target. -/
structure PreparedLivingDamage where
  /-- The exact living object whose life will change. -/
  target : ObjId
  /-- The target's controller when the damage was prepared. -/
  controller : PlayerId
  /-- Final damage after replacement effects. -/
  amount : Nat
  /-- Counter to remove from the target if it spent a shield. -/
  shield : Option CounterKind := none
  /-- Prevention effects that may banish the damage source before life changes. -/
  allySourcePreventions : List (PlayerId × ObjId) := []
deriving DecidableEq, Repr

/-- Per-target damage for one multi-target combat attack pending one shared GSP (CR 7.5.2c). -/
structure CombatDamageSequence where
  /-- Targets and damage packets still to be processed, in combat order. -/
  remaining : List (AttackTarget × Nat)
  /-- Damage already applied, in the order it was dealt. -/
  dealt : List (AttackTarget × Nat) := []
  /-- Whether the damage from this attack can be prevented. -/
  preventable : Bool := true
deriving DecidableEq, Repr

/-- Damage to multiple living recipients whose life totals change together (CR 4.5.4a). -/
structure DamageBatch where
  /-- Player controlling the effect that initiated the batch. -/
  controller : PlayerId
  /-- Source of the effect credited with the resulting damage. -/
  source : ObjId
  /-- Targets whose proposed damage still needs to pass through replacement effects. -/
  remaining : List (PlayerId × Nat)
  /-- Final damage amounts waiting for simultaneous application. -/
  settled : List (PlayerId × Nat) := []
  /-- Living targets to prepare after the hero's replacement choices. -/
  livingRemaining : List (ObjId × Nat) := []
  /-- Living targets prepared before the hero's replacement choices. -/
  livingSettled : List PreparedLivingDamage := []
  /-- All living targets precede hero targets when an Ally was selected to go first. -/
  livingFirst : Bool := false
  /-- Damage kind shared by the hero and permanent recipients. -/
  kind : DamageKind := .arcane
  /-- Continue the remaining targets of the same attack if this is a combat damage packet. -/
  combatSequence : Option CombatDamageSequence := none
deriving DecidableEq, Repr

/-- State threaded through the 4-stage replacement pipeline (CR 6.4-6.5). -/
structure ReplacementState where
  /-- Current (possibly modified) proposed event. -/
  event : ProposedEvent
  /-- IDs of replacement effects already applied to this event for at-most-once (CR 6.4.5). -/
  usedIds : List Nat := []
  /-- Remaining amounts of damage shields used in this event (CR 6.4.10a). -/
  shieldRemainders : List (Nat × Nat) := []
  /-- Unused modifiers waiting for this turn's next prevention of physical damage. -/
  preventionReductions : List (Nat × Nat) := []
  /-- One-shot reduction effects consumed during this event. -/
  usedPreventionReductions : List Nat := []
  /-- Shield IDs that actually prevented damage and spent a one-time reward. -/
  usedShieldRewards : List Nat := []
  /-- Token creation due to prevention that actually reduced the proposed damage. -/
  preventionRewards : List (PlayerId × CardId × Bool) := []
  /-- Final token counts selected for reward sub-events during prevention. -/
  preventionRewardCounts : List (Nat × Nat) := []
  /-- Objects that actually prevented arcane damage for this event, in application order. -/
  arcanePreventions : List (ObjId × Nat) := []
  /-- Counters that paid for prevention, committed before damage is dealt. -/
  counterRemovals : List (ObjId × CounterKind × Nat) := []
  /-- Printed payment abilities used on this event, independent of the cards chosen to pay. -/
  paidPreventionAbilities : List (ObjId × Nat) := []
  /-- Sources destroyed as part of Ward / Spellvoid prevention (CR 8.3.11, 8.3.21). -/
  destroyedSources : List ObjId := []
  /-- Sources banished in exchange for prevention before the damage is dealt. -/
  banishedSources : List ObjId := []
  /-- The exact Ally sources from which these players prevented positive damage. -/
  allySourcePreventions : List (PlayerId × ObjId) := []
  /-- Sources whose first-damage prevention has applied to this event. -/
  firstDamagePreventions : List ObjId := []
  /-- Equipment marked for destruction at the end phase after paying a prevention cost. -/
  quellMarked : List ObjId := []
  /-- Remaining resource points `{r}` available to pay Arcane Barrier / Quell costs. -/
  availResources : Nat := 0
  /-- Total resource points `{r}` spent on prevention costs. -/
  resourcesPaid : Nat := 0
  /-- Life gained from draw-replacement effects. -/
  lifeGained : Nat := 0
  /-- Controller and source object of a proposed damage event, preserved through prevention. -/
  damageSource : Option (PlayerId × ObjId) := none
  /-- An independently flicked dagger and its printed follow-up, carried through prevention. -/
  daggerFlick : Option DaggerFlickOutcome := none
  /-- Whether prevention can reduce this event's damage (CR 6.4.10h). -/
  damagePreventable : Bool := true
  /-- Whether the source and damage kind allow prevention independently of the recipient. -/
  inherentlyPreventable : Bool := true
  /-- Recipients whose public prevention effects were already inventoried for this event. -/
  preventionRecipients : List PlayerId := []
  /-- The incoming damage was positive before applying replacements. -/
  positiveDamageProposed : Bool := false
  /-- Deferred life changes when this is part of simultaneous damage. -/
  batch : Option DamageBatch := none
  /-- The public non-hero card taking damage, when the affected player is its controller. -/
  livingTarget : Option ObjId := none
  /-- Hand cards discarded as part of optional prevention. -/
  discardedCards : List ObjId := []
  /-- Draws scheduled as a prevention reward. -/
  preventionDraws : List (PlayerId × Nat) := []
deriving DecidableEq, Repr

/-- A source already paid as part of this damage event cannot pay again. -/
def ReplacementState.preventionSourceAvailable (st : ReplacementState) (source : ObjId) : Bool :=
  !st.destroyedSources.contains source && !st.banishedSources.contains source

/-- Permanents that have not already been spent on this damage event. -/
def ReplacementState.availablePreventionPermanents (st : ReplacementState)
    (candidates : List ObjId) : List ObjId :=
  candidates.filter st.preventionSourceAvailable

/-- Whether replacement effect `e` is currently eligible to apply to `st` at `stage`
(CR 6.4.5, 6.4.10). -/
def ReplacementEffect.eligible (e : ReplacementEffect) (stage : ReplacementStage)
    (st : ReplacementState) : Bool :=
  e.stage == stage &&
  !(st.usedIds.contains e.id) &&
  match e.action, st.event with
  | .modifyDamage _, .damage _ _ amt _ => decide (0 < amt)
  | .ampDamage _, .damage _ .arcane damage _ =>
    st.damageSource.any (fun origin => origin.1 == e.controller) && decide (0 < damage)
  | .increaseCardArcaneDamage card _, .damage _ .arcane damage _ =>
    st.damageSource.any (fun origin => origin.2 == card) && decide (0 < damage)
  | .raiseSmallDamage minimum, .damage _ _ damage _ =>
    st.damageSource.any (fun origin => origin.1 == e.controller) && decide (0 < damage ∧ damage < minimum)
  | .shatterEquipment (some _), .damage _ .physical damage _ => decide (0 < damage)
  | .redirectZone watchDst _ _, .moveToZone _ _ _ dst _ => dst == watchDst
  | .replaceDrawWithLife _, .drawCard _ cnt => decide (0 < cnt)
  | .wardPrevent _, .damage target _ amt _ | .banishPrevent _, .damage target _ amt _ =>
    e.controller == target && st.preventionSourceAvailable e.source && decide (0 < amt)
  | .discardInstantPrevent _ candidates, .damage target _ amt _ =>
    e.controller == target && st.preventionSourceAvailable e.source && decide (0 < amt) &&
      !(st.availablePreventionPermanents candidates).isEmpty &&
      st.damageSource.any fun origin => origin.1 != e.controller
  | .arcaneBarrierPrevent amt, .damage target .arcane dmg _ =>
    e.controller == target && st.preventionSourceAvailable e.source &&
      decide (0 < dmg) && decide (amt ≤ st.availResources)
  | .variableArcaneBarrierPrevent, .damage target .arcane dmg _ =>
    e.controller == target && st.preventionSourceAvailable e.source && decide (0 < dmg)
  | .arcaneBarrierPrevent _, _ | .variableArcaneBarrierPrevent, _ => false
  | .spellvoidPrevent _, .damage target .arcane dmg _
  | .spellvoidByEquipmentNamePrevent _, .damage target .arcane dmg _ =>
    e.controller == target && st.preventionSourceAvailable e.source && decide (0 < dmg)
  | .spellvoidPrevent _, _ | .spellvoidByEquipmentNamePrevent _, _ => false
  | .resistPrevent _, .damage target _ dmg _ =>
    e.controller == target && st.preventionSourceAvailable e.source && decide (0 < dmg)
  | .quellPrevent amt, .damage target _ dmg _ =>
    e.controller == target && st.preventionSourceAvailable e.source &&
      decide (0 < dmg) && decide (amt ≤ st.availResources)
  | .shieldPrevent _ onlyKind, .damage target kind dmg _ =>
    e.controller == target && decide (0 < dmg) && onlyKind.all (· == kind)
  | .fixedPrevent _ onlyKind, .damage target kind dmg _ =>
    e.controller == target && decide (0 < dmg) && onlyKind.all (· == kind)
      && (e.additionalLivingRecipients.isNone || st.damagePreventable)
  | .firstDamagePrevent _, .damage target _ dmg _ =>
    e.controller == target && st.preventionSourceAvailable e.source && decide (0 < dmg)
  | .fixedPreventAll, .damage target _ dmg _ =>
    e.controller == target && decide (0 < dmg)
  | .lethalDamageHeldCardShield _ life candidates, .damage target _ dmg _ =>
    e.controller == target && st.livingTarget.isNone && decide (0 < life ∧ life ≤ Int.ofNat dmg) &&
      !(st.availablePreventionPermanents candidates).isEmpty
  | .redirectDamageToHero hero _, .damage target _ dmg _ =>
    e.controller == target && hero != target && decide (0 < dmg)
  | .preventAllFromAlly _, .damage _ _ dmg _ =>
    st.damagePreventable && decide (0 < dmg)
  | .exactPrevent (amount + 1), .damage target _ dmg _ =>
    e.controller == target && dmg == amount + 1 && st.preventionSourceAvailable e.source
  | .boundedPrevent maximum, .damage target _ dmg _ =>
    e.controller == target && decide (0 < dmg ∧ dmg ≤ maximum)
  | .counterPrevent _ available, .damage target _ dmg _ =>
    e.controller == target && st.preventionSourceAvailable e.source && decide (0 < min available dmg)
  | .controlledCounterPrevent card kind available index, .damage target .arcane dmg _ =>
    let spent := (st.counterRemovals.filterMap fun (id, counter, count) =>
      if id == card && counter == kind then some count else none).sum
    e.controller == target && st.preventionSourceAvailable e.source &&
      st.preventionSourceAvailable card && !st.paidPreventionAbilities.contains (e.source, index) &&
      decide (0 < dmg && spent < available)
  | .soulCardPrevent card index, .damage target _ dmg _
  | .mandatorySoulCardPrevent card index, .damage target _ dmg _ =>
    e.controller == target && st.preventionSourceAvailable e.source &&
      st.preventionSourceAvailable card && !st.paidPreventionAbilities.contains (e.source, index) &&
      decide (0 < dmg)
  | .permanentPrevent candidates, .damage target _ dmg _ =>
    e.controller == target && st.preventionSourceAvailable e.source &&
      decide (0 < dmg) && !(st.availablePreventionPermanents candidates).isEmpty
  | .replaceOutcome _, .damage _ _ _ _ => true
  | .replaceOutcome _, .clashOutcome _ _ => true
  | _, _ => false

/-- Collect the effects that can modify prevention, independently of the affected hero. -/
def ReplacementState.armPreventionReductions (st : ReplacementState)
    (effects : List ReplacementEffect) : ReplacementState :=
  match st.event with
  | .damage _ .physical _ _ =>
    { st with preventionReductions := effects.filterMap fun effect =>
        match effect.action with
        | .reduceNextPhysicalPrevention (amount + 1) => some (effect.id, amount + 1)
        | _ => none }
  | _ => st

/-- Apply pending reductions to the capacity of an otherwise applicable prevention effect. -/
def ReplacementState.reducePrevention (st : ReplacementState) (capacity : Nat) :
    ReplacementState × Nat :=
  if !st.damagePreventable || capacity == 0 || st.preventionReductions.isEmpty then (st, capacity)
  else
    let (reduced, used) := st.preventionReductions.foldl (fun (remaining, ids) (id, amount) =>
      if remaining == 0 then (0, ids) else (remaining - amount, id :: ids)) (capacity, [])
    ({ st with
      usedPreventionReductions := used ++ st.usedPreventionReductions
      preventionReductions := st.preventionReductions.filter (fun (id, _) => !used.contains id) }, reduced)

@[simp] theorem ReplacementState.reducePrevention_usedIds (st : ReplacementState) (capacity : Nat) :
    (st.reducePrevention capacity).1.usedIds = st.usedIds := by
  unfold reducePrevention
  split <;> rfl

/-- Compute a replacement before reporting its prevented arcane damage. -/
def performOneReplacement (st : ReplacementState) (e : ReplacementEffect) : ReplacementState :=
  let stUsed := { st with usedIds := e.id :: st.usedIds }
  let remaining (damage amount : Nat) := if st.damagePreventable then damage - amount else damage
  let rewards (damage amount : Nat) :=
    if remaining damage amount < damage then
      st.preventionRewards ++ e.rewardToken.toList.map (fun (player, token) => (player, token, e.rewardFromActionCard))
    else st.preventionRewards
  match e.action, st.event with
  | .modifyDamage delta, .damage target kind amt tag =>
    { stUsed with event := .damage target kind (clampNonNeg (Int.ofNat amt + delta)) tag }
  | .ampDamage amount, .damage target .arcane damage tag
  | .increaseCardArcaneDamage _ amount, .damage target .arcane damage tag =>
    { stUsed with event := .damage target .arcane (damage + amount) tag }
  | .raiseSmallDamage minimum, .damage target kind _ tag =>
    { stUsed with event := .damage target kind minimum tag }
  | .shatterEquipment equipment, .damage target .physical amount tag =>
    { stUsed with event := .damage target .physical (if equipment.isSome then 0 else amount) tag
                  destroyedSources := st.destroyedSources ++ equipment.toList }
  | .redirectZone _ newDst fd, .moveToZone obj owner src _ _ =>
    { stUsed with event := .moveToZone obj owner src newDst fd }
  | .replaceDrawWithLife gain, .drawCard p _ =>
    { stUsed with event := .drawCard p 0, lifeGained := st.lifeGained + gain }
  | .wardPrevent amt, .damage target kind dmg tag | .resistPrevent amt, .damage target kind dmg tag =>
    let (adjusted, maximum) := stUsed.reducePrevention (min dmg amt)
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      destroyedSources := st.destroyedSources ++ [e.source] }
  | .banishPrevent amt, .damage target kind dmg tag =>
    let (adjusted, maximum) := stUsed.reducePrevention (min dmg amt)
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      banishedSources := st.banishedSources ++ [e.source] }
  | .discardInstantPrevent amount candidates, .damage target kind dmg tag =>
    let paid := (st.availablePreventionPermanents candidates).take 1
    let (adjusted, maximum) := stUsed.reducePrevention (if paid.isEmpty then 0 else min amount dmg)
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      discardedCards := st.discardedCards ++ paid
      preventionDraws := st.preventionDraws ++ (if paid.isEmpty then [] else [(target, 1)]) }
  | .arcaneBarrierPrevent amt, .damage target .arcane dmg tag =>
    { stUsed with
      event := .damage target .arcane (remaining dmg amt) tag
      availResources := st.availResources - amt
      resourcesPaid := st.resourcesPaid + amt }
  | .spellvoidPrevent amt, .damage target .arcane dmg tag =>
    { stUsed with
      event := .damage target .arcane (remaining dmg amt) tag
      destroyedSources := st.destroyedSources ++ [e.source] }
  | .quellPrevent amt, .damage target kind dmg tag =>
    let (adjusted, maximum) := stUsed.reducePrevention (min dmg amt)
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      availResources := st.availResources - amt
      resourcesPaid := st.resourcesPaid + amt
      quellMarked := st.quellMarked ++ [e.source] }
  | .shieldPrevent amt _, .damage target kind dmg tag =>
    let capacity := e.shieldMaximumPerEvent.map (min amt) |>.getD amt
    let spent := min dmg capacity
    let (adjusted, maximum) := stUsed.reducePrevention spent
    let getsReward := st.damagePreventable && maximum > 0 && e.rewardToken.isSome
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      preventionRewards := rewards dmg maximum
      usedShieldRewards := if getsReward then e.id :: st.usedShieldRewards else st.usedShieldRewards
      shieldRemainders := (e.id, if st.damagePreventable then amt - spent else amt) ::
        stUsed.shieldRemainders }
  | .fixedPrevent amt _, .damage target kind dmg tag =>
    let (adjusted, maximum) := stUsed.reducePrevention (min dmg amt)
    { adjusted with event := .damage target kind (remaining dmg maximum) tag, preventionRewards := rewards dmg maximum }
  | .redirectDamageToHero hero amount, .damage _ kind dmg tag =>
    let (adjusted, maximum) := stUsed.reducePrevention (min dmg amount)
    { adjusted with event := .damage hero kind (remaining dmg maximum) tag }
  | .firstDamagePrevent amt, .damage target kind dmg tag =>
    let (adjusted, maximum) := stUsed.reducePrevention (min dmg amt)
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      firstDamagePreventions := e.source :: st.firstDamagePreventions }
  | .fixedPreventAll, .damage target kind dmg tag
  | .exactPrevent _, .damage target kind dmg tag | .boundedPrevent _, .damage target kind dmg tag =>
    let (adjusted, maximum) := stUsed.reducePrevention dmg
    { adjusted with event := .damage target kind (remaining dmg maximum) tag }
  | .preventAllFromAlly ally, .damage target kind dmg tag =>
    let (adjusted, maximum) := stUsed.reducePrevention dmg
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      allySourcePreventions := if st.damagePreventable && maximum > 0 then
        st.allySourcePreventions ++ [(e.controller, ally)] else st.allySourcePreventions }
  | .counterPrevent counter available, .damage target kind dmg tag =>
    let amount := min available dmg
    let (adjusted, maximum) := stUsed.reducePrevention amount
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      counterRemovals := st.counterRemovals ++ [(e.source, counter, e.counterPayment.getD amount)] }
  | .controlledCounterPrevent card counter _ index, .damage target kind dmg tag =>
    let (adjusted, maximum) := stUsed.reducePrevention 1
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      counterRemovals := st.counterRemovals ++ [(card, counter, 1)]
      paidPreventionAbilities := (e.source, index) :: st.paidPreventionAbilities }
  | .soulCardPrevent card index, .damage target kind dmg tag
  | .mandatorySoulCardPrevent card index, .damage target kind dmg tag =>
    let (adjusted, maximum) := stUsed.reducePrevention 1
    let destroysAtEnd := match e.action with
      | .soulCardPrevent .. => true
      | _ => false
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      banishedSources := st.banishedSources ++ [card]
      quellMarked := if destroysAtEnd && !st.quellMarked.contains e.source then
        e.source :: st.quellMarked else st.quellMarked
      paidPreventionAbilities := (e.source, index) :: st.paidPreventionAbilities }
  | .lethalDamageHeldCardShield _ _ candidates, .damage target kind dmg tag =>
    let paid := (st.availablePreventionPermanents candidates).take 1
    let (adjusted, maximum) := stUsed.reducePrevention (if paid.isEmpty then 0 else dmg)
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      banishedSources := st.banishedSources ++ paid }
  | .permanentPrevent candidates, .damage target kind dmg tag =>
    let used := (st.availablePreventionPermanents candidates).take dmg
    let (adjusted, maximum) := stUsed.reducePrevention used.length
    { adjusted with
      event := .damage target kind (remaining dmg maximum) tag
      destroyedSources := st.destroyedSources ++ used }
  | .replaceOutcome newTag, .damage target kind dmg _ =>
    { stUsed with event := .damage target kind dmg newTag }
  | .replaceOutcome newTag, .clashOutcome w _ =>
    { stUsed with event := .clashOutcome w newTag }
  | _, _ => stUsed

/-- Apply an active replacement once and retain its source and actual prevention (CR 6.4.5). -/
def applyOneReplacement (before : ReplacementState) (effect : ReplacementEffect) : ReplacementState :=
  let applied := performOneReplacement before effect
  match before.event, applied.event with
  | .damage _ .arcane proposed _, .damage _ .arcane remaining _ =>
    if effect.stage == .prevention && remaining < proposed then
      { applied with arcanePreventions := applied.arcanePreventions ++ [(effect.source, proposed - remaining)] }
    else applied
  | _, _ => applied

private theorem applyOneReplacement_usedIds (st : ReplacementState) (effect : ReplacementEffect) :
    (applyOneReplacement st effect).usedIds = (performOneReplacement st effect).usedIds := by
  simp only [applyOneReplacement]
  split
  · split <;> rfl
  · rfl

/-- Preserve unused effects and the unspent amounts of applied shields (CR 6.4.10a). -/
def keepDamageReplacements (effects : List ReplacementEffect) (result : ReplacementState) :
    List ReplacementEffect :=
  effects.filterMap fun effect =>
    if result.usedPreventionReductions.contains effect.id then none
    else if !result.usedIds.contains effect.id then some effect
    else match result.shieldRemainders.lookup effect.id, effect.action with
    | some (amount + 1), .shieldPrevent _ onlyKind =>
      some { effect with
        action := .shieldPrevent (amount + 1) onlyKind
        rewardToken := if result.usedShieldRewards.contains effect.id then none else effect.rewardToken }
    | _, .preventAllFromAlly _ => some effect
    | _, _ => none

/-- Choose the next eligible replacement effect in `stage` respecting the affected player's
explicit choice list `acceptedIds` (CR 6.5.1):
- Optional effects apply ONLY if their `id ∈ acceptedIds`.
- Mandatory effects including Ward (CR 8.3.21) ALWAYS apply even if absent from `acceptedIds`.
- Among eligible effects that will apply, pick the one appearing earliest in `acceptedIds`,
  otherwise the first mandatory eligible effect. -/
def pickNextReplacement (stage : ReplacementStage) (acceptedIds : List Nat)
    (effs : List ReplacementEffect) (st : ReplacementState) : Option ReplacementEffect :=
  let elig := effs.filter fun e =>
    e.eligible stage st && (e.isMandatory || acceptedIds.contains e.id)
  match acceptedIds.findSome? fun cid => elig.find? (fun e => e.id == cid) with
  | some e => some e
  | none => elig.head?

/-- Fuel-bounded application loop for a single `ReplacementStage` (CR 6.4.5, 6.5.1). -/
def applyStageLoop (stage : ReplacementStage) (acceptedIds : List Nat)
    (effs : List ReplacementEffect) : Nat → ReplacementState → ReplacementState
  | 0, st => st
  | fuel + 1, st =>
    match pickNextReplacement stage acceptedIds effs st with
    | none => st
    | some e => applyStageLoop stage acceptedIds effs fuel (applyOneReplacement st e)

/-- Run all eligible effects in a single `ReplacementStage` using exact bound `effs.length`. -/
def applyReplacementStage (stage : ReplacementStage) (acceptedIds : List Nat)
    (effs : List ReplacementEffect) (st : ReplacementState) : ReplacementState :=
  applyStageLoop stage acceptedIds effs effs.length st

/-- Full 4-stage replacement pipeline:
`selfOrIdentity` → `standard` → `prevention` → `outcome` (CR 6.4.10, 6.5.1). -/
def applyReplacementPipeline (acceptedIds : List Nat) (effs : List ReplacementEffect)
    (init : ReplacementState) : ReplacementState :=
  ReplacementStage.order.foldl (fun st stage => applyReplacementStage stage acceptedIds effs st) init

/-- Helper: every effect returned by `pickNextReplacement` is eligible and has `e.id ∉ st.usedIds`. -/
theorem pickNextReplacement_not_used {stage : ReplacementStage} {acceptedIds : List Nat}
    {effs : List ReplacementEffect} {st : ReplacementState} {e : ReplacementEffect}
    (h : pickNextReplacement stage acceptedIds effs st = some e) :
    e.id ∉ st.usedIds := by
  have helig : e ∈ effs.filter fun x =>
      x.eligible stage st && (x.isMandatory || acceptedIds.contains x.id) := by
    unfold pickNextReplacement at h
    dsimp only at h
    cases hf : acceptedIds.findSome? (fun cid =>
        (effs.filter fun x => x.eligible stage st && (x.isMandatory || acceptedIds.contains x.id)).find?
          (fun x => x.id == cid)) with
    | some e1 =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      have hmem := List.exists_of_findSome?_eq_some hf
      obtain ⟨cid, _, hfind⟩ := hmem
      exact List.mem_of_find?_eq_some hfind
    | none =>
      rw [hf] at h
      exact List.mem_of_head? h
  have hcond := (List.mem_filter.mp helig).2
  simp only [Bool.and_eq_true, ReplacementEffect.eligible, Bool.not_eq_true'] at hcond
  have hnc : st.usedIds.contains e.id = false := hcond.1.1.2
  intro hin
  have : st.usedIds.contains e.id = true := List.contains_iff_mem.mpr hin
  rw [hnc] at this
  cases this

/-- **At-most-once preservation** (CR 6.4.5): `applyStageLoop` preserves `st.usedIds.Nodup` (no
replacement effect ID is ever applied twice to the same event). -/
theorem applyStageLoop_nodup (stage : ReplacementStage) (acceptedIds : List Nat)
    (effs : List ReplacementEffect) :
    ∀ (fuel : Nat) {st : ReplacementState},
      st.usedIds.Nodup → (applyStageLoop stage acceptedIds effs fuel st).usedIds.Nodup
  | 0, _, hnd => hnd
  | fuel + 1, st, hnd => by
    unfold applyStageLoop
    cases hp : pickNextReplacement stage acceptedIds effs st with
    | none => exact hnd
    | some e =>
      have hnot : e.id ∉ st.usedIds := pickNextReplacement_not_used hp
      have hnd1 : (applyOneReplacement st e).usedIds.Nodup := by
        have hu : (applyOneReplacement st e).usedIds = e.id :: st.usedIds := by
          rw [applyOneReplacement_usedIds]
          unfold performOneReplacement
          cases e.action <;> cases st.event <;>
            first
            | rfl
            | (rename_i _ kind _ _; cases kind <;> rfl)
            | simp only [ReplacementState.reducePrevention_usedIds]
        rw [hu, List.nodup_cons]
        exact ⟨hnot, hnd⟩
      exact applyStageLoop_nodup stage acceptedIds effs fuel hnd1

/-- **At-most-once global** (CR 6.4.5): starting from `usedIds = []`, `applyReplacementPipeline`
never applies any replacement effect ID more than once. -/
theorem applyReplacementPipeline_nodup (acceptedIds : List Nat) (effs : List ReplacementEffect)
    (init : ReplacementState) (hnd : init.usedIds.Nodup) :
    (applyReplacementPipeline acceptedIds effs init).usedIds.Nodup := by
  unfold applyReplacementPipeline ReplacementStage.order
  simp only [List.foldl_cons, List.foldl_nil]
  apply applyStageLoop_nodup
  apply applyStageLoop_nodup
  apply applyStageLoop_nodup
  apply applyStageLoop_nodup
  exact hnd

/-- **L5** (independent relational specification of 4-stage replacement pipeline) (CR 6.4.10, 6.5.1):
explicitly chains `selfOrIdentity` → `standard` → `prevention` → `outcome` and asserts
at-most-once application (`usedIds.Nodup`). -/
inductive ReplacementStageSpec (acceptedIds : List Nat) (effs : List ReplacementEffect)
    (init : ReplacementState) : ReplacementState → Prop where
  /-- Exact 4-stage chaining with `usedIds.Nodup`. -/
  | run (s1 s2 s3 s4 : ReplacementState)
      (hnd0 : init.usedIds.Nodup)
      (h1 : s1 = applyReplacementStage .selfOrIdentity acceptedIds effs init)
      (h2 : s2 = applyReplacementStage .standard acceptedIds effs s1)
      (h3 : s3 = applyReplacementStage .prevention acceptedIds effs s2)
      (h4 : s4 = applyReplacementStage .outcome acceptedIds effs s3)
      (hnd4 : s4.usedIds.Nodup) :
      ReplacementStageSpec acceptedIds effs init s4

/-- **L5** (soundness): `applyReplacementPipeline` satisfies `ReplacementStageSpec`. -/
theorem applyReplacementPipeline_matches_spec (acceptedIds : List Nat)
    (effs : List ReplacementEffect) (init : ReplacementState) (hnd : init.usedIds.Nodup) :
    ReplacementStageSpec acceptedIds effs init (applyReplacementPipeline acceptedIds effs init) := by
  exact ReplacementStageSpec.run
    (applyReplacementStage .selfOrIdentity acceptedIds effs init)
    (applyReplacementStage .standard acceptedIds effs _)
    (applyReplacementStage .prevention acceptedIds effs _)
    (applyReplacementPipeline acceptedIds effs init)
    hnd rfl rfl rfl rfl (applyReplacementPipeline_nodup acceptedIds effs init hnd)

/-- **L5** (uniqueness): `ReplacementStageSpec` determines the final `ReplacementState` uniquely. -/
theorem ReplacementStageSpec.unique {acceptedIds : List Nat} {effs : List ReplacementEffect}
    {init out1 out2 : ReplacementState}
    (h1 : ReplacementStageSpec acceptedIds effs init out1)
    (h2 : ReplacementStageSpec acceptedIds effs init out2) :
    out1 = out2 := by
  cases h1; cases h2; simp_all

/-- **Release Notes Ruling (Ward mandatory vs optional decline)** (CR 8.3.21):
Ward X is ALWAYS mandatory — even when `acceptedIds = []` (player declines all optional
preventions), Ward X destroys its source permanent and prevents up to `amt` damage. -/
theorem ward_mandatory_prevents_damage (p : PlayerId) (src : ObjId) (kind : DamageKind)
    (dmg amt : Nat) (hdmg : 0 < dmg) :
    let wardEff : ReplacementEffect :=
      { id := 1, source := src, controller := p, stage := .prevention,
        action := .wardPrevent amt, optional := true }
    let res := applyReplacementPipeline [] [wardEff] { event := .damage p kind dmg }
    res.event = .damage p kind (dmg - amt) ∧ res.destroyedSources = [src] := by
  unfold applyReplacementPipeline ReplacementStage.order applyReplacementStage applyStageLoop
    pickNextReplacement ReplacementEffect.eligible ReplacementEffect.isMandatory applyOneReplacement performOneReplacement
  cases kind <;>
    simp [hdmg, applyStageLoop, ReplacementState.preventionSourceAvailable,
      ReplacementState.reducePrevention, ← Nat.sub_eq_sub_min] <;> (split <;> simp_all)

/-- **Release Notes Ruling (Arcane Barrier arcane-only)** (CR 8.3.1):
Arcane Barrier X is NEVER eligible against physical damage, even when accepted with ample
resources. -/
theorem arcaneBarrier_ignores_physical (p : PlayerId) (src : ObjId) (dmg amt res : Nat) :
    let abEff : ReplacementEffect :=
      { id := 1, source := src, controller := p, stage := .prevention,
        action := .arcaneBarrierPrevent amt, optional := true }
    abEff.eligible .prevention { event := .damage p .physical dmg, availResources := res } = false := by
  rfl

/-- **Release Notes Ruling (Arcane Barrier optional decline)** (CR 8.3.1):
Arcane Barrier X is optional — when `acceptedIds = []`, even with ample resources against arcane
damage, the full arcane damage passes through untouched and 0 resources are paid. -/
theorem arcaneBarrier_optional_can_decline (p : PlayerId) (src : ObjId) (dmg amt avail : Nat) :
    let abEff : ReplacementEffect :=
      { id := 1, source := src, controller := p, stage := .prevention,
        action := .arcaneBarrierPrevent amt, optional := true }
    let res := applyReplacementPipeline [] [abEff] { event := .damage p .arcane dmg, availResources := avail }
    res.event = .damage p .arcane dmg ∧ res.resourcesPaid = 0 := by
  unfold applyReplacementPipeline ReplacementStage.order applyReplacementStage applyStageLoop
    pickNextReplacement ReplacementEffect.eligible ReplacementEffect.isMandatory
  simp

end Fab

end
