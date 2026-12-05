module

public import Fab.State.Lki
public import Fab.Card.IR.Effect
public import Fab.State.Phase

/-!
# Triggered Abilities, Delayed Triggers, and Simultaneous Trigger Stacking (CR 6.6)

Implements Flesh and Blood's unique simultaneous trigger ordering rule (CR 1.10.2d, 6.6.6b):
Unlike APNAP in other TCGs, when simultaneous triggered layers are added to the stack:
1. The **turn-player chooses any seated player `start`** to begin stacking triggers.
2. Proceeding **clockwise from `start`** around `turnOrder`, each player places all of their
   controlled pending triggers onto the stack in their chosen order.

In 1v1, this lets the turn-player completely control whether their own triggers or the opponent's
triggers sit on top of the stack (resolving first LIFO).

Proves **I19** (`rotateTurnOrderFrom_head`, `rotateTurnOrderFrom_perm`,
`rotateTurnOrderFrom_1v1`, `stackTriggersClockwise_1v1_lifo`).
-/

@[expose] public section

namespace Fab

/-- A pending triggered ability awaiting placement onto `Zone.stack` (CR 1.10.2d, 6.6). -/
structure PendingTrigger where
  /-- Copiable properties of a defender at the event that generated this trigger. -/
  capturedDefenderFace : Option CardFace := none
  /-- Unique identifier for this pending trigger instance. -/
  id : Nat
  /-- Source object that triggered (CR 6.6.5a). -/
  source : ObjId
  /-- Last Known Information of the source at trigger time (CR 1.2.3, 6.6). -/
  sourceLki : LkiSnapshot
  /-- Player who controls this triggered-layer (CR 6.6.5). -/
  controller : PlayerId
  /-- Ability index on the source card. -/
  abilityIdx : Nat := 0
  /-- Whether the card that created an on-play trigger was played from arsenal. -/
  fromArsenal : Bool := false
  /-- Effect body executed when this triggered-layer resolves. -/
  effect : Effect := .nop
  /-- The damage source specified by the effect, if different from the trigger's source (CR 1.8.1a). -/
  damageOrigin : Option (PlayerId × ObjId) := none
  /-- Attack and last known result for a power comparison on this trigger. -/
  attackPowerCheck : Option (ObjId × Bool) := none
  /-- Exact attack and last live power recorded for a per-defender trigger. -/
  sourceAttackPower : Option (ObjId × Nat) := none
  /-- Untargeted mode choices declared before the trigger is stacked (CR 6.6.6a). -/
  modes : List Effect := []
  /-- Public target specifications for declared modes, when any mode requires a target. -/
  modeTargets : List (Option TargetSpec) := []
  /-- The selected mode's public target, to be declared before the trigger is added. -/
  selectedModeTarget : Option TargetSpec := none
  /-- Evaluate this many distinct modes before stacking this trigger, capped by available modes. -/
  modeCount : Option NumExpr := none
  /-- When set, this player declares the mode and receives its relative effects. -/
  modalBeneficiary : Option PlayerId := none
  /-- Controller and optional required counter of the equipment this trigger must target. -/
  equipmentTarget : Option (Option PlayerId × Option CounterKind) := none
  /-- Aura declaration rules and the required controller, if restricted. -/
  auraTarget : Option (Option PlayerId × TargetSpec) := none
  /-- Declared target of a triggered effect that can affect any permanent. -/
  permanentTarget : Option CardFilter := none
  /-- The attacking hero whose low-cost item this trigger must target. -/
  itemTarget : Option PlayerId := none
  /-- Declaration rules for zero or one public living target. -/
  livingTarget : Option TargetSpec := none
  /-- Whether the trigger must choose one opposing hero. -/
  requiresOpposingHero : Bool := false
  /-- Number and filter of graveyard cards to target before the trigger is stacked. -/
  graveyardTargets : Option (Nat × CardFilter) := none
  /-- The only eligible active attack for a single attack target. -/
  attackTarget : Option (TargetSpec × ObjId) := none
  /-- A trigger whose target slot allows zero or one public attack. -/
  optionalAttackTarget : Option TargetSpec := none
  /-- Defender filter for a single defending-card target chosen at declaration. -/
  defendingTarget : Option CardFilter := none
  /-- Whether a required Dagger target must be off the active link. -/
  daggerTarget : Option Bool := none
  /-- Whether the trigger must declare one eligible permanent for a freeze effect. -/
  permanentFreezeTarget : Bool := false
deriving DecidableEq, Repr

/-- Bind the chosen opposing hero, including damage that follows destruction of the source. -/
def Effect.bindOpposingHeroTarget (effect : Effect) (hero : PlayerId) : Option Effect :=
  match effect with
  | .seq (.cons (.prim (.destroy .self_)) (.cons (.prim (.dealDamage kind (.ownerOfSlot 0) amount preventable)) .nil)) =>
    some (.seqL [.prim (.destroy .self_), .prim (.dealDamage kind (.seated hero) amount preventable)])
  | _ => effect.bindHeroTarget hero

/-- Whether this triggered effect must bind the exact public hero object. -/
def Effect.needsHeroObjectDeclaration : Effect → Bool
  | .prim (.copyHeroUntilNextTurn (.slot 0)) => true
  | _ => false

/-- A Dagger-triggered effect that also declares the hero receiving its damage. -/
def Effect.needsDaggerHeroDeclaration : Effect → Bool
  | .prim (.flickDagger (.slot 0) (.ownerOfSlot 1) _ _) => true
  | _ => false

/-- The hero declarations available when stacking a pending trigger. -/
def PendingTrigger.heroChoices (t : PendingTrigger) (players : List PlayerId) :
    List (Option PlayerId) :=
  if t.requiresOpposingHero then (players.filter (· != t.controller)).map some
  else if (t.effect.bindHeroTarget t.controller).isSome then players.map some
  else [none]

/-- Bind the declared target into the supported triggered effect. -/
def PendingTrigger.declaredEffect (t : PendingTrigger) (hero : Option PlayerId)
    (equipment : Option ObjId) : Effect :=
  if t.requiresOpposingHero then (hero.bind t.effect.bindOpposingHeroTarget).getD .nop
  else match t.effect, equipment, t.attackTarget with
  | .prim (.addCounter (.slot 0) kind amount), some id, _ => .prim (.addCounter (.declared id) kind amount)
  | .prim (.destroy (.slot 0)), some id, _ => .prim (.destroy (.declared id))
  | .prim (.lockEquipmentActivations (.slot 0)), some id, _ =>
    .prim (.lockEquipmentActivations (.declared id))
  | .destroyThen (.slot 0) reward, some id, _ => .destroyThen (.declared id) reward
  | .prim (.freezeObject (.slot 0) true false), some id, _ =>
    .prim (.freezeObject (.declared id) true)
  | .prim (.banishedCardEffect (.untilAuraLeaves (.slot 0) maximumCost)), target, _ =>
    (target.map (fun id => Effect.prim (.banishedCardEffect (.untilAuraLeaves (.declared id) maximumCost)))).getD .nop
  | .prim (.moveCard (.slot 0) .deck .bottom false), target, _ =>
    (target.map (fun id => Effect.prim (.moveCard (.declared id) .deck .bottom false))).getD .nop
  | .decompose (.prim (.moveCard (.slot 0) .deck .bottom false)), target, _ =>
    .decompose ((target.map fun id => Effect.prim (.moveCard (.declared id) .deck .bottom false)).getD .nop)
  | .may (.prim (.moveCard (.slot 0) .hand .top false)) .nop, some id, _ =>
    .may (.prim (.moveCard (.declared id) .hand .top false)) .nop
  | .prim (.flickDagger (.slot 0) (.ownerOfSlot 1) offLink outcome), some id, _ =>
    (hero.map fun player => Effect.prim (.flickDagger (.declared id) (.seated player) offLink outcome)).getD .nop
  | .prim (.flickDagger (.slot 0) target offLink outcome), some id, _ =>
    .prim (.flickDagger (.declared id) target offLink outcome)
  | .seq (.cons (.may (.prim (.flickDagger (.slot 0) target offLink outcome)) .nop)
      (.cons (.prim (.destroy (.slot 0))) .nil)), some id, _ =>
    .seqL [.may (.prim (.flickDagger (.declared id) target offLink outcome)) .nop, .prim (.destroy (.declared id))]
  | .unlessPayResources payer cost (.grant (.obj (.slot 0)) mod dur), _, some (_, target) =>
    .unlessPayResources payer cost (.grant (.paidAttack target) mod dur)
  | _, _, _ => (hero.bind t.effect.bindHeroTarget).getD t.effect

/-- An event that a delayed trigger can watch (CR 6.6.3). -/
inductive DelayedTriggerWatch where
  /-- Trigger once at the beginning of this phase. -/
  | phase (phase : Phase)
  /-- Return this exact object banished by Intimidate at the start of this turn's end phase. -/
  | intimidationReturn (turn : Nat)
  /-- Trigger once at the beginning of this hero's next end phase. -/
  | playerEndPhase (player : PlayerId)
  /-- Complete a control return after the turn's other end-phase procedures. -/
  | finishTurnControl
  /-- Complete an object’s control return before the action phase ends. -/
  | finishActionPhaseControl
  /-- Observe the first opposing draw event in the current action phase. -/
  | nextOpposingActionPhaseDraw (turn : Nat)
  /-- Trigger only at this player's next start phase, even when scheduled during a start phase. -/
  | nextPlayerStartPhase (player : PlayerId) (afterTurn : Nat)
  /-- Trigger once during the next combat-chain Close Step (CR 6.6.3a, 7.7.3). -/
  | combatClose
  /-- Trigger once when this exact active chain link becomes resolved (CR 7.6.2). -/
  | combatLinkResolves (link : LinkId)
  /-- Trigger when a link attacking with this exact source resolves. -/
  | sourceAttackLinkResolves
  /-- Repeats when the controller resolves Go Again in the registration turn. -/
  | goAgainThisTurn (turn : Nat) (livingTarget : TargetSpec)
  /-- The selected opponent's end phase and their attacks against the arena source's controller. -/
  | arenaOpponent (opponent : PlayerId) (onTargeted : Effect)
  /-- The next positive arcane damage this effect’s controller deals to a hero this turn. -/
  | nextHeroArcaneDamageThisTurn (turn : Nat) (token : CardId)
  /-- The controller's next physical damage to a hero at or above the declared threshold. -/
  | nextHeroPhysicalDamageAtLeastThisTurn (turn minimum : Nat)
  /-- The next positive arcane damage this effect's controller deals this turn. -/
  | nextArcaneDamageThisTurn (turn : Nat)
  /-- Observe departures of controlled matching auras during the registration turn. -/
  | arenaAuraDepartureThisTurn (turn : Nat) (filter : CardFilter)
  /-- Repeat for the first destruction of each different Disease name during this turn. -/
  | firstDiseaseDestructionThisTurn (turn : Nat)
  /-- Trigger every time the controller pays a boost cost in the specified turn. -/
  | boostThisTurn (turn : Nat)
  /-- Observe the first card matching the filter banished to pay for Boost this turn. -/
  | nextBoostBanishThisTurn (turn : Nat) (filter : CardFilter)
  /-- Repeat on each matching random discard from the controller's hand this turn. -/
  | randomDiscardForRevealThisTurn (turn : Nat) (filter : CardFilter)
  /-- Repeat when the controller declares a weapon attack this turn. -/
  | weaponAttackThisTurn (turn : Nat) (filter : CardFilter) (once : Bool)
  /-- Observe attacks against marked heroes declared by this player during the specified turn. -/
  | attackMarkedHeroThisTurn (turn : Nat) (once : Bool)
  /-- Trigger once on the controller's next attack action card hit during the specified turn. -/
  | nextAttackActionHitThisTurn (turn : Nat)
  /-- Trigger on each attack action card hit until this combat chain closes. -/
  | attackActionHitsThisChain
  /-- One attack action hit consumes the suppression, even if no effects would have triggered. -/
  | suppressNextAttackActionHitThisTurn (turn : Nat)
  /-- Observe qualifying hits on this turn, using the printed repeat behavior. -/
  | attackHitThisTurn (turn : Nat) (watch : DelayedAttackHit)
  /-- Observe the selected kind of damage to a hero during this turn. -/
  | heroDamageThisTurn (watch : HeroDamageWatch) (turn : Nat)
  /-- Trigger once after playing an action card whose base cost is at least `minCost`. -/
  | nextActionCardThisTurn (turn : Nat) (minCost : Nat)
  /-- Trigger after the controller plays their next instant card on one exact link. -/
  | nextInstantCardThisLink (turn : Nat) (link : LinkId) (auraTarget : Option CardFilter)
  /-- Trigger once when the controller completes a Fusion of this talent during the turn. -/
  | nextTalentFusionThisTurn (turn : Nat) (talent : Talent)
  /-- Watch each action card played by the hero through the end of their next turn. -/
  | actionCardThroughNextTurn (hero : PlayerId) (createdTurn : Nat)
  /-- Watch the hero's completed ability activations through the end of their next turn. -/
  | activatedAbilityThroughNextTurn (hero : PlayerId) (createdTurn : Nat)
  /-- The next matching card paid from banishment by this effect's controller. -/
  | nextBanishedCardThisTurn (turn : Nat) (filter : CardFilter)
  /-- Observe every matching card paid for this turn. -/
  | matchingCardThisTurn (turn : Nat) (filter : CardFilter)
  /-- Watch qualifying completions on the same turn, optionally consuming the first. -/
  | contractCompletedThisTurn (turn : Nat) (once : Bool)
deriving DecidableEq, Repr

/-- A delayed triggered ability waiting for a future phase/event even if its source leaves the
arena (e.g. Intimidate returning banished cards at End Phase) (CR 6.6.3, 8.5.10). -/
structure DelayedTrigger where
  /-- Unique identifier for this delayed trigger. -/
  id : Nat
  /-- Controller of the delayed trigger. -/
  controller : PlayerId
  /-- Source object that created the delayed trigger. -/
  source : ObjId
  /-- Identity at registration, for delayed effects created by a resolving layer. -/
  sourceLki : Option LkiSnapshot := none
  /-- Event that causes this delayed trigger to fire. -/
  watch : DelayedTriggerWatch
  /-- Whether a hit leaves no effect when the watched combat link resolves. -/
  onlyIfLinkMissed : Bool := false
  /-- Effect executed when triggered. -/
  effect : Effect := .nop
deriving DecidableEq, Repr

/-- Rotate clockwise `turnOrder` so that the turn-player's chosen `start` player appears first,
followed by all other players in clockwise order (CR 6.6.6b). -/
def rotateTurnOrderFrom (order : List PlayerId) (start : PlayerId) : List PlayerId :=
  match order.idxOf? start with
  | none => order
  | some idx => order.drop idx ++ order.take idx

/-- **I19** (starting player is first): whenever `start ∈ order`, `rotateTurnOrderFrom order start`
begins with `start` (CR 6.6.6b). -/
theorem rotateTurnOrderFrom_head {order : List PlayerId} {start : PlayerId}
    (hmem : start ∈ order) :
    (rotateTurnOrderFrom order start).head? = some start := by
  unfold rotateTurnOrderFrom
  cases hi : order.idxOf? start with
  | none =>
    have := List.idxOf?_eq_none_iff.mp hi
    exact False.elim (this hmem)
  | some idx =>
    dsimp only
    have hlt : idx < order.length := by
      have := List.idxOf?_eq_some_iff.mp hi
      exact this.1
    have hget : order[idx] = start := (List.idxOf?_eq_some_iff.mp hi).2.1
    have hdrop : (order.drop idx).head? = some start := by
      rw [List.head?_drop, List.getElem?_eq_getElem hlt, hget]
    cases hd : order.drop idx with
    | nil => rw [hd] at hdrop; cases hdrop
    | cons x xs =>
      rw [hd] at hdrop
      simp only [List.head?_cons, Option.some.injEq] at hdrop
      subst hdrop
      rfl

/-- **I19** (all players visited clockwise): `rotateTurnOrderFrom order start` is always a
permutation of `order` (every seated player stacks their pending triggers exactly once)
(CR 6.6.6b). -/
theorem rotateTurnOrderFrom_perm (order : List PlayerId) (start : PlayerId) :
    (rotateTurnOrderFrom order start).Perm order := by
  unfold rotateTurnOrderFrom
  cases order.idxOf? start with
  | none => exact List.Perm.refl _
  | some idx =>
    dsimp only
    refine List.perm_append_comm.trans ?_
    rw [List.take_append_drop]

/-- **I19** (1v1 turn-player control): in a 1v1 turn order `[p0, p1]` with `p0 ≠ p1`, choosing `p0`
produces `[p0, p1]` and choosing `p1` produces `[p1, p0]` (CR 6.6.6b). -/
theorem rotateTurnOrderFrom_1v1 {p0 p1 : PlayerId} (hne : p0 ≠ p1) :
    rotateTurnOrderFrom [p0, p1] p0 = [p0, p1] ∧
    rotateTurnOrderFrom [p0, p1] p1 = [p1, p0] := by
  unfold rotateTurnOrderFrom
  have h0 : [p0, p1].idxOf? p0 = some 0 := by
    simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : [p0, p1].idxOf? p1 = some 1 := by
    have hne' : (p0 == p1) = false := by simp [hne]
    simp [List.idxOf?, List.findIdx?, List.findIdx?.go, hne']
  rw [h0, h1]
  exact ⟨rfl, rfl⟩

/-- Stack triggers clockwise from `start` onto an existing LIFO `stack` (each player pushes their
ordered triggers onto the top of the stack in clockwise turn order) (CR 6.6.6b). -/
def stackTriggersClockwise (order : List PlayerId) (start : PlayerId)
    (perPlayer : PlayerId → List PendingTrigger) (stack : List PendingTrigger) :
    List PendingTrigger :=
  (rotateTurnOrderFrom order start).foldl
    (fun stk p => (perPlayer p).foldl (fun acc t => t :: acc) stk)
    stack

/-- **I19** (1v1 LIFO resolution order control): when `p0` has trigger `t0` and `p1` has trigger
`t1` (`p0 ≠ p1`), choosing `start = p0` leaves `t1` on TOP of the stack (so `t1` resolves first
LIFO), whereas choosing `start = p1` leaves `t0` on TOP of the stack (so `t0` resolves first LIFO)
(CR 6.6.6b). -/
theorem stackTriggersClockwise_1v1_lifo {p0 p1 : PlayerId} (hne : p0 ≠ p1)
    (t0 t1 : PendingTrigger) :
    let perPlayer : PlayerId → List PendingTrigger := fun p =>
      if p == p0 then [t0] else if p == p1 then [t1] else []
    stackTriggersClockwise [p0, p1] p0 perPlayer [] = [t1, t0] ∧
    stackTriggersClockwise [p0, p1] p1 perPlayer [] = [t0, t1] := by
  obtain ⟨h0, h1⟩ := rotateTurnOrderFrom_1v1 hne
  have hne1 : p1 ≠ p0 := fun e => hne e.symm
  unfold stackTriggersClockwise
  rw [h0, h1]
  simp [hne1]

end Fab

end
