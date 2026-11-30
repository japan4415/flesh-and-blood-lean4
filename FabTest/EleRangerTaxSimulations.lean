module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

/-! # Tales of Aria Ranger announcement costs and next-turn restrictions -/

namespace FabTest.EleRangerTaxSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  (((initial.setLife payer 30).setLife opponent 30).setPool payer
    { resources := 2, actionPoints := 1 }).setPool opponent { resources := 4 }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩

/-- Apply the test's opposing-hero surcharge before advancing the normal
payment frame. The engine handles resource payment and the ability layer. -/
private def announce (state : GameState) (action : Action) (tax : Option Nat) : Option GameState := do
  let (announced, events) ← applyFrame state action
  let .playPayCost player layer arsenal mode price :: rest := announced.pending | none
  let applies := player == opponent && tax.any fun id => state.activeEffects.any (·.id == id)
  let cost := { price with resources := price.resources + if applies then 1 else 0 }
  ((advance 64 { announced with pending := .playPayCost player layer arsenal mode cost :: rest } events).toOption).map
    Prod.fst

private def marker (state : GameState) (source : ObjId) (duration : Duration) : ContinuousEffect :=
  { id := state.nextTimestamp, source, controller := payer, target := .objects [], op := .addPower 0,
    duration, endAfterTurnOf := if duration == .untilEndOfNextTurn then some (opponent, state.turn) else none,
    timestamp := ⟨state.nextTimestamp⟩ }

private def insert (state : GameState) (effect : ContinuousEffect) : GameState :=
  { state with activeEffects := state.activeEffects ++ [effect], nextTimestamp := state.nextTimestamp + 1 }

private def zeroCostProtected (state : GameState) (restriction : Nat) (p : PlayerId) (id : ObjId) : Bool :=
  p == opponent && state.activeEffects.any (·.id == restriction) &&
    (state.objectFace? id).any (fun face => face.cost.any (·.resources == 0))

private def admit (state : GameState) (restriction : Nat) (action : Action) : Bool :=
  (legalActions state).contains action &&
    match action with
    | ⟨.player player, .playCard id _⟩ | ⟨.player player, .pitchCard id⟩ =>
      !zeroCostProtected state restriction player id
    | _ => true

-- ELE035 and ELE038–ELE040 distinguish responses while the arrow is on the
-- stack, costs during its turn, and a hit restriction based on printed cost.
private def coldCost (power : Int) (frostLock fused hits : Bool) : Option Bool := do
  let baseEffect := Effect.ifThen .additionalCostPaid (.grant .self_ (.addPower (.const 1)) .thisChainLink) .nop
  let arrow : CardDef :=
    { id := ⟨"simulation-ice-arrow-surcharge"⟩
      front := { name := "Test arrow affecting resource costs", types := [.action], subtypes := [.arrow, .attack],
                 power := some power, defense := some 3, cost := some { actionPoints := 1, resources := 1 },
                 playEffect := if frostLock then some { body := baseEffect } else none } }
  let bow : CardDef :=
    { id := ⟨"simulation-ice-arrow-surcharge-bow"⟩
      front := { name := "Test bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }
  let ice : CardDef :=
    { id := ⟨"simulation-ice-arrow-surcharge-material"⟩
      front := { name := "Test Ice material", types := [.action], supertypes := [.talent .ice] } }
  let instant (name : String) (cost : Nat) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.instant], cost := some { resources := cost }, pitch := some 3,
                 defense := some 10 } }
  let zero := instant "Test zero-base card" 0
  let priced := instant "Test nonzero-base card" 2
  let tool : CardDef :=
    { id := ⟨"simulation-ice-arrow-surcharge-tool"⟩
      front := { name := "Test instant-speed equipment", types := [.equipment], subtypes := [.head],
                 abilities := [.activated .instant false { resources := 1 } [] none false { body := .nop }] } }
  let (armed, _) ← placeCard (board [arrow, bow, ice, zero, priced, tool]) payer .weapon bow
  let (loaded, source) ← placeCard armed payer .arsenal arrow
  let (withIce, proof) ← placeInHand loaded payer ice
  let (withSelf, ownZero) ← placeInHand withIce payer zero
  let (withOpponent, theirZero) ← placeInHand withSelf opponent zero
  let (withExpensive, theirPriced) ← placeInHand withOpponent opponent priced
  let (withPitch, pitch) ← placeInHand withExpensive opponent priced
  let (ready, equipment) ← placeCard withPitch opponent .head tool
  let (paid, _) ← playWithFusion ready payer source [.talent .ice] true (if fused then [proof] else [])
  let replying ← runActions paid [⟨.player payer, .pass⟩]
  let activate : Action := ⟨.player opponent, .activateAbility equipment 0 none⟩
  let before ← announce replying activate none
  let attacking ← runActions paid passBoth
  let first ← attacking.combat.bind CombatChain.activeLink?
  let live ← first.attack
  let global := marker attacking live .thisTurn
  let taxed := if frostLock || first.additionalCostPaid then insert attacking global else attacking
  let own ← announce taxed (play payer ownZero) (some global.id)
  let withPriority ← runActions taxed [⟨.player payer, .pass⟩]
  let afterCard ← announce withPriority (play opponent theirZero) (some global.id)
  let afterAbility ← announce withPriority activate (some global.id)
  let defending ← runActions taxed passBoth
  let blocked ← if hits then some defending else runActions defending [⟨.player opponent, .defendCard theirZero⟩]
  let damaged ← runActions blocked (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let dealt ← damaged.combat.bind CombatChain.activeLink?
  let restriction := marker damaged live .untilEndOfNextTurn
  let restricted := frostLock && dealt.additionalCostPaid && dealt.hit
  let affected := if restricted then insert damaged restriction else damaged
  let next := { affected.finishTurnEffects with
    turn := affected.turn + 1, active := some opponent, combat := none, pending := [.priority opponent 0] }
  let started := next.startTurnEffects
  let cleanResources := (started.setPool opponent {}).setPool payer {}
  let afterExpiry := cleanResources.finishTurnEffects
  let afterTax ← announce (started.setPool opponent { resources := 2 }) activate (some global.id)
  let zeroAction := play opponent theirZero
  let wantsZero : Action := ⟨.player opponent, .pitchCard theirZero⟩
  let wantsPaid : Action := ⟨.player opponent, .pitchCard pitch⟩
  let requesting ← runActions cleanResources [play opponent theirPriced]
  let pitched ← if restricted then runActions requesting [wantsPaid]
    else if hits then runActions requesting [wantsZero] else runActions requesting [wantsPaid]
  let shouldTax := frostLock || fused
  return first.additionalCostPaid == fused && (before.poolOf opponent).resources == 3 &&
    (own.poolOf payer).resources == 1 &&
    (afterCard.poolOf opponent).resources == (if shouldTax then 3 else 4) &&
    (afterAbility.poolOf opponent).resources == (if shouldTax then 2 else 3) &&
    (afterTax.poolOf opponent).resources == 1 &&
    linkAttackPower defending first == power + (if frostLock && fused then 1 else 0) &&
    dealt.hit == hits && (damaged.lifeOf opponent == if hits then 30 - power - (if frostLock && fused then 1 else 0) else 30) &&
    restricted == (frostLock && fused && hits) &&
    (if hits then admit cleanResources restriction.id zeroAction == !restricted &&
       admit afterExpiry restriction.id zeroAction && admit requesting restriction.id wantsZero == !restricted
     else true) && admit requesting restriction.id wantsPaid && (pitched.poolOf opponent).resources == 1

#guard [true, false].all fun fused => [true, false].all fun hits =>
  coldCost 3 true fused hits == some true
#guard [5, 4, 3].all fun power => [true, false].all fun fused =>
  [true, false].all fun hits => coldCost power false fused hits == some true

end FabTest.EleRangerTaxSimulations
