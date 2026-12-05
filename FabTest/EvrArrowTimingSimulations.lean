module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrArrowTimingSimulations

open Fab FabTest.CruSimulationFixtures

private def enterAttack (s : GameState) (player : PlayerId) (kind : ActionKind) : Option GameState :=
  let passes := if player == payer then passBoth else passBoth.reverse
  runActions s (⟨.player player, kind⟩ :: (passes ++ passes))

private def finishAttack (s : GameState) (attacker defender : PlayerId) : Option GameState :=
  let passes := if attacker == payer then passBoth else passBoth.reverse
  runActions s (⟨.player defender, .defendDone⟩ :: (passes ++ passes ++ passes))

private def nextTurn (s : GameState) (player : PlayerId) : Option GameState := do
  let (ready, _) ← (advance 64 { s with
    turn := s.turn + 1, active := some player, phase := .startPhase
    pending := [.startPhaseWork player, .actionPhaseStart player] } []).toOption
  return ready.setPool player { resources := 3, actionPoints := 4 }

private structure ArrowFixture where
  next : GameState
  sword : ObjId
  first : ObjId
  second : ObjId
  attackReaction : ObjId
  beforeNext : GameState

private def prepare (arrow : CardDef) (basePower : Int) (hit : Bool) : Option ArrowFixture := do
  let bow : CardDef :=
    { id := ⟨"simulation-fatigue-timidity-bow"⟩
      front := { name := "Test bow", types := [.weapon], subtypes := [.bow] } }
  let sword : CardDef :=
    { id := ⟨"simulation-fatigue-timidity-sword"⟩
      front := { name := "Test sword", types := [.weapon], subtypes := [.sword], power := some 3
                 keywords := [.dominate], abilities := [.activated .action false { actionPoints := 1 }
                   [] none false { body := .prim .weaponAttack }] } }
  let strike : CardDef :=
    { id := ⟨"simulation-fatigue-timidity-attack"⟩
      front := { name := "Test attack action", types := [.action], subtypes := [.attack], keywords := [.dominate]
                 power := some basePower, defense := some 8, cost := some { actionPoints := 1 } } }
  let grantDominate : Effect := .grant (.obj .currentAttack) (.grantKeyword .dominate) .thisChainLink
  let grant : CardDef :=
    { id := ⟨"simulation-fatigue-timidity-grant"⟩
      front := { name := "Test reaction granting Dominate", types := [.attackReaction]
                 cost := some {}, playEffect := some { body := grantDominate } } }
  let state : GameState :=
    { config := .ccDuel, cards := ⟨[arrow, bow, sword, strike, grant]⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let ready := ((state.setLife payer 40).setLife opponent 40).setPool payer { resources := 2, actionPoints := 1 }
  let (equipped, _) ← placeCard ready payer .weapon bow
  let (stored, source) ← placeCard equipped payer .arsenal arrow
  let (foe, swordId) ← placeCard stored opponent .weapon sword
  let (defender, block) ← placeInHand foe opponent strike
  let defending ← enterAttack defender payer (.playCard source)
  let blocks := if hit then [] else [⟨.player opponent, .defendCard block⟩]
  let dealt ← runActions defending (blocks ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  if dealt.pendingTriggers.length != (if hit then 1 else 0) then none else
  let settled ← if hit then resolveSingleTrigger dealt else some dealt
  let closed ← runActions settled (passBoth ++ passBoth)
  let (held, first) ← placeInHand closed opponent strike
  let withoutDominate := { strike with
    id := ⟨"simulation-fatigue-timidity-second-attack"⟩, front := { strike.front with keywords := [] } }
  let held := { held with cards := ⟨withoutDominate :: held.cards.cards⟩ }
  let (held, second) ← placeInHand held opponent withoutDominate
  let (held, reaction) ← placeInHand held opponent grant
  let next ← nextTurn held opponent
  return { next, sword := swordId, first, second, attackReaction := reaction, beforeNext := closed }

private def fatigue (arrow : CardDef) (basePower : Int) (hit : Bool) : Option Bool := do
  let fixture ← prepare arrow basePower hit
  let weapon ← enterAttack fixture.next opponent (.attackWeapon fixture.sword)
  let weaponLink ← weapon.combat.bind CombatChain.activeLink?
  let afterWeapon ← finishAttack weapon opponent payer
  let paid ← runActions afterWeapon [⟨.player opponent, .playCard fixture.first⟩]
  let onStack ← (paid.zone .stack).head?
  let stackBase ← (paid.characteristics onStack).bind (·.basePower)
  let buff : ContinuousEffect :=
    { id := paid.nextTimestamp, source := onStack, controller := opponent, target := .playTrackedCard onStack
      op := .addPower 2, duration := .thisCombatChain, timestamp := ⟨paid.nextTimestamp⟩ }
  let first ← runActions { paid with activeEffects := paid.activeEffects ++ [buff] }
    (passBoth.reverse ++ passBoth.reverse)
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let between ← finishAttack first opponent payer
  let second ← enterAttack between opponent (.playCard fixture.second)
  let secondLink ← second.combat.bind CombatChain.activeLink?
  let expected := if hit then (basePower + 1) / 2 else basePower
  return linkAttackPower weapon weaponLink == 3 && stackBase == expected &&
    linkAttackPower first firstLink == (expected + 2).toNat && linkAttackPower second secondLink == basePower.toNat &&
    fixture.beforeNext.activeEffects.countP (fun effect =>
      effect.op == .halveBasePowerRoundedUp && effect.waitsForNextTurn) == (if hit then 1 else 0)

#guard [FabCards.EVR.EVR_094_R, FabCards.EVR.EVR_095_Y, FabCards.EVR.EVR_096_B].all
  (fun card => [true, false].all fun hit => [5, 6].all fun power => fatigue card power hit == some true)

private def timidity (arrow : CardDef) (hit : Bool) : Option Bool := do
  let fixture ← prepare arrow 5 hit
  let weapon ← enterAttack fixture.next opponent (.attackWeapon fixture.sword)
  let weaponLink ← weapon.combat.bind CombatChain.activeLink?
  let afterWeapon ← finishAttack weapon opponent payer
  let first ← enterAttack afterWeapon opponent (.playCard fixture.first)
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let firstId ← firstLink.attack
  let between ← finishAttack first opponent payer
  let second ← enterAttack between opponent (.playCard fixture.second)
  let ready ← runActions second (⟨.player payer, .defendDone⟩ :: passBoth.reverse)
  let granted ← runActions ready (⟨.player opponent, .playCard fixture.attackReaction⟩ :: passBoth.reverse)
  let secondLink ← granted.combat.bind CombatChain.activeLink?
  let expired := granted.finishTurnEffects
  let grantedAfterExpiry := applyChainLinkMod expired opponent fixture.attackReaction [] (.obj .currentAttack)
    (.grantKeyword .dominate) .thisChainLink
  let refreshedLink ← grantedAfterExpiry.combat.bind CombatChain.activeLink?
  return !fixture.beforeNext.attackKeywordDenied opponent .dominate &&
    linkHasKeyword weapon weaponLink .dominate == !hit &&
    linkHasKeyword first firstLink .dominate == !hit &&
    (first.characteristics firstId).any (·.keywords.contains .dominate) == !hit &&
    linkHasKeyword granted secondLink .dominate == !hit &&
    linkHasKeyword expired secondLink .dominate == !hit &&
    linkHasKeyword grantedAfterExpiry refreshedLink .dominate

#guard [FabCards.EVR.EVR_097_R, FabCards.EVR.EVR_098_Y, FabCards.EVR.EVR_099_B].all
  (fun card => [true, false].all fun hit => timidity card hit == some true)

private def dreadbore : Option Bool := do
  let bow := FabCards.EVR.EVR_087
  let arrow := FabCards.EVR.EVR_094_R
  let ordinary := FabCards.WTR.WTR_203_R
  let reaction := FabCards.WTR.WTR_212_R
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[bow, arrow, ordinary, reaction]⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let start := (((initial.setLife payer 35).setLife opponent 35).setPool payer
    { resources := 3, actionPoints := 1 }).setPool opponent { resources := 2 }
  let (armed, weapon) ← placeCard start payer .weapon bow
  let (held, source) ← placeInHand armed payer arrow
  let (other, nonArrow) ← placeInHand held payer ordinary
  let (withBlock, block) ← placeInHand other opponent ordinary
  let (withResponse, response) ← placeInHand withBlock opponent reaction
  let (ready, arsenalReaction) ← placeCard withResponse opponent .arsenal reaction
  let activate : Action := ⟨.player payer, .activateAbility weapon 0⟩
  let choosing ← runActions ready (activate :: passBoth)
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let loaded ← runActions choosing [pick (some source), pick none]
  let skip ← runActions choosing [pick none]
  let stored ← (loaded.zone (.player payer .arsenal)).head?
  let openLink ← enterAttack loaded payer (.playCard stored)
  let reacting ← runActions openLink (⟨.player opponent, .defendDone⟩ :: passBoth ++ [⟨.player payer, .pass⟩])
  let ordinaryLink ← enterAttack skip payer (.playCard nonArrow)
  let noArrow ← runActions ordinaryLink
    (⟨.player opponent, .defendDone⟩ :: passBoth ++ [⟨.player payer, .pass⟩])
  let silence : ContinuousEffect :=
    { id := reacting.nextTimestamp, source := response, controller := opponent, target := .obj weapon
      op := .loseAllAbilities, duration := .thisTurn, timestamp := ⟨reacting.nextTimestamp⟩ }
  let silenced := { reacting with activeEffects := reacting.activeEffects ++ [silence] }
  let play (id : ObjId) : Action := ⟨.player opponent, .playCard id⟩
  return !(legalActions choosing).contains (pick (some nonArrow)) &&
    (loaded.obj? stored).any (!·.faceDown) && (loaded.poolOf payer).resources == 2 &&
    (loaded.poolOf payer).actionPoints == 1 && !(legalActions loaded).contains activate &&
    (skip.zone (.player payer .arsenal)).isEmpty &&
    (legalActions openLink).contains ⟨.player opponent, .defendCard block⟩ &&
    !(legalActions reacting).contains (play response) && (legalActions reacting).contains (play arsenalReaction) &&
    (legalActions silenced).contains (play response) && (legalActions noArrow).contains (play response)

#guard dreadbore == some true

end FabTest.EvrArrowTimingSimulations
