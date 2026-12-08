module

import FabCards.ARD.AMX
import FabTest.CruSimulationFixtures
meta import FabCards.ARD.AMX
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Construct Bank Breaker (AMX022)

Transforms an equipped wrench and three controlled Hyper Drivers into Bank Breaker, equipping
the back-face two-handed wrench. Bank Breaker attacks twice per turn once its controller has
cranked this turn, and may banish a card under it on attack for Overpower and Go Again.
-/

namespace FabTest.ConstructBankBreakerSimulations

open Fab FabTest.CruSimulationFixtures

private def construct := FabCards.ARD.AMX.AMX_022_Y

private def wrench : CardDef :=
  { id := ⟨"amx022-test-wrench"⟩
    front := { name := "AMX022 Test Wrench", types := [.weapon], subtypes := [.wrench] } }

private def driver : CardDef :=
  { id := ⟨"amx022-test-driver"⟩
    front := { name := "Hyper Driver", types := [.action], subtypes := [.item] } }

private def hero (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.hero], life := some 20, intellect := some 4 } }

private def payerHero : CardDef := hero "AMX022 Payer Hero"
private def opponentHero : CardDef := hero "AMX022 Opponent Hero"

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

/-- Place the construct front, both heroes, an optional equipped wrench, and Hyper Drivers. -/
private def table (equipped : Bool) (drivers : Nat) :
    Option (GameState × ObjId × List ObjId) := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[construct, wrench, driver, payerHero, opponentHero]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let board := ((setup.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let (board, _payerHeroId) ← placeCard board payer .hero payerHero
  let (board, _opponentHeroId) ← placeCard board opponent .hero opponentHero
  let (board, held) ← placeInHand board payer construct
  let (board, wrenchIds) ← if equipped
      then (placeCard board payer .weapon wrench).map fun pair => (pair.1, [pair.2])
      else some (board, ([] : List ObjId))
  let (board, driverIds) ← (List.range drivers).foldlM
    (fun (acc : GameState × List ObjId) (_ : Nat) => do
      let (state, id) ← placeCard acc.1 payer .permanent driver
      return (state, acc.2 ++ [id])) (board, ([] : List ObjId))
  return (board, held, wrenchIds ++ driverIds)

/-- Announce the construct, select its materials in printed requirement order, and resolve it. -/
private def play (equipped : Bool) (drivers : Nat) :
    Option (GameState × ObjId × List ObjId) := do
  let (board, held, materials) ← table equipped drivers
  let selection ← runActions board [act payer (.playCard held)]
  let chosen ← runActions selection (materials.map fun id => act payer (.pickShuffleCard (some id)))
  let paid ← runActions chosen [act payer (.pickShuffleCard none)]
  let resolved ← runActions paid passBoth
  let some breaker := (resolved.zone (.player payer .weapon)).find? fun id =>
    (resolved.characteristics id).any (·.name == "Bank Breaker") | none
  return (resolved, breaker, materials)

/-- Passing priority until the attacking weapon's trigger is ready to be put on the stack. -/
private partial def passToTrigger (s : GameState) (fuel : Nat) : Option GameState :=
  match fuel with
  | 0 => none
  | n + 1 =>
    if (legalActions s).contains ⟨.player payer, .pickTriggerStart payer⟩ then some s
    else
      let candidates : List Action :=
        [⟨.player opponent, .defendDone⟩, ⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩]
      let advanceOne (action : Action) : Option GameState :=
        if (legalActions s).contains action then
          match step 64 s action with
          | .ok (next, _) => some next
          | .error _ => none
        else none
      match candidates.findSome? advanceOne with
      | some next => passToTrigger next n
      | none => none

/-- A wrench and exactly three Hyper Drivers are needed to announce the construct. -/
private def requirementScenario : Option Bool := do
  let (twoDrivers, heldTwo, _) ← table true 2
  let (noWrench, heldNone, _) ← table false 3
  return (runActions twoDrivers [act payer (.playCard heldTwo)]).isNone &&
    (runActions noWrench [act payer (.playCard heldNone)]).isNone

/-- The construct becomes the equipped back face with all four materials underneath it. -/
private def constructScenario : Option Bool := do
  let (resolved, breaker, materials) ← play true 3
  let subcards := activationSubcardChoices resolved breaker
  let faceState := (resolved.obj? breaker).map (fun object : Object => object.faceState)
  return construct.wfBool && construct.status == .full &&
    resolved.zone (.player payer .weapon) == [breaker] &&
    (resolved.characteristics breaker).any (·.name == "Bank Breaker") &&
    faceState == some .back &&
    ((resolved.objectFace? breaker).map (·.subtypes)) == some [.wrench, .twoHanded] &&
    ((resolved.objectFace? breaker).map (·.power)) == some (some 3) &&
    subcards.length == materials.length &&
    subcards.all (fun id => resolved.locate id == some (.player payer .subcards)) &&
    materials.all (fun id => (resolved.locate id).isNone)

/-- Bank Breaker may attack twice per turn, only after a Crank, and never a third time. -/
private def twicePerTurnScenario : Option Bool := do
  let (resolved, breaker, _materials) ← play true 3
  let ready := ((resolved.setPool payer { actionPoints := 3, resources := 1 }).setPool opponent
    { actionPoints := 0, resources := 0 })
  let ready := { ready with crankedThisTurn := [payer] }
  let firstAttack := (runActions ready [act payer (.activateAbility breaker 0)]).isSome
  let secondAttack := (runActions { ready with activatedThisTurn := [(breaker, 0)] }
    [act payer (.activateAbility breaker 0)]).isSome
  let thirdAttack := (runActions { ready with activatedThisTurn := [(breaker, 0), (breaker, 0)] }
    [act payer (.activateAbility breaker 0)]).isSome
  let uncranked := (runActions { ready with crankedThisTurn := [] }
    [act payer (.activateAbility breaker 0)]).isNone
  return firstAttack && secondAttack && !thirdAttack && uncranked

/-- Banishing a card under Bank Breaker on attack grants Overpower and Go Again. -/
private def banishSubcardScenario : Option Bool := do
  let (resolved, breaker, _materials) ← play true 3
  let ready := ((resolved.setPool payer { actionPoints := 5, resources := 1 }).setPool opponent
    { actionPoints := 0, resources := 0 })
  let ready := { ready with crankedThisTurn := [payer] }
  let activated ← runActions ready [act payer (.activateAbility breaker 0)]
  let hit ← passToTrigger activated 64
  let some trigger := hit.pendingTriggers.head? | none
  let stacked ← runActions hit ([act payer (.pickTriggerStart trigger.controller),
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩] ++ passBoth)
  let after ← runActions stacked [act payer (.pickMode 1)]
  let some link := after.combat.bind CombatChain.activeLink? | none
  return linkHasKeyword after link .overpower && linkHasKeyword after link .goAgain &&
    (activationSubcardChoices after breaker).length == 3 &&
    (after.zone (.player payer .banished)).length == 1 &&
    linkAttackPower after link == 3

#guard requirementScenario == some true
#guard constructScenario == some true
#guard twicePerTurnScenario == some true
#guard banishSubcardScenario == some true

end FabTest.ConstructBankBreakerSimulations
