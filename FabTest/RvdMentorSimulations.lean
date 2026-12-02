module

import FabCards.RVD
import FabTest.CruSimulationFixtures
meta import FabCards.RVD
meta import FabTest.CruSimulationFixtures

namespace FabTest.RvdMentorSimulations

open Fab FabTest.CruSimulationFixtures

private def lesson : CounterKind := .named "lesson"

private def neutral : CardDef :=
  { id := ⟨"simulation-classic-mentor-wrong-specialization"⟩
    front := { name := "Test non-matching specialization", types := [.action], keywords := [.specialization "Test"] } }

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := { GameConfig.ccDuel with format := .blitz }, cards := ⟨neutral :: cards⟩, turn := 3
      active := some payer, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 20).setLife opponent 20).setPool payer { resources := 4, actionPoints := 3 }

private def revealAtStart (state : GameState) (mentor : CardDef) (earlier : Nat) (reveal : Bool) :
    Option (GameState × ObjId) := do
  let (s, id) ← placeCard state payer .arsenal mentor
  let hidden := updateSingleObject s id (fun o => { (o.addCounterVal lesson earlier) with faceDown := true })
  let (beginning, _) ← (advance 64 { hidden with pending := .startPhaseWork payer :: hidden.pending } []).toOption
  let [trigger] := beginning.pendingTriggers | none
  let offered ← runActions beginning [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let (finished, events) ← (step 64 offered ⟨.player payer, .pickMay reveal⟩).toOption
  if trigger.sourceLki.cardId.isNone && (finished.obj? id).any (·.faceDown == !reveal) &&
      events.contains (.madePublic payer id mentor.id) == reveal then
    some ({ finished with phase := .actionPhase }, id)
  else none

private def collect (state : GameState) (source reward wrong : ObjId) (recovers : Bool) : Option GameState := do
  if !recovers then return state
  let select (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let choices := legalActions state
  if !(choices.contains (select (some reward))) || choices.contains (select (some wrong)) ||
      (state.locate source).isSome then none else
  let shuffling ← runActions state [select (some reward), select none]
  runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone (.player payer .deck)).reverse⟩]

private def checkMentor (state : GameState) (mentor reward : CardDef) (id : ObjId)
    (earlier : Nat) (fired : Bool) : Bool :=
  let graduated := earlier == 1 && fired
  if graduated then
    (state.locate id).isNone &&
    (state.zone (.player payer .banished)).any (fun obj => (state.cardDefOf? obj).any (·.id == mentor.id)) &&
    (state.zone (.player payer .arsenal)).any (fun obj =>
      (state.obj? obj).any (!·.faceDown) && (state.cardDefOf? obj).any (·.id == reward.id))
  else
    state.locate id == some (.player payer .arsenal) &&
    (state.obj? id).any (fun obj => obj.counterCount lesson == earlier + if fired then 1 else 0)

private def ruk (earlier : Nat) (reveal boost : Bool) (power : Int) : Option Bool := do
  let mentor := FabCards.RVD.RVD_007
  let reward := FabCards.WTR.WTR_006_R
  let hero := FabCards.WTR.WTR_001
  let attack : CardDef :=
    { id := ⟨"simulation-classic-ruk-attack"⟩
      front := { name := "Test card observed by Ruk'utan", types := [.action], subtypes := [.attack]
                 power := some power, defense := some 3, cost := some { actionPoints := 1 } } }
  let (home, _) ← placeCard (board [mentor, reward, hero, attack]) payer .hero hero
  let (rival, _) ← placeCard home opponent .hero hero
  let (junk, wrong) ← placeCard rival payer .deck neutral
  let (prize, objective) ← placeCard junk payer .deck reward
  let (withMentor, source) ← revealAtStart prize mentor earlier reveal
  let (stocked, sourceCard) ← placeInHand withMentor payer attack
  let (opposed, _) ← placeInHand stocked opponent neutral
  let (ready, _) ← placeInHand opposed opponent neutral
  let effects : List ContinuousEffect := if boost then [
    { id := ready.nextTimestamp, source, controller := payer, target := .nextAttackCard .attackAction
      op := .addPower 1, duration := .thisTurn, timestamp := ⟨ready.nextTimestamp⟩ }] else []
  let (paid, _) ← (step 64 { ready with activeEffects := effects } ⟨.player payer, .playCard sourceCard⟩).toOption
  let fires := reveal && power + (if boost then 1 else 0) >= 6
  let processed ← if fires then do
      let [trigger] := paid.pendingTriggers | none
      let started ← runActions paid [⟨.player payer, .pickTriggerStart payer⟩]
      let rolled ← runActions started (⟨.player payer, .pickTrigger trigger.id (some opponent)⟩ :: passBoth)
      runActions rolled [⟨.chance, .shuffleOrder (rolled.zone (.player opponent .hand)).reverse⟩]
    else some paid
  let finished ← collect processed source objective wrong (fires && earlier == 1)
  return paid.pendingTriggers.length == (if fires then 1 else 0) &&
    (finished.zone (.player opponent .hand)).length == (if fires then 1 else 2) &&
    checkMentor finished mentor reward source earlier fires

#guard [0, 1].all fun earlier => [true, false].all fun reveal => [true, false].all fun boost =>
  [5, 6].all fun power => ruk earlier reveal boost power == some true

private def hala (earlier : Nat) (reveal sword hit : Bool) : Option Bool := do
  let mentor := FabCards.RVD.DVR_007
  let reward := FabCards.RVD.Meta.DVR_008_Y_meta
  let arm : CardDef :=
    { id := ⟨"simulation-classic-hala-weapon"⟩
      front := { name := "Test Hala weapon", types := [.weapon], subtypes := [if sword then .sword else .club]
                 power := some 2, abilities := [FabCards.WTR.weaponAttackAbility 1] } }
  let wall : CardDef :=
    { id := ⟨"simulation-classic-hala-defense"⟩
      front := { name := "Test Hala blocker", types := [.action], defense := some 4 } }
  let (junk, wrong) ← placeCard (board [mentor, reward, arm, wall]) payer .deck neutral
  let (prize, objective) ← placeCard junk payer .deck reward
  let (withMentor, source) ← revealAtStart prize mentor earlier reveal
  let (armed, weapon) ← placeCard withMentor payer .weapon arm
  let (ready, defender) ← placeInHand armed opponent wall
  let defending ← runActions ready (⟨.player payer, .attackWeapon weapon⟩ :: (passBoth ++ passBoth))
  let guarded ← if hit then some defending else runActions defending [⟨.player opponent, .defendCard defender⟩]
  let dealt ← runActions guarded (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let fires := reveal && sword && hit
  let processed ← if fires then resolveSingleTrigger dealt else some dealt
  let finished ← collect processed source objective wrong (fires && earlier == 1)
  let link ← finished.combat.bind CombatChain.activeLink?
  return dealt.pendingTriggers.length == (if fires then 1 else 0) &&
    linkHasKeyword finished link .goAgain == fires && checkMentor finished mentor reward source earlier fires

#guard [0, 1].all fun earlier => [true, false].all fun reveal => [true, false].all fun sword =>
  [true, false].all fun hit => hala earlier reveal sword hit == some true

end FabTest.RvdMentorSimulations
