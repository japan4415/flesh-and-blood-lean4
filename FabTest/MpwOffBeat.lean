module

import FabDriver.DecisionProgress
meta import FabDriver.DecisionProgress

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpwOffBeat

open Fab FabCards FabTest.CruSimulationFixtures

private def offBeat := MPW.MPW_066_B
private def sword : CardDef := {
  id := ⟨"Off Beat Sword"⟩, front := {
    name := "Fixture Sword", types := [.weapon], subtypes := [.sword, .oneHanded],
    power := some 3, abilities := [WTR.weaponAttackAbility 0] } }
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[offBeat, sword, MPW.MPW_134, MPW.MPW_135]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def token (s : GameState) (owner : PlayerId) (card : CardDef) : Option (GameState × ObjId) :=
  addObject s (.player owner .permanent) (enteringToken s owner card.id false) .top
private def choices (s : GameState) : List Effect :=
  match s.pending with
  | .chooseModal _ _ _ _ modes _ :: _ => modes
  | _ => []
private def choose (s : GameState) (targets : List ObjId) : Option (GameState × List Event) := do
  let index ← (choices s).findIdx? fun
    | .prim (.choosePermanentsToDestroy _ _ selected ..) => selected == targets
    | _ => false
  (step 64 s (act (.pickMode index))).toOption

private def destroysDistinct (accept : Bool) : Option Bool := do
  let (s, blade) ← placeCard board payer .weapon sword
  let (s, spare) ← placeCard s payer .weapon sword
  let (s, action) ← placeInHand s payer offBeat
  let (s, dance) ← token s opponent MPW.MPW_134
  let (s, anotherDance) ← token s payer MPW.MPW_134
  let (s, flurry) ← token s opponent MPW.MPW_135
  let offered ← runActions s ([act (.playCard action), act (.pickWeaponTarget blade)] ++ passBoth)
  let (after, events, grouped) ← if !accept then do
    let (after, events) ← choose offered []
    some (after, events, true)
  else do
    let (one, events) ← choose offered [dance]
    guard (FabDriver.decisionProgress one payer [] == some (.selection 1 2 false [flurry]))
    guard (FabDriver.decisionProgress one opponent [] == none)
    let (after, resolution) ← choose one [dance, flurry]
    some (after, resolution, events.isEmpty && (choices one).length == 2)
  return offBeat.wfBool && grouped &&
    after.locate anotherDance == some (.player payer .permanent) &&
    after.locate dance == (if accept then none else some (.player opponent .permanent)) &&
    after.locate flurry == (if accept then none else some (.player opponent .permanent)) &&
    (after.obj? blade).any (fun obj => obj.plusPowerCounters == (if accept then 2 else 0)) &&
    (after.obj? spare).any (·.plusPowerCounters == 0) &&
    events.countP (fun | .destroyed _ => true | _ => false) == (if accept then 2 else 0)

#guard destroysDistinct true == some true
#guard destroysDistinct false == some true

end FabTest.MpwOffBeat
