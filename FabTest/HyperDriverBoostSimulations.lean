module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.HyperDriverBoostSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def driver : CardDef :=
  { id := ⟨"boost-driver-fixture"⟩
    front := {
      name := "Hyper Driver", types := [.action], subtypes := [.item]
      supertypes := [.class_ .mechanologist], cost := some { actionPoints := 1 }
      entryCounters := [(.steam, 2)] } }

private def follower : CardDef :=
  { id := ⟨"boost-driver-follower"⟩
    front := {
      name := "Boost follower", types := [.action], subtypes := [.attack]
      keywords := [.boost], power := some 2, cost := some { actionPoints := 1 } } }

private def board (source : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[source, follower, driver]⟩, active := some payer, turn := 6
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 5, resources := 10 }

private def play (id : ObjId) (instant : Bool := false) : Action :=
  ⟨.player payer, .playCard id instant⟩

private def boostPower (s : GameState) : Option Nat := do
  let (s, _) ← placeCard s payer .deck driver
  let (s, next) ← placeInHand s payer follower
  let attacking ← runActions s ([play next, ⟨.player payer, .pickMay true⟩] ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return linkAttackPower attacking link

private def gasUp (source : CardDef) (bonus : Nat) (recover : Bool) : Option Bool := do
  let (s, visible) ← placeCard (board source) payer .banished driver
  let (s, hidden) ← placeCard s payer .banished driver
  let (s, opponentDriver) ← placeCard s opponent .banished driver
  let s := updateSingleObject s hidden (fun obj => { obj with faceDown := true })
  let (s, action) ← placeInHand s payer source
  let choice ← runActions s (play action :: passBoth)
  let .chooseShuffleCards player 1 [eligible] [] false (some options) :: _ := choice.pending | none
  let select := if recover then [Action.mk (.player payer) (.pickShuffleCard (some eligible))] else []
  let done ← runActions choice (select ++ [⟨.player payer, .pickShuffleCard none⟩])
  let moved := done.zone (.player payer .permanent)
  let count := moved.head?.bind done.obj? |>.map (·.counterCount .steam)
  return player == payer && eligible == visible && options.mayFail &&
    done.zone (.player payer .banished) == ([hidden] ++ (if recover then [] else [visible])) &&
    done.zone (.player opponent .banished) == [opponentDriver] &&
    count == (if recover then some 2 else none) &&
    boostPower done == some (2 + bonus)

private def reCharge (source : CardDef) (bonus : Nat) (onStack : Bool) : Option Bool := do
  let (s, id) ← if onStack then placeInHand (board source) payer driver
    else placeCard (board source) payer .permanent driver
  let setup ← if onStack then runActions s [play id]
    else some (updateSingleObject s id (·.addCounterVal .steam 2))
  let (setup, action) ← placeInHand setup payer source
  let ready := if onStack then
    { setup with activeEffects := [{
      id := setup.nextTimestamp, source := action, controller := payer, target := .player payer
      op := .nextCardAsInstant { nameIn := ["Re-Charge!"] } 0
      timestamp := ⟨setup.nextTimestamp⟩ }] }
  else setup
  let choosing ← runActions ready (play action onStack :: passBoth)
  let .chooseModal _ _ _ _ [_] _ :: _ := choosing.pending | none
  let paid ← runActions choosing [⟨.player payer, .pickMode 0⟩]
  let paid ← if onStack && !(paid.zone .stack).isEmpty then runActions paid passBoth else some paid
  let [installed] := paid.zone (.player payer .permanent) | none
  let counters ← (paid.obj? installed).map (·.counterCount .steam)
  return counters == 3 && boostPower paid == some (2 + bonus)

#guard [(EVO.EVO_222_R, 4), (EVO.EVO_223_Y, 3), (EVO.EVO_224_B, 2)].all fun (card, amount) =>
  gasUp card amount true == some true && gasUp card amount false == some true

#guard [(EVO.EVO_228_R, 4), (EVO.EVO_229_Y, 3), (EVO.EVO_230_B, 2)].all fun (card, amount) =>
  reCharge card amount false == some true && reCharge card amount true == some true

end FabTest.HyperDriverBoostSimulations
