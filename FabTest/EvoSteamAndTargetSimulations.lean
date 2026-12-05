module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoSteamAndTargetSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def card (name : String) (types : List CardType) (subtypes : List Subtype) : CardDef :=
  { id := ⟨name⟩, front := { name, types, subtypes } }

private def gear := card "Steam fixture armor" [.equipment] [.head]
private def weapon := card "Steam fixture weapon" [.weapon] [.oneHanded]
private def item := card "Steam fixture item" [.action] [.item]
private def decoy := card "Steam fixture aura" [.action] [.aura]
private def angel := card "Steam fixture Angel" [.token] [.angel, .ally]
private def demon := card "Steam fixture Demon" [.token] [.demon, .ally]

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 3, resources := 12 }

private def withSteam (s : GameState) (id : ObjId) (count : Nat) : GameState :=
  updateSingleObject s id (·.addCounterVal .steam count)

private def steam (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .steam)).getD 0

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def choose (id : ObjId) : Action := ⟨.player payer, .pickObjectTarget id⟩

private def systemFailure (n : Nat) (removeTarget : Bool) : Option Bool := do
  let initial := board [EVO_144_Y, gear, weapon, item, decoy]
  let (s, spell) ← placeInHand initial payer EVO_144_Y
  let (s, armor) ← placeCard s opponent .head gear
  let (s, sword) ← placeCard s payer .weapon weapon
  let (s, target) ← placeCard s opponent .permanent item
  let (s, unrelated) ← placeCard s opponent .permanent decoy
  let (s, hidden) ← placeCard s opponent .graveyard item
  let prepared := withSteam (withSteam (withSteam s target n) unrelated 4) sword 2
  let declaring ← runActions prepared [play spell]
  let actions := legalActions declaring
  let cast ← runActions declaring [choose target]
  let responding := if removeTarget then (destroyObject cast target).1 else cast
  let resolved ← runActions responding passBoth
  return ([armor, sword, target].all fun id => actions.contains (choose id)) &&
    ([unrelated, hidden].all fun id => !(actions.contains (choose id))) &&
    steam resolved target == 0 && steam resolved unrelated == 4 && steam resolved sword == 2 &&
    resolved.lifeOf opponent == (if !removeTarget && n ≥ 2 then 38 else 40)

#guard [0, 1, 2, 4].all fun n => systemFailure n false == some true
#guard systemFailure 4 true == some true

private def spring (attack : CardDef) : Option Bool := do
  let (s, source) ← placeInHand (board [attack, gear, item, decoy]) payer attack
  let (s, _) ← placeCard s payer .deck item
  let (s, armor) ← placeCard s opponent .head gear
  let (s, theirItem) ← placeCard s opponent .permanent item
  let (s, ourItem) ← placeCard s payer .permanent item
  let (s, theirAura) ← placeCard s opponent .permanent decoy
  let prepared := withSteam (withSteam (withSteam s theirItem 3) ourItem 5) theirAura 7
  let paid ← runActions prepared [play source, ⟨.player payer, .pickMay false⟩]
  let defending ← runActions paid (passBoth ++ passBoth)
  let hits ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let [trigger] := hits.pendingTriggers | none
  let typed := trigger.targetChoices hits == [(none, none)]
  let selecting ← resolveSingleTrigger hits
  let .chooseModal who _ _ _ effects :: _ := selecting.pending | none
  let selection ← effects.idxOf? (.prim (.removeAllCounters (.declared theirItem) (some .steam)))
  let resolved ← runActions selecting [⟨.player payer, .pickMode selection⟩]
  return typed && who == payer && effects.length == 2 &&
    effects.contains (.prim (.removeAllCounters (.declared armor) (some .steam))) &&
    steam resolved theirItem == 0 && steam resolved ourItem == 5 && steam resolved theirAura == 7

#guard [EVO_150_R, EVO_151_Y, EVO_152_B].all fun source => spring source == some true

private def sonata (n : Nat) : Option Bool := do
  let source := EVO_242_B
  let runechant := FabCards.ARC.ARC_112
  let (s, spell) ← placeInHand (board [source, runechant, decoy]) payer source
  let filled ← (List.range 4).foldlM (fun state _ =>
    (placeInHand state opponent decoy).map Prod.fst) s
  let cast ← runActions filled [
    play spell,
    ⟨.player payer, .pickHeroTarget opponent⟩,
    ⟨.player payer, .pickVariableResources (some n)⟩]
  let afterTokens ← runActions cast passBoth
  let resolved ← match afterTokens.pending with
    | .chanceShuffle hand :: _ =>
      runActions afterTokens [⟨.chance, .shuffleOrder (afterTokens.zone hand).reverse⟩]
    | _ => some afterTokens
  return (cast.poolOf payer).resources == 12 - 2 * n &&
    controlledPermanentCount afterTokens payer runechant.id == n &&
    (resolved.zone (.player opponent .hand)).length == (if n ≥ 6 then 1 else 4) &&
    (resolved.zone (.player opponent .graveyard)).length == (if n ≥ 6 then 3 else 0)

#guard [0, 5, 6].all fun n => sonata n == some true

private def waxOff (played : Option PlayerId) : Option Bool := do
  let source := EVO_239_B
  let zen := FabCards.CRU.CRU_075
  let attacker := EVO_150_R
  let s := board [source, zen, attacker]
  let (s, id) ← placeInHand s payer attacker
  let (s, reaction) ← placeInHand s opponent source
  let (s, _) ← placeCard s payer .deck attacker
  let started ← runActions s [play id, ⟨.player payer, .pickMay false⟩]
  let defending ← runActions started (passBoth ++ passBoth)
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ [⟨.player payer, .pass⟩])
  let recorded := { reacting with cardNamesPlayedThisTurn := played.toList.map (·, "Wax On") }
  let resolving ← runActions recorded [⟨.player opponent, .playCard reaction⟩]
  let resolved ← runActions resolving passBoth.reverse
  return controlledPermanentCount resolved opponent zen.id == (if played == some opponent then 1 else 0)

#guard [none, some payer, some opponent].all fun p => waxOff p == some true

private def slay : Option Bool := do
  let (s, spell) ← placeInHand (board [EVO_248_R, angel, demon]) payer EVO_248_R
  let (s, unfit) ← addObject s (.player opponent .permanent)
    { kind := .token demon.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let (s, target) ← addObject s (.player opponent .permanent)
    { kind := .token angel.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let declaring ← runActions s [play spell]
  let resolved ← runActions declaring (choose target :: passBoth)
  return (legalActions declaring).contains (choose target) &&
    !(legalActions declaring).contains (choose unfit) && (resolved.obj? target).isNone &&
    (resolved.obj? unfit).isSome

#guard slay == some true

end FabTest.EvoSteamAndTargetSimulations
