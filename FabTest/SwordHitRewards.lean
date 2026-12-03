module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.SwordHitRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def sword : CardDef :=
  { id := ⟨"Sword reward test sword"⟩
    front := {
      name := "Sword reward test sword", types := [.weapon], subtypes := [.sword], power := some 3
      abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .weaponAttack }] } }

private def filler (name : String) (types : List CardType := [.action]) (subtypes : List Subtype := []) :
    CardDef :=
  { id := ⟨name⟩, front := { name, types, subtypes, cost := some {}, defense := some 2 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨sword :: cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 5, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def start (s : GameState) (weapon : ObjId) : Option GameState :=
  runActions s (act (.attackWeapon weapon) :: passBoth ++ passBoth)

private def reactions (s : GameState) : Option GameState :=
  runActions s (defAct .defendDone :: passBoth)

private def closeAfterHit (s : GameState) : Option GameState := do
  let resolved ← runActions s passBoth
  return (closeCombatChainStep resolved).1

private def drawn (threshold : Bool) : Option Bool := do
  let card := MPW.MPW_030_Y
  let drawnCard := filler "Drawn to the Blade draw"
  let (s, chosen) ← placeCard (board [card, drawnCard]) payer .weapon sword
  let (s, other) ← placeCard s payer .weapon sword
  let (s, _) ← placeCard s payer .deck drawnCard
  let (s, source) ← placeInHand s payer card
  let s := if threshold then updateSingleObject s chosen (·.addCounterVal .plusOnePower 1) else s
  let prepared ← runActions s ([act (.playCard source), act (.pickWeaponTarget chosen)] ++ passBoth)
  let lowered := updateSingleObject prepared chosen (·.removeCounterVal .plusOnePower 1)
  let first ← start lowered other >>= reactions
  let firstHit ← runActions first passBoth
  let closed ← closeAfterHit firstHit
  let second ← start closed chosen >>= reactions
  let secondHit ← runActions second passBoth
  let done ← if threshold then resolveSingleTrigger secondHit else some secondHit
  let hitWatches (state : GameState) := state.delayedTriggers.countP fun trigger =>
    match trigger.watch with
    | .attackHitThisTurn _ _ => true
    | _ => false
  return card.wfBool && (prepared.obj? chosen).any (fun object =>
      object.counterCount .plusOnePower == if threshold then 2 else 1) &&
    firstHit.pendingTriggers.isEmpty && (closed.zone (.player payer .hand)).isEmpty &&
    hitWatches prepared == (if threshold then 1 else 0) && hitWatches done == 0 &&
    (done.zone (.player payer .hand)).length == (if threshold then 1 else 0)

#guard [false, true].all fun threshold => drawn threshold == some true

private def honed (threshold take : Bool) : Option Bool := do
  let card := MPW.MPW_031_B
  let valid := filler "Honed for Honor reaction" [.attackReaction]
  let invalid := filler "Honed for Honor action"
  let (s, chosen) ← placeCard (board [card, valid, invalid]) payer .weapon sword
  let (s, target) ← placeCard s payer .graveyard valid
  let (s, wrong) ← placeCard s payer .graveyard invalid
  let (s, source) ← placeInHand s payer card
  let s := updateSingleObject s chosen (·.addCounterVal .plusOnePower (if threshold then 2 else 1))
  let selecting ← runActions s ([act (.playCard source), act (.pickWeaponTarget chosen)] ++ passBoth)
  let picked := act (.pickShuffleCard (some target))
  let options := legalActions selecting
  let done ← if threshold then
      runActions selecting ((if take then [picked] else []) ++ [act (.pickShuffleCard none)])
    else some selecting
  return card.wfBool && options.contains picked == threshold &&
    !options.contains (act (.pickShuffleCard (some wrong))) &&
    (done.poolOf payer).actionPoints == 4 &&
    ((done.zone (.player payer .deck)).head?.bind done.cardDefOf?).map (·.id) ==
      (if threshold && take then some valid.id else none)

#guard [false, true].all fun threshold => [false, true].all fun take => honed threshold take == some true

private def counterReward (card : CardDef) (withCounter accept : Bool) : Option Bool := do
  let arsenal := filler "Weapon hit arsenal"
  let aura := filler "Weapon hit aura" [.action] [.aura]
  let hand := filler "Weapon hit hand"
  let (s, weapon) ← placeCard (board [card, arsenal, aura, hand]) payer .weapon sword
  let (s, theirArsenal) ← placeCard s opponent .arsenal arsenal
  let (s, theirAura) ← placeCard s opponent .permanent aura
  let (s, ourAura) ← placeCard s payer .permanent aura
  let (s, theirCard) ← placeInHand s opponent hand
  let (s, reaction) ← placeInHand s payer card
  let s := if withCounter then updateSingleObject s weapon (·.addCounterVal .plusOnePower 1) else s
  let reacting ← start s weapon >>= reactions
  let granted ← runActions reacting (act (.playCard reaction) :: passBoth)
  let hit ← runActions granted passBoth
  let paying ← resolveSingleTrigger hit
  let done ← if withCounter then runActions paying [act (.pickMay accept)] else some paying
  let paid := withCounter && accept
  return card.wfBool && (legalActions paying).contains (act (.pickMay true)) == withCounter &&
    (done.obj? weapon).any (fun object => object.counterCount .plusOnePower == if withCounter && !accept then 1 else 0) &&
    (done.locate theirArsenal).isNone == (paid && card.id == MPW.MPW_079_Y.id) &&
    (done.locate theirAura).isNone == (paid && card.id == MPW.MPW_083_B.id) &&
    (done.locate theirCard).isNone == (paid && card.id == MPW.MPW_089_R.id) &&
    done.locate ourAura == some (.player payer .permanent) &&
    done.lifeOf opponent == (if withCounter then 36 else 37)

#guard [MPW.MPW_079_Y, MPW.MPW_083_B, MPW.MPW_089_R].all fun card =>
  [false, true].all fun counter => [false, true].all fun accept =>
    counterReward card counter accept == some true

end FabTest.SwordHitRewards
