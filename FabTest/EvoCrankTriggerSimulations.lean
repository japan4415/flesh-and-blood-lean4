module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoCrankTriggerSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def fixture (name : String) (subtypes : List Subtype) (color : Option ColorStrip)
    (mech : Bool := true) : CardDef :=
  { id := ⟨name⟩
    front :=
      { name, types := [.action], subtypes, color, power := some 4, cost := some { actionPoints := 1 }
        supertypes := if mech then [.class_ .mechanologist] else [.generic] } }

private def mechAttack := fixture "Crank test attack" [.attack] (some .blue)
private def ordinaryAttack := fixture "Crank test generic attack" [.attack] (some .blue) false

private def ally : CardDef :=
  { id := ⟨"Crank test ally"⟩
    front := { name := "Crank test ally", types := [.action], subtypes := [.ally], life := some 12 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [mechAttack, ordinaryAttack, ally]⟩, active := some payer,
    phase := .actionPhase, turn := 5, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 10 }

private def steamOf (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .steam)).getD 0

private def permanent (s : GameState) (card : CardDef) : Option ObjId :=
  (s.zone (.player payer .permanent)).find? fun id => (s.cardDefOf? id).any (·.id == card.id)

private def cardStack (s : GameState) (card : CardDef) : Option ObjId :=
  (s.zone .stack).find? fun id => (s.cardDefOf? id).any (·.id == card.id)

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def mode (index : Nat) : Action := ⟨.player payer, .pickMode index⟩
private def shuffle (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩

private def cogAndSteamCanister (gem : Bool) (accept : Bool) : Option Bool := do
  let source := EVO_072_Y
  let (s, item) ← placeInHand (board [source, EVO_000_Y, EVO_077_B]) payer source
  let (s, material) ← placeCard s payer (if gem then .hand else .permanent) (if gem then EVO_000_Y else EVO_077_B)
  let ready := if gem then s.setPool payer { actionPoints := 2 } else s
  let cast ← runActions ready [play item]
  let choice ← if gem then do
      let pitched ← runActions cast [⟨.player payer, .pitchCard material⟩]
      resolveSingleTrigger pitched
    else runActions cast (⟨.player payer, .activateAbility material 0⟩ :: passBoth)
  let card ← cardStack choice source
  let .chooseModal player _ _ _ options _ :: _ := choice.pending | none
  let reward ← options.idxOf? (.prim (.addCounter (.declared card) .steam (.const 1)))
  let funded ← runActions choice [mode (if !gem || accept then reward else 0)]
  let offered ← runActions funded passBoth
  let entered ← runActions offered [⟨.player payer, .pickMay false⟩]
  let id ← permanent entered source
  return player == payer && options.contains .nop == gem && steamOf choice card == 0 &&
    steamOf funded card == (if !gem || accept then 1 else 0) &&
    steamOf entered id == (if !gem || accept then 2 else 1)

#guard cogAndSteamCanister false true == some true
#guard [true, false].all fun accept => cogAndSteamCanister true accept == some true

private def lens (withColor : Bool) : Option Bool := do
  let top := fixture "Prismatic Lens deck prime" [.attack] (if withColor then some .red else none)
  let eligible := fixture "Prismatic Lens match" [.item] (some .red)
  let other := fixture "Prismatic Lens distinct color" [.item] (some .yellow)
  let (s, source) ← placeCard (board [EVO_071_Y, top, eligible, other]) payer .permanent EVO_071_Y
  let (s, original) ← placeCard s payer .deck top
  let (s, matching) ← placeCard s payer .banished eligible
  let (s, wrong) ← placeCard s payer .banished other
  let (s, hidden) ← placeCard s payer .banished eligible
  let ready := updateSingleObject s hidden fun obj => { obj with faceDown := true }
  let activation : Action := ⟨.player payer, .activateAbility source 1⟩
  let cast ← runActions ready (activation :: [⟨.player payer, .pass⟩])
  let (choosing, events) ← (step 64 cast ⟨.player opponent, .pass⟩).toOption
  let actions := legalActions choosing
  let settled ← if withColor then runActions choosing [shuffle (some matching), shuffle none] else some choosing
  let first := (settled.zone (.player payer .deck)).head?
  return events.contains (.revealed payer original top.id) &&
    actions.contains (shuffle (some matching)) == withColor &&
    !(actions.contains (shuffle (some wrong))) && !(actions.contains (shuffle (some hidden))) &&
    (first.bind settled.cardDefOf?).any (·.id == if withColor then eligible.id else top.id) &&
    !(legalActions settled).contains activation

#guard [false, true].all fun sameColor => lens sameColor == some true

private def grenade (source : CardDef) (damage : Int) (mech hitsHero remove : Bool) : Option Bool := do
  let attack := if mech then mechAttack else ordinaryAttack
  let (s, item) ← placeCard (board [source]) payer .permanent source
  let (s, cast) ← placeInHand s payer attack
  let (s, living) ← if hitsHero then some (s, none)
    else (placeCard s opponent .permanent ally).map (fun (s, id) => (s, some id))
  let target := living.map (fun id => (⟨.player payer, .pickObjectTarget id⟩ : Action))
  let announcement := if hitsHero then [] else target.toList
  let opened ← runActions s (play cast :: announcement ++ passBoth ++ passBoth)
  let combat ← if hitsHero then runActions opened (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
    else runActions opened passBoth
  let eligible := mech && hitsHero
  let entered := if remove then (destroyObject combat item).1 else combat
  let finished ← if eligible then resolveSingleTrigger entered else some entered
  return combat.pendingTriggers.length == (if eligible then 1 else 0) &&
    finished.lifeOf opponent == 30 - (if hitsHero then 4 else 0) - (if eligible then damage else 0) &&
    (finished.locate item).isNone == (eligible || remove)

#guard [(EVO_084_R,4), (EVO_085_Y,3), (EVO_086_B,2)].all fun (source, damage) =>
  grenade source damage true true false == some true &&
  grenade source damage true true true == some true &&
  grenade source damage false true false == some true &&
  grenade source damage true false false == some true

private def collider (source : CardDef) (steam : Nat) (remove : Bool) : Option Bool := do
  let attack := EVO_162_R
  let (s, item) ← placeCard (board [source, attack]) payer .permanent source
  let (s, crate) ← placeInHand s payer attack
  let (s, _) ← placeCard s payer .deck mechAttack
  let loaded := updateSingleObject s item (·.addCounterVal .steam steam)
  let paid ← runActions loaded [play crate, ⟨.player payer, .pickMay true⟩]
  let modified := if remove then (destroyObject paid item).1 else updateSingleObject paid item (·.removeCounterVal .steam 1)
  let powered ← resolveSingleTrigger modified
  let attacking ← runActions powered passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (powered.locate item).isNone && linkAttackPower attacking link ==
    (attack.front.power.getD 0).toNat + (if remove then 0 else steam - 1)

#guard [(EVO_090_R,4), (EVO_091_Y,3), (EVO_092_B,2)].all fun (source, count) =>
  [false, true].all fun remove => collider source count remove == some true

end FabTest.EvoCrankTriggerSimulations
