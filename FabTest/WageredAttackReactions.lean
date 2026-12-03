module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.WageredAttackReactions

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Wager reaction test attack"⟩
    front := {
      name := "Wager reaction test attack", types := [.action], subtypes := [.attack]
      power := some 7, defense := some 2, cost := some { actionPoints := 1 } } }

private def helmet : CardDef :=
  { id := ⟨"Wager reaction test equipment"⟩
    front := { name := "Wager reaction test equipment", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def reply : CardDef :=
  { id := ⟨"Wager reaction test defense reaction"⟩
    front := {
      name := "Wager reaction test defense reaction", types := [.defenseReaction]
      defense := some 3, cost := some {} } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def reacting (extra : List CardDef) (blocks : Bool) :
    Option (GameState × ObjId × Option (ObjId × ObjId)) := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨attack :: helmet :: reply :: extra⟩, active := some payer
    turn := 2, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 3 }
  let (s, fromHand) ← placeInHand s payer attack
  let (s, hand) ← placeInHand s opponent attack
  let (s, cap) ← placeCard s opponent .head helmet
  let declared ← runActions s (act (.playCard fromHand) :: passBoth ++ passBoth)
  let guard := if blocks then [defAct (.defendCard hand), defAct (.defendCard cap)] else []
  let ready ← runActions declared (guard ++ [defAct .defendDone] ++ passBoth)
  let link ← ready.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let defenders ← if !blocks then some none else do
    let hand ← link.defending.find? fun id => (ready.cardDefOf? id).any (·.id == attack.id)
    let cap ← link.defending.find? fun id => (ready.cardDefOf? id).any (·.id == helmet.id)
    some (some (hand, cap))
  return (ready, id, defenders)

private def registerWager (s : GameState) (wagerer : Option PlayerId) (attack : ObjId) : GameState :=
  (wagerer.map fun player => (execPrim s player attack [] (.wager .currentAttack .draw)).1).getD s

private def dealersGrip (wagerer : Option PlayerId) : Option Bool := do
  let gear := MPW.MPW_019
  let (s, active, defenders) ← reacting [gear] true
  let (_, cap) ← defenders
  let (s, equipped) ← placeCard s payer .arms gear
  let live := registerWager s wagerer active
  let activate (target : ObjId) := act (.activateAbility equipped 0 (some target))
  let actions := legalActions live
  if wagerer.isNone then return !(actions.contains (activate active))
  let done ← runActions live (activate active :: passBoth)
  return gear.wfBool && actions.contains (activate active) && !(actions.contains (activate cap)) &&
    (done.locate equipped).isNone && done.poolOf payer == { resources := 8, actionPoints := 2 } &&
    activeAttackPower? done == some 8

#guard [none, some payer, some opponent].all fun wagerer => dealersGrip wagerer == some true

private def intoTheMuck (wagerer : Option PlayerId) (blocks pendingReply : Bool) : Option Bool := do
  let card := MPW.MPW_023_R
  let (s, active, defenders) ← reacting [card] blocks
  let (s, fromHand) ← placeInHand s payer card
  let (s, reaction) ← placeInHand s opponent reply
  let live := registerWager s wagerer active
  let live ← if pendingReply then
      runActions live [act .pass, defAct (.playCard reaction), defAct .pass]
    else some live
  let play := act (.playCard fromHand)
  let playable := (legalActions live).contains play
  if wagerer != some payer then return !playable
  let offered ← runActions live (play :: passBoth)
  let some (block, cap) := defenders | return card.wfBool && playable && (offered.zone (.player opponent .banished)).isEmpty
  let pick (id : ObjId) := act (.pickShuffleCard (some id))
  let choices := legalActions offered
  let noStackTargets := (offered.zone .stack).all fun id => !(choices.contains (pick id))
  let done ← runActions offered [pick block, act (.pickShuffleCard none)]
  return card.wfBool && playable && choices.contains (pick block) && !(choices.contains (pick cap)) &&
    noStackTargets && (done.locate block).isNone && done.locate cap == some .combatChain &&
    (done.zone (.player opponent .banished)).any fun id => (done.cardDefOf? id).any (·.id == attack.id)

#guard [none, some payer, some opponent].all fun wagerer =>
  [false, true].all fun blocks => [false, true].all fun pendingReply => intoTheMuck wagerer blocks pendingReply == some true

end FabTest.WageredAttackReactions
