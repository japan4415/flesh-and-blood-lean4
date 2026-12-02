module

import FabCards.OUT
import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DaggerDefenseDebuffs

open Fab FabCards FabTest.CruSimulationFixtures

private def attack := WTR.WTR_203_R
private def block : CardDef :=
  { id := ⟨"fixture-defense-group-block"⟩
    front := { name := "Fixture block", types := [.block], defense := some 3 } }

private def candidate (name : String) (types : List CardType) (subtypes : List Subtype := []) : CardDef :=
  { id := ⟨name⟩, front := { name, types, subtypes, defense := some 3, cost := some {} } }

private def response := candidate "Fixture defense reaction" [.defenseReaction]
private def armor := candidate "Fixture helmet" [.equipment] [.head]
private def secondArmor := candidate "Fixture gauntlets" [.equipment] [.arms]
private def attackDefender := candidate "Fixture defending attack" [.action] [.attack]
private def actionDefender := candidate "Fixture defending non-attack" [.action]

private def board (cards : List CardDef) (active : PlayerId := payer) : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨[attack, block, response, armor, secondArmor, attackDefender, actionDefender] ++ cards⟩
    active := some active, turnOrder := [payer, opponent], phase := .actionPhase, turn := 7
    pending := [.priority active 0] }
  let assets : AssetPool := { resources := 20, actionPoints := 8 }
  (((s.setLife payer 40).setLife opponent 40).setPool payer assets).setPool opponent assets

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def swing (s : GameState) (dagger : ObjId) : Option GameState := do
  let attack ← runActions s (act (.attackWeapon dagger) :: passBoth ++ passBoth)
  let hit ← runActions attack (other .defendDone :: passBoth ++ passBoth)
  let after ← resolveSingleTrigger hit
  runActions after passBoth

private def newAttack (s : GameState) : Option GameState := do
  let (s, id) ← placeInHand s payer attack
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def effective (s : GameState) : Option (List Int) := do
  let link ← s.combat.bind CombatChain.activeLink?
  return link.defending.map (cardDefenseOnLink s link)

private def countsPending (s : GameState) : Nat :=
  s.activeEffects.countP fun effect =>
    match effect.target with
    | .nextDefendGroup owner _ => owner == opponent
    | _ => false

private def defenseGroup (daggerCard card : CardDef) (equipment twice : Bool) : Option Bool := do
  let (s, dagger) ← placeCard (board [daggerCard, card]) payer .weapon daggerCard
  let (s, another) ← if twice then placeCard s payer .weapon daggerCard else some (s, dagger)
  let first ← swing s dagger
  let struck ← if twice then swing first another else some first
  let (struck, unmatched) ← placeInHand struck opponent block
  let next ← newAttack struck
  let earlier ← runActions next [other (.defendCard unmatched), other .defendDone]
  let opened ← runActions earlier (passBoth ++ passBoth ++ passBoth)
  let (s, a) ← if equipment then placeCard opened opponent .head armor else placeInHand opened opponent card
  let (s, b) ← if equipment then placeCard s opponent .arms secondArmor else placeInHand s opponent card
  let (s, third) ← placeInHand s opponent block
  let pending ← newAttack s
  let staged ← runActions pending [other (.defendCard a), other (.defendCard b), other (.defendCard third)]
  let applied ← runActions staged [other .defendDone]
  let reduced := if twice then 1 else 2
  return countsPending earlier == (if twice then 2 else 1) && effective earlier == some [3] &&
    countsPending staged == countsPending earlier && countsPending applied == 0 &&
    (effective applied).any (fun values => values.count reduced == 2 && values.count 3 == 1)

#guard [(DYN.DYN_115, attackDefender, false), (OUT.OUT_007, actionDefender, false), (OUT.OUT_009, armor, true)].all
  fun (dagger, card, equips) => dagger.front.wfBool && [false, true].all fun twice =>
    defenseGroup dagger card equips twice == some true

private def nerve : Option Bool := do
  let daggerCard := OUT.OUT_005
  let (s, dagger) ← placeCard (board [daggerCard]) payer .weapon daggerCard
  let weakened ← swing s dagger
  let (s, a) ← placeInHand weakened opponent response
  let (s, b) ← placeInHand s opponent response
  let attacking ← newAttack s
  let before ← runActions attacking (other .defendDone :: passBoth ++ [act .pass])
  let first ← runActions before (other (.playCard a) :: passBoth.reverse)
  let second ← runActions first (act .pass :: other (.playCard b) :: passBoth.reverse)
  return countsPending before == 1 && countsPending first == 0 &&
    effective first == some [2] && (effective second).any (fun values => values.contains 2 && values.contains 3)

#guard OUT.OUT_005.front.wfBool && nerve == some true

private def boulder (buffed : Bool) : Option Bool := do
  let trap := OUT.OUT_106_Y
  let (s, ourArmor) ← placeCard (board [trap] opponent) payer .head armor
  let (s, theirArmor) ← placeCard s opponent .arms secondArmor
  let modifier : ContinuousEffect := {
    id := 0, source := theirArmor, controller := opponent, target := .nextAttack .any
    op := .addPower 2, duration := .thisTurn, timestamp := ⟨0⟩ }
  let (s, trapId) ← placeInHand { s with activeEffects := if buffed then [modifier] else [] } payer trap
  let (s, source) ← placeInHand s opponent attack
  let started ← runActions s (other (.playCard source) :: passBoth.reverse ++ passBoth.reverse)
  let ready ← runActions started (act .defendDone :: passBoth.reverse ++ [other .pass])
  let defended ← runActions ready (act (.playCard trapId) :: passBoth)
  let counters (state : GameState) (id : ObjId) := ((state.obj? id).map (·.counterCount .minusOneDefense)).getD 0
  if !buffed then return defended.pendingTriggers.isEmpty && counters defended theirArmor == 0
  let choosing ← resolveSingleTrigger defended
  let done ← runActions choosing [act (.pickMode 0)]
  return counters done theirArmor == 1 && counters done ourArmor == 0

#guard OUT.OUT_106_Y.front.wfBool && [false, true].all fun buffed => boulder buffed == some true

end FabTest.DaggerDefenseDebuffs
