module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArcaneFrostbiteTriggers

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Fixture Permafrost attack"⟩
    front := {
      name := "Fixture Permafrost attack", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some 5 } }

private def ice : CardDef :=
  { id := ⟨"Fixture Permafrost Ice card"⟩
    front := {
      name := "Fixture Permafrost Ice card", types := [.action], supertypes := [.talent .ice],
      cost := some { actionPoints := 1 } } }

private def staff : CardDef :=
  { id := ⟨"Fixture Permafrost staff"⟩
    front := {
      name := "Fixture Permafrost staff", types := [.weapon], subtypes := [.staff],
      abilities := [.activated .instant false {} [] none false {
        body := .prim (.dealDamage .arcane (.seated payer) (.const 3)) }] } }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def passPriority (s : GameState) : Option GameState := do
  let a ← (legalActions s).find? (·.kind == .pass)
  runActions s [a]

private def fuseSigil (sigil : CardDef) (fused : Bool) : Option (GameState × ObjId) := do
  let state : GameState := {
    config := .ccDuel, cards := ⟨[sigil, attack, ice, staff, ELE.ELE_111]⟩, active := some payer,
    turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := (((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 })
    |>.setPool opponent { resources := 4 }
  let (s, strike) ← placeInHand s payer attack
  let (s, response) ← placeInHand s opponent sigil
  let (s, witness) ← placeInHand s opponent ice
  let (s, wand) ← placeCard s opponent .weapon staff
  let defending ← runActions s (act payer (.playCard strike) :: passBoth ++ passBoth)
  let reacting ← runActions defending (act opponent .defendDone :: passBoth)
  let holding ← passPriority reacting
  let choosing ← runActions holding [act opponent (.playCard response), act opponent (.pickMay fused)]
  let paid ← if fused then runActions choosing [act opponent (.pickHandCostCard witness)] else some choosing
  let done ← (passPriority paid).bind passPriority
  return (done, wand)

private def cast (s : GameState) (wand : ObjId) : Option GameState := do
  let holding ← passPriority s
  let casted ← runActions holding [act opponent (.activateAbility wand 0)]
  (passPriority casted).bind passPriority

private def countFrostbites (s : GameState) : Nat :=
  controlledPermanentCount s payer ELE.ELE_111.id

private def verify (sigil : CardDef) (fused : Bool) : Option Bool := do
  let (active, wand) ← fuseSigil sigil fused
  let guarded := (execPrim active payer wand [] (.preventNextDamage .controller (.const 3) .thisTurn)).1
  let blocked ← cast guarded wand
  let damaged ← cast blocked wand
  let resolved ← if fused then resolveSingleTrigger damaged else some damaged
  let further ← cast resolved wand
  let count := if fused then 3 else 0
  return sigil.front.wfBool && active.delayedTriggers.length == (if fused then 1 else 0) &&
    blocked.delayedTriggers.length == active.delayedTriggers.length && blocked.lifeOf payer == 30 &&
    damaged.delayedTriggers.isEmpty && damaged.lifeOf payer == 27 &&
    countFrostbites damaged == 0 && countFrostbites resolved == count &&
    countFrostbites further == count && further.lifeOf payer == 24

#guard [UPR.UPR_106_R, UPR.UPR_107_Y, UPR.UPR_108_B].all fun sigil =>
  verify sigil true == some true && verify sigil false == some true

end FabTest.ArcaneFrostbiteTriggers
