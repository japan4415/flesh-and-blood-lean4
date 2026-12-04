module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.NervesOfSteel

open Fab FabCards FabTest.CruSimulationFixtures

private def nerves := EVR.EVR_023_B

private def equipment (keyword : KeywordInst) (slot : Subtype := .chest) : CardDef := {
  id := ⟨"Nerves equipment fixture " ++ toString (repr keyword) ++ toString (repr slot)⟩
  front := { name := "Fixture Equipment", types := [.equipment], subtypes := [slot]
             defense := some 4, keywords := [keyword] } }

private def strike : CardDef := {
  id := ⟨"Nerves attack fixture"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack]
    power := some 2, cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[nerves, strike] ++ cards⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 3, actionPoints := 1 }

private def install (s : GameState) : Option GameState := do
  let (s, held) ← placeInHand s payer nerves
  let pending ← runActions s (⟨.player payer, .playCard held⟩ :: passBoth)
  resolveSingleTrigger pending

private def enter : Option Bool := do
  let chest := equipment .battleworn
  let head := equipment .battleworn .head
  let (s, first) ← placeCard (board [chest, head]) payer .chest chest
  let (s, other) ← placeCard s payer .head head
  let (s, rival) ← placeCard s opponent .chest chest
  let prepared := [first, other, rival].foldl (fun s id => updateSingleObject s id (·.addCounterVal .minusOneDefense 1)) s
  let selecting ← install prepared
  let .chooseModal chooser _ _ _ choices _ :: _ := selecting.pending | none
  let repaired ← runActions selecting [⟨.player payer, .pickMode 0⟩]
  let count (id : ObjId) := (repaired.obj? id).map (·.minusDefenseCounters)
  return nerves.wfBool && chooser == payer && choices == [.prim (.removeCounter (.declared first) .minusOneDefense (.const 1))] &&
    count first == some 0 && count other == some 1 && count rival == some 1

private def wear (keyword : KeywordInst) (higher : Bool) : Option Bool := do
  let armor := equipment keyword
  let (s, gear) ← placeCard (board [armor]) payer .chest armor
  let installed ← install s
  let start := { installed with active := some opponent, pending := [.priority opponent 0] }
  let (s, held) ← placeInHand (start.setPool opponent { actionPoints := 1 }) opponent strike
  let attacking ← runActions s (⟨.player opponent, .playCard held⟩ :: passBoth.reverse ++ passBoth.reverse)
  let blocking ← runActions attacking [⟨.player payer, .defendCard gear⟩, ⟨.player payer, .defendDone⟩]
  let link ← blocking.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let changed := if higher then
    applyChainLinkMod blocking opponent source [] (.paidAttack source) (.addPower (.const 1)) .thisChainLink
    else blocking
  let closed := (closeCombatChainStep changed).1
  return if keyword == .bladeBreak then (closed.locate gear).isNone
    else closed.locate gear == some (.player payer .chest) &&
      (closed.obj? gear).any (fun obj => obj.minusDefenseCounters == (if higher then 1 else 0))

private def afterDamage (damage : Bool) : Option Bool := do
  let ready ← install (board [])
  let source ← (ready.zone (.player payer .permanent)).head?
  let effect := if damage then Effect.prim (.dealDamage .arcane .controller (.const 1))
    else .prim (.loseLife .controller (.const 1))
  let (settled, _) ← (advance 64 { ready with
    pending := [.run payer source false [] [effect], .flushTriggers, .priority payer 0] } []).toOption
  let after ← if damage then resolveSingleTrigger settled else some settled
  return after.lifeOf payer == 29 && (after.locate source).isNone == damage

#guard enter == some true
#guard [KeywordInst.battleworn, .temper].all fun keyword =>
  wear keyword false == some true && wear keyword true == some true
#guard wear .bladeBreak false == some true
#guard afterDamage true == some true
#guard afterDamage false == some true

end FabTest.NervesOfSteel
