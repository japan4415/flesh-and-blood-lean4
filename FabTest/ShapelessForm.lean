module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShapelessForm

open Fab FabCards FabTest.CruSimulationFixtures

private def source := PEN.PEN_264_B
private def tiger := DYN.DYN_065
private def ordinary : CardDef := {
  id := ⟨"Shapeless Form attack fixture"⟩
  front := {
    name := "Shapeless Form attack fixture", types := [.action], subtypes := [.attack]
    cost := some { actionPoints := 1 }, power := some 3, defense := some 2 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[source, tiger, ordinary]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (withEphemeral : Bool) : Option Bool := do
  let (s, first) ← placeInHand board payer source
  let attack := if withEphemeral then tiger else ordinary
  let (s, second) ← placeInHand s payer attack
  let (s, spare) ← placeInHand s payer tiger
  let opened ← runActions s (act (.playCard first) :: passBoth ++ passBoth)
  let ready ← runActions opened (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  let form ← (ready.combat.bind CombatChain.activeLink?).bind (·.attack)
  let announcing ← runActions ready [act (.playCard second)]
  let [played] := announcing.zone .stack | none
  if !withEphemeral then return source.wfBool && announcing.pendingTriggers.isEmpty
  let [trig] := announcing.pendingTriggers | none
  let choosing ← resolveSingleTrigger announcing
  let .chooseModal player _ _ _ options _ :: _ := choosing.pending | none
  let name := ordinary.front.name
  let selected ← options.idxOf? (.prim (.modifyCardsByName (.namePlayedCard (some played)) (some name)))
  let named ← runActions choosing [act (.pickMode selected)]
  let attacking ← runActions named passBoth
  let renamed ← (attacking.combat.bind CombatChain.activeLink?).bind (·.attack)
  let hasName (s : GameState) (id : ObjId) (value : String) :=
    (s.characteristics id).any fun chars => chars.allNames.contains value
  return source.wfBool && player == payer && trig.source == form &&
    hasName named played name && hasName attacking renamed name &&
    hasName attacking renamed tiger.front.name && !(hasName attacking spare name) &&
    !(hasName attacking form name)

#guard [false, true].all fun ephemeral => scenario ephemeral == some true

end FabTest.ShapelessForm
