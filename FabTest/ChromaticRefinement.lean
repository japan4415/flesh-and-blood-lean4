module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ChromaticRefinement

open Fab FabCards FabTest.CruSimulationFixtures

private def instant (name : String) (color : ColorStrip) (cost : Nat) (damage : List Nat) : CardDef :=
  { id := ⟨name⟩, front := {
    name, types := [.instant], color := some color, cost := some { resources := cost },
    playEffect := some { body := .seqL (damage.map fun amount =>
      .prim (.dealDamage .arcane (.seated opponent) (.const (Int.ofNat amount)))) } } }

private def physicalAttack : CardDef :=
  { id := ⟨"Refinement Attack"⟩, front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], color := some .blue,
    cost := some { resources := 2, actionPoints := 1 }, power := some 4, defense := some 3 } }

private def action (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def setup (refinement : CardDef) (cards : List CardDef) (kind : DamageKind) :
    Option GameState := do
  let initial : GameState := {
    config := .ccDuel, cards := ⟨refinement :: cards⟩, active := some payer, turn := 3,
    phase := .startPhase, turnOrder := [payer, opponent] }
  let initial := ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 1 }
  let (initial, aura) ← placeCard initial payer .permanent refinement
  let shield := Effect.prim (.preventNextDamage .controller (.const 2) .thisTurn (some kind))
  let (initial, _) ← (advance 64 { initial with
    pending := [.run opponent aura false [] [shield], .actionPhaseStart payer] } []).toOption
  resolveSingleTrigger initial

private def arcaneResult (refinement : CardDef) (color incorrect : ColorStrip) : Option Bool := do
  let unrelated := instant "Refinement Other Card" incorrect 0 [1]
  let qualifying := instant "Refinement Matching Card" color 2 [1, 2]
  let ready ← setup refinement [unrelated, qualifying] .arcane
  let (ready, other) ← placeInHand ready payer unrelated
  let (ready, matching) ← placeInHand ready payer qualifying
  let unchanged ← runActions ready (action (.playCard other) :: passBoth)
  let accepted ← runActions unchanged [action (.playCard matching)]
  let [source] := accepted.zone .stack | none
  let done ← runActions accepted passBoth
  return refinement.wfBool && (ready.zone (.player payer .permanent)).isEmpty &&
    unchanged.lifeOf opponent == 30 && (unchanged.poolOf payer).resources == 1 &&
    (accepted.poolOf payer).resources == 0 && done.lifeOf opponent == 27 &&
    accepted.activeReplacements.any (fun effect => effect.onlyDamageSource == some source) &&
    !(done.activeReplacements.any (fun effect => effect.onlyDamageSource == some source))

private def physicalResult : Option Bool := do
  let ready ← setup OMN.OMN_195_B [physicalAttack] .physical
  let (ready, attack) ← placeInHand ready payer physicalAttack
  let entering ← runActions ready (action (.playCard attack) :: passBoth ++ passBoth)
  let link ← entering.combat.bind CombatChain.activeLink?
  let layer ← link.attack
  let done ← runActions entering (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  return linkAttackPower entering link == 4 &&
    entering.activeReplacements.any (fun effect => effect.onlyDamageSource == some layer) &&
    (entering.poolOf payer).resources == 0 && done.lifeOf opponent == 27 &&
    !(done.activeReplacements.any (fun effect => effect.onlyDamageSource == some layer))

#guard arcaneResult OMN.OMN_193_R .red .blue == some true
#guard arcaneResult OMN.OMN_194_Y .yellow .red == some true
#guard physicalResult == some true

end FabTest.ChromaticRefinement
