module

import FabCards.PEN
import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.BubbaLubba

open Fab FabCards FabTest.CruSimulationFixtures

private def bubba := PEN.PEN_157_Y
private def aura := HNT.HNT_167
private def ordinaryAura : CardDef :=
  { id := ⟨"Bubba test ordinary aura"⟩
    front := { name := "Bubba test ordinary aura", types := [.action], subtypes := [.aura] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def checks : Option Bool := do
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[bubba, aura, ordinaryAura]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let ready := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 3, resources := 4 }
  let (ready, hand) ← placeInHand ready payer bubba
  let installed ← runActions ready (act (.playCard hand) :: passBoth)
  let [ally] := installed.zone (.player payer .permanent) | none
  let paidAttack ← runActions installed [act (.activateAbility ally 0)]
  let attacking ← runActions paidAttack passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let cost := act (.activateAbility ally 1 (some ally))
  let noAuras ← runActions installed (cost :: passBoth)
  let (ready, ordinary) ← placeCard installed opponent .permanent ordinaryAura
  let ready := createTokens (createTokens ready payer aura.id 1) opponent aura.id 1
  let ours ← (ready.zone (.player payer .permanent)).find? (· != ally)
  let theirs ← (ready.zone (.player opponent .permanent)).find? (· != ordinary)
  let paying ← runActions ready [cost]
  let choosing ← runActions paying passBoth
  let select := Effect.prim (.destroy (.declared theirs))
  let .chooseModal _ _ _ _ choices _ :: _ := choosing.pending | none
  let index ← choices.idxOf? select
  let done ← runActions choosing [act (.pickMode index)]
  return bubba.wfBool && bubba.front.keywords.contains .wateryGrave &&
    (installed.obj? ally).any (fun obj => obj.counterCount .plusOnePower == 1) &&
    (paidAttack.obj? ally).any (·.tapped) && (paidAttack.poolOf payer).resources == 0 &&
    link.attackSource == some ally && linkAttackPower attacking link == 2 &&
    (noAuras.poolOf payer).actionPoints == 2 && (paying.obj? ally).any (fun obj => obj.counterCount .plusOnePower == 0) &&
    choices.length == 2 && done.locate theirs == none && (done.locate ours).isSome &&
    (done.locate ordinary).isSome && (done.poolOf payer).actionPoints == 2 &&
    !(legalActions done).contains cost

#guard checks == some true

end FabTest.BubbaLubba
