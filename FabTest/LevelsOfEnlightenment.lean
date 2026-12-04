module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.LevelsOfEnlightenment

open Fab FabCards.MST FabTest.CruSimulationFixtures

private def blue : CardDef :=
  { id := ⟨"Levels fixture blue"⟩, front := { name := "Blue fixture", color := some .blue, pitch := some 3 } }

private def red : CardDef :=
  { id := ⟨"Levels fixture red"⟩, front := { name := "Red fixture", color := some .red, pitch := some 1 } }

private def draw : Effect := .prim (.draw .controller (.const 1))
private def power : Effect := .grant .self_ (.addPower (.const 2)) .thisChainLink
private def goAgain : Effect := .grant .self_ (.grantKeyword .goAgain) .thisChainLink

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def resolve (blueCount : Nat) (chosen : List Effect) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MST_077_B, red, blue]⟩, active := some payer
    phase := .actionPhase, turn := 4, turnOrder := [payer, opponent], pending := [.priority payer 0]
    pitchedCardFacesThisTurn := ((payer, red.front) :: List.replicate blueCount (payer, blue.front)) ++
      [(opponent, blue.front)] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 1 }
  let (s, _) ← placeCard s payer .deck red
  let (s, _) ← placeCard s payer .pitch blue
  let (s, card) ← placeInHand s payer MST_077_B
  let attacked ← runActions s (act (.playCard card) :: passBoth)
  let [trigger] := attacked.pendingTriggers | none
  let proposed ← runActions attacked [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let (stacked, distinctChoices) ← if blueCount == 0 then
      some (proposed, (proposed.zone .stack).length == 1)
    else do
      let .chooseTriggerMode _ _ request :: _ := proposed.pending | none
      let mode ← request.modes.findIdx? (· == Effect.seqL chosen)
      let decided ← runActions proposed [act (.pickMode mode)]
      let expected := if blueCount == 1 then 3 else 6
      pure (decided, request.modes.length == expected && decide request.modes.Nodup)
  let resolved ← runActions stacked passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return distinctChoices && linkAttackPower resolved link == (if chosen.contains power then 5 else 3) &&
    linkHasKeyword resolved link .goAgain == chosen.contains goAgain &&
    (resolved.zone (.player payer .hand)).length == (if chosen.contains draw then 1 else 0)

#guard MST_077_B.wfBool
#guard resolve 0 [] == some true
#guard resolve 1 [draw] == some true
#guard resolve 2 [goAgain, power] == some true
#guard resolve 2 [power, draw] == some true
#guard resolve 3 [power, draw, goAgain] == some true
#guard resolve 4 [goAgain, draw, power] == some true

end FabTest.LevelsOfEnlightenment
