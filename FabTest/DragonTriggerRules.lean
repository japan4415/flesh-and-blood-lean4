module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DragonTriggerRules

open Fab FabCards FabTest.CruSimulationFixtures

private def cromai := UPR.UPR_010_R
private def dominia := UPR.UPR_008_R
private def ash := UPR.UPR_043
private def sandikai := UPR.UPR_003

private def sample (color : ColorStrip) : CardDef :=
  { id := ⟨"fixture-dragon-reveal-" ++ reprStr color⟩
    front := { name := "Fixture revealed card", types := [.action], color := some color } }

private def destroyAlly : CardDef :=
  { id := ⟨"fixture-dragon-destruction"⟩
    front := {
      name := "Fixture ally removal", types := [.instant], cost := some {}
      playEffect := some { targets := [{ kind := .permanent .controller, filter := { subtypes := [.ally] } }]
                           body := .prim (.destroy (.slot 0)) } } }

private def initial : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[cromai, dominia, sandikai, ash, sample .red, sample .blue, destroyAlly]⟩
    active := some payer, turnOrder := [payer, opponent], turn := 6, phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def summon (s : GameState) (invocation : CardDef) : Option (GameState × ObjId) := do
  let (ready, _) ← placeCard (createTokens s payer ash.id 1) payer .weapon sandikai
  let [material] := ready.zone (.player payer .permanent) | none
  let (held, card) ← placeInHand ready payer invocation
  let played ← runActions held ([act (.playCard card), act (.pickObjectTarget material)] ++ passBoth)
  let [dragon] := played.zone (.player payer .permanent) | none
  return (played, dragon)

private def once (attacked : Bool) : Option Bool := do
  let (s, dragon) ← summon initial cromai
  let before ← if attacked then
    let attacking ← runActions s (act (.activateAbility dragon 1) :: passBoth)
    resolveSingleTrigger attacking
    else some s
  let (held, removal) ← placeInHand before payer destroyAlly
  let removed ← runActions held ([act (.playCard removal), act (.pickObjectTarget dragon)] ++ passBoth)
  let done ← if attacked then some removed else resolveSingleTrigger removed
  return cromai.front.wfBool && cromai.back.any (·.wfBool) &&
    (before.poolOf payer).actionPoints == 6 &&
    removed.pendingTriggers.length == (if attacked then 0 else 1) &&
    (done.poolOf payer).actionPoints == (if attacked then 6 else 7)

#guard [false, true].all fun attacked => once attacked == some true

private def revealer (color : ColorStrip) : Option Bool := do
  let (s, top) ← placeCard initial payer .deck (sample color)
  let (s, hand) ← placeInHand s opponent (sample .blue)
  let (summoned, dragon) ← summon s dominia
  let attacking ← runActions summoned (act (.activateAbility dragon 1) :: passBoth)
  let selecting ← resolveSingleTrigger attacking
  let chosen := act (.pickShuffleCard (some hand))
  let finish := act (.pickShuffleCard none)
  let red := color == .red
  let resolved ← if red then runActions selecting [chosen, finish] else some selecting
  return dominia.front.wfBool && dominia.back.any (·.wfBool) &&
    (legalActions selecting).contains chosen == red &&
    !(legalActions selecting).contains finish &&
    resolved.zone (.player payer .deck) == [top] &&
    (resolved.zone (.player opponent .banished)).length == (if red then 1 else 0)

#guard [ColorStrip.red, .blue].all fun color => revealer color == some true

end FabTest.DragonTriggerRules
