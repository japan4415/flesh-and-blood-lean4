module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.OmensPlayTriggers

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"Omnis hero fixture"⟩
  front := { name := "Omnis hero fixture", types := [.hero] } }

private def lightning : CardDef := {
  id := ⟨"Starplate lightning fixture"⟩
  front := {
    name := "Starplate lightning fixture", types := [.instant], supertypes := [.talent .lightning]
    cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨[hero, lightning, OMN.OMN_141, OMN.OMN_146_R, OMN.OMN_204, OMN.OMN_203, ELE.ELE_110]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def starplate (offTurn prior : Bool) : Option Bool := do
  let base := { board with
    active := some (if offTurn then opponent else payer)
    supertypesPlayedThisTurn := if prior then [(payer, .talent .lightning)] else [] }
  let (s, _) ← placeCard base payer .chest OMN.OMN_141
  let (s, first) ← placeInHand s payer lightning
  let (s, second) ← placeInHand s payer lightning
  let initial ← runActions s [act (.playCard first)]
  let triggers := offTurn && !prior
  let settled ← if !triggers then some initial else do
    let [trigger] := initial.pendingTriggers | none
    runActions initial ([⟨.player opponent, .pickTriggerStart payer⟩, act (.pickTrigger trigger.id)] ++ passBoth)
  let nextActions := if settled.pending.head?.any (fun
      | .priority player _ => player == opponent
      | _ => false) then [⟨.player opponent, .pass⟩] else []
  let next ← runActions settled (nextActions ++ [act (.playCard second)])
  return OMN.OMN_141.wfBool && initial.pendingTriggers.length == (if triggers then 1 else 0) &&
    (settled.poolOf payer).resources == (if triggers then 1 else 0) &&
    next.pendingTriggers.isEmpty && (next.poolOf payer).resources == (settled.poolOf payer).resources

#guard [false, true].all fun offTurn => [false, true].all fun prior =>
  starplate offTurn prior == some true

private def flowstate (past chooseLightningFlow : Bool) : Option Bool := do
  let (s, cast) ← placeInHand (board.setPool payer { actionPoints := 2, resources := 2 }) payer OMN.OMN_146_R
  let (s, spell) ← placeInHand s payer lightning
  let defend ← runActions s (act (.playCard cast) :: passBoth ++ passBoth)
  let reacting ← runActions defend (⟨.player opponent, .defendDone⟩ :: passBoth)
  let ready ← if past then runActions reacting (passBoth ++ passBoth) else some reacting
  let watched ← runActions ready [act (.playCard spell)]
  let tokens ← if past then some watched else do
    let choice ← resolveSingleTrigger watched
    runActions choice [act (.pickMode (if chooseLightningFlow then 1 else 0))]
  return OMN.OMN_146_R.wfBool && watched.pendingTriggers.length == (if past then 0 else 1) &&
    controlledPermanentCount tokens payer OMN.OMN_203.id == (if !past && chooseLightningFlow then 1 else 0) &&
    controlledPermanentCount tokens payer ELE.ELE_110.id == (if !past && !chooseLightningFlow then 1 else 0)

#guard [false, true].all fun past => [false, true].all fun flow => flowstate past flow == some true

private def boots (arcane : Bool) : Option Bool := do
  let (s, boots) ← placeCard board payer .legs OMN.OMN_204
  let (s, wearer) ← placeCard s payer .hero hero
  let kind := if arcane then DamageKind.arcane else .generic
  let struck := (execPrim s opponent ⟨100⟩ [] (.dealDamage kind (.seated payer) (.const 1))).1
  let paid ← runActions struck [act (.activateAbility boots 1 none)]
  let settled ← runActions paid passBoth
  let (after, _) := applyDamageWithPrevention settled payer .generic 2
  let (spent, _) := applyDamageWithPrevention after payer .generic 2
  return OMN.OMN_204.wfBool && (struck.characteristics boots).bind (·.defense) == some (if arcane then 2 else 1) &&
    (paid.obj? wearer).any (·.tapped) && (paid.obj? boots).isNone &&
    struck.lifeOf payer == 29 && after.lifeOf payer == 28 && spent.lifeOf payer == 26

#guard boots true == some true
#guard boots false == some true

end FabTest.OmensPlayTriggers
