module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.QuickdodgeFlexors

open Fab FabCards FabTest.CruSimulationFixtures

private def legs := HNT.HNT_215

private def strike : CardDef := {
  id := ⟨"Quickdodge attack fixture"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 3
    keywords := [.goAgain], cost := some { actionPoints := 1 } } }

private def protectedStrike : CardDef :=
  { strike with id := ⟨"Quickdodge attack that forbids equipment"⟩
                front := { strike.front with abilities := [.static_ none .self_ .forbidEquipmentDefenseOnAttack] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[legs, strike, protectedStrike]⟩, active := some payer
    turn := 3, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  (((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }).setPool opponent { resources := 2 }

private def atEnd (s : GameState) : Option GameState := do
  let closed := (closeCombatChainStep s).1
  let (ending, _) ← (advance 64 { closed with pending := [.endPhaseStart payer] } []).toOption
  match ending.pendingTriggers with
  | [] => some ending
  | [trigger] => runActions ending [act (.pickTriggerStart opponent), defend (.pickTrigger trigger.id)]
  | _ => none

private def activate (s : GameState) (boots : ObjId) : Option GameState :=
  runActions s ([defend .defendDone] ++ passBoth ++ [act .pass, defend (.activateAbility boots 0)] ++ passBoth.reverse)

private def scenario (earlier onCurrent : Bool) : Option Bool := do
  let (s, boots) ← placeCard board opponent .legs legs
  let (s, first) ← placeInHand s payer strike
  let (s, second) ← placeInHand s payer strike
  let started ← runActions s (act (.playCard first) :: passBoth ++ passBoth)
  let current ← if earlier then do
    let completed ← runActions started
      ([defend (.defendCard boots), defend .defendDone] ++ passBoth ++ passBoth ++ passBoth)
    runActions completed (act (.playCard second) :: passBoth ++ passBoth)
  else some started
  let declared ← if onCurrent then runActions current [defend (.defendCard boots)] else some current
  let resolving ← activate declared boots
  let chain ← resolving.combat
  let link ← chain.activeLink?
  let ended ← atEnd resolving
  let discarded := ended.zone (.player opponent .graveyard)
  return legs.wfBool && link.defending == [boots] && cardDefenseOnLink resolving link boots == 2 &&
    !chain.links.tail.any (·.defending.contains boots) &&
    resolving.defendedThisTurn.contains boots && (resolving.poolOf opponent).resources == 1 &&
    discarded.any (fun id => (ended.cardDefOf? id).any (·.id == legs.id))

private def untouched : Option Bool := do
  let (s, boots) ← placeCard board opponent .legs legs
  let ended ← atEnd s
  return ended.locate boots == some (.player opponent .legs)

private def prohibited : Option Bool := do
  let (s, boots) ← placeCard board opponent .legs legs
  let (s, attack) ← placeInHand s payer protectedStrike
  let first ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let resolved ← activate first boots
  let link ← resolved.combat.bind CombatChain.activeLink?
  let ended ← atEnd resolved
  return link.defending.isEmpty && !resolved.defendedThisTurn.contains boots &&
    ended.locate boots == some (.player opponent .legs) &&
    (ended.characteristics boots).any (·.baseDefense == some 0)

#guard prohibited == some true
#guard scenario false false == some true
#guard scenario true false == some true
#guard scenario false true == some true
#guard untouched == some true

end FabTest.QuickdodgeFlexors
