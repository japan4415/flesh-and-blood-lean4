module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.ExpendableLimbs

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (power : Int) : CardDef := {
  id := ⟨"Expendable Limbs fixture " ++ toString power⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some power
    cost := some { actionPoints := 1 } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[DTD.DTD_110_B, attack 3, attack 6]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  (((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }).setPool opponent { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def scenario (banishSix : Bool) : Option Bool := do
  let (s, preexisting) ← placeCard board opponent .banished (attack 6)
  let (s, low) ← placeInHand s opponent (attack 3)
  let (s, high) ← placeInHand s opponent (attack 6)
  let (s, reaction) ← placeInHand s opponent DTD.DTD_110_B
  let (s, incoming) ← placeInHand s payer (attack 6)
  let attacking ← runActions s (act (.playCard incoming) :: passBoth ++ passBoth)
  let ready ← runActions attacking (defend .defendDone :: passBoth ++ [act .pass])
  let choosing ← runActions ready [defend (.playCard reaction)]
  let order := if banishSix then [high, low] else [low, high]
  let paid ← runActions choosing [⟨.chance, .shuffleOrder order⟩]
  let resolved ← runActions paid passBoth.reverse
  let [moved] := (resolved.zone (.player opponent .banished)).filter (· != preexisting) | none
  let current? := hasBanishedPlayPermission resolved opponent moved
  let closed := (closeCombatChainStep resolved).1
  let start := ({ closed with active := some opponent, phase := .startPhase, turn := 5 }).startTurnEffects
  let during := { start with phase := .actionPhase, pending := [.priority opponent 0] }
  let endPhase := { during with phase := .endPhase }
  let link ← resolved.combat.bind CombatChain.activeLink?
  return DTD.DTD_110_B.wfBool && choosing.pending.head? == some (.chanceShuffle (.player opponent .hand)) &&
    (resolved.cardDefOf? moved).any (·.id == (attack (if banishSix then 6 else 3)).id) &&
    linkTotalDefense resolved link == 4 && !current? &&
    !(hasBanishedPlayPermission start opponent moved) && !(hasBanishedPlayPermission endPhase opponent moved) &&
    (canPlayCard during opponent moved) == banishSix &&
    !(hasBanishedPlayPermission during opponent preexisting) &&
    !(hasBanishedPlayPermission during.finishTurnEffects opponent moved)

#guard scenario true == some true
#guard scenario false == some true

end FabTest.ExpendableLimbs
