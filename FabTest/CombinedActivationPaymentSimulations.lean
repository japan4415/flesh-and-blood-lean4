module

import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.CombinedActivationPaymentSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def other (stealth : Bool) : CardDef :=
  { id := ⟨"combined-payment-fixture-" ++ toString stealth⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 2
      keywords := if stealth then [.stealth] else [] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MPA.MPA_024_R, other true, other false]⟩
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 35).setLife opponent 35).setPool payer { actionPoints := 3, resources := 1 }

private def openReaction (s : GameState) (id : ObjId) : Option (GameState × ObjId) := do
  let defending ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth ++ passBoth)
  let reaction ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let source ← (reaction.combat.bind CombatChain.activeLink?).bind (·.attack)
  return (reaction, source)

private def combine (sourceFirst eligible : Bool) : Option Bool := do
  let (s, prey) ← placeInHand board payer MPA.MPA_024_R
  let (s, target) ← placeInHand s payer (other eligible)
  let (s, payment) ← placeInHand s payer (other false)
  let (s, first) ← openReaction s (if sourceFirst then prey else target)
  let continuing ← runActions s (passBoth ++ passBoth)
  let (s, second) ← openReaction continuing (if sourceFirst then target else prey)
  let src := if sourceFirst then first else second
  let dst := if sourceFirst then second else first
  let activate (id : ObjId) : Action := ⟨.player payer, .activateAbility src 0 (some id)⟩
  if !eligible then
    return !(legalActions s).contains (activate dst)
  else
    let staged ← runActions s [activate dst]
    let canceled ← runActions staged [⟨.player payer, .cancelPlay⟩]
    let (paid, events) ← (step 64 staged ⟨.player payer, .pickHandCostCard payment⟩).toOption
    let resolved ← runActions paid passBoth
    let record ← resolved.combat.bind (fun chain => chain.links.find? (·.attack == some dst))
    let deck := resolved.zone (.player payer .deck)
    return !(legalActions s).contains (activate src) &&
      (canceled.zone (.player payer .hand)).contains payment && (canceled.zone .combatChain).contains src &&
      events.contains (.destroyed src) && (paid.locate src).isNone &&
      deck.length == 1 && deck.any (fun card => (resolved.cardDefOf? card).any (·.id == (other false).id)) &&
      linkAttackPower resolved record == 5

#guard combine true true == some true
#guard combine false true == some true
#guard combine true false == some true

end FabTest.CombinedActivationPaymentSimulations
