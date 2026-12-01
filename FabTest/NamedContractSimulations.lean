module

import FabCards.EVR
import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.NamedContractSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def deckCard (name : String) : CardDef :=
  { id := ⟨"contract-deck-fixture-" ++ name⟩
    front := { name, types := [.action] } }

private def matchCard := deckCard "Fixture named"
private def mismatchCard := deckCard "Fixture stops"

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MPA.MPA_029_R, EVR.EVR_195, matchCard, mismatchCard]⟩
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 35).setLife opponent 35).setPool payer { actionPoints := 2, resources := 10 }

private def resolveOne (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def settleSilver : Nat → GameState → Option GameState
  | 0, s => some s
  | fuel + 1, s => do
    let choice := (legalFrameActions s).find? fun action =>
      match action.kind with
      | .pickTriggerStart _ | .pickTrigger _ _ _ => action.actor == .player payer
      | .pass => !(s.zone .stack).isEmpty
      | _ => false
    match choice with
    | none => some s
    | some action => settleSilver fuel (← runActions s [action])

private def namedHit (topMatches : Bool) : Option Bool := do
  let attack := MPA.MPA_029_R
  let (s, id) ← placeInHand board payer attack
  let (s, next) ← placeCard s opponent .deck matchCard
  let (s, _) ← placeCard s opponent .deck mismatchCard
  let (s, _) ← if topMatches then placeCard s opponent .deck matchCard else some (s, ⟨0⟩)
  let (s, _) ← if topMatches then placeCard s opponent .deck matchCard else some (s, ⟨0⟩)
  let attacking ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let source ← (attacking.combat.bind CombatChain.activeLink?).bind (·.attack)
  let naming ← resolveOne attacking
  let some (.chooseModal _ _ _ _ choices _) := naming.pending.head? | none
  let index ← choices.findIdx? (· == .prim (.nameCardForChain (some matchCard.front.name)))
  let (named, events) ← (step 64 naming ⟨.player payer, .pickMode index⟩).toOption
  let defending ← runActions named passBoth
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let completed ← resolveOne hit
  let settled ← settleSilver 16 completed
  let banished := (settled.zone (.player opponent .banished)).filterMap fun card =>
    (settled.cardDefOf? card).map (·.id)
  return events.contains (.namedCard payer matchCard.front.name) &&
    (queueRuleEventTriggers named [.heroHitOnLink payer opponent source]).pendingTriggers.length == 1 &&
    (queueRuleEventTriggers named [.heroHitOnLink payer opponent ⟨source.n + 1⟩]).pendingTriggers.isEmpty &&
    chosenChainCardName named source == some matchCard.front.name &&
    chosenChainCardName (named.expireEffects .thisCombatChain) source == none &&
    banished == (if topMatches then [mismatchCard.id, matchCard.id, matchCard.id] else [mismatchCard.id]) &&
    settled.zone (.player opponent .deck) == [next] &&
    controlledPermanentCount settled payer EVR.EVR_195.id == (if topMatches then 2 else 0)

#guard namedHit true == some true
#guard namedHit false == some true

end FabTest.NamedContractSimulations
