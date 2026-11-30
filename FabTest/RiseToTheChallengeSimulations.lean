module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.RiseToTheChallengeSimulations

open Fab FabTest.CruSimulationFixtures

private def attack := FabCards.WTR.WTR_203_R
private def high := FabCards.WTR.WTR_006_R
private def low := FabCards.WTR.WTR_205_B

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨attack :: cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 5 }

private def defend (card : CardDef) (top : Option CardDef) : Option Bool := do
  let s := board ([card, attack, low] ++ top.toList)
  let (s, rest) ← if top.isSome then
      (placeCard s opponent .deck low).map fun (next, id) => (next, [id])
    else some (s, [])
  let (s, revealed) ← match top with
    | some test => (placeCard s opponent .deck test).map fun (next, id) => (next, some (id, test))
    | none => some (s, none)
  let (s, attackId) ← placeInHand s payer attack
  let (s, block) ← placeInHand s opponent card
  let withAttack ← runActions s (⟨.player payer, .playCard attackId⟩ :: (passBoth ++ passBoth))
  let defending ← runActions withAttack [⟨.player opponent, .defendCard block⟩, ⟨.player opponent, .defendDone⟩]
  let [trigger] ← some defending.pendingTriggers | none
  let stacked ← runActions defending [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player opponent, .pickTrigger trigger.id⟩, ⟨.player payer, .pass⟩]
  let (resolved, events) ← (step 64 stacked ⟨.player opponent, .pass⟩).toOption
  let link ← resolved.combat.bind CombatChain.activeLink?
  let [defender] ← some link.defending | none
  let buff := top.any fun test => test.front.power.any (fun p => 6 ≤ p)
  let shown := revealed.all fun (id, test) => events.contains (.revealed opponent id test.id)
  let expected := if buff then revealed.toList.map Prod.fst ++ rest else rest ++ revealed.toList.map Prod.fst
  return shown && resolved.zone (.player opponent .deck) == expected &&
    objEffectiveDefense resolved defender == card.front.defense.map (· + if buff then 2 else 0)

private def discardForPower (card : CardDef) : Option Bool := do
  let (s, source) ← placeInHand (board [card]) payer card
  let (s, hit) ← placeInHand s payer attack
  let (paid, events) ← (step 64 s ⟨.player payer, .activateAbility source 1⟩).toOption
  let paidCard ← (paid.zone (.player payer .graveyard)).head?
  let resolved ← runActions paid passBoth
  let withAttack ← runActions resolved (⟨.player payer, .playCard hit⟩ :: (passBoth ++ passBoth))
  let link ← withAttack.combat.bind CombatChain.activeLink?
  return events.contains (.discarded payer paidCard) &&
    linkAttackPower withAttack link == (attack.front.power.getD 0).toNat + 2

#guard [FabCards.IAR.IAR_050_R, FabCards.IAR.IAR_051_Y, FabCards.IAR.IAR_052_B].all fun card =>
  defend card (some high) == some true && defend card (some low) == some true &&
    defend card none == some true && discardForPower card == some true

end FabTest.RiseToTheChallengeSimulations
