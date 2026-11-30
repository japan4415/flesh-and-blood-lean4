module

import FabCards.IAR
import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.SpecialRunechantSimulations

open Fab FabTest.CruSimulationFixtures

private def rune := FabCards.ARC.runechantToken
private def attack := FabCards.IAR.IAR_146_R
private def regularAttack := FabCards.WTR.WTR_203_R
private def discountCard := FabCards.ARC.ARC_082_Y
private def gateAttack := FabCards.DTD.DTD_158_R

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[rune, attack, regularAttack, discountCard, gateAttack] ++ cards⟩,
      active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 1 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def resolveChoices (s : GameState) : Option GameState := do
  let pending := s.pendingTriggers
  if pending.isEmpty then some s else do
    let selected ← runActions s (⟨.player payer, .pickTriggerStart payer⟩ ::
      pending.map (fun trig => ⟨.player trig.controller, .pickTrigger trig.id⟩))
    runActions selected (List.flatten (List.replicate pending.length passBoth))

private def playSpecial (s : GameState) (card : CardDef) : Option (GameState × ObjId × Bool) := do
  let (s, source) ← placeInHand s payer card
  let onStack ← runActions s [play source]
  let placed ← runActions onStack passBoth
  let special ← (controlledRunechants placed payer).head?
  return (placed, special, (controlledRunechants onStack payer).isEmpty &&
    (placed.characteristics special).any (fun face => face.name == card.front.name))

private def usurp (card : CardDef) (reward : Nat) : Option Bool := do
  let (s, toDraw) ← placeCard (board [card]) payer .deck regularAttack
  let (installed, aura, onlyArena) ← playSpecial s card
  let (s, id) ← placeInHand installed payer attack
  let (paid, events) ← (step 64 s (play id)).toOption
  let [layer] ← some (paid.zone .stack) | none
  let twoRewards := paid.pendingTriggers.length == 2 && paid.pendingTriggers.all (·.source == aura)
  let resolved ← resolveChoices paid
  let onChain ← runActions resolved passBoth
  let active ← onChain.combat.bind CombatChain.activeLink?
  let resourceCost := (attack.front.cost.map (·.resources)).getD 0
  let tokenCount := controlledPermanentCount resolved payer rune.id
  return onlyArena && twoRewards && events.contains (.destroyed aura) && events.contains (.usurped payer layer aura) &&
    (paid.locate aura).isNone && (paid.zone (.player payer .graveyard)).length == 1 &&
    tokenCount == (if reward == 3 then 2 else 1) &&
    (resolved.locate toDraw).isNone == (reward == 0) &&
    resolved.lifeOf payer == (if reward == 1 then 21 else 20) &&
    (resolved.poolOf payer).resources == 10 - resourceCost + (if reward == 2 then 1 else 0) &&
    linkAttackPower onChain active == (attack.front.power.getD 0).toNat + 2 + (if reward == 4 then 1 else 0) &&
    linkHasKeyword onChain active .goAgain == (reward == 5) &&
    linkHasKeyword onChain active .overpower == (reward == 6)

#guard [(FabCards.IAR.IAR_145_Y, 0), (FabCards.IAR.IAR_152_Y, 1), (FabCards.IAR.IAR_153_Y, 2),
  (FabCards.IAR.IAR_154_Y, 3), (FabCards.IAR.IAR_155_Y, 4), (FabCards.IAR.IAR_156_Y, 5),
  (FabCards.IAR.IAR_157_Y, 6)].all fun (card, reward) => usurp card reward == some true

private def upkeep (byAttack : Bool) : Option Bool := do
  let card := FabCards.IAR.IAR_145_Y
  let (ready, aura, _) ← playSpecial (board [card]) card
  let (withDeck, top) ← placeCard ready payer .deck regularAttack
  let due ← if byAttack then do
    let (held, attacker) ← placeInHand withDeck payer regularAttack
    runActions held [play attacker]
    else ((advance 64 { withDeck with pending := [.actionPhaseStart payer] } []).toOption).map Prod.fst
  let [start] ← some due.pendingTriggers | none
  let destroyed ← resolveChoices due
  let [reward] ← some destroyed.pendingTriggers | none
  let finished ← resolveChoices destroyed
  return start.source == aura && reward.source == aura && (destroyed.locate aura).isNone &&
    withDeck.locate top == finished.locate top && controlledPermanentCount finished payer rune.id == 1

#guard upkeep true == some true
#guard upkeep false == some true

private def countsAndMoving : Option Bool := do
  let card := FabCards.IAR.IAR_152_Y
  let (s, aura, _) ← playSpecial (board [card]) card
  let up := createTokens s payer rune.id 1
  let (e, banished) ← placeCard up payer .banished gateAttack
  let toGrave := Zone.player payer .graveyard
  let (moved, newId) ← moveObj e aura toGrave
  let direct := queueRuleEventTriggers moved [.moved aura newId (.player payer .permanent) toGrave] (before := some e)
  return (controlledRunechants up payer).length == 2 && controlledPermanentCount up payer rune.id == 1 &&
    (modifiedCardPlayCost up payer discountCard).resources ==
      (discountCard.front.cost.map (·.resources)).getD 0 - 2 &&
    canRuneGate e payer banished && !canRuneGate direct payer banished && direct.pendingTriggers.isEmpty

#guard countsAndMoving == some true

end FabTest.SpecialRunechantSimulations
