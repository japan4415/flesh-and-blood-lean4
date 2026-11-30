module

import FabCards.IAR
import FabCards.PEN
import FabCards.SEA
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.PEN
meta import FabCards.SEA
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DiscardAndConcealSimulations

open Fab FabTest.CruSimulationFixtures

private def exorcism := FabCards.IAR.IAR_229_R
private def favorable := FabCards.IAR.IAR_251_Y
private def war := FabCards.PEN.PEN_254_R
private def harpoon := FabCards.SEA.Meta.SEA_093_meta
private def phoenix := FabCards.UPR.Meta.UPR_101_R_meta
private def attack := FabCards.WTR.WTR_203_R

private def draconic : CardDef :=
  { attack with
    id := ⟨"war-draconic-fixture"⟩
    front := { attack.front with supertypes := [.talent .draconic] } }

private def wall : CardDef :=
  { attack with id := ⟨"exorcism-defender-fixture"⟩, front := { attack.front with defense := some 7 } }

private def matchState : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[exorcism, favorable, war, harpoon, phoenix, attack, draconic, wall]⟩,
      phase := .actionPhase, active := some payer, turn := 4,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 23).setLife opponent 23).setPool payer { actionPoints := 2, resources := 4 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def pay (id : ObjId) : Action := ⟨.player payer, .pickHandCostCard id⟩

private def selectedDiscard (source payment : CardDef) (fromArsenal : Bool) : Option Bool := do
  let (deck, _) ← placeCard matchState payer .deck attack
  let (deck, _) ← placeCard deck payer .deck attack
  let (wrong, alternative) ← placeInHand deck payer wall
  let (unpaid, sourceId) ← placeCard wrong payer (if fromArsenal then .arsenal else .hand) source
  let illegal := !(legalActions unpaid).contains (play sourceId)
  let (ready, costId) ← placeInHand unpaid payer payment
  let waiting ← runActions ready [play sourceId]
  let again ← runActions waiting [⟨.player payer, .cancelPlay⟩]
  let (paid, events) ← (step 64 waiting (pay costId)).toOption
  let finished ← runActions paid passBoth
  let inHand := finished.zone (.player payer .hand)
  let testAttack := if source.id == war.id then draconic else attack
  let (ready, next) ← placeInHand finished payer testAttack
  let attacking ← runActions ready (play next :: (passBoth ++ passBoth))
  let link ← attacking.combat.bind CombatChain.activeLink?
  let expected := if source.id == war.id then 5 else 4
  return illegal && !(legalActions waiting).contains (pay alternative) &&
    again.locate costId == some (.player payer .hand) && again.poolOf payer == matchState.poolOf payer &&
    events.any (fun | .discarded player _ => player == payer | _ => false) &&
    (paid.locate costId).isNone && inHand.length == 3 &&
    inHand.contains alternative && linkAttackPower attacking link == expected

#guard selectedDiscard favorable harpoon false == some true
#guard selectedDiscard favorable harpoon true == some true
#guard selectedDiscard war phoenix false == some true

private def concealAfterHit (unblocked : Bool) : Option Bool := do
  let (s, own) ← placeCard matchState payer .banished attack
  let (s, first) ← placeCard s opponent .banished attack
  let (s, second) ← placeCard s opponent .banished war
  let (s, already) ← placeCard s opponent .banished favorable
  let s := updateSingleObject s already (fun card => { card with faceDown := true })
  let (s, blocker) ← placeInHand s opponent wall
  let (s, effect) ← placeInHand s payer exorcism
  let (s, firstAttack) ← placeInHand s payer attack
  let s ← runActions s (play effect :: passBoth)
  let activated ← runActions s (play firstAttack :: (passBoth ++ passBoth))
  let link ← activated.combat.bind CombatChain.activeLink?
  let blocked ← if unblocked then some activated else
    runActions activated [⟨.player opponent, .defendCard blocker⟩]
  let hit ← runActions blocked (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let resolved ← if unblocked then do
    let [trigger] := hit.pendingTriggers | none
    runActions hit ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  else some hit
  let targetZone := Zone.player opponent .banished
  return linkAttackPower activated link == 7 && hit.lifeOf opponent == (if unblocked then 16 else 23) &&
    resolved.zone targetZone == [already, second, first] &&
    (resolved.obj? first).any (fun card => card.faceDown == unblocked) &&
    (resolved.obj? second).any (fun card => card.faceDown == unblocked) &&
    (resolved.obj? already).any (·.faceDown) &&
    !(resolved.obj? own).any (·.faceDown) && resolved.cardsEnteredBanishedThisTurn.isEmpty

#guard [true, false].all fun unblocked => concealAfterHit unblocked == some true

end FabTest.DiscardAndConcealSimulations
