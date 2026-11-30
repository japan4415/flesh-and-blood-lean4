module

import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.AmbushSimulations

open Fab FabTest.CruSimulationFixtures

private def tiger := FabCards.DYN.DYN_065
private def ordinary := FabCards.WTR.WTR_203_R

private def opener : CardDef :=
  { ordinary with
    id := ⟨"ambush-test-attack"⟩
    front := { ordinary.front with keywords := [.dominate] } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, tiger, opener, ordinary]⟩,
      active := some opponent, turn := 8, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority opponent 0] }
  ((s.setLife payer 26).setLife opponent 31).setPool opponent { actionPoints := 1, resources := 6 }

private def attack : List Action :=
  [⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]

private def checkReflex (card : CardDef) (faceDown : Bool) : Option Bool := do
  let (s, tucked) ← placeCard (board card) payer .arsenal card
  let s := updateSingleObject s tucked (fun obj => { obj with faceDown })
  let (s, plain) ← placeInHand s payer ordinary
  let (s, attackId) ← placeInHand s opponent opener
  let declaring ← runActions s (⟨.player opponent, .playCard attackId⟩ :: (attack ++ attack))
  let hand ← runActions declaring [⟨.player payer, .defendCard plain⟩]
  let defend : Action := ⟨.player payer, .defendCard tucked⟩
  let withoutAmbush := updateSingleObject hand tucked fun obj => {
    obj with kind := .card ⟨tucked.n⟩ ordinary.id }
  let (armed, moves) ← (step 64 hand defend).toOption
  let triggered ← runActions armed [⟨.player payer, .defendDone⟩]
  let t ← triggered.pendingTriggers.head?
  let resolved ← runActions triggered ([⟨.player opponent, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger t.id⟩] ++ attack)
  let [created] := resolved.zone (.player payer .banished) | none
  let [continuous] := resolved.activeEffects | none
  let intervening := ({ resolved with turn := resolved.turn + 1 }).startTurnEffects
  let own := ({ resolved with turn := resolved.turn + 2, active := some payer }).startTurnEffects
  let atEnd := own.finishTurnEffects
  let link ← armed.combat.bind CombatChain.activeLink?
  return !(step 64 withoutAmbush defend).isOk &&
    moves.any (fun | .moved previous _ (.player _ .arsenal) .combatChain => previous == tucked | _ => false) &&
    link.defendedFromHandCount == 1 && link.defending.length == 2 &&
    (resolved.obj? created).any (·.kind == .createdCard tiger.id) && continuous.waitsForNextTurn &&
    !canPlayFromBanished resolved payer created && !canPlayFromBanished intervening payer created &&
    canPlayFromBanished own payer created && !canPlayFromBanished atEnd payer created

#guard [FabCards.TCC.TCC_098_Y, FabCards.TCC.TCC_102_B].all fun card =>
  [true, false].all fun faceDown => checkReflex card faceDown == some true

end FabTest.AmbushSimulations
