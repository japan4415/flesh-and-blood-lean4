module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.SuspenseSimulations

open Fab FabTest.CruSimulationFixtures

private def attack := FabCards.WTR.WTR_203_R
private def spare := FabCards.WTR.WTR_205_B

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, attack, spare]⟩, active := some payer, turn := 4
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 1 }

private def settle (target : Option PlayerId := none) : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s => do
    let next := (legalFrameActions s).find? fun action =>
      match action.kind with
      | .pickTriggerStart start => start == payer
      | .pickTrigger _ hero _ => hero == target || hero.isNone
      | .pass => !(s.zone .stack).isEmpty
      | _ => false
    if let some action := next then
      settle target fuel (← runActions s [action])
    else some s

private def playAura (s : GameState) (card : CardDef) (target : Option PlayerId := none) :
    Option (GameState × ObjId) := do
  let (ready, id) ← placeInHand s payer card
  let played ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let resolved ← settle target 20 played
  let [aura] ← some (resolved.zone (.player payer .permanent)) | none
  return (resolved, aura)

private def laterTurn (s : GameState) : Option GameState := do
  let start := { s with turn := s.turn + 2, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (queued, _) ← (advance 64 start []).toOption
  settle none 25 queued

private def count (s : GameState) (aura : ObjId) : Option Nat :=
  (s.obj? aura).map (·.counterCount FabCards.SUP.suspenseCounter)

private def attackAfter (s : GameState) (bonus : Nat) : Option Bool := do
  let (s, id) ← placeInHand s payer attack
  let active ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← active.combat.bind CombatChain.activeLink?
  return linkAttackPower active link == (attack.front.power.getD 0).toNat + bonus &&
    !(active.activeEffects.any fun eff => match eff.target with | .nextAttack _ => true | _ => false)

private def power (card : CardDef) (bonus : Nat) : Option Bool := do
  let (opened, aura) ← playAura (board card) card
  let first ← laterTurn opened
  let last ← laterTurn first
  let powerCorrect ← attackAfter last bonus
  return count opened aura == some 2 && count first aura == some 1 &&
    (last.locate aura).isNone && (last.zone (.player payer .graveyard)).length == 1 && powerCorrect

#guard [(FabCards.SUP.SUP_195_R, 6), (FabCards.SUP.SUP_196_Y, 5), (FabCards.SUP.SUP_197_B, 4),
  (FabCards.SUP.SUP_201_R, 5), (FabCards.SUP.SUP_202_Y, 4), (FabCards.SUP.SUP_203_B, 3),
  (FabCards.SUP.SUP_204_R, 4), (FabCards.SUP.SUP_205_Y, 3), (FabCards.SUP.SUP_206_B, 2)].all
  fun (card, n) => power card n == some true

private def draws : Option Bool := do
  let card := FabCards.SUP.SUP_171_R
  let (s, _) ← placeCard (board card) payer .deck spare
  let (s, _) ← placeCard s payer .deck attack
  let (opened, aura) ← playAura s card
  let first ← laterTurn opened
  let last ← laterTurn first
  return (opened.zone (.player payer .hand)).length == 1 && (first.zone (.player payer .hand)).length == 1 &&
    (last.zone (.player payer .hand)).length == 2 && (last.locate aura).isNone

#guard draws == some true

private def intimidateOnEntry : Option Bool := do
  let card := FabCards.SUP.SUP_074_R
  let (s, _) ← placeInHand (board card) opponent spare
  let (opened, _) ← playAura s card (some opponent)
  let [banished] ← some (opened.zone (.player opponent .banished)) | none
  let first ← laterTurn opened
  let last ← laterTurn first
  let bonus ← attackAfter last 4
  return (opened.obj? banished).any (·.faceDown) && bonus

#guard intimidateOnEntry == some true

private def lifeOnDeparture : Option Bool := do
  let card := FabCards.SUP.SUP_175_R
  let (opened, _) ← playAura (board card) card
  let first ← laterTurn opened
  let last ← laterTurn first
  return opened.lifeOf payer == 20 && first.lifeOf payer == 20 && last.lifeOf payer == 23

#guard lifeOnDeparture == some true

end FabTest.SuspenseSimulations
