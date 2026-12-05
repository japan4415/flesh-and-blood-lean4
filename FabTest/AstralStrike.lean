module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.AstralStrike

open Fab FabCards FabTest.CruSimulationFixtures

private def strike := OMN.OMN_145_R
private def flow := OMN.OMN_203
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def initiate (payerDestroys : Bool) : Option GameState := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[strike, flow]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { resources := 1, actionPoints := 1 }
  let s := createTokens s opponent flow.id 1
  let [permanent] := s.zone (.player opponent .permanent) | none
  let (s, drawCard) ← placeCard s payer .deck strike
  let choose := if payerDestroys then
    Effect.destroyPermanentChoice .controller OMN.lightningFlowFilter false .nop .nop (some (.seated opponent))
    else .opponentsDestroyPermanent OMN.lightningFlowFilter
  let (s, events) ← (advance 64 {
    s with pending := [.run payer drawCard false [] [choose], .priority payer 0] } []).toOption
  if !events.contains (.destroyed permanent) ||
      !(s.destroyedCardsByPlayerThisTurn.any (fun (who, face) =>
        who == (if payerDestroys then payer else opponent) && cardFaceMatches OMN.lightningFlowFilter face))
  then none else
  let (s, card) ← placeInHand s payer strike
  runActions s (act (.playCard card) :: passBoth)

private def modes (mode : Nat) : Option Bool := do
  let s ← initiate true
  let [trigger] := s.pendingTriggers | none
  let choose ← runActions s [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let stacked ← runActions choose [act (.pickMode mode)]
  let defenderWindow ← runActions stacked passBoth
  let link ← defenderWindow.combat.bind CombatChain.activeLink?
  return strike.wfBool && trigger.modes.length == 3 &&
    (defenderWindow.zone (.player payer .hand)).length == (if mode == 0 then 1 else 0) &&
    linkAttackPower defenderWindow link == (if mode == 1 then 7 else 5) &&
    linkHasKeyword defenderWindow link .goAgain == (mode == 2)

#guard modes 0 == some true
#guard modes 1 == some true
#guard modes 2 == some true
#guard (initiate false).any (·.pendingTriggers.isEmpty)

end FabTest.AstralStrike
