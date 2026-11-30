module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.BanishedPlayWatchSimulations

open Fab FabTest.CruSimulationFixtures

private def promise := FabCards.IAR.IAR_122_Y
private def attack := FabCards.WTR.WTR_203_R
private def runechant := FabCards.ARC.ARC_112

private def board : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[promise, attack, runechant]⟩, active := some payer,
      turn := 10, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { resources := 8, actionPoints := 3 }

private def play (source : ObjId) : Action := ⟨.player payer, .playCard source⟩

private def watchedPlay (fromBanished : Bool) : Option Bool := do
  let (s, spell) ← placeInHand board payer promise
  let (s, source) ← placeCard s payer (if fromBanished then .banished else .hand) attack
  let s := if fromBanished then { s with activeEffects :=
    [{ id := 0, source, controller := payer, target := .obj source, op := .allowBanishedPlay none,
       timestamp := ⟨0⟩ }] } else s
  let readied ← runActions s (play spell :: passBoth)
  let announced ← runActions readied [play source]
  let watched (s : GameState) := s.delayedTriggers.countP fun entry =>
    match entry.watch with | .nextBanishedCardThisTurn _ _ => true | _ => false
  if fromBanished then
    let [trigger] := announced.pendingTriggers | none
    let finished ← runActions announced ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    return watched readied == 1 && watched announced == 0 &&
      controlledPermanentCount finished payer runechant.id == 2
  else return watched readied == 1 && watched announced == 1 && announced.pendingTriggers.isEmpty

#guard [false, true].all fun fromBanished => watchedPlay fromBanished == some true

end FabTest.BanishedPlayWatchSimulations
