module

import FabDriver.BrowserDuel
import FabTest.CruSimulationFixtures
meta import FabDriver.BrowserDuel
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarNextDecisionLabels

open Fab FabTest.CruSimulationFixtures

private def choices (modes : List Effect) (played : List CardPlayRecord := []) : List String :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[]⟩, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
    pending := [.chooseModal payer ⟨9⟩ false [] modes], cardPlaysThisTurn := played }
  let view := FabDriver.browserDuelView { game := s, rng := ⟨1⟩ } 0
  (view.splitOn "\n").filterMap fun row =>
    let fields := row.splitOn "\t"
    if fields[0]? == some "a" && fields[2]? == some "mode" then fields[5]? else none

#guard choices [.nop, .seqL [.prim (.loseLife .controller (.const 2)),
    .prim (.createToken .controller ⟨"ARC_112"⟩ 2)]] == ["ライフを支払わない", "ライフを2点支払う"]

#guard choices [.prim (.banishedCardEffect (.declarePlayPermission none)),
    .prim (.banishedCardEffect (.declarePlayPermission (some ⟨10⟩)))] [{
  player := payer, object := ⟨10⟩, names := ["Embrace Sin"], types := [.action], subtypes := [], supertypes := [] }] ==
  ["既存の許可でプレイする", "Embrace Sinの効果でプレイする"]

end FabTest.IarNextDecisionLabels
