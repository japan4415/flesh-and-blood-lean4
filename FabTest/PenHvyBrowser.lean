module

import FabDriver.BrowserDuel
meta import FabDriver.BrowserDuel

namespace FabTest.PenHvyBrowser

open Fab

private def declarationButtons : Bool :=
  let player : PlayerId := ⟨0⟩
  let s : GameState := {
    config := .ccDuel, cards := ⟨[]⟩, active := some player
    phase := .actionPhase, turnOrder := [player, ⟨1⟩] }
  let instruction := Prim.heroGroup (.declarePhysicalDamageThreshold ⟨"TCC_105"⟩ (some 12) false)
  let (_, _, pending) := execPrim s player ⟨0⟩ [] instruction
  let options := (FabDriver.browserDuelView ⟨{ s with pending }, ⟨0⟩, {}⟩ 0).splitOn "\n"
  options.any (·.endsWith "\tconfirm\t-\t-\t宣言する値 12") &&
    (List.range 10).all (fun digit => options.any (·.endsWith s!"\tmode\t-\t-\t{digit} を入力"))

#guard declarationButtons

end FabTest.PenHvyBrowser
