module

import FabDriver.BrowserDuel
import FabTest.CruSimulationFixtures
meta import FabDriver.BrowserDuel
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarNextDecisionLabels

open Fab FabTest.CruSimulationFixtures

private def actionDetails (s : GameState) (category : String) : List String :=
  let view := FabDriver.browserDuelView { game := s, rng := ⟨1⟩ } 0
  (view.splitOn "\n").filterMap fun row =>
    let fields := row.splitOn "\t"
    if fields[0]? == some "a" && fields[2]? == some category then fields[5]? else none

private def choices (modes : List Effect) (played : List CardPlayRecord := []) : List String :=
  actionDetails {
    config := .ccDuel, cards := ⟨[]⟩, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
    pending := [.chooseModal payer ⟨9⟩ false [] modes], cardPlaysThisTurn := played } "mode"

#guard choices [.nop, .seqL [.prim (.loseLife .controller (.const 2)),
    .prim (.createToken .controller ⟨"ARC_112"⟩ 2)]] == ["ライフを支払わない", "ライフを2点支払う"]

#guard choices [.prim (.banishedCardEffect (.declarePlayPermission none)),
    .prim (.banishedCardEffect (.declarePlayPermission (some ⟨10⟩)))] [{
  player := payer, object := ⟨10⟩, names := ["Embrace Sin"], types := [.action], subtypes := [], supertypes := [] }] ==
  ["既存の許可でプレイする", "Embrace Sinの効果でプレイする"]

#guard choices [.nop, .prim (.permanentControl (.nameAndReturnAura .defendingHero (some (⟨10⟩, "Runechant"))))] ==
  ["オーラを戻さない", "Runechantを手札に戻す"]

private def bottom (object : ObjRef) : Effect := .prim (.moveCard object .deck .bottom true)

#guard choices [.seqL [bottom .self_, bottom (.declared ⟨10⟩)],
    .seqL [bottom (.declared ⟨10⟩), bottom .self_]] ==
  ["選んだカードを一番下に置く", "このカードを一番下に置く（選んだカードと一緒に）"]

private def allyPrevention : List String :=
  let player := payer
  let source : ObjId := ⟨10⟩
  let ally : ObjId := ⟨11⟩
  let dragon : ObjId := ⟨12⟩
  let shield : ReplacementEffect := {
    id := 1, source, controller := player, stage := .prevention,
    action := .preventAllFromAlly ally, onlyDamageSource := some ally }
  let endurance : ReplacementEffect := {
    id := 2, source := dragon, controller := player, stage := .prevention,
    action := .counterPrevent (.named "endurance") 3, counterPayment := some 1 }
  let damage : ReplacementState := {
    event := .damage player .physical 2, livingTarget := some dragon }
  let played : CardPlayRecord := {
    player, object := source, names := ["Chains of Consecration"], types := [.instant],
    subtypes := [], supertypes := [.talent .light] }
  let s : GameState := {
    config := .ccDuel, cards := ⟨[]⟩, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
    pending := [.chooseReplacement player .prevention [1, 2] false,
      .arcaneDamage player [shield, endurance] damage .readChoice], cardPlaysThisTurn := [played] }
  actionDetails s "replacement"

#guard allyPrevention == ["Chains of Consecrationで防ぐ", "カウンターを取り除いて防ぐ"]

end FabTest.IarNextDecisionLabels
