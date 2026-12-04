module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.MyrkhellirHelm

open Fab FabCards FabTest.CruSimulationFixtures

private def helm := PEN.PEN_315
private def gold := DYN.DYN_243
private def countsAsGold := HVY.HVY_051
private def drawNormally : CardDef :=
  { id := ⟨"Helm test ordinary draw"⟩
    front :=
      { name := "Helm test ordinary draw"
        types := [.instant]
        playEffect := some { body := .prim (.draw .controller (.const 1)) } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def checks : Option Bool := do
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[helm, gold, countsAsGold, drawNormally]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let ready := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 6 }
  let (ready, helmet) ← placeCard ready payer .head helm
  let (goldEquipment, shield) ← placeCard ready payer .weapon countsAsGold
  let withoutShield := (destroyObject goldEquipment shield).1
  let readyWithGold := createTokens withoutShield payer gold.id 2
  let [first, second] := readyWithGold.zone (.player payer .permanent) | none
  let (s, draw) ← placeInHand readyWithGold payer drawNormally
  let s ← (List.range 5).foldlM (fun state _ =>
    (placeCard state payer .deck drawNormally).map Prod.fst) s
  let scheduled ← runActions s (act (.activateAbility helmet 1) :: passBoth)
  let normal ← runActions scheduled (act (.playCard draw) :: passBoth)
  let doubled ← runActions normal (act (.activateAbility first 0) :: passBoth)
  let single ← runActions doubled (act (.activateAbility second 0) :: passBoth)
  let expired ← runActions (normal.finishTurnEffects) (act (.activateAbility first 0) :: passBoth)
  return helm.wfBool && helm.front.keywords.contains .temper &&
    (ready.characteristics helmet).any (fun chars => chars.defense == some 1) &&
    (goldEquipment.characteristics helmet).any (fun chars => chars.defense == some 2) &&
    (withoutShield.characteristics helmet).any (fun chars => chars.defense == some 1) &&
    (readyWithGold.characteristics helmet).any (fun chars => chars.defense == some 2) &&
    (scheduled.locate helmet).isNone && (normal.zone (.player payer .hand)).length == 1 &&
    (doubled.zone (.player payer .hand)).length == 3 && (single.zone (.player payer .hand)).length == 4 &&
    (expired.zone (.player payer .hand)).length == 2 && (single.poolOf payer).resources == 0

#guard checks == some true

end FabTest.MyrkhellirHelm
