module

import FabCards.MST
import Fab.Invariant.Info
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import Fab.Invariant.Info
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilCloakedTriggers

open Fab FabCards FabTest.CruSimulationFixtures

private def inner : CardDef :=
  { id := ⟨"Fixture search Chi"⟩
    front := { name := "Inner Chi", types := [.resource], subtypes := [.chi], pitch := some 3, pitchAsset := .chi } }

private def aura : CardDef :=
  { id := ⟨"Fixture recoverable aura"⟩
    front := { name := "Fixture recoverable aura", types := [.action], subtypes := [.aura] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (cards : List CardDef) (life : Int := 1) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [inner, aura]⟩, active := some payer, turn := 6,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer life).setLife opponent 40).setPool payer { resources := 4, actionPoints := 4 }

private def equip (s : GameState) (card : CardDef) (slot : ZoneKind) : Option (GameState × ObjId) := do
  let (s, id) ← placeCard s payer slot card
  return (updateSingleObject s id Object.conceal, id)

private def begin (s : GameState) : Option GameState :=
  (advance 64 { s with pending := [.startPhaseWork payer, .actionPhaseStart payer, .priority payer 0] } []).toOption.map Prod.fst

private def stackTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]

private def heirloom (card : CardDef) (accept : Bool) (life : Int) : Option Bool := do
  let (s, id) ← equip (board [card] life) card .chest
  let offered ← begin s
  let (chosen, events) ← (step 64 offered (act (.pickMay accept))).toOption
  let finished ← if accept then stackTrigger chosen else some chosen
  let turned := (finished.obj? id).any (!·.faceDown)
  let privateChoice := !(view opponent offered).pending.any fun
    | .chooseMay .. => true
    | _ => false
  return card.front.wfBool && privateChoice && offered.pendingTriggers.isEmpty &&
    events.contains (.madePublic payer id card.id) == accept &&
    (chosen.obj? id).any (·.faceDown) && turned == (accept && life == 1)

#guard [MST.MST_005, MST.MST_028, MST.MST_049].all fun card =>
  [true, false].all fun accept => [1, 2].all fun life => heirloom card accept life == some true

private def kimono (takeChi : Bool) : Option Bool := do
  let card := MST.MST_068
  let (s, id) ← equip (board [card]) card .chest
  let (s, chi) ← placeCard s payer .deck inner
  let offered ← begin s
  let accepted ← runActions offered [act (.pickMay true)]
  let turned ← stackTrigger accepted
  let searching ← stackTrigger turned
  let moves := if takeChi then [act (.pickShuffleCard (some chi))] else []
  let chosen ← runActions searching (moves ++ [act (.pickShuffleCard none)])
  let finished ← runActions chosen [⟨.chance, .shuffleOrder (chosen.zone (.player payer .deck))⟩]
  return card.front.wfBool && (turned.obj? id).any (!·.faceDown) && (finished.locate id).isNone &&
    (finished.zone (.player payer .hand)).any (fun oid => (finished.cardDefOf? oid).any (·.id == inner.id)) == takeChi

#guard [false, true].all fun take => kimono take == some true

private def truths : Option Bool := do
  let card := MST.MST_029
  let (s, equipped) ← equip (board [card] 1) card .head
  let (s, oldTop) ← placeCard s payer .deck inner
  let (s, recovering) ← placeCard s payer .graveyard aura
  let choosing ← runActions s (act (.activateAbility equipped 0) :: passBoth)
  let finished ← runActions choosing [act (.pickShuffleCard (some recovering)), act (.pickShuffleCard none)]
  let [top, bottom] := finished.zone (.player payer .deck) | none
  return card.front.wfBool && top == oldTop &&
    (finished.cardDefOf? bottom).any (·.id == aura.id) && (finished.obj? equipped).any (!·.faceDown)

#guard truths == some true

end FabTest.MistveilCloakedTriggers
