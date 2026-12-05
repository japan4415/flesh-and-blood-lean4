module

import FabCards.EVO
import FabCards.IAR
import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.IAR
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.SteamAndBloodDebtEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def item : CardDef :=
  { id := ⟨"Fixture Mechanologist Item"⟩
    front := {
      name := "Fixture Mechanologist Item"
      types := [.action]
      subtypes := [.item]
      supertypes := [.class_ .mechanologist]
      cost := some { actionPoints := 1 } } }

private def debt : CardDef :=
  { id := ⟨"Fixture Debt"⟩, front := { name := "Fixture Debt", types := [.action], keywords := [.bloodDebt] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[item, debt] ++ cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 4, resources := 8 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def steam (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .steam)).getD 0

private def opening (accept : Bool) : Option Bool := do
  let gun := EVO.EVO_003
  let (s, id) ← placeCard (board [gun]) payer .weapon gun
  let (s, _) ← placeCard s payer .permanent item
  let (s, _) ← placeCard s payer .permanent item
  let s := updateSingleObject s id (·.addCounterVal .steam 5)
  let (started, _) ← (advance 64 { s with turn := 0, pending := [.beginTurn] } []).toOption
  let [first, second] := started.pendingTriggers | none
  let offer ← runActions started [act (.pickTriggerStart payer), act (.pickTrigger first.id),
    act (.pickTrigger second.id)]
  let paid ← runActions offer [act (.pickMay accept)]
  let next ← if accept then some paid else runActions paid [act (.pickMay false)]
  return gun.wfBool && next.turn == 1 && steam next id == (if accept then 6 else 5) &&
    !(legalActions next).contains (act (.pickMay true))

#guard [true, false].all fun accept => opening accept == some true

private def normal (controller : PlayerId) : Option Bool := do
  let gun := EVO.EVO_003
  let (s, id) ← placeCard (board [gun]) payer .weapon gun
  let s := (s.setPool controller { actionPoints := 3, resources := 0 })
  let s := { s with active := some controller, pending := [.priority controller 0] }
  let (s, loaded) ← placeInHand s controller item
  let passes := if controller == payer then passBoth else passBoth.reverse
  let entered ← runActions s (⟨.player controller, .playCard loaded⟩ :: passes)
  if controller != payer then return entered.pendingTriggers.isEmpty
  let choice ← resolveSingleTrigger entered
  let ready ← runActions choice [act (.pickMay true)]
  let (seen, _) ← (step 64 ready (act (.attackWeapon id))).toOption
  return !(legalActions s).contains (act (.attackWeapon id)) &&
    steam ready id == 1 && steam seen id == 0

#guard [payer, opponent].all fun controller => normal controller == some true

private def hydra (visible hidden : Nat) : Option Bool := do
  let card := DTD.DTD_108_Y
  let start := board [card]
  let prepared ← (List.range (visible + hidden)).foldlM (fun current index => do
    let (placed, id) ← placeCard current payer .banished debt
    return if visible ≤ index then updateSingleObject placed id (fun obj => { obj with faceDown := true }) else placed) start
  let (s, _) ← placeCard prepared opponent .banished debt
  let (s, id) ← placeInHand s payer card
  let announced ← runActions s (act (.playCard id) :: passBoth)
  let done ← resolveSingleTrigger announced
  return card.wfBool && done.lifeOf payer == 40 - Int.ofNat (13 - visible) && done.lifeOf opponent == 40

#guard [(0, 2), (5, 3), (13, 1), (14, 0)].all fun (visible, hidden) => hydra visible hidden == some true

private def gauntlet (chooseSelf : Bool) : Option Bool := do
  let card := IAR.IAR_004
  let (s, id) ← placeCard (board [card]) payer .arms card
  let (s, rival) ← placeCard s opponent .banished debt
  let (s, other) ← placeCard s payer .banished debt
  let choosing ← runActions s (act (.activateAbility id 0) :: passBoth)
  let own ← (choosing.zone (.player payer .banished)).find? (fun cardId =>
    (choosing.cardDefOf? cardId).any (·.id == card.id))
  let some (.chooseModal _ _ _ _ modes _) := choosing.pending.head? | none
  let conceal := if chooseSelf then own else other
  let index ← modes.findIdx? fun choice =>
    match choice with
    | .prim (.concealPublicCards (.finish _ selected)) => selected.contains conceal
    | _ => false
  let done ← runActions choosing [act (.pickMode index)]
  return card.wfBool && done.locate id == none && modes.length == 2 &&
    (done.obj? own).any (·.faceDown) == chooseSelf &&
    (done.obj? other).any (·.faceDown) == !chooseSelf &&
    (done.obj? rival).any (!·.faceDown)

#guard [true, false].all fun chooseSelf => gauntlet chooseSelf == some true

end FabTest.SteamAndBloodDebtEffects
