module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.FloatingDojo

open Fab FabCards FabTest.CruSimulationFixtures

private def dojo := OUT.OUT_055_B
private def strike := WTR.WTR_107_R
private def combo := WTR.WTR_110_R
private def filler := WTR.WTR_108_Y

private def board : GameState :=
  let base : GameState := {
    config := .ccDuel, cards := ⟨[dojo, strike, combo, filler]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  (base.setLife payer 30).setLife opponent 30

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def choose (id : ObjId) : List Action :=
  [act (.pickShuffleCard (some id)), act (.pickShuffleCard none)]

private def deckCards (s : GameState) : List CardId :=
  (s.zone (.player payer .deck)).filterMap fun id => do
    let obj ← s.obj? id
    match obj.kind with
    | .card _ card => some card
    | _ => none

private def both (comboFirst bottomStrike bottomCombo : Bool) : Option (List CardId) := do
  let (s, _) ← placeCard board payer .deck filler
  let (s, strikeId) ← placeCard s payer .graveyard strike
  let (s, comboId) ← placeCard s payer .graveyard combo
  let (s, spell) ← placeInHand s payer dojo
  let resolved ← runActions s (act (.playCard spell) :: passBoth)
  let first ← runActions resolved [act (.pickMode (if comboFirst then 1 else 0))]
  let move (id : ObjId) (bottom : Bool) :=
    act (.pickMode (if bottom then 1 else 0)) :: choose id
  let strikeMove := move strikeId bottomStrike
  let comboMove := move comboId bottomCombo
  let settled ← runActions first (if comboFirst then comboMove ++ strikeMove else strikeMove ++ comboMove)
  return deckCards settled

private def one (card : CardDef) : Option Bool := do
  let (s, _) ← placeCard board payer .deck filler
  let (s, id) ← placeCard s payer .graveyard card
  let (s, spell) ← placeInHand s payer dojo
  let resolved ← runActions s (act (.playCard spell) :: passBoth)
  let selecting ← runActions resolved [act (.pickMode 0)]
  let settled ← runActions selecting (choose id)
  return (runActions selecting [act (.pickShuffleCard none)]).isNone &&
    deckCards settled == [card.id, filler.id]

#guard dojo.wfBool
#guard both false false false == some [combo.id, strike.id, filler.id]
#guard both true false false == some [strike.id, combo.id, filler.id]
#guard both false true false == some [combo.id, filler.id, strike.id]
#guard one strike == some true
#guard one combo == some true

end FabTest.FloatingDojo
