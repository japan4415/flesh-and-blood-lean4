module

import FabCards.PEN
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.GraveyardConcealment

open Fab FabCards FabTest.CruSimulationFixtures

private def ally : CardDef :=
  { id := ⟨"Fixture yellow ally"⟩
    front := { name := "Fixture yellow ally", subtypes := [.ally], color := some .yellow, life := some 3 } }

private def strike : CardDef :=
  { id := ⟨"Fixture red attack"⟩
    front := {
      name := "Fixture red attack", types := [.action], subtypes := [.attack], power := some 4,
      color := some .red, cost := some { actionPoints := 1 } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def playerAct (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, ally, strike, DYN.DYN_243]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4 }

private def hidden (s : GameState) (id : ObjId) : Bool := (s.obj? id).any (·.faceDown)

private def gold (s : GameState) (player : PlayerId) : Nat :=
  (s.zone (.player player .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == DYN.DYN_243.id)

private def selection (s : GameState) (id : ObjId) : Option Nat := do
  let .chooseModal _ _ _ _ choices _ :: _ := s.pending | none
  choices.findIdx? fun option =>
    match option with
    | .prim (.concealPublicCards (.choose _ selected)) => selected.getLast? == some id
    | .prim (.concealPublicCards (.finish choice selected)) =>
      (!choice.optional || selected.length == choice.limit) && selected.getLast? == some id
    | _ => false

private def toll (card : CardDef) (limit : Nat) (take : Bool) : Option Bool := do
  let (s, wrong) ← placeCard (board card) payer .graveyard strike
  let (s, rival) ← placeCard s opponent .graveyard ally
  let (s, already) ← placeCard s payer .graveyard ally
  let s := updateSingleObject s already Object.conceal
  let (s, first) ← placeCard s payer .graveyard ally
  let (s, second) ← placeCard s payer .graveyard ally
  let (s, third) ← placeCard s payer .graveyard ally
  let (s, held) ← placeInHand s payer card
  let choosing ← runActions s (act (.playCard held) :: passBoth)
  let chosen := if take then [first, second, third].take limit else []
  let done ← if take then chosen.foldlM (fun state id => do
    let index ← selection state id
    runActions state [act (.pickMode index)]) choosing
    else runActions choosing [act (.pickMode 0)]
  return card.front.wfBool && (selection choosing wrong).isNone && (selection choosing rival).isNone &&
    (selection choosing already).isNone && !hidden done rival && !hidden done wrong &&
    chosen.all (hidden done) && gold done payer == chosen.length

#guard [(PEN.PEN_162_R, 3), (PEN.PEN_163_Y, 2), (PEN.PEN_164_B, 1)].all fun (card, limit) =>
  [false, true].all fun take => toll card limit take == some true

private def salvage (pickYellow : Bool) : Option Bool := do
  let card := SEA.SEA_146_B
  let (s, red) ← placeCard (board card) payer .graveyard strike
  let (s, yellow) ← placeCard s opponent .graveyard ally
  let (s, held) ← placeInHand s payer card
  let choosing ← runActions s (act (.playCard held) :: passBoth)
  let index ← selection choosing (if pickYellow then yellow else red)
  let done ← runActions choosing [act (.pickMode index)]
  return card.front.wfBool && hidden done yellow == pickYellow &&
    hidden done red == !pickYellow && gold done payer == (if pickYellow then 1 else 0)

#guard [true, false].all fun pickYellow => salvage pickYellow == some true

private def sunken (take : Bool) : Option Bool := do
  let card := SEA.SEA_133_B
  let (s, yellow) ← placeCard (board card) payer .graveyard ally
  let (s, defensive) ← placeInHand s opponent card
  let (s, attack) ← placeInHand s payer strike
  let attacking ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let declared ← runActions attacking [playerAct opponent (.defendCard defensive), playerAct opponent .defendDone]
  let choosing ← resolveSingleTrigger declared
  let index ← if take then selection choosing yellow else some 0
  let done ← runActions choosing [playerAct opponent (.pickMode index)]
  return card.front.wfBool && hidden done yellow == take && gold done opponent == (if take then 1 else 0)

#guard [true, false].all fun take => sunken take == some true

private def scrub (yellow : Bool) : Option Bool := do
  let card := SEA.SEA_147_B
  let (s, top) ← placeCard (board card) opponent .deck (if yellow then ally else strike)
  let (s, held) ← placeInHand s payer card
  let done ← runActions s ([act (.playCard held), act (.pickHeroTarget opponent)] ++ passBoth)
  return card.front.wfBool && (done.locate top).isNone &&
    (done.zone (.player opponent .graveyard)).length == 1 && gold done payer == (if yellow then 1 else 0)

#guard [true, false].all fun yellow => scrub yellow == some true

end FabTest.GraveyardConcealment
