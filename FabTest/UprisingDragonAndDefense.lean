module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprisingDragonAndDefense

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (power : Int) : CardDef :=
  { id := ⟨"Fixture simple attack"⟩
    front := {
      name := "Fixture simple attack", types := [.action], subtypes := [.attack], power := some power,
      cost := some { actionPoints := 1 } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [UPR.UPR_003, UPR.UPR_042, UPR.UPR_043]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 3 }

private def silken (targetLeaves : Bool) : Option Bool := do
  let card := UPR.UPR_004
  let (s, gear) ← placeCard (board [card]) payer .arms card
  let (s, ash) ← placeCard s payer .permanent UPR.UPR_043
  let (s, rival) ← placeCard s opponent .permanent UPR.UPR_043
  let use (id : ObjId) := act (.activateAbility gear 0 (some id))
  let available := legalActions s
  let declared ← runActions s [use ash]
  let ready := if targetLeaves then (destroyObject declared ash).1 else declared
  let done ← runActions ready passBoth
  return card.front.wfBool && available.contains (use ash) && !available.contains (use rival) &&
    (declared.locate gear).isNone && (done.locate rival).isSome &&
    (done.zone (.player payer .permanent)).any
      (fun id => (done.cardDefOf? id).any (·.id == UPR.UPR_042.id)) == !targetLeaves

#guard [false, true].all fun removed => silken removed == some true

private def dragon (s : GameState) (player : PlayerId) : Option (GameState × ObjId) := do
  let (s, id) ← placeCard s player .permanent UPR.UPR_013_R
  return (updateSingleObject s id (fun obj => { obj with faceState := .back, life := some 7 }), id)

private def ashes (s : GameState) (player : PlayerId) : Nat :=
  (s.zone (.player player .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == UPR.UPR_043.id)

private def dealt : Option Bool := do
  let (s, _) ← placeCard (board [UPR.UPR_013_R]) payer .weapon UPR.UPR_003
  let (s, ally) ← dragon s payer
  let attacked ← runActions s (act (.activateAbility ally 1) :: passBoth ++ passBoth)
  let damaged ← runActions attacked ([other .defendDone] ++ passBoth ++ passBoth)
  let done ← resolveSingleTrigger damaged
  return UPR.UPR_013_R.front.wfBool && done.lifeOf opponent == 36 && ashes done payer == 1 &&
    (done.obj? ally).any (fun obj => obj.counterCount decayLifeCounter == 1 && obj.life == some 6) &&
    ((resetAlliesLife done).obj? ally).any (·.life == some 6)

#guard dealt == some true

private def received (power : Int) : Option Bool := do
  let source := strike power
  let (s, ally) ← dragon (board [UPR.UPR_013_R, source]) opponent
  let (s, card) ← placeInHand s payer source
  let damaged ← runActions s ([act (.playCard card), act (.pickObjectTarget ally)] ++ passBoth ++ passBoth ++ passBoth)
  let done ← resolveSingleTrigger damaged
  return done.lifeOf opponent == 40 && ashes done opponent == 1 &&
    (if power >= 6 then (done.locate ally).isNone
     else (done.obj? ally).any (fun obj => obj.counterCount decayLifeCounter == 1 && obj.life == some (6 - power)))

#guard [1, 6, 7].all fun power => received power == some true

private def closeDefense (power : Int) : Option Bool := do
  let card := UPR.UPR_189_Y
  let source := strike power
  let (s, attacker) ← placeInHand (board [card, source]) payer source
  let (s, defender) ← placeInHand s opponent card
  let (s, _) ← placeCard s opponent .deck source
  let attacking ← runActions s (act (.playCard attacker) :: passBoth ++ passBoth)
  let reacting ← runActions attacking ([other .defendDone] ++ passBoth)
  let ready ← runActions reacting ([act .pass, other (.playCard defender)] ++ passBoth.reverse)
  let settled ← runActions ready (passBoth ++ passBoth)
  let chain ← settled.combat
  let queued := combatCloseTriggers settled chain
  let done ← runActions settled passBoth
  let finished ← if power <= 2 then resolveSingleTrigger done else some done
  return card.front.wfBool && queued.length == (if power <= 2 then 1 else 0) &&
    (finished.zone (.player opponent .hand)).length == (if power <= 2 then 1 else 0)

#guard [2, 3].all fun power => closeDefense power == some true

private def tiara : Option Bool := do
  let card := DYN.DYN_171
  let (s, gear) ← placeCard (board [card, ARC.runechantToken]) payer .head card
  let s := createTokens (createTokens s payer ARC.runechantToken.id 1) opponent ARC.runechantToken.id 1
  let done ← runActions s (act (.activateAbility gear 0) :: passBoth)
  let more := createTokens done payer ARC.runechantToken.id 1
  return card.front.wfBool && (done.locate gear).isNone && (spellvoidEffects done payer).length == 1 &&
    (spellvoidEffects more payer).length == 2 && (spellvoidEffects more opponent).isEmpty &&
    (spellvoidEffects more.finishTurnEffects payer).isEmpty

#guard tiara == some true

end FabTest.UprisingDragonAndDefense
