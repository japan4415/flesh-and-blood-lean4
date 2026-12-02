module

import FabCards.ELE
import FabCards.OUT
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.OUT
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArsenalHitSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attack := WTR.WTR_203_R
private def action := WTR.WTR_220_B
private def instant := WTR.WTR_173_R
private def reaction := WTR.WTR_215_R
private def horizon := ELE.ELE_213
private def arsenal := Zone.player opponent .arsenal

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, action, attack, instant, reaction, horizon]⟩,
    active := some payer, turn := 5, phase := .actionPhase,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let funded := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 10 }
  funded.setPool opponent { resources := 10 }

private def arsenalCard (s : GameState) (card : CardDef) (hidden : Bool) : Option (GameState × ObjId) := do
  let (stored, id) ← placeCard s opponent .arsenal card
  return (updateSingleObject stored id (fun object => { object with faceDown := hidden }), id)

private def attackWith (s : GameState) (card : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand s payer card
  runActions ready (⟨.player payer, .playCard id⟩ :: passBoth ++ passBoth)

private def unblocked (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)

private def pickMode (s : GameState) (option : Nat) : Option GameState :=
  runActions s [⟨.player payer, .pickMode option⟩]

private def banished (s : GameState) (card : CardDef) : Bool :=
  (s.zone (.player opponent .banished)).any fun id =>
    (s.cardDefOf? id).any (·.id == card.id) && (s.obj? id).any (!·.faceDown)

private def separateCard (card wanted : CardDef) (addHidden : Bool) : Option Bool := do
  let (s, _) ← placeCard (board card) opponent .head horizon
  let (s, publicId) ← arsenalCard s wanted false
  let (s, other) ← if addHidden then arsenalCard s reaction true else some (s, publicId)
  let hit ← (attackWith s card).bind unblocked
  let done ← resolveSingleTrigger hit
  return s.zone arsenal == (if addHidden then [other, publicId] else [publicId]) &&
    done.zone arsenal == (if addHidden then [other] else []) &&
    (!addHidden || (done.obj? other).any (!·.faceDown)) && banished done wanted

#guard [(ROS.ROS_220_R, action), (ROS.ROS_221_R, attack), (ROS.ROS_222_R, instant)].all
  fun (card, wanted) => [false, true].all fun hidden => separateCard card wanted hidden == some true

private def choosePublic (firstPublic : Bool) : Option Bool := do
  let card := ROS.ROS_221_R
  let (s, _) ← placeCard (board card) opponent .head horizon
  let (s, older) ← arsenalCard s attack false
  let (s, hidden) ← arsenalCard s attack true
  let hit ← (attackWith s card).bind unblocked
  let choosing ← resolveSingleTrigger hit
  let done ← pickMode choosing (if firstPublic then 0 else 1)
  let retained := if firstPublic then older else hidden
  return (choosing.obj? hidden).any (!·.faceDown) && choosing.zone arsenal == [hidden, older] &&
    done.zone arsenal == [retained] && banished done attack

#guard [false, true].all fun first => choosePublic first == some true

private def wreck (card : CardDef) (turnFaceUp : Bool) : Option Bool := do
  let (s, _) ← placeCard (board card) opponent .head horizon
  let (s, publicReaction) ← if turnFaceUp then some (s, ⟨0⟩)
    else arsenalCard s reaction false
  let (s, hidden) ← arsenalCard s reaction true
  let (s, hand) ← placeInHand s opponent reaction
  let attacking ← attackWith s card
  let reacting ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let hit ← runActions reacting passBoth
  let choosing ← resolveSingleTrigger hit
  let done ← pickMode choosing (if turnFaceUp then 1 else 0)
  let destroyed := if turnFaceUp then hidden else publicReaction
  return !canPlayCard reacting opponent hand && !canPlayCard reacting opponent hidden &&
    done.zone arsenal == (if turnFaceUp then [] else [hidden]) &&
    (turnFaceUp || (done.obj? hidden).any (·.faceDown)) && (done.obj? destroyed).isNone &&
    ((done.zone (.player opponent .graveyard)).filter fun id => (done.cardDefOf? id).any (·.id == reaction.id)).length == 1

#guard [OUT.OUT_198_R, OUT.OUT_199_Y, OUT.OUT_200_B].all
  fun card => [false, true].all fun turnFaceUp => wreck card turnFaceUp == some true

end FabTest.ArsenalHitSimulations
