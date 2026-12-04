module

import FabCards.DTD
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.DtdMorlockHill

open Fab FabCards FabTest.CruSimulationFixtures

private def hill := DTD.DTD_209_B
private def mentor := MON.BOL_002

private def ordinaryShield : CardDef := {
  id := ⟨"Morlock prevention fixture"⟩
  front := {
    name := "Morlock prevention fixture", types := [.instant], cost := some {}
    playEffect := some { body := .prim (.preventDamageOnce .controller (.const 1)) } } }

private def board : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[hill, mentor, ordinaryShield]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (state.setLife payer 5).setLife opponent 30

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def accept (id : Nat) : Action := ⟨.player payer, .pickReplacement (some id)⟩

private def damage (state : GameState) (amount : Int) : Option GameState :=
  let effect : Effect := .prim (.dealDamage .physical (.seated payer) (.const amount))
  let pending := Frame.run opponent ⟨0⟩ false [] [effect] :: state.pending
  ((advance 64 { state with pending } []).toOption).map Prod.fst

private def chooseEffect (state : GameState) (predicate : ReplacementAction → Bool) : Option Nat :=
  match state.pending with
  | _ :: .arcaneDamage _ effects _ _ _ :: _ =>
    (effects.find? (fun effect => predicate effect.action)).map (·.id)
  | _ => none

private def lethal (otherFirst : Bool) : Option Bool := do
  let (s, spell) ← placeInHand board payer hill
  let (s, shield) ← placeInHand s payer ordinaryShield
  let (s, handMentor) ← placeInHand s payer mentor
  let (s, hidden) ← placeCard s payer .arsenal mentor
  let s := updateSingleObject s hidden (fun object => { object with faceDown := true })
  let ready ← runActions s (play spell :: passBoth)
  let armed ← if otherFirst then runActions ready (play shield :: passBoth) else some ready
  let hasMorlock (action : ReplacementAction) := match action with
    | .lethalDamageHeldCardShield .. => true
    | _ => false
  let (saved, next, chosen, unchosen) ← if otherFirst then do
    let initial ← damage armed 5
    let one ← chooseEffect initial (fun action => match action with
      | .fixedPrevent 1 _ => true
      | _ => false)
    let saved ← runActions initial [accept one]
    let next ← damage saved 1
    some (saved, next, handMentor, hidden)
  else do
    let saved ← damage armed 2
    let next ← damage saved 3
    some (saved, next, hidden, handMentor)
  let effect ← chooseEffect next hasMorlock
  let payment ← runActions next [accept effect]
  let stopped ← runActions payment [accept chosen.n]
  return hill.wfBool && saved.lifeOf payer == (if otherFirst then 1 else 3) &&
    stopped.lifeOf payer == saved.lifeOf payer && (stopped.locate unchosen).isSome &&
    (stopped.zone (.player payer .banished)).length == 1 &&
    (stopped.locate chosen).isNone &&
    !stopped.activeReplacements.any (fun replacement => hasMorlock replacement.action)

#guard lethal false == some true
#guard lethal true == some true

end FabTest.DtdMorlockHill
