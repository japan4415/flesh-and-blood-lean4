module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.TranquilPassing

open Fab FabCards FabTest.CruSimulationFixtures

private def aura (name : String) (cost : Option Nat) : CardDef := {
  id := ⟨"Tranquil Passing fixture " ++ name⟩
  front := {
    name, types := [.action], subtypes := [.aura], cost := cost.map fun resources => { resources }
    abilities := [.triggered .onEnterArena false none none {
      body := .prim (.gainLife .controller (.const 1)) }] } }

private def cheap := aura "Cheap Aura" (some 1)
private def medium := aura "Medium Aura" (some 2)
private def expensive := aura "Expensive Aura" (some 3)
private def noCost := aura "No-cost Aura" none

private def shield : CardDef := {
  id := ⟨"Tranquil Passing fixture Token"⟩
  front := { name := "Aura Token", types := [.token], subtypes := [.aura] } }

private def board (passing : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[passing, cheap, medium, expensive, noCost, shield]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 1, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def announce (s : GameState) (passing : CardDef) :
    Option (GameState × PendingTrigger × ObjId) := do
  let (s, held) ← placeInHand s payer passing
  let entered ← runActions s (act (.playCard held) :: passBoth)
  let declaring ← runActions entered [act (.pickTriggerStart payer)]
  let [trigger] := declaring.pendingTriggers | none
  let permanent ← (declaring.zone (.player payer .permanent)).find? fun id =>
    (declaring.cardDefOf? id).any (·.id == passing.id)
  return (declaring, trigger, permanent)

private def declarations (passing : CardDef) (maximum : Nat) : Option Bool := do
  let (s, one) ← placeCard (board passing) opponent .permanent cheap
  let (s, two) ← placeCard s opponent .permanent medium
  let (s, three) ← placeCard s opponent .permanent expensive
  let (s, undefined) ← placeCard s opponent .permanent noCost
  let (s, allied) ← placeCard s payer .permanent cheap
  let (s, inGraveyard) ← placeCard s opponent .graveyard cheap
  let withToken := createTokens s opponent shield.id 1
  let token ← (withToken.zone (.player opponent .permanent)).head?
  let (choosing, trigger, _) ← announce withToken passing
  let legal := legalActions choosing
  let choose (target : Option ObjId) := act (.pickTrigger trigger.id none target)
  let declined ← runActions choosing (choose none :: passBoth)
  return passing.wfBool && legal.contains (choose none) && legal.contains (choose (some token)) &&
    legal.contains (choose (some one)) && legal.contains (choose (some two)) == (maximum >= 2) &&
    legal.contains (choose (some three)) == (maximum >= 3) &&
    !([undefined, allied, inGraveyard].any fun id => legal.contains (choose (some id))) &&
    declined.zone (.player opponent .permanent) == withToken.zone (.player opponent .permanent)

private def applyEffect (s : GameState) (source : ObjId) (effect : Effect) : Option (GameState × List Event) :=
  (advance 64 { s with pending := .run payer source false [] [effect] :: s.pending } []).toOption

private def physicalReturn (moveAway : Bool) : Option Bool := do
  let passing := DYN.DYN_221_R
  let (s, id) ← placeCard (board passing) payer .permanent cheap
  let (s, id) ← moveObj s id (.player opponent .permanent)
  let s := updateSingleObject s id fun object =>
    ({ object with controller := opponent }).addCounterVal .plusOnePower 1
  let (choosing, trigger, source) ← announce s passing
  let banished ← runActions choosing (act (.pickTrigger trigger.id none (some id)) :: passBoth)
  let [linked] := banished.zone (.player payer .banished) | none
  let (banished, linkedAway) ← if moveAway then
    moveObj banished linked (.player payer .graveyard) else some (banished, linked)
  let (returned, events) ← applyEffect banished source (.prim (.destroy .self_))
  let cleared := !returned.activeEffects.any (fun effect => effect.op == .returnBanishedWhenSourceLeaves)
  if moveAway then
    return cleared && returned.locate linkedAway == some (.player payer .graveyard) &&
      (returned.zone (.player payer .permanent)).isEmpty
  let [fresh] := returned.zone (.player payer .permanent) | none
  let resolved ← resolveSingleTrigger returned
  return resolved.lifeOf payer == 31 && cleared && linked != id && fresh != linked && fresh != id &&
    (returned.obj? fresh).any (fun object => object.owner == payer && object.controller == payer &&
      object.plusPowerCounters == 0) &&
    events.contains (.moved linked fresh (.player payer .banished) (.player payer .permanent)) &&
    returned.pendingTriggers.any (fun pending => pending.source == fresh && pending.controller == payer)

private def goneEarly : Option Bool := do
  let passing := DYN.DYN_222_Y
  let (s, target) ← placeCard (board passing) opponent .permanent cheap
  let (choosing, trigger, source) ← announce s passing
  let stacked ← runActions choosing [act (.pickTrigger trigger.id none (some target))]
  let (destroyed, _) ← applyEffect stacked source (.prim (.destroy .self_))
  let resolved ← runActions destroyed passBoth
  return resolved.locate target == some (.player opponent .permanent) &&
    (resolved.zone (.player opponent .banished)).isEmpty

private def tokenCeases : Option Bool := do
  let passing := DYN.DYN_223_B
  let s := createTokens (board passing) opponent shield.id 1
  let [token] := s.zone (.player opponent .permanent) | none
  let (choosing, trigger, source) ← announce s passing
  let banished ← runActions choosing (act (.pickTrigger trigger.id none (some token)) :: passBoth)
  let (finished, _) ← applyEffect banished source (.prim (.destroy .self_))
  return (banished.zone (.player opponent .banished)).isEmpty &&
    (finished.zone (.player opponent .permanent)).isEmpty &&
    !finished.activeEffects.any (fun effect => effect.op == .returnBanishedWhenSourceLeaves)

#guard declarations DYN.DYN_221_R 3 == some true
#guard declarations DYN.DYN_222_Y 2 == some true
#guard declarations DYN.DYN_223_B 1 == some true
#guard physicalReturn false == some true
#guard physicalReturn true == some true
#guard goneEarly == some true
#guard tokenCeases == some true

end FabTest.TranquilPassing
