module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.CrownOfReflection

open Fab FabCards FabTest.CruSimulationFixtures

private def crown := EVR.EVR_137

private def aura (name : String) (cost : Nat) (class_ : ClassType := .illusionist) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.aura], supertypes := [.class_ class_],
    cost := some { actionPoints := 1, resources := cost } } }

private def target := aura "Reflection Target" 2
private def cheaper := aura "Reflection Free" 0
private def equal := aura "Reflection Equal" 2
private def expensive := aura "Reflection Expensive" 3
private def wrongClass := aura "Reflection Wrong Class" 0 .runeblade
private def token : CardDef := {
  id := ⟨"Reflection Token"⟩, front := {
    name := "Reflection Token", types := [.token], subtypes := [.aura],
    supertypes := [.class_ .illusionist] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[crown, target, cheaper, equal, expensive, wrongClass, token]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  (s.setLife payer 30).setLife opponent 30

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def activate (source target : ObjId) : Action := act (.activateAbility source 0 (some target))
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def originalCost (useToken : Bool) : Option Bool := do
  let (s, gear) ← placeCard board payer .head crown
  let (s, opponentAura) ← placeCard s opponent .permanent target
  let (s, ineligible) ← placeCard s payer .permanent wrongClass
  let (s, selected) ← if useToken then
    addObject s (.player payer .permanent)
      { kind := .token token.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
    else placeCard s payer .permanent target
  let (s, zero) ← placeInHand s payer cheaper
  let (s, same) ← placeInHand s payer equal
  let (s, over) ← placeInHand s payer expensive
  let (s, wrongHand) ← placeInHand s payer wrongClass
  let queued ← runActions s [activate gear selected]
  let declaring ← runActions queued passBoth
  let .chooseShuffleCards _ 1 choices [] _ _ :: _ := declaring.pending | none
  let skipped ← runActions declaring [pick none]
  let entered ← runActions declaring [pick (some (if useToken then zero else same)), pick none]
  let enteredCard := if useToken then cheaper else equal
  return crown.wfBool && crown.front.keywords.contains (.arcaneBarrier 1) &&
    (runActions s [activate gear opponentAura]).isNone && (runActions s [activate gear ineligible]).isNone &&
    (runActions { s with active := some opponent } [activate gear selected]).isNone &&
    (runActions { s with phase := .startPhase } [activate gear selected]).isNone &&
    !(queued.zone (.player payer .head)).contains gear && (declaring.obj? selected).isNone &&
    choices.contains zero && (choices.contains same == !useToken) &&
    !choices.contains over && !choices.contains wrongHand &&
    (skipped.zone (.player payer .hand)).contains same &&
    (entered.zone (.player payer .permanent)).any (fun id => (entered.cardDefOf? id).any (·.id == enteredCard.id))

private def invalidTarget : Option Bool := do
  let (s, gear) ← placeCard board payer .head crown
  let (s, original) ← placeCard s payer .permanent target
  let (s, hand) ← placeInHand s payer cheaper
  let queued ← runActions s [activate gear original]
  let (gone, _) ← moveObj queued original (.player payer .graveyard) .top false
  let resolved ← runActions gone passBoth
  return (resolved.zone (.player payer .hand)).contains hand &&
    !(resolved.pending.any (fun | .chooseShuffleCards .. => true | _ => false))

#guard originalCost false == some true
#guard originalCost true == some true
#guard invalidTarget == some true

end FabTest.CrownOfReflection
