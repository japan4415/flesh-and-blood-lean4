module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.HeroPermanentChoices

open Fab FabCards FabTest.CruSimulationFixtures

private def hero (royal : Bool) : CardDef :=
  let name := if royal then "Selection Royal hero" else "Selection hero"
  { id := ⟨name⟩, front := { name, types := [.hero], supertypes := if royal then [.talent .royal] else [] } }

private def permanent (name : String) (subtype : Subtype) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [subtype], life := if subtype == .ally then some 3 else none } }

private def ally := permanent "Selection ally" .ally
private def aura := permanent "Selection aura" .aura
private def item := permanent "Selection item" .item

private def pitch (attacks : Bool) : CardDef :=
  let name := if attacks then "Red pitch attack" else "Yellow pitch action"
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := if attacks then [.attack] else [],
      cost := some { actionPoints := 1 }, pitch := some (if attacks then 1 else 2),
      power := if attacks then some 4 else none } }

private def board (card : CardDef) (royal : Bool) (resources : Nat) : Option GameState := do
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[card, hero false, hero true, ally, aura, item, pitch true, pitch false]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  let start := ((initial.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources }
  let (ready, _) ← placeCard start payer .hero (hero royal)
  let (ready, _) ← placeCard ready opponent .hero (hero false)
  return ready

private def select (player : PlayerId) (index : Nat) : Action := ⟨.player player, .pickMode index⟩

private def hasOnlyChooser (s : GameState) (player : PlayerId) : Bool :=
  match s.pending.head? with
  | some (.chooseModal controller _ _ _ _ chooser) => chooser.getD controller == player
  | _ => false

private def ultimatum : Option Bool := do
  let card := DYN.DYN_174_R
  let ready ← board card false 0
  let (ready, ownAlly) ← placeCard ready payer .permanent ally
  let (ready, keepAlly) ← placeCard ready payer .permanent ally
  let (ready, theirAlly) ← placeCard ready opponent .permanent ally
  let (ready, keepTheirAlly) ← placeCard ready opponent .permanent ally
  let (ready, ownAura) ← placeCard ready payer .permanent aura
  let (ready, keepAura) ← placeCard ready payer .permanent aura
  let (ready, theirAura) ← placeCard ready opponent .permanent aura
  let (ready, itemId) ← placeCard ready opponent .permanent item
  let (ready, attack) ← placeInHand ready payer (pitch true)
  let (ready, action) ← placeInHand ready payer (pitch false)
  let (ready, spell) ← placeInHand ready payer card
  let first ← runActions ready ([⟨.player payer, .playCard spell⟩,
    ⟨.player payer, .pitchCard attack⟩, ⟨.player payer, .pitchCard action⟩] ++ passBoth)
  let second ← runActions first [select payer 1]
  let auraStep ← runActions second [select opponent 1]
  let finished ← runActions auraStep [select payer 1]
  return card.wfBool && hasOnlyChooser first payer && first.locate theirAlly != none &&
    hasOnlyChooser second opponent && second.locate ownAlly == none && second.locate theirAlly != none &&
    hasOnlyChooser auraStep payer && auraStep.locate theirAlly == none && auraStep.locate ownAura != none &&
    [ownAlly, theirAlly, ownAura, theirAura].all (fun id => finished.locate id == none) &&
    [keepAlly, keepTheirAlly, keepAura, itemId].all (fun id => finished.locate id != none)

#guard ultimatum == some true

private def warhorn (royal choose : Bool) : Option Bool := do
  let card := DYN.DYN_242_R
  let ready ← board card royal 1
  let (ready, source) ← placeCard ready payer .permanent card
  let (ready, own) ← placeCard ready payer .permanent aura
  let (ready, theirs) ← placeCard ready opponent .permanent item
  let (ready, keep) ← placeCard ready opponent .permanent ally
  let offered ← runActions ready (⟨.player payer, .activateAbility source 0⟩ :: passBoth)
  let resolved ← if !choose then runActions offered [select payer 0] else do
    let one ← runActions offered [select payer 2]
    let two ← runActions one [select payer 1]
    let third ← runActions two [select payer 0]
    if !(hasOnlyChooser two payer && hasOnlyChooser third (if royal then payer else opponent) &&
        third.locate own != none && third.locate theirs != none) then none
    else runActions third [select (if royal then payer else opponent) 1]
  return card.wfBool && (offered.locate source).isNone && (offered.poolOf payer).resources == 0 &&
    resolved.locate keep != none &&
    (resolved.locate own == none) == choose && (resolved.locate theirs == none) == choose

#guard [false, true].all fun royal =>
  [false, true].all fun choose => warhorn royal choose == some true

end FabTest.HeroPermanentChoices
