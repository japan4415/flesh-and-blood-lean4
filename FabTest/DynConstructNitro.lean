module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynConstructNitro

open Fab FabCards FabTest.CruSimulationFixtures

private def item (name : String) (types : List CardType) (subtypes : List Subtype) : CardDef := {
  id := ⟨name⟩, front := { name, types, subtypes, supertypes := [.class_ .mechanologist] } }

private def head := item "Construct Head" [.equipment] [.head]
private def chest := item "Construct Chest" [.equipment] [.chest]
private def arms := item "Construct Arms" [.equipment] [.arms]
private def legs := item "Construct Legs" [.equipment] [.legs]
private def weapon := item "Construct Weapon" [.weapon] [.gun]
private def driver := item "Hyper Driver" [.action] [.item]
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (remove : Bool) : Option Bool := do
  let construct := DYN.DYN_092_Y
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[construct, head, chest, arms, legs, weapon, driver]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let board := ((setup.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 4 }
  let (board, h) ← placeCard board payer .head head
  let (board, c) ← placeCard board payer .chest chest
  let (board, a) ← placeCard board payer .arms arms
  let (board, l) ← placeCard board payer .legs legs
  let (board, w) ← placeCard board payer .weapon weapon
  let (board, d1) ← placeCard board payer .permanent driver
  let (board, d2) ← addObject board (.player payer .permanent)
    { kind := .token driver.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (board, d3) ← placeCard board payer .permanent driver
  let (board, d4) ← placeCard board payer .permanent driver
  let (board, held) ← placeInHand board payer construct
  let materials := [h, c, a, l, w, d1, d2, d3]
  let selection ← runActions board [act (.playCard held)]
  let chosen ← runActions selection (materials.map (fun id => act (.pickShuffleCard (some id))))
  let paid ← runActions chosen [act (.pickShuffleCard none)]
  let ready ← if remove then (moveObj paid d1 (.player payer .graveyard)).map Prod.fst else some paid
  let completed ← runActions ready passBoth
  let found := (completed.zone (.player payer .permanent)).find? fun id =>
    (completed.characteristics id).any (·.name == "Nitro Mechanoid")
  if remove then
    return construct.wfBool && found.isNone && (completed.poolOf payer).actionPoints == 0 &&
      (materials.filter (· != d1)).all (fun id => completed.locate id == paid.locate id)
  else do
    let mech ← found
    let subcards := activationSubcardChoices completed mech
    let cost ← subcards.find? fun id => (completed.obj? id).any fun
      | { kind := .token _, .. } => true
      | _ => false
    let attacking ← runActions completed [act (.activateAbility mech 0 (some cost))]
    let combat ← runActions attacking passBoth
    let link ← combat.combat.bind CombatChain.activeLink?
    return construct.wfBool && subcards.length == 8 && completed.locate d4 == some (.player payer .permanent) &&
      (completed.poolOf payer).actionPoints == 1 && (combat.zone (.player payer .banished)).isEmpty &&
      (activationSubcardChoices combat mech).length == 7 && link.attackSource == some mech &&
      linkAttackPower combat link == 5 && linkHasKeyword combat link .overpower

#guard scenario false == some true
#guard scenario true == some true

end FabTest.DynConstructNitro
