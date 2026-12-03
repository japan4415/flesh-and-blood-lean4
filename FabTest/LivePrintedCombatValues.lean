module

import FabCards.PEN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.LivePrintedCombatValues

open Fab FabCards FabTest.CruSimulationFixtures

private def wardEquipment : CardDef :=
  { id := ⟨"Fortress prevention armor"⟩
    front := {
      name := "Arcanite Ward", types := [.equipment], subtypes := [.arms], keywords := [.ward 1] } }

private def similarEquipment : CardDef :=
  { id := ⟨"Fortress similar armor"⟩
    front := { name := "Arcaniter Hood", types := [.equipment], subtypes := [.head] } }

private def weapon (name : String) (power : Int) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.weapon], subtypes := [.sword], power := some power } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, phase := .actionPhase,
    turn := 4, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 20).setLife opponent 20

private def arcaniteFortress : Option Bool := do
  let fortress := ROS.ROS_211
  let (s, chest) ← placeCard (board [fortress, wardEquipment, similarEquipment]) payer .chest fortress
  let (s, ward) ← placeCard s payer .arms wardEquipment
  let (s, _) ← placeCard s payer .head similarEquipment
  let (s, _) ← placeCard s opponent .arms wardEquipment
  let defense (state : GameState) := (state.characteristics chest).bind (·.baseDefense)
  let damage := Frame.run opponent ⟨0⟩ false [] [.prim (.dealDamage .arcane (.seated payer) (.const 4))]
  let (damaging, _) ← (advance 64 { s with pending := damage :: s.pending } []).toOption
  let .chooseReplacement _ _ _ false :: .arcaneDamage _ effects _ _ _ :: _ := damaging.pending | none
  let fortressEffect ← effects.find? (·.source == chest)
  let wardEffect ← effects.find? (·.source == ward)
  let fortressId := fortressEffect.id
  let wardId := wardEffect.id
  let choose (e : Nat) : Action := ⟨.player payer, .pickReplacement (some e)⟩
  let afterWard ← runActions damaging [choose wardId]
  let afterBoth ← runActions afterWard [choose fortressId]
  let withoutWard := (destroyObject s ward).1
  return fortress.wfBool && defense s == some 2 && defense withoutWard == some 1 &&
    (legalActions afterWard).contains (choose fortressId) && afterBoth.lifeOf payer == 18 &&
    afterBoth.locate chest == none && afterBoth.locate ward == none &&
    (afterBoth.zone (.player payer .graveyard)).length == 2

#guard arcaniteFortress == some true

private def rockyardRodeo : Option Bool := do
  let rodeo := PEN.PEN_322_B
  let small := weapon "Rodeo smaller sword" 2
  let big := weapon "Rodeo larger sword" 5
  let (s, hand) ← placeInHand (board [rodeo, small, big]) payer rodeo
  let (s, hidden) ← placeCard s payer .arsenal rodeo
  let s := updateSingleObject s hidden (fun object => { object with faceDown := true })
  let (s, weak) ← placeCard s payer .weapon small
  let (s, _) ← placeCard s opponent .weapon big
  let base (state : GameState) (id : ObjId) := (state.characteristics id).bind (·.basePower)
  let modified := { s with activeEffects := [{
    id := 0, source := weak, controller := payer, target := .obj weak, op := .addPower 7, timestamp := ⟨0⟩ }] }
  let (strong, strongId) ← placeCard modified payer .weapon big
  let (onChain, _) ← moveObj strong strongId .combatChain .top false
  let after := (destroyObject onChain strongId).1
  let noneLeft := (destroyObject after weak).1
  return rodeo.wfBool && base modified hand == some 2 && base strong hidden == some 5 &&
    base onChain hand == some 5 && base after hand == some 2 && base noneLeft hidden == some 0

#guard rockyardRodeo == some true

end FabTest.LivePrintedCombatValues
