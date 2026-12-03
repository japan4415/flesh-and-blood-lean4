module

import FabCards.EVO
import FabCards.ROS
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.ROS
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.ModularEquipmentMoves

open Fab FabCards FabTest.CruSimulationFixtures

private def armor : CardDef := {
  id := ⟨"Modular armor fixture"⟩
  front := { name := "Occupied armor fixture", types := [.equipment], defense := some 1 } }

private def attack : CardDef := {
  id := ⟨"Modular attack fixture"⟩
  front := {
    name := "Modular attack fixture", types := [.action], subtypes := [.attack], power := some 5
    cost := some { actionPoints := 1 } } }

private def item : CardDef := {
  id := ⟨"Modular Galvanize fixture"⟩
  front := { name := "Modular Galvanize fixture", types := [.action], subtypes := [.item] } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, armor, item, attack]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def reEquip (card : CardDef) (across : Bool) : Option Bool := do
  let (s, source) ← placeCard (board card) payer .head card
  let (s, _) ← placeCard s payer .chest armor
  let (s, _) ← placeCard s opponent .chest armor
  let s := updateSingleObject s source (fun object => { object with minusDefenseCounters := 1 })
  let offered ← runActions s (act (.activateAbility source 0) :: passBoth)
  let some (.chooseModal owner _ _ _ options _) := offered.pending.head? | none
  let isMove (player : PlayerId) (slot : EquipSlot) : Effect → Bool
    | .prim (.equipmentOperation (.moveModular _ (some (receiver, requested)))) =>
      receiver == player && requested == slot
    | _ => false
  let receiver := if across then opponent else payer
  let index ← options.findIdx? (isMove receiver .legs)
  let result ← runActions offered [act (.pickMode index)]
  return card.wfBool && owner == payer && (offered.poolOf payer).actionPoints == 0 &&
    !(options.any (isMove payer .head)) && !(options.any (isMove opponent .head)) &&
    !(options.any (isMove payer .chest)) && !(options.any (isMove opponent .chest)) &&
    options.any (isMove opponent .legs) == across &&
    (s.characteristics source).any (fun c => c.subtypes.contains .head) &&
    result.locate source == some (.player receiver .legs) &&
    (result.obj? source).any (fun object => object.owner == payer && object.controller == receiver &&
      object.minusDefenseCounters == 1) &&
    (result.characteristics source).any (fun c => c.subtypes.contains .legs && !c.subtypes.contains .head)

#guard reEquip EVO.EVO_013 false == some true
#guard reEquip ROS.ROS_246 false == some true
#guard reEquip SUP.SUP_253 true == some true

private def noEmptySlot : Option Bool := do
  let card := ROS.ROS_246
  let (s, source) ← placeCard (board card) payer .head card
  let (s, _) ← placeCard s payer .chest armor
  let (s, _) ← placeCard s payer .arms armor
  let (s, _) ← placeCard s payer .legs armor
  let done ← runActions s (act (.activateAbility source 0) :: passBoth)
  return done.locate source == some (.player payer .head) &&
    (done.poolOf payer).actionPoints == 0 &&
    done.pending.head?.all (fun frame => match frame with | .chooseModal .. => false | _ => true)

#guard noEmptySlot == some true

private def platingDefends : Option Bool := do
  let card := EVO.EVO_013
  let (s, attacker) ← placeInHand (board card) payer attack
  let (s, plating) ← placeCard s opponent .arms card
  let (s, fuel) ← placeCard s opponent .permanent item
  let defending ← runActions s (act (.playCard attacker) :: passBoth ++ passBoth)
  let triggered ← runActions defending [defAct (.defendCard plating), defAct .defendDone]
  let waiting ← resolveSingleTrigger triggered
  let some (.chooseModal _ _ _ _ options _) := waiting.pending.head? | none
  let choice ← options.findIdx? fun
    | .prim (.finishGalvanize (.defense 2) id) => id == fuel
    | _ => false
  let done ← runActions waiting [defAct (.pickMode choice)]
  return done.locate plating == some .combatChain &&
    (done.characteristics plating).any (fun c => c.subtypes.contains .arms && c.defense == some 3) &&
    done.locate fuel == none

#guard platingDefends == some true

end FabTest.ModularEquipmentMoves
