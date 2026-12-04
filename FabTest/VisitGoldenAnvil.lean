module

import FabCards.MST
import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.VisitGoldenAnvil

open Fab FabCards FabTest.CruSimulationFixtures

private def anvil := MST.MST_226_B
private def gold := DYN.DYN_243
private def aegis := HVY.HVY_051
private def gear (name : String) (types : List CardType) (subtypes : List Subtype) : CardDef :=
  { id := ⟨name⟩, front := { name, types, subtypes } }

private def headgear := gear "Anvil Headgear" [.equipment] [.head]
private def armgear := gear "Anvil Armgear" [.equipment] [.arms]
private def parry := gear "Anvil Parry Fixture" [.weapon, .equipment] [.oneHanded]
private def actionCard := gear "Anvil Non-equipment" [.action] []

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[anvil, gold, aegis, headgear, armgear, parry, actionCard]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def chooseX (n : Nat) : Action := act (.pickVariableResources (some n))

private def pickEquipment (s : GameState) (id : ObjId) (slot : Option EquipSlot) : Option GameState := do
  let .chooseModal _ _ _ _ choices _ :: _ := s.pending | none
  let index ← choices.findIdx? fun
    | .prim (.equipmentOperation (.equipFromInventory _ (some option))) => option == (id, slot)
    | _ => false
  runActions s [act (.pickMode index)]

private def equip (declineRest : Bool) : Option Bool := do
  let (s, card) ← placeInHand board payer anvil
  let (s, payment) ← addObject s (.player payer .permanent) (enteringToken s payer gold.id false)
  let (s, shield) ← placeCard s payer .weapon aegis
  let (s, opponentGold) ← addObject s (.player opponent .permanent) (enteringToken s opponent gold.id false)
  let (s, worn) ← placeCard s payer .head headgear
  let (s, extraHead) ← placeCard s payer .inventory headgear
  let (s, arms) ← placeCard s payer .inventory armgear
  let (s, sword) ← placeCard s payer .inventory parry
  let (s, spell) ← placeCard s payer .inventory actionCard
  let announced ← runActions s [act (.playCard card)]
  let picking ← runActions announced [chooseX 2]
  let paid ← runActions picking [act (.pickObjectTarget payment), act (.pickObjectTarget shield)]
  let selecting ← runActions paid passBoth
  let .chooseModal chooser _ _ _ choices _ :: _ := selecting.pending | none
  let equipped ← pickEquipment selecting sword none
  let .chooseModal _ _ _ _ later _ :: _ := equipped.pending | none
  let final ← if declineRest then runActions equipped [act (.pickMode (later.idxOf .nop))]
    else pickEquipment equipped arms (some .arms)
  return anvil.wfBool && !((legalActions announced).contains (chooseX 3)) &&
    !((legalActions picking).contains (act (.pickObjectTarget opponentGold))) &&
    chooser == payer && choices.length == 3 &&
    (final.zone (.player payer .head)) == [worn] &&
    (final.zone (.player payer .inventory)).contains extraHead && (final.zone (.player payer .inventory)).contains spell &&
    (final.zone (.player payer .weapon)).any (fun id => (final.cardDefOf? id).any (·.id == parry.id)) &&
    (final.zone (.player payer .arms)).isEmpty == declineRest &&
    !(final.zone (.player payer .permanent)).contains payment &&
    (final.zone (.player opponent .permanent)).contains opponentGold

private def zero : Option Bool := do
  let (s, card) ← placeInHand board payer anvil
  let (s, arms) ← placeCard s payer .inventory armgear
  let ending ← runActions s ([act (.playCard card), chooseX 0] ++ passBoth)
  return (ending.zone (.player payer .inventory)) == [arms] && (ending.zone (.player payer .arms)).isEmpty

#guard equip false == some true
#guard equip true == some true
#guard zero == some true

end FabTest.VisitGoldenAnvil
