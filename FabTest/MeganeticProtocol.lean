module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.MeganeticProtocol

open Fab FabCards FabTest.CruSimulationFixtures

private def protocol := EVO.EVO_059_B

private def evo : CardDef := {
  id := ⟨"Meganetic Evo fixture"⟩
  front := { name := "Fixture Evo", types := [.equipment], subtypes := [.evo] } }

private def equipment : CardDef := {
  id := ⟨"Meganetic armor fixture"⟩
  front := { name := "Fixture Armor", types := [.equipment], defense := some 2 } }

private def lead : CardDef := {
  id := ⟨"Meganetic earlier attack fixture"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], keywords := [.goAgain]
    power := some 4, cost := some { actionPoints := 1 } } }

private def block (id : ObjId) : Action := ⟨.player opponent, .defendCard id⟩
private def done : Action := ⟨.player opponent, .defendDone⟩

private def attack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, held) ← placeInHand s payer card
  runActions s (⟨.player payer, .playCard held⟩ :: passBoth ++ passBoth)

private def board (evoCount : Nat) : Option (GameState × ObjId × ObjId × ObjId × ObjId) := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[protocol, evo, equipment, lead]⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 3, actionPoints := 1 }
  let s ← ([ZoneKind.head, .chest].take evoCount).foldlM (fun s slot => (placeCard s payer slot evo).map Prod.fst) s
  let (s, first) ← placeCard s opponent .head equipment
  let (s, second) ← placeCard s opponent .chest equipment
  let (s, third) ← placeCard s opponent .arms equipment
  let (s, plain) ← placeCard s opponent .legs equipment
  return (s, first, second, third, plain)

private def addCounter (s : GameState) (id : ObjId) : GameState :=
  updateSingleObject s id (·.addCounterVal .minusOneDefense 1)

private def chooseTwo : Option Bool := do
  let (s, first, second, third, plain) ← board 2
  let opened ← attack ([first, second, third].foldl addCounter s) protocol
  let selecting ← runActions opened [block second]
  let enough ← runActions selecting [block third]
  let plainFirst ← runActions opened [block plain]
  return protocol.wfBool && !(legalActions opened).contains done &&
    [first, second, third, plain].all (fun id => (legalActions opened).contains (block id)) &&
    !(legalActions selecting).contains done && (legalActions enough).contains done &&
    !(legalActions plainFirst).contains done

private def fewer (evoCount : Nat) : Option Bool := do
  let (s, first, second, _, _) ← board evoCount
  let opened ← attack (addCounter s first) protocol
  let another ← runActions opened [block second]
  let competing ← runActions another [block first]
  return (legalActions opened).contains done == (evoCount == 0) &&
    (legalActions another).contains done == (evoCount == 0) && (legalActions competing).contains done

private def earlierLink : Option Bool := do
  let (s, first, second, _, _) ← board 2
  let opened ← attack (addCounter (addCounter s first) second) lead
  let next ← runActions opened ([block first, done] ++ passBoth ++ passBoth ++ passBoth)
  let attackAgain ← attack next protocol
  let current ← runActions attackAgain [block second]
  return !(legalActions attackAgain).contains (block first) &&
    !(legalActions attackAgain).contains done && (legalActions current).contains done

#guard chooseTwo == some true
#guard fewer 0 == some true
#guard fewer 2 == some true
#guard earlierLink == some true

end FabTest.MeganeticProtocol
