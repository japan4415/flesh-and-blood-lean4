module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaAuraMovement

open Fab FabCards FabTest.CruSimulationFixtures

private def material : CardDef := {
  id := ⟨"Summer's Fall Earth fixture"⟩
  front := { name := "Earth material", types := [.action], supertypes := [.talent .earth] } }

private def aura : CardDef := {
  id := ⟨"Summer's Fall aura fixture"⟩
  front := { name := "Aura to bottom", types := [.action], subtypes := [.aura], cost := some {} } }

private def board (attack : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, material, aura]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 4, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def summersFall (card : CardDef) (targetAura accept invalidate : Bool) : Option Bool := do
  let (s, attack) ← placeInHand (board card) payer card
  let (s, first) ← placeCard s payer .graveyard material
  let (s, second) ← placeCard s payer .graveyard material
  let (s, third) ← placeCard s payer .graveyard aura
  let (s, target) ← placeCard s opponent .permanent aura
  let (s, other) ← placeCard s payer .permanent aura
  let (s, deckTop) ← placeCard s opponent .deck material
  let triggered ← runActions s (act (.playCard attack) :: passBoth)
  let [trigger] := triggered.pendingTriggers | none
  let declaring ← runActions triggered [act (.pickTriggerStart payer)]
  let pick (id : Option ObjId) := act (.pickTrigger trigger.id none id)
  let selected ← runActions declaring [pick (if targetAura then some target else none)]
  let responding := if invalidate then (execPrim selected opponent target [] (.destroy .self_)).1 else selected
  let resolved ← runActions responding passBoth
  let (settled, paid) ← if invalidate then pure (resolved, false) else do
    let choose (id : Option ObjId) := act (.pickShuffleCard id)
    let picks := if accept then [choose (some first), choose (some second), choose (some third)] else []
    let finished ← runActions resolved (picks ++ [choose none])
    pure (finished, accept)
  let deck := settled.zone (.player opponent .deck)
  let moved := deck.getLast?.any fun id => (settled.cardDefOf? id).any (·.id == aura.id)
  return card.wfBool && (legalActions declaring).contains (pick none) &&
    (legalActions declaring).contains (pick (some other)) &&
    !(legalActions declaring).contains (pick (some third)) &&
    deck.head? == some deckTop && moved == (targetAura && paid) &&
    (settled.zone (.player payer .banished)).length == (if paid then 3 else 0) &&
    settled.locate other == some (.player payer .permanent) &&
    (if invalidate then
      settled.pending.head?.all (fun frame => match frame with | .chooseShuffleCards .. => false | _ => true)
    else (settled.locate target).isNone == (targetAura && paid))

#guard [ROS.ROS_039_R, ROS.ROS_040_Y, ROS.ROS_041_B].all fun card =>
  summersFall card true true false == some true
#guard summersFall ROS.ROS_039_R false true false == some true
#guard summersFall ROS.ROS_039_R true false false == some true
#guard summersFall ROS.ROS_039_R true true true == some true

end FabTest.RosettaAuraMovement
