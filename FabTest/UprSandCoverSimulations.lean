module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprSandCoverSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.UPR

private def physicalAsh : CardDef :=
  { id := ⟨"Test physical Ash for Sand Cover"⟩
    front := { name := "Test physical Ash for Sand Cover", types := [.action], subtypes := [.ash] } }

private def board (spell : CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[spell, UPR_043, physicalAsh, UPR_042]⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  (initial.setLife payer 40).setLife opponent 40

private def scenario (spell : CardDef) (ward : Nat) (token removeTarget : Bool) : Option Bool := do
  let (s, cast) ← placeInHand (board spell) payer spell
  let opposing := createTokens s opponent UPR_043.id 1
  let rival ← (opposing.zone (.player opponent .permanent)).head?
  let withDecoy := createTokens opposing payer UPR_042.id 1
  let decoy ← (withDecoy.zone (.player payer .permanent)).head?
  let withAsh := createTokens withDecoy payer UPR_043.id 1
  let (ready, ash) ← if token then
      ((withAsh.zone (.player payer .permanent)).head?).map (withAsh, ·)
    else placeCard withDecoy payer .permanent physicalAsh
  let use : Action := ⟨.player payer, .playCard cast⟩
  let pick (id : ObjId) : Action := ⟨.player payer, .pickObjectTarget id⟩
  let choosing ← runActions ready [use]
  let (declared, events) ← (step 64 choosing (pick ash)).toOption
  let [layer] ← some (declared.zone .stack) | none
  let before := if removeTarget then (destroyObject declared ash).1 else declared
  let finished ← runActions before passBoth
  let (aged, _) ← microStep { finished with pending := [.endTurnFinish] }
  let (damaged, _) := applyDamageWithPrevention finished payer .arcane (ward + 2)
  return !(legalActions withDecoy).contains use &&
    !(legalActions choosing).contains (pick rival) && !(legalActions choosing).contains (pick decoy) &&
    events.contains (.targetedPermanent layer ash) &&
    (finished.characteristics ash).any (fun chars => chars.keywords.contains (.ward ward)) == !removeTarget &&
    !(aged.characteristics ash).any (fun chars => chars.keywords.contains (.ward ward)) &&
    (damaged.locate ash).isNone && damaged.lifeOf payer == 40 - Int.ofNat (if removeTarget then ward + 2 else 2)

#guard [(UPR_039_R, 4), (UPR_040_Y, 3), (UPR_041_B, 2)].all fun (card, ward) =>
  [false, true].all fun token => [false, true].all fun removed => scenario card ward token removed == some true

end FabTest.UprSandCoverSimulations
