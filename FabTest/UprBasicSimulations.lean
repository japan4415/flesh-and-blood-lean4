module

import FabCards.ThroughUpr
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughUpr
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprBasicSimulations

open Fab FabTest.CruSimulationFixtures

private def attack (id : CardId) (cost power defense pitch : Nat) (goAgain : Bool) : Option Bool := do
  let card ← FabCards.throughUprDB.find? id
  let paymentProbe : CardDef :=
    { id := ⟨"test-pitch-funded-action"⟩
      front := { name := "Test action paid with the Uprising card", types := [.action], subtypes := [.attack],
                 cost := some { actionPoints := 1, resources := pitch }, power := some 1 } }
  let snapshot : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[card, paymentProbe]⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let board := (snapshot.setLife payer 30).setLife opponent 30
  let playAction (obj : ObjId) : Action := ⟨.player payer, .playCard obj⟩
  let (holding, source) ← placeInHand (board.setPool payer { resources := cost, actionPoints := 1 }) payer card
  let (ready, blocker) ← placeInHand holding opponent card
  let incoming ← runActions ready (playAction source :: (passBoth ++ passBoth))
  let blocked ← runActions incoming [⟨.player opponent, .defendCard blocker⟩]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let hit ← runActions blocked (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let (probe, fundable) ← placeInHand (board.setPool payer { actionPoints := 1 }) payer paymentProbe
  let (funded, fundingCard) ← placeInHand probe payer card
  let payment ← runActions funded [playAction fundable]
  let (paid, events) ← (step 64 payment ⟨.player payer, .pitchCard fundingCard⟩).toOption
  let [pitched] ← some (paid.zone (.player payer .pitch)) | none
  return (incoming.poolOf payer).totalEnergy == 0 && linkAttackPower incoming link == power &&
    linkTotalDefense blocked link == defense && linkHasKeyword blocked link .goAgain == goAgain &&
    hit.lifeOf opponent == 30 - Int.ofNat (power - defense) &&
    (hit.poolOf payer).actionPoints == (if goAgain then 1 else 0) &&
    (paid.poolOf payer).totalEnergy == 0 && events.contains (.pitched payer pitched pitch 0)

#guard [(⟨"UPR_066_R"⟩, 1, 4, 1), (⟨"UPR_067_Y"⟩, 1, 3, 2), (⟨"UPR_068_B"⟩, 1, 2, 3),
    (⟨"UPR_072_R"⟩, 2, 5, 1), (⟨"UPR_073_Y"⟩, 2, 4, 2), (⟨"UPR_074_B"⟩, 2, 3, 3),
    (⟨"UPR_078_R"⟩, 0, 3, 1), (⟨"UPR_079_Y"⟩, 0, 2, 2), (⟨"UPR_080_B"⟩, 0, 1, 3)].all
  fun (id, cost, power, pitch) => attack id cost power 2 pitch true == some true

#guard [(⟨"UPR_206_R"⟩, 5, 1), (⟨"UPR_207_Y"⟩, 4, 2), (⟨"UPR_208_B"⟩, 3, 3)].all
  fun (id, power, pitch) => attack id 1 power 3 pitch false == some true

end FabTest.UprBasicSimulations
