module

import FabCards.ThroughRos
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughRos
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosOpeningSimulations

open Fab FabTest.CruSimulationFixtures

private def board (turn : PlayerId := payer) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := FabCards.throughRosDB, turn := 3, active := some turn
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority turn 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool turn { resources := 4, actionPoints := 3 }

private def settle (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- Embodiment of Lightning skips weapon attacks, then is consumed by an attack action.
private def lightning : Option Bool := do
  let tokenCard ← FabCards.throughRosDB.find? ⟨"ELE_110"⟩
  let club ← FabCards.throughRosDB.find? ⟨"WTR_003"⟩
  let strike ← FabCards.throughRosDB.find? ⟨"WTR_203_R"⟩
  let installed := createTokens (board) payer tokenCard.id 1
  let [token] ← some (installed.zone (.player payer .permanent)) | none
  let (armed, weapon) ← placeCard installed payer .weapon club
  let (ready, attack) ← placeInHand armed payer strike
  let clubDefend ← runActions ready (⟨.player payer, .attackWeapon weapon⟩ :: (passBoth ++ passBoth))
  let link ← clubDefend.combat.bind CombatChain.activeLink?
  let done ← runActions clubDefend (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
  let announced ← runActions done [⟨.player payer, .playCard attack⟩]
  let spent ← settle announced
  let later ← runActions spent (passBoth ++ passBoth)
  let actionLink ← later.combat.bind CombatChain.activeLink?
  return clubDefend.locate token == some (.player payer .permanent) && !linkHasKeyword clubDefend link .goAgain &&
    spent.locate token == none && linkHasKeyword later actionLink .goAgain

#guard lightning == some true

-- Fertile Ground counts Earth cards only in the controller's banished zone.
private def fertile (id : CardId) (earthCount bonus : Nat) : Option Bool := do
  let spell ← FabCards.throughRosDB.find? id
  let earth ← FabCards.throughRosDB.find? ⟨"ELE_128_R"⟩
  let unrelated ← FabCards.throughRosDB.find? ⟨"WTR_203_R"⟩
  let (opposing, _) ← placeCard board opponent .banished earth
  let (initial, _) ← placeCard opposing payer .banished unrelated
  let stocked ← (List.replicate earthCount earth).foldlM
    (fun state card => (·.1) <$> placeCard state payer .banished card) initial
  let (ready, source) ← placeInHand stocked payer spell
  let done ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  return done.lifeOf payer == 30 + (if earthCount ≥ 4 then Int.ofNat bonus else 2)

#guard [(⟨"ROS_067_R"⟩, 5), (⟨"ROS_068_Y"⟩, 4), (⟨"ROS_069_B"⟩, 3)].all fun (id, value) =>
  [3, 4].all fun count => fertile id count value == some true

-- The shield applies to the first damage event only, and expires if unused at end of turn.
private def cloud (id : CardId) (shield : Nat) : Option Bool := do
  let card ← FabCards.throughRosDB.find? id
  let (ready, source) ← placeInHand (board) payer card
  let installed ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  let first := (applyDamageWithPrevention installed payer .physical 3).1
  let after := (applyDamageWithPrevention first payer .arcane 1).1
  let (cleaned, _) ← microStep { installed with pending := [.endTurnCleanup payer] }
  let expired := (applyDamageWithPrevention cleaned payer .physical 3).1
  return first.lifeOf payer == 27 + Int.ofNat shield && after.lifeOf payer == 26 + Int.ofNat shield &&
    expired.lifeOf payer == 27

#guard [(⟨"AUR_023_Y"⟩, 2), (⟨"TER_020_Y"⟩, 2), (⟨"TER_026_B"⟩, 1)].all fun (id, amount) =>
  cloud id amount == some true

end FabTest.RosOpeningSimulations
