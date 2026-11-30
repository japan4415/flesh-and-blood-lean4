module

import FabCards.ThroughEvo
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEvo
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoOpeningSimulations

open Fab FabTest.CruSimulationFixtures

private def board (resources : Nat := 3) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := FabCards.throughEvoDB, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { resources, actionPoints := 3 }

private def beginAttack (state : GameState) (action : ActionKind) : Option GameState :=
  runActions state (⟨.player payer, action⟩ :: (passBoth ++ passBoth))

private def finishAttack (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))

-- Teklo Blaster pays three resources and cannot be used a second time in that turn.
private def blaster : Option Bool := do
  let card ← FabCards.throughEvoDB.find? ⟨"TCC_002"⟩
  let (equipped, source) ← placeCard (board 6) payer .weapon card
  let openLink ← beginAttack equipped (.attackWeapon source)
  let link ← openLink.combat.bind CombatChain.activeLink?
  let after ← finishAttack openLink
  return linkAttackPower openLink link == 2 && (after.poolOf payer).resources == 3 &&
    after.lifeOf opponent == 38 && !(legalActions after).contains ⟨.player payer, .attackWeapon source⟩

#guard blaster == some true

-- Vigor waits for its controller's turn, disappears, and grants one resource.
private def vigor : Option Bool := do
  let card ← FabCards.throughEvoDB.find? ⟨"TCC_107"⟩
  let ready := createTokens (board 0) payer card.id 1
  let [token] ← some (ready.zone (.player payer .permanent)) | none
  let start (state : GameState) (player : PlayerId) : Option GameState :=
    (advance 64 { state with active := some player, pending := [.startPhaseWork player] } []).toOption.map Prod.fst
  let other ← start ready opponent
  let own ← start other payer
  let [trigger] ← some own.pendingTriggers | none
  let done ← runActions own [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  return other.locate token == some (.player payer .permanent) && other.pendingTriggers.isEmpty &&
    done.locate token == none && (done.poolOf payer).resources == 1 && (done.poolOf opponent).resources == 0

#guard vigor == some true

-- Boost only grants Go Again when it banishes a Mechanologist card.
private def boost (id : CardId) (mech : Bool) : Option Bool := do
  let card ← FabCards.throughEvoDB.find? id
  let top ← FabCards.throughEvoDB.find? (if mech then ⟨"EVO_163_Y"⟩ else ⟨"WTR_203_R"⟩)
  let (deck, _) ← placeCard board payer .deck top
  let (ready, source) ← placeInHand deck payer card
  let paid ← runActions ready [⟨.player payer, .playCard source⟩, ⟨.player payer, .pickMay true⟩]
  let attack ← runActions paid (passBoth ++ passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  let damaged ← finishAttack attack
  let [banished] ← some (paid.zone (.player payer .banished)) | none
  return (paid.cardDefOf? banished).any (·.id == top.id) && linkHasKeyword attack link .goAgain == mech &&
    (damaged.poolOf payer).actionPoints == (if mech then 3 else 2) &&
    damaged.lifeOf opponent == 40 - card.front.power.getD 0

#guard [⟨"EVO_162_R"⟩, ⟨"EVO_166_Y"⟩, ⟨"EVO_173_B"⟩].all fun id =>
  [true, false].all fun mech => boost id mech == some true

-- Gigawatt does not consume its grant on a Generic attack and boosts one Mechanologist attack.
private def gigawatt (id : CardId) (bonus : Nat) : Option Bool := do
  let card ← FabCards.throughEvoDB.find? id
  let mech ← FabCards.throughEvoDB.find? ⟨"EVO_162_R"⟩
  let generic ← FabCards.throughEvoDB.find? ⟨"WTR_203_R"⟩
  let (deck, _) ← placeCard (board 6) payer .deck generic
  let (start, buff) ← placeInHand deck payer card
  let (holding, other) ← placeInHand start payer generic
  let (armed, chosen) ← placeInHand holding payer mech
  let (ready, next) ← placeInHand armed payer mech
  let setup ← runActions ready (⟨.player payer, .playCard buff⟩ :: passBoth)
  let skipped ← beginAttack setup (.playCard other)
  let skippedLink ← skipped.combat.bind CombatChain.activeLink?
  let before ← finishAttack skipped
  let resolved ← runActions before ([⟨.player payer, .playCard chosen⟩, ⟨.player payer, .pickMay false⟩] ++
    passBoth ++ passBoth)
  let resolvedLink ← resolved.combat.bind CombatChain.activeLink?
  let afterFirst ← finishAttack resolved
  let last ← runActions afterFirst ([⟨.player payer, .playCard next⟩, ⟨.player payer, .pickMay false⟩] ++ passBoth ++ passBoth)
  let lastLink ← last.combat.bind CombatChain.activeLink?
  return linkAttackPower skipped skippedLink == 4 && linkAttackPower resolved resolvedLink == 3 + bonus && linkAttackPower last lastLink == 3

#guard [(⟨"EVO_156_R"⟩, 4), (⟨"EVO_157_Y"⟩, 3), (⟨"EVO_158_B"⟩, 2)].all fun (id, bonus) =>
  gigawatt id bonus == some true

end FabTest.EvoOpeningSimulations
