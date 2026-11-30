module

import FabCards.ThroughMst
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughMst
meta import FabTest.CruSimulationFixtures

namespace FabTest.MstOpeningSimulations

open Fab FabTest.CruSimulationFixtures

private def board : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := FabCards.throughMstDB, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2 }

private inductive Prior where
  | none | red | opposingBlue | blue
  deriving DecidableEq

private def withPrior (prior : Prior) : Option GameState := do
  if prior == .none then return board
  let before ← FabCards.throughMstDB.find? (if prior == .red then ⟨"WTR_173_R"⟩ else ⟨"WTR_175_B"⟩)
  let hero := if prior == .opposingBlue then opponent else payer
  let (holding, source) ← placeInHand { board with pending := [.priority hero 0] } hero before
  let played ← runActions holding (⟨.player hero, .playCard source⟩ :: (if hero == payer then passBoth else passBoth.reverse))
  return { played with pending := [.priority payer 0] }

-- The card's own blue color and a different hero's play cannot satisfy its condition.
private def homage (prior : Prior) : Option Bool := do
  let homage ← FabCards.throughMstDB.find? ⟨"MST_096_B"⟩
  let setup ← withPrior prior
  let (ready, source) ← placeInHand setup payer homage
  let identity ← (ready.obj? source).bind (·.kind.phys?)
  let resolution ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  let hand := resolution.zone (.player payer .hand)
  let gaveLife := resolution.lifeOf payer == ready.lifeOf payer + 1
  if prior != .blue then
    return gaveLife && hand.isEmpty && !resolution.transcendedThisTurn.contains payer &&
      (resolution.zone (.player payer .graveyard)).any (fun id => (resolution.cardDefOf? id).any (·.id == homage.id))
  else
    let [back] ← some hand | none
    let face ← resolution.objectFace? back
    let check := face.name == "Inner Chi" && face.pitchAsset == .chi && face.pitch == some 3 &&
      (resolution.obj? back).any (fun o => o.faceState == .back && o.kind.phys? == some identity)
    let tide ← FabCards.throughMstDB.find? ⟨"MST_082_B"⟩
    let (holding, next) ← placeInHand resolution payer tide
    let announcing ← runActions holding [⟨.player payer, .playCard next⟩]
    let paid ← runActions announcing [⟨.player payer, .pitchCard back⟩]
    let attacking ← runActions paid (passBoth ++ passBoth)
    let link ← attacking.combat.bind CombatChain.activeLink?
    return check && gaveLife && resolution.transcendedThisTurn == [payer] &&
      (paid.poolOf payer).totalEnergy == 0 && linkAttackPower attacking link == 7

#guard [.none, .red, .opposingBlue, .blue].all fun prior => homage prior == some true

-- These four attacks gain power only after a distinct blue play by the same player.
private def anotherBlue (id : CardId) (prior : Prior) : Option Bool := do
  let strike ← FabCards.throughMstDB.find? id
  let setup ← withPrior prior
  let stocked := setup.setPool payer { actionPoints := 2, resources := 4 }
  let (ready, card) ← placeInHand stocked payer strike
  let defending ← runActions ready (⟨.player payer, .playCard card⟩ :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let base := (strike.front.power.getD 0).toNat
  return linkAttackPower defending link == base + if prior == .blue then 2 else 0

#guard [⟨"MST_087_B"⟩, ⟨"MST_088_B"⟩, ⟨"MST_089_B"⟩, ⟨"MST_090_B"⟩].all fun id =>
  [.none, .red, .opposingBlue, .blue].all fun prior => anotherBlue id prior == some true

end FabTest.MstOpeningSimulations
