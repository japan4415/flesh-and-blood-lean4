module

import FabTest.CruSimulationFixtures
import FabCards.ThroughRvd
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughRvd

namespace FabTest.RvdOpeningSimulations

open Fab FabTest.CruSimulationFixtures

private def board : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := FabCards.throughRvdDB, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  (initial.setLife payer 30).setLife opponent 30

-- RVD002 and RVD027 use ordinary weapon attack payment and pitch.
private def club : Option Bool := do
  let weapon ← board.cards.find? ⟨"RVD_002"⟩
  let payment ← board.cards.find? ⟨"RVD_027_B"⟩
  let (armed, source) ← placeCard (board.setPool payer { actionPoints := 1 }) payer .weapon weapon
  let (ready, asset) ← placeInHand armed payer payment
  let swing : Action := ⟨.player payer, .attackWeapon source⟩
  let paying ← runActions ready [swing]
  let paid ← runActions paying [⟨.player payer, .pitchCard asset⟩]
  let incoming ← runActions paid (passBoth ++ passBoth)
  let link ← incoming.combat.bind CombatChain.activeLink?
  let done ← runActions incoming (⟨.player opponent, .defendDone⟩ ::
    (passBoth ++ passBoth ++ passBoth ++ passBoth))
  let funded := done.setPool payer { resources := 2, actionPoints := 1 }
  return (paid.poolOf payer).resources == 1 && (paid.zone (.player payer .pitch)).length == 1 &&
    linkAttackPower incoming link == 4 && done.lifeOf opponent == 26 &&
    !(legalActions funded).contains swing && (runActions funded [swing]).isNone

#guard club == some true

-- Both printings of the same chest equipment share the cost and resource effect.
private def blossom : Option Bool := do
  let equipment ← board.cards.find? ⟨"RVD_004"⟩
  let start := board.setPool payer { actionPoints := 1 }
  let (ready, source) ← placeCard start payer .chest equipment
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let paid ← runActions ready [activate]
  let resolved ← runActions paid passBoth
  return (paid.zone (.player payer .chest)).isEmpty && (paid.poolOf payer).actionPoints == 0 &&
    (paid.poolOf payer).resources == 0 && (resolved.poolOf payer).actionPoints == 1 &&
    (resolved.poolOf payer).resources == 1 && !(legalActions resolved).contains activate

#guard blossom == some true

-- RVD018 attacks with printed power. RVD026 and DVR024 defend during the reaction step.
private def reactions (id : CardId) (cost defense : Nat) : Option Bool := do
  let strike ← board.cards.find? ⟨"RVD_018_Y"⟩
  let reaction ← board.cards.find? id
  let funded := (board.setPool payer { resources := 3, actionPoints := 1 })
    |>.setPool opponent { resources := 2 }
  let (held, attack) ← placeInHand funded payer strike
  let (ready, defenseCard) ← placeInHand held opponent reaction
  let incoming ← runActions ready (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  let permission ← runActions incoming (⟨.player opponent, .defendDone⟩ :: (passBoth ++ [⟨.player payer, .pass⟩]))
  let paid ← runActions permission [⟨.player opponent, .playCard defenseCard⟩]
  let resolved ← runActions paid passBoth.reverse
  let link ← resolved.combat.bind CombatChain.activeLink?
  let settled ← runActions resolved (passBoth ++ passBoth ++ passBoth)
  return linkAttackPower resolved link == 6 && linkTotalDefense resolved link == defense &&
    (paid.poolOf opponent).resources == 2 - cost && settled.lifeOf opponent == 24 + Int.ofNat defense

#guard reactions ⟨"RVD_026_B"⟩ 0 2 == some true
#guard reactions ⟨"DVR_024_B"⟩ 2 4 == some true

end FabTest.RvdOpeningSimulations
