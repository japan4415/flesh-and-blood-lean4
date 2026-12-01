module

import FabCards.EVR
import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.AssassinChainDefenderSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def block : CardDef :=
  { id := ⟨"bribe-example-block"⟩
    front := { name := "Fixture defender", types := [.action], defense := some 3 } }

private def secondAttack : CardDef :=
  { id := ⟨"bribe-example-attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 5 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MPA.MPA_017_B, EVR.EVR_195, block, secondAttack]⟩
    active := some payer, turn := 7, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3 }

private def defend (s : GameState) (id : ObjId) : Option (GameState × ObjId) := do
  let after ← runActions s [⟨.player opponent, .defendCard id⟩, ⟨.player opponent, .defendDone⟩]
  let link ← after.combat.bind CombatChain.activeLink?
  let [defender] := link.defending | none
  return (after, defender)

private def bribeTwice : Option Bool := do
  let (s, bribe) ← placeInHand board payer MPA.MPA_017_B
  let (s, firstBlock) ← placeInHand s opponent block
  let (s, second) ← placeInHand s payer secondAttack
  let (s, secondBlock) ← placeInHand s opponent block
  let s := createTokens (createTokens s payer EVR.EVR_195.id 2) opponent EVR.EVR_195.id 1
  let attacking ← runActions s (⟨.player payer, .playCard bribe⟩ :: passBoth ++ passBoth)
  let firstLink ← attacking.combat.bind CombatChain.activeLink?
  let source ← firstLink.attack
  let (defended, first) ← defend attacking firstBlock
  let between ← runActions defended (passBoth ++ passBoth ++ passBoth)
  let attacking ← runActions between (⟨.player payer, .playCard second⟩ :: passBoth ++ passBoth)
  let (later, other) ← defend attacking secondBlock
  let activate (id : ObjId) : Action := ⟨.player payer, .activateAbility source 0 (some id)⟩
  let (paying, announced) ← (step 64 later (activate first)).toOption
  let some (.choosePermanentCost _ layer _ _ _ _ available _) := paying.pending.head? | none
  let firstSilver ← available.head?
  let paid ← runActions paying (⟨.player payer, .pickObjectTarget firstSilver⟩ :: passBoth)
  let waiting ← runActions paid [activate first]
  let some (.choosePermanentCost _ _ _ _ _ _ remaining _) := waiting.pending.head? | none
  let secondSilver ← remaining.head?
  let applied ← runActions waiting (⟨.player payer, .pickObjectTarget secondSilver⟩ :: passBoth)
  return announced.contains (.targetedDefendingCard layer first) &&
    !(legalActions later).contains (activate other) &&
    !(legalActions applied).contains (activate first) &&
    controlledPermanentCount applied payer EVR.EVR_195.id == 0 &&
    controlledPermanentCount applied opponent EVR.EVR_195.id == 1 &&
    objEffectiveDefense applied first == some 1 && objEffectiveDefense applied other == some 3 &&
    objEffectiveDefense (applied.expireEffects .thisCombatChain) first == some 3

#guard bribeTwice == some true

end FabTest.AssassinChainDefenderSimulations
