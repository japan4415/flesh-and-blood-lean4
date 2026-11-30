module

import FabCards.MPA
import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.AssassinTokenBoundarySimulations

open Fab FabTest.CruSimulationFixtures

private def banger := FabCards.MPA.MPA_141_B
private def barrier := FabCards.MPA.MPA_142_B
private def silver := FabCards.EVR.EVR_195
private def disease := FabCards.OUT.Meta.OUT_234_meta
private def headgear := FabCards.IAR.IAR_161

private def board : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[banger, barrier, silver, disease, headgear]⟩,
      active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 22).setLife opponent 25).setPool payer { resources := 5, actionPoints := 2 }

private def bangerPower (defended : Bool) : Option Bool := do
  let (s, shield) ← placeCard board opponent .head headgear
  let (s, source) ← placeInHand s payer banger
  let waiting ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let declared ← if defended then runActions waiting [⟨.player opponent, .defendCard shield⟩] else some waiting
  let link ← declared.combat.bind CombatChain.activeLink?
  let damaged ← runActions declared (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let amount := if defended then 7 else 1
  return linkAttackPower declared link == amount && damaged.lifeOf opponent == 25 - Int.ofNat amount

#guard [true, false].all fun defended => bangerPower defended == some true

private def makeSilver : Option Bool := do
  let (s, source) ← placeInHand board payer banger
  let finished ← runActions s (⟨.player payer, .activateAbility source 1⟩ :: passBoth)
  return (finished.locate source).isNone &&
    controlledPermanentCount finished payer silver.id == 1 &&
    (finished.poolOf payer).actionPoints == 2

#guard makeSilver == some true

private def tokenFence : Option Bool := do
  let (s, source) ← placeInHand board payer barrier
  let guarded ← runActions s (⟨.player payer, .activateAbility source 0⟩ :: passBoth)
  let create (seat : PlayerId) (token : CardId) : Effect := .prim (.createToken (.seated seat) token 1)
  let attempted := [
    Frame.run opponent ⟨0⟩ false [] [create payer disease.id, create payer silver.id, create opponent silver.id],
    Frame.run payer ⟨0⟩ false [] [create payer silver.id]]
  let (settled, events) ← (advance 64 { guarded with pending := attempted } []).toOption
  let expired := settled.expireEffects .thisTurn
  let (next, _) ← (advance 64 { expired with pending :=
    [.run opponent ⟨0⟩ false [] [create payer disease.id]] } []).toOption
  return !events.contains (.tokenCreated opponent payer disease.id) &&
    !events.contains (.tokenCreated opponent payer silver.id) &&
    events.contains (.tokenCreated opponent opponent silver.id) &&
    events.contains (.tokenCreated payer payer silver.id) &&
    controlledPermanentCount settled payer silver.id == 1 &&
    controlledPermanentCount settled opponent silver.id == 1 &&
    controlledPermanentCount settled payer disease.id == 0 &&
    controlledPermanentCount next payer disease.id == 1

#guard tokenFence == some true

end FabTest.AssassinTokenBoundarySimulations
