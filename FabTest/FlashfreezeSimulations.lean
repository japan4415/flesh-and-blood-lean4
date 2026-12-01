module

import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.FlashfreezeSimulations

open Fab FabTest.CruSimulationFixtures

private def flash := FabCards.ELE.ELE_092_R
private def attack := FabCards.WTR.WTR_203_R

private def material (kind : Talent) : CardDef :=
  { id := ⟨if kind == .ice then "flash-ice-material" else "flash-lightning-material"⟩
    front := { name := "Fusion material fixture", types := [.action], supertypes := [.talent kind] } }

private def board (resources : Nat) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[flash, attack, material .ice, material .lightning]⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  let s := ((s.setLife payer 28).setLife opponent 28).setPool payer { resources := 8, actionPoints := 3 }
  s.setPool opponent { resources }

private def play (target : ObjId) : Action := ⟨.player payer, .playCard target⟩

private def resolveOne (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def prepare (ice lightning : Bool) (funds : Nat) :
    Option (GameState × ObjId × ObjId) := do
  let (s, source) ← placeInHand (board funds) payer flash
  let (s, i) ← placeInHand s payer (material .ice)
  let (s, l) ← placeInHand s payer (material .lightning)
  let (s, a) ← placeInHand s payer attack
  let (s, b) ← placeInHand s payer attack
  let selected := (if ice then [i] else []) ++ (if lightning then [l] else [])
  let picking := selected.map fun id => Action.mk (.player payer) (.pickShuffleCard (some id))
  let args := [play source, ⟨.player payer, .pickMay (!selected.isEmpty)⟩] ++ picking ++
    (if selected.isEmpty then [] else [⟨.player payer, .pickShuffleCard none⟩])
  let paid ← runActions s (args ++ passBoth)
  return (paid, a, b)

private def swing (s : GameState) (id : ObjId) (ice lightning pay : Bool) :
    Option (GameState × Bool) := do
  let declared ← runActions s (play id :: passBoth)
  let taxed ← if ice then resolveOne declared else some declared
  let settled ← if ice then runActions taxed [⟨.player opponent, .pickMay pay⟩] else some taxed
  let link ← settled.combat.bind CombatChain.activeLink?
  let defending ← runActions settled passBoth
  let damaged ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let rewarded ← if lightning then resolveOne damaged else some damaged
  let finished ← runActions rewarded (passBoth ++ passBoth)
  return (finished, linkHasKeyword settled link .dominate)

private def exercise (ice lightning pay : Bool) : Option Bool := do
  let (s, a, b) ← prepare ice lightning 4
  let (first, dominate) ← swing s a ice lightning pay
  let (second, again) ← swing first b ice lightning pay
  return dominate == (ice && !pay) && again == dominate &&
    second.lifeOf opponent == 20 - (if lightning then 6 else 0) &&
    (second.poolOf opponent).resources == (if ice && pay then 0 else 4)

#guard [false, true].all fun ice => [false, true].all fun lightning =>
  [false, true].all fun pay => exercise ice lightning pay == some true

end FabTest.FlashfreezeSimulations
