module

import FabCards.ELE
import FabCards.FST
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.FST
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.NextAttackSimulations

open Fab FabTest.CruSimulationFixtures

private def attackCard (affinity : List Supertype) : CardDef :=
  { id := ⟨"test_attack"⟩
    front :=
      { name := "Test attack"
        supertypes := affinity
        types := [.action]
        subtypes := [.attack]
        power := some 2
        cost := some { actionPoints := 1 } } }

private def nextAttack (modifier : CardDef) (affinity : List Supertype) :
    Option (Int × Nat) := do
  let attack := attackCard affinity
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[modifier, attack]⟩, active := some payer, turn := 3
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { resources := 3, actionPoints := 1 }
  let (held, buff) ← placeInHand funded payer modifier
  let resolved ← runActions held (⟨.player payer, .playCard buff⟩ :: passBoth)
  let (readied, id) ← placeInHand resolved payer attack
  let attacking ← runActions readied (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let waiting := attacking.activeEffects.countP fun effect =>
    match effect.target with
    | .nextAttack _ => true
    | _ => false
  return (linkAttackPower attacking link, waiting)

#guard nextAttack FabCards.FST.AUR_014_R [.talent .lightning] == some (5, 0)
#guard nextAttack FabCards.FST.AUR_014_R [.talent .elemental] == some (5, 0)
#guard nextAttack FabCards.FST.AUR_014_R [.talent .lightning, .talent .elemental] == some (5, 0)
#guard nextAttack FabCards.FST.AUR_014_R [.talent .earth] == some (2, 1)
#guard nextAttack FabCards.FST.AUR_021_Y [.talent .lightning] == some (4, 0)
#guard nextAttack FabCards.ELE.ELE_137_R [] == some (7, 0)
#guard nextAttack FabCards.ELE.ELE_138_Y [] == some (6, 0)
#guard nextAttack FabCards.ELE.ELE_139_B [] == some (5, 0)
#guard nextAttack FabCards.PEN.PEN_222_R [] == some (5, 0)
#guard nextAttack FabCards.PEN.PEN_223_Y [] == some (4, 0)
#guard nextAttack FabCards.PEN.PEN_224_B [] == some (3, 0)

end FabTest.NextAttackSimulations
