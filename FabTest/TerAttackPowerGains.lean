module

import FabCards.FST
import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.FST
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.TerAttackPowerGains

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef := {
  id := ⟨"Attack gain fixture"⟩
  front := {
    name := "Attack gain fixture", types := [.action], subtypes := [.attack]
    power := some 3, cost := some { actionPoints := 1 } } }

private def reaction (name : String) (delta : Int) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.attackReaction], cost := some {}
      playEffect := some { body := .grant (.obj .currentAttack) (.addPower (.const delta)) .thisChainLink } } }

private def weapon : CardDef := {
  id := ⟨"Weapon gain fixture"⟩
  front := { name := "Weapon gain fixture", types := [.weapon], subtypes := [.sword], power := some 2 } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def replacedGains (card : CardDef) (firstBonus secondBonus : Nat) : Option Bool := do
  let penalty := reaction "Attack reduction" (-1)
  let first := reaction "First increase" 1
  let second := reaction "Second increase" 2
  let s : GameState := {
    cards := ⟨[card, attack, first, second, penalty, weapon]⟩
    config := .ccDuel, active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, action) ← placeInHand s payer card
  let (s, swing) ← placeInHand s payer attack
  let (s, down) ← placeInHand s payer penalty
  let (s, firstUp) ← placeInHand s payer first
  let (s, secondUp) ← placeInHand s payer second
  let (s, source) ← placeCard s payer .weapon weapon
  let ready ← runActions s (play action :: passBoth)
  let weaponBuffed := applyChainLinkMod ready payer source [] (.obj (.declared source))
    (.addPower (.const 1)) .thisTurn
  let defending ← runActions weaponBuffed (play swing :: passBoth ++ passBoth)
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let lowered ← runActions reacting (play down :: passBoth)
  let raised ← runActions lowered (play firstUp :: passBoth)
  let twice ← runActions raised (play secondUp :: passBoth)
  let downLink ← lowered.combat.bind CombatChain.activeLink?
  let firstLink ← raised.combat.bind CombatChain.activeLink?
  let secondLink ← twice.combat.bind CombatChain.activeLink?
  return (ready.poolOf payer).actionPoints == 1 &&
    (weaponBuffed.characteristics source).any (·.power == some 3) &&
    linkAttackPower lowered downLink == 2 &&
    linkAttackPower raised firstLink == 3 + firstBonus &&
    linkAttackPower twice secondLink == 5 + firstBonus + secondBonus

#guard replacedGains FST.TER_017_Y 3 0 == some true
#guard replacedGains FST.TER_024_B 2 0 == some true
#guard replacedGains FST.TER_019_Y 1 1 == some true

private def orderedGain (reduceFirst : Bool) : Option Bool := do
  let flourish := FST.TER_017_Y
  let shield := HVY.HVY_053
  let buff := reaction "Gauntlets ordering fixture" 1
  let s : GameState := {
    cards := ⟨[flourish, shield, attack, buff]⟩, config := .ccDuel, active := some payer
    turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, preparation) ← placeInHand s payer flourish
  let (s, swing) ← placeInHand s payer attack
  let (s, increase) ← placeInHand s payer buff
  let (s, gauntlets) ← placeCard s opponent .arms shield
  let ready ← runActions s (play preparation :: passBoth)
  let defending ← runActions ready (play swing :: passBoth ++ passBoth)
  let guarded ← runActions defending
    [⟨.player opponent, .defendCard gauntlets⟩, ⟨.player opponent, .defendDone⟩]
  let reduced ← resolveSingleTrigger guarded
  let reacting ← runActions reduced passBoth
  let choosing ← runActions reacting (play increase :: passBoth)
  let pick (index : Nat) : Action := ⟨.player payer, .pickMode index⟩
  let applied ← runActions choosing [pick (if reduceFirst then 1 else 0)]
  let link ← applied.combat.bind CombatChain.activeLink?
  return [pick 0, pick 1].all (legalActions choosing).contains &&
    link.pendingPowerGainReductions.isEmpty &&
    linkAttackPower applied link == (if reduceFirst then 3 else 6) &&
    applied.activeEffects.any (·.op == .improveAttackPowerGain 3 true) == reduceFirst

#guard orderedGain true == some true
#guard orderedGain false == some true

end FabTest.TerAttackPowerGains
