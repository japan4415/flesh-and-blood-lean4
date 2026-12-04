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
  front := {
    name := "Weapon gain fixture", types := [.weapon], subtypes := [.sword], power := some 2
    abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .weaponAttack }] } }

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

private def orderedGain (modifier : ContinuousMod) (scope : ModScope) (duration : Duration)
    (reduceFirst : Bool) (withThreshold : Bool := false) : Option Bool := do
  let attack := if withThreshold then
    { attack with front := { attack.front with abilities := [.static_ none .self_ (.addPowerAtThreshold 4 1)] } }
    else attack
  let flourish := FST.TER_017_Y
  let shield := HVY.HVY_053
  let base := reaction "Gauntlets ordering fixture" 1
  let buff := { base with front := { base.front with playEffect := some { body := .grant scope modifier duration } } }
  let later := reaction "Follow-up power increase" 1
  let s : GameState := {
    cards := ⟨[flourish, shield, attack, buff, later]⟩, config := .ccDuel, active := some payer
    turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, preparation) ← placeInHand s payer flourish
  let (s, swing) ← placeInHand s payer attack
  let (s, increase) ← placeInHand s payer buff
  let (s, followUp) ← placeInHand s payer later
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
  let finished ← runActions applied (play followUp :: passBoth)
  let finalLink ← finished.combat.bind CombatChain.activeLink?
  let waiting ← choosing.combat.bind CombatChain.activeLink?
  return [pick 0, pick 1].all (legalActions choosing).contains &&
    linkAttackPower choosing waiting == 3 &&
    choosing.activeEffects.any (·.op == .improveAttackPowerGain 3 true) &&
    link.pendingPowerGainReductions.isEmpty &&
    linkAttackPower applied link == (if reduceFirst then 3 else if withThreshold then 7 else 6) &&
    applied.activeEffects.any (·.op == .improveAttackPowerGain 3 true) == reduceFirst &&
    linkAttackPower finished finalLink == (if withThreshold then 8 else 7) &&
    !finished.activeEffects.any (·.op == .improveAttackPowerGain 3 true)

#guard orderedGain (.addPower (.const 1)) (.obj .currentAttack) .thisChainLink true == some true
#guard orderedGain (.addPower (.const 1)) (.obj .currentAttack) .thisChainLink false == some true
#guard orderedGain (.addPower (.const 1)) (.liveAttacks .any false) .thisTurn true == some true
#guard orderedGain (.addPower (.const 1)) (.liveAttacks .any false) .thisTurn false == some true
#guard orderedGain (.grantKeyword (.piercing 1)) (.liveAttacks .any false) .thisTurn true == some true
#guard orderedGain (.grantKeyword (.piercing 1)) (.liveAttacks .any false) .thisTurn false == some true
#guard orderedGain (.addPower (.const 1)) (.liveAttacks .any false) .thisTurn true true == some true
#guard orderedGain (.addPower (.const 1)) (.liveAttacks .any false) .thisTurn false true == some true

private def orderedWeaponGain (reduceFirst : Bool) : Option Bool := do
  let flourish := FST.TER_017_Y
  let shield := HVY.HVY_053
  let s : GameState := {
    cards := ⟨[flourish, shield, weapon]⟩, config := .ccDuel, active := some payer
    turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, preparation) ← placeInHand s payer flourish
  let (s, sword) ← placeCard s payer .weapon weapon
  let (s, gauntlets) ← placeCard s opponent .arms shield
  let ready ← runActions s (play preparation :: passBoth)
  let defending ← runActions ready (⟨.player payer, .attackWeapon sword⟩ :: passBoth ++ passBoth)
  let guarded ← runActions defending
    [⟨.player opponent, .defendCard gauntlets⟩, ⟨.player opponent, .defendDone⟩]
  let reduced ← resolveSingleTrigger guarded
  let reacting ← runActions reduced passBoth
  let gain : ContinuousEffect := {
    id := reacting.nextTimestamp, source := sword, controller := payer, target := .obj sword
    op := .addPower 1, duration := .thisTurn, timestamp := ⟨reacting.nextTimestamp⟩ }
  let reflected := recordCombatStatGain reacting { reacting with activeEffects := reacting.activeEffects ++ [gain] } []
  let reflectedLink ← reflected.combat.bind CombatChain.activeLink?
  let attackGain := { gain with
    id := gain.id + 1, target := .weaponAttacks sword, timestamp := ⟨gain.timestamp.n + 1⟩ }
  let choosing := recordCombatStatGain reflected
    { reflected with activeEffects := reflected.activeEffects ++ [attackGain] } []
  let pick (index : Nat) : Action := ⟨.player payer, .pickMode index⟩
  let applied ← runActions choosing [pick (if reduceFirst then 1 else 0)]
  let link ← applied.combat.bind CombatChain.activeLink?
  let proposed ← choosing.combat.bind CombatChain.activeLink?
  return !(legalActions reflected).contains (pick 0) &&
    reflectedLink.pendingPowerGainReductions == [1] &&
    reflected.activeEffects.any (·.op == .improveAttackPowerGain 3 true) &&
    linkAttackPower reflected reflectedLink == 3 &&
    [pick 0, pick 1].all (legalActions choosing).contains &&
    linkAttackPower choosing proposed == 3 && objEffectivePower applied sword == some 3 &&
    linkAttackPower applied link == (if reduceFirst then 3 else 6) &&
    applied.activeEffects.any (·.op == .improveAttackPowerGain 3 true) == reduceFirst

#guard orderedWeaponGain true == some true
#guard orderedWeaponGain false == some true

private def stackPowerGain (card : CardDef) (gain : Nat) (once removeAndReapply : Bool) : Option Bool := do
  let s : GameState := {
    cards := ⟨[card, attack]⟩, config := .ccDuel, active := some payer,
    turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, preparation) ← placeInHand s payer card
  let (s, swing) ← placeInHand s payer attack
  let ready ← runActions s (play preparation :: passBoth)
  let announced ← runActions ready [play swing]
  let [layer] := announced.zone .stack | none
  let buff : ContinuousEffect := {
    id := announced.nextTimestamp, source := layer, controller := payer, target := .playTrackedCard layer,
    op := .addPower 1, duration := .thisTurn, timestamp := ⟨announced.nextTimestamp⟩ }
  let stronger := recordCombatStatGain announced
    { announced with activeEffects := announced.activeEffects ++ [buff] } []
  let current := if !removeAndReapply then stronger else
    let absent := recordCombatStatGain stronger
      { stronger with activeEffects := stronger.activeEffects.filter (·.id != buff.id) } []
    recordCombatStatGain absent { absent with activeEffects := absent.activeEffects ++ [buff] } []
  let settled ← runActions current passBoth
  let link ← settled.combat.bind CombatChain.activeLink?
  let expected := if removeAndReapply then 4 else 4 + gain
  return (stronger.characteristics layer).any (·.power == some (4 + Int.ofNat gain)) &&
    (current.characteristics layer).any (·.power == some (Int.ofNat expected)) &&
    stronger.activeEffects.any (·.op == .improveAttackPowerGain gain once) == !once &&
    link.attack != some layer && linkAttackPower settled link == expected &&
    settled.activeEffects.any (·.op == .improveAttackPowerGain gain once) == !once

#guard stackPowerGain FST.TER_017_Y 3 true false == some true
#guard stackPowerGain FST.TER_024_B 2 true true == some true
#guard stackPowerGain FST.TER_019_Y 1 false false == some true
#guard stackPowerGain FST.TER_019_Y 1 false true == some true

private def stackWeaponPowerGain : Option Bool := do
  let flourish := FST.TER_017_Y
  let s : GameState := {
    cards := ⟨[flourish, weapon]⟩, config := .ccDuel, active := some payer,
    turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, preparation) ← placeInHand s payer flourish
  let (s, sword) ← placeCard s payer .weapon weapon
  let ready ← runActions s (play preparation :: passBoth)
  let announced ← runActions ready [⟨.player payer, .attackWeapon sword⟩]
  let [layer] := announced.zone .stack | none
  let ordinary : ContinuousEffect := {
    id := announced.nextTimestamp, source := sword, controller := payer, target := .obj sword
    op := .addPower 1, duration := .thisTurn, timestamp := ⟨announced.nextTimestamp⟩ }
  let reflected := recordCombatStatGain announced
    { announced with activeEffects := announced.activeEffects ++ [ordinary] } []
  let attackEffect := { ordinary with
    id := ordinary.id + 1, target := .weaponAttacks sword, timestamp := ⟨ordinary.timestamp.n + 1⟩ }
  let stronger := recordCombatStatGain reflected
    { reflected with activeEffects := reflected.activeEffects ++ [attackEffect] } []
  let settled ← runActions stronger passBoth
  let link ← settled.combat.bind CombatChain.activeLink?
  return objEffectivePower reflected layer == some 3 && objEffectivePower stronger layer == some 7 &&
    reflected.activeEffects.any (·.op == .improveAttackPowerGain 3 true) &&
    !stronger.activeEffects.any (·.op == .improveAttackPowerGain 3 true) &&
    linkAttackPower settled link == 7 && objEffectivePower settled sword == some 3

#guard stackWeaponPowerGain == some true

end FabTest.TerAttackPowerGains
