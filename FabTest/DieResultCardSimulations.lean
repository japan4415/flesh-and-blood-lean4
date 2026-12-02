module

import FabCards.HVY
import FabCards.EVR
import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.EVR
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.DieResultCardSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool payer { resources := 3, actionPoints := 2 }

private def feed (s : GameState) (faces : List Nat) : Option GameState :=
  runActions s (faces.map fun face => ⟨.chance, .die6Roll face⟩)

private def skullsAndWeapon (initialValue replacement : Nat) (reroll : Bool) : Option Bool := do
  let skull := FabCards.EVR.EVR_001
  let extra := FabCards.EVR.EVR_003_B
  let leathers := FabCards.WTR.WTR_004
  let gloves := FabCards.CRU.CRU_179
  let weapon := FabCards.DTD.DTD_199
  let (armed, club) ← placeCard (board [skull, extra, leathers, gloves, weapon]) payer .weapon weapon
  let (wearing, arms) ← placeCard armed payer .arms skull
  let (equipped, roll) ← placeCard wearing payer .legs leathers
  let (withGloves, rerollId) ← placeCard equipped opponent .arms gloves
  let (holding, addDie) ← placeInHand withGloves payer extra
  let ready ← runActions holding (⟨.player payer, .playCard addDie⟩ :: passBoth)
  let waiting ← runActions ready (⟨.player payer, .activateAbility roll 0⟩ :: passBoth)
  let offered ← feed waiting [1, initialValue]
  let decision := if reroll then some rerollId.n else none
  let selected ← runActions offered [⟨.player opponent, .pickReplacement decision⟩]
  let rolled ← if reroll then feed selected [1, replacement] else some selected
  let result := if reroll then replacement else initialValue
  let triggers := if result == 1 || result ≥ 5 then 1 else 0
  let processed ← if triggers == 1 then resolveSingleTrigger rolled else some rolled
  let attack : Action := ⟨.player payer, .attackWeapon club⟩
  let swung ← if result == 6 then do
      let declared ← runActions processed (attack :: passBoth)
      let link ← declared.combat.bind CombatChain.activeLink?
      some (linkAttackPower declared link == 7)
    else some true
  return !(legalActions ready).contains attack && offered.dieResultsThisTurn.isEmpty &&
    offered.pendingTriggers.isEmpty && rolled.dieResultsThisTurn == [(payer, result)] &&
    rolled.pendingTriggers.length == triggers && (processed.locate arms).isNone == (result == 1) &&
    (legalActions processed).contains attack == (result == 6) && swung &&
    !canAttackWithWeapon { processed with dieResultsThisTurn := [(opponent, 6)] } payer club

#guard skullsAndWeapon 6 1 false == some true
#guard skullsAndWeapon 6 1 true == some true
#guard skullsAndWeapon 1 6 true == some true
#guard skullsAndWeapon 6 3 true == some true

private def currentBruteAttack : Option Bool := do
  let skull := FabCards.EVR.EVR_001
  let chest := FabCards.WTR.WTR_005
  let attack : CardDef :=
    { id := ⟨"simulation-skull-crushers-brute"⟩
      front := { name := "Test Brute attack", supertypes := [.class_ .brute], types := [.action]
                 subtypes := [.attack], power := some 6, cost := some { actionPoints := 1 } } }
  let (wearing, arms) ← placeCard (board [skull, chest, attack]) payer .arms skull
  let (equipped, dice) ← placeCard wearing payer .chest chest
  let (ready, source) ← placeInHand equipped payer attack
  let defending ← runActions ready (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let resolving ← runActions reacting (⟨.player payer, .activateAbility dice 0⟩ :: passBoth)
  let rolled ← feed resolving [5]
  let enhanced ← resolveSingleTrigger rolled
  let link ← enhanced.combat.bind CombatChain.activeLink?
  let prior ← reacting.combat.bind CombatChain.activeLink?
  return linkAttackPower reacting prior == 6 && linkAttackPower enhanced link == 7 &&
    enhanced.locate arms == some (.player payer .arms) &&
    linkAttackPower (enhanced.expireEffects .thisTurn) link == 6

#guard currentBruteAttack == some true

private def reckless (previous result : Nat) : Option Bool := do
  let charge := FabCards.HVY.HVY_015_B
  let chest := FabCards.WTR.WTR_005
  let card := FabCards.WTR.WTR_203_R
  let (equipped, roller) ← placeCard (board [charge, chest, card]) payer .chest chest
  let (holding, id) ← placeInHand equipped payer charge
  let (ready, _) ← placeCard holding payer .deck card
  let first ← runActions ready (⟨.player payer, .activateAbility roller 0⟩ :: passBoth)
  let rolled ← feed first [previous]
  let rolling ← runActions rolled (⟨.player payer, .playCard id⟩ :: passBoth)
  let resolved ← feed rolling [result]
  return resolved.dieResultsThisTurn == [(payer, result), (payer, previous)] &&
    (resolved.poolOf payer).actionPoints == 1 + result / 2 &&
    (resolved.zone (.player payer .hand)).length == (if previous == 6 || result == 6 then 1 else 0)

#guard [5, 6].all fun previous => [3, 6].all fun result => reckless previous result == some true

private def knucklehead (result : Nat) : Option Bool := do
  let card := FabCards.HVY.HVY_009
  let hero := FabCards.WTR.WTR_001
  let (withHero, p) ← placeCard (board [card, hero]) payer .hero hero
  let (equipped, id) ← placeCard withHero payer .head card
  let entered ← runActions equipped (⟨.player payer, .activateAbility id 0⟩ :: passBoth)
  let rolled ← feed entered [result]
  let bonus : ContinuousEffect :=
    { id := rolled.nextTimestamp, source := p, controller := payer, target := .obj p
      op := .addIntellect 1, duration := .thisTurn, timestamp := ⟨rolled.nextTimestamp⟩ }
  let stacked := { rolled with activeEffects := rolled.activeEffects ++ [bonus] }
  let intellect (s : GameState) := (s.characteristics p).bind (·.intellect)
  return (rolled.locate id).isNone && intellect rolled == some (Int.ofNat result) &&
    intellect stacked == some (Int.ofNat result + 1) &&
    intellect stacked.finishTurnEffects == hero.front.intellect.map Int.ofNat

#guard [1, 6].all fun result => knucklehead result == some true

private def highRoll (card : CardDef) (minimum result : Nat) : Option Bool := do
  let hero := FabCards.WTR.WTR_001
  let chest := FabCards.WTR.WTR_005
  let sample := FabCards.WTR.WTR_203_R
  let deck := board [card, hero, chest, sample]
  let (firstHero, _) ← placeCard deck payer .hero hero
  let (secondHero, _) ← placeCard firstHero opponent .hero hero
  let (equipped, roller) ← placeCard secondHero payer .chest chest
  let (withCard, id) ← placeInHand equipped payer card
  let stocked ← (List.range 3).foldlM (fun state _ => (placeInHand state opponent sample).map Prod.fst) withCard
  let funded ← runActions stocked (⟨.player payer, .activateAbility roller 0⟩ :: passBoth)
  let ready ← feed funded [result]
  let announced ← runActions ready [⟨.player payer, .playCard id⟩]
  let targeting : Action := ⟨.player payer, .pickHeroTarget opponent⟩
  let waiting ← runActions announced (targeting :: passBoth)
  let hand := Zone.player opponent .hand
  let shuffle (state : GameState) := runActions state [⟨.chance, .shuffleOrder (state.zone hand).reverse⟩]
  let first ← shuffle waiting
  let double := minimum ≤ result
  let finished ← if double then shuffle first else some first
  let banished := finished.zone (.player opponent .banished)
  return (legalActions announced).contains targeting && (first.zone hand).length == 2 &&
    banished.length == (if double then 2 else 1) && banished.all (fun id => (finished.obj? id).any (·.faceDown)) &&
    (finished.poolOf payer).actionPoints == 2 &&
    finished.dieResultsThisTurn == [(payer, result)] && finished.delayedTriggers.length == banished.length

#guard [(FabCards.EVR.EVR_005_R, 4), (FabCards.EVR.EVR_006_Y, 5), (FabCards.EVR.EVR_007_B, 6)].all
  (fun (card, minimum) => [minimum - 1, minimum, 6].all fun result => highRoll card minimum result == some true)

end FabTest.DieResultCardSimulations
