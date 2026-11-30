module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle
import Fab.Rules.Deck
meta import Fab.Rules.Deck

/-! # Tales of Aria Guardian weapons and off-hands -/

namespace FabTest.EleClassGuardianEquipmentSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) (active : PlayerId) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some active
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority active 0] }
  let started := ((initial.setLife payer 30).setLife opponent 30).setPool active { actionPoints := 2 }
  started.setPool payer { actionPoints := 2, resources := 2 }

private def weapon (name : String) (grants : List Ability := []) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.weapon], subtypes := [.oneHanded, .hammer], power := some 3,
               supertypes := [.class_ .guardian],
               abilities := [.activated .action true { resources := 3 } [] none false { body := .prim .weaponAttack }] ++ grants } }

-- ELE202 uses a live printed-cost predicate in the pitch zone. A large
-- card pitched to pay for the weapon also satisfies the predicate.
private def titan (sufficient : Bool) : Option Bool := do
  let check := Condition.zoneCountGe .controller .pitch { minCost := some 3 } 1
  let card := weapon "Test Guardian hammer with a pitch check"
    [.static_ (some check) .self_ (.addPower (.const 1))]
  let pitched : CardDef :=
    { id := ⟨"simulation-guardian-printed-cost-pitch"⟩
      front := { name := "Test card pitched for hammer attack", types := [.action], pitch := some 3,
                 cost := some { resources := if sufficient then 3 else 2 } } }
  let (armed, id) ← placeCard (board [card, pitched] payer) payer .weapon card
  let (ready, material) ← placeInHand armed payer pitched
  let action : Action := ⟨.player payer, .attackWeapon id⟩
  let owed ← runActions ready [action]
  let (paid, events) ← (step 64 owed ⟨.player payer, .pitchCard material⟩).toOption
  let [current] ← some (paid.zone (.player payer .pitch)) | none
  let incoming ← runActions paid (passBoth ++ passBoth)
  let link ← incoming.combat.bind CombatChain.activeLink?
  let (removed, _) ← moveObj incoming current (.player payer .deck) .bottom true
  let hit ← runActions incoming (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  return events.contains (.pitched payer current 3 0) &&
    (paid.poolOf payer).resources == 2 && link.attackSource == some id &&
    linkAttackPower incoming link == (if sufficient then 4 else 3) &&
    linkAttackPower removed link == 3 && hit.lifeOf opponent == (if sufficient then 26 else 27)

#guard [true, false].all fun sufficient => titan sufficient == some true

-- ELE203 and ELE204 defend from the off-hand slot. A paid Rampart
-- increase survives chain closure; the other shield breaks on closure.
private def shield (breaks take : Bool) : Option Bool := do
  let primary := weapon "Test weapon reserving one hand"
  let both := { primary with
    id := ⟨"simulation-guardian-2h-equipment-test"⟩, front := { primary.front with subtypes := [.twoHanded, .hammer] } }
  let card ← FabCards.throughEleDB.find? (if breaks then ⟨"ELE_204"⟩ else ⟨"ELE_203"⟩)
  let attacker : CardDef :=
    { id := ⟨"simulation-guardian-off-hand-test-attack"⟩
      front := { name := "Test attack facing shield", types := [.action], subtypes := [.attack],
                 power := some 3, cost := some { actionPoints := 1 } } }
  let db : CardDB := ⟨[primary, both, card, attacker]⟩
  let (armed, _) ← placeCard (board db.cards opponent) payer .weapon primary
  let (withShield, id) ← placeCard armed payer .weapon card
  let (withFirst, first) ← placeInHand withShield opponent attacker
  let (ready, second) ← placeInHand withFirst opponent attacker
  let rival := passBoth.reverse
  let go (state : GameState) (attack : ObjId) : Option (GameState × Nat × Bool) := do
    let defending ← runActions state (⟨.player opponent, .playCard attack⟩ :: (rival ++ rival))
    let declaring : Action := ⟨.player payer, .defendCard id⟩
    let block ← runActions defending [declaring]
    let selected ← runActions block (⟨.player payer, .defendDone⟩ :: rival)
    let mayPay := !breaks && (selected.poolOf payer).resources > 0
    let frame := Frame.run payer id false [] [.may .nop .nop]
    let (choosing, _) ← if mayPay then (advance 64 { selected with pending := frame :: selected.pending } []).toOption
      else some (selected, [])
    let chosen ← if mayPay then runActions choosing [⟨.player payer, .pickMay take⟩] else some choosing
    let funds ← if mayPay && take then spendAssetCost chosen payer { resources := 1 } else some chosen
    let effect : ContinuousEffect :=
      { id := funds.nextTimestamp, source := id, controller := payer, target := .obj id,
        op := .addDefense 1, duration := .thisTurn, timestamp := ⟨funds.nextTimestamp⟩ }
    let raised := if mayPay && take then
      { funds with activeEffects := funds.activeEffects ++ [effect], nextTimestamp := funds.nextTimestamp + 1 } else funds
    let link ← raised.combat.bind CombatChain.activeLink?
    let paidDefense := linkTotalDefense raised link
    let completed ← runActions raised (rival ++ rival ++ rival)
    return (completed, paidDefense, !(legalActions block).contains declaring && link.defending.contains id)
  let (once, d1, wasUsed) ← go ready first
  let twice ← if breaks then some (once, 0, true) else go once second
  return decide (WeaponsValid db [primary.id, card.id]) && !decide (WeaponsValid db [both.id, card.id]) &&
    wasUsed && twice.2.2 && d1 == (if breaks || take then 1 else 0) &&
    (once.locate id).isNone == breaks &&
    (once.zone (.player payer .graveyard)).length == (if breaks then 1 else 0) &&
    if breaks then once.lifeOf payer == 28 else
      twice.2.1 == (if take then 2 else 0) && twice.1.locate id == some (.player payer .weapon) &&
      (twice.1.obj? id).any (fun obj => obj.minusDefenseCounters == 0) &&
      objEffectiveDefense twice.1.finishTurnEffects id == some 0 &&
      twice.1.lifeOf payer == (if take then 27 else 24)

#guard [true, false].all fun breaks => [true, false].all fun take => shield breaks take == some true

end FabTest.EleClassGuardianEquipmentSimulations
