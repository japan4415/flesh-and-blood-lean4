module

import FabCards.MPW
import FabCards.CRU
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabCards.CRU
meta import FabTest.CruSimulationFixtures

namespace FabTest.WarriorPackSimulations

open Fab FabTest.CruSimulationFixtures

private def sword := FabCards.WTR.WTR_115
private def attackCard := FabCards.CRU.CRU_192_R

private def arena (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 20).setLife opponent 20).setPool payer { resources := 6, actionPoints := 2 }

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]

private def attack (s : GameState) (withWeapon : Bool) : Option GameState := do
  let card := if withWeapon then sword else attackCard
  let (ready, id) ← placeCard s payer (if withWeapon then .weapon else .hand) card
  let announce := if withWeapon then ActionKind.attackWeapon id else .playCard id
  runActions ready (⟨.player payer, announce⟩ :: passBoth)

private def steelOnSteel (reaction : CardDef) (withWeapon : Bool) : Option Bool := do
  let (ready, id) ← placeInHand (arena [sword, attackCard, reaction]) opponent reaction
  let entered ← attack ready withWeapon
  let defending ← runActions entered (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth)
  let resolved ← runActions defending [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard id⟩,
    ⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
  let link ← resolved.combat.bind CombatChain.activeLink?
  let [defender] ← some link.defending | none
  let expected := reaction.front.defense.getD 0 + if withWeapon then 1 else 0
  return objEffectiveDefense resolved defender == some expected && linkTotalDefense resolved link == expected.toNat

#guard [FabCards.MPW.MPW_096_R, FabCards.MPW.MPW_097_Y, FabCards.MPW.MPW_098_B].all fun card =>
  steelOnSteel card true == some true && steelOnSteel card false == some true

private def heavySwing : Option Bool := do
  let aura := FabCards.MPW.MPW_133_R
  let (ready, id) ← placeInHand (arena [sword, aura]) payer aura
  let installed ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let [permanent] ← some (installed.zone (.player payer .permanent)) | none
  let nextTurn := { installed with
    turn := 5
    pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (phase, _) ← (advance 64 nextTurn []).toOption
  let triggered ← resolveTrigger phase
  let entered ← attack triggered true
  let link ← entered.combat.bind CombatChain.activeLink?
  return (triggered.obj? permanent).isNone && linkAttackPower entered link == 6

#guard heavySwing == some true

private def bladeDance (withWeapon : Bool) : Option Bool := do
  let token := FabCards.MPW.MPW_134
  let start := arena [sword, attackCard, token]
  let installed := createTokens start payer token.id 1
  let [original] ← some (installed.zone (.player payer .permanent)) | none
  let card := if withWeapon then sword else attackCard
  let (ready, id) ← placeCard installed payer (if withWeapon then .weapon else .hand) card
  let announce := if withWeapon then ActionKind.attackWeapon id else .playCard id
  let paid ← runActions ready [⟨.player payer, announce⟩]
  if !withWeapon then return paid.pendingTriggers.isEmpty && (paid.obj? original).isSome
  else
    let stacked ← resolveTrigger paid
    let entered ← runActions stacked (passBoth ++ passBoth)
    let link ← entered.combat.bind CombatChain.activeLink?
    return (entered.obj? original).isNone && linkHasKeyword entered link .goAgain

#guard bladeDance true == some true
#guard bladeDance false == some true

private def flurryLimit : Option Bool := do
  let token := FabCards.MPW.MPW_135
  let start := (arena [sword, attackCard, token]).setPool payer { resources := 6, actionPoints := 3 }
  let installed := createTokens start payer token.id 2
  let (withSword, id) ← placeCard installed payer .weapon sword
  let (ready, block) ← placeInHand withSword opponent attackCard
  let announce : Action := ⟨.player payer, .attackWeapon id⟩
  let queued ← runActions ready [announce]
  let [first, second] ← some queued.pendingTriggers | none
  let choices : List Action := [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger first.id⟩, ⟨.player payer, .pickTrigger second.id⟩]
  let entered ← runActions queued (choices ++ passBoth ++ passBoth ++ passBoth)
  let defend : Action := ⟨.player opponent, .defendDone⟩
  let throughDamage := passBoth ++ passBoth ++ passBoth
  let firstLink ← runActions entered (passBoth ++ [defend] ++ throughDamage)
  let secondIsLegal := (legalActions firstLink).contains announce
  let next ← runActions firstLink (announce :: (passBoth ++ passBoth))
  let secondLink ← runActions next (⟨.player opponent, .defendCard block⟩ :: defend :: throughDamage)
  return secondIsLegal && !(legalActions secondLink).contains announce &&
    (entered.zone (.player payer .permanent)).isEmpty && secondLink.combat.any (·.step == .resolution) &&
    (secondLink.poolOf payer).actionPoints == 1 && secondLink.activatedThisTurn.count (id, 0) == 2

#guard flurryLimit == some true

private def createWarriorAura (equip : Bool) (mode : Nat) : Option Bool := do
  let shuck := FabCards.MPW.MPW_129_B
  let leggings := FabCards.MPW.MPW_016
  let dance := FabCards.MPW.MPW_134
  let flurry := FabCards.MPW.MPW_135
  let initial := arena [shuck, leggings, dance, flurry]
  let created ← if equip then do
      let (ready, id) ← placeCard initial payer .legs leggings
      let chosen ← runActions ready (⟨.player payer, .activateAbility id 0 none⟩ :: passBoth)
      runActions chosen [⟨.player payer, .pickMode mode⟩]
    else do
      let (ready, id) ← placeInHand initial payer shuck
      runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let [token] ← some (created.zone (.player payer .permanent)) | none
  let expected := if equip && mode == 0 then dance else flurry
  return (created.cardDefOf? token).any (·.id == expected.id) &&
    (created.zone (.player payer .legs)).isEmpty

#guard createWarriorAura false 0 == some true
#guard createWarriorAura true 0 == some true
#guard createWarriorAura true 1 == some true

private def steelToTheDome (warrior : Bool) : Option Bool := do
  let action := FabCards.MPW.MPW_070_R
  let hero := if warrior then FabCards.WTR.WTR_113 else FabCards.WTR.WTR_001
  let (withHero, _) ← placeCard (arena [action, sword, hero, attackCard]) opponent .hero hero
  let (withCard, keep) ← placeInHand withHero opponent attackCard
  let (withTwo, selected) ← placeInHand withCard opponent attackCard
  let (ready, boost) ← placeInHand withTwo payer action
  let strengthened ← runActions ready (⟨.player payer, .playCard boost⟩ :: passBoth)
  let entered ← attack strengthened true
  let link ← entered.combat.bind CombatChain.activeLink?
  let damaged ← runActions entered (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  if !warrior then
    return linkAttackPower entered link == 7 && damaged.lifeOf opponent == 13 && damaged.pendingTriggers.isEmpty
  else
    let stacked ← resolveTrigger damaged
    let waiting ← runActions stacked passBoth
    let discarded ← runActions waiting [⟨.player opponent, .pickDiscardCard selected⟩]
    return linkAttackPower entered link == 7 && discarded.lifeOf opponent == 13 &&
      discarded.zone (.player opponent .hand) == [keep] && (discarded.zone (.player opponent .graveyard)).length == 1

#guard steelToTheDome true == some true
#guard steelToTheDome false == some true

end FabTest.WarriorPackSimulations
