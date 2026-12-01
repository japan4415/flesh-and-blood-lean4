module

import FabTest.CruSimulationFixtures
import FabCards.CRU
meta import FabTest.CruSimulationFixtures
meta import FabCards.CRU

/-! # Crucible of War Ninja combat chain simulations -/

namespace FabTest.CruNinjaChainSimulations

open Fab FabTest.CruSimulationFixtures FabCards.CRU

private def priorLink (ordinal : Nat) (name : String) (hit : Bool) : ChainLink :=
  { linkId := ⟨ordinal⟩, attacker := payer, defender := opponent, hit
    attackLki := { cardId := none, name, owner := payer, controller := payer } }

private def chainFixture (cards : List CardDef) (history : List ChainLink) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0]
      combat := some { step := .resolution, links := history } }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer
    { actionPoints := 1, resources := 2 }

private def strike (id : String) (power : Int) (keywords : List KeywordInst := [.combo]) :
    CardDef :=
  { id := ⟨id⟩
    front := { name := "Test strike", types := [.action], subtypes := [.attack]
               cost := some { actionPoints := 1 }, power := some power, keywords } }

private def beginLink (state : GameState) (card : CardDef) : Option (GameState × ChainLink) := do
  let (ready, id) ← placeInHand state payer card
  let defending ← runActions ready (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  return (defending, link)

private def announceLink (state : GameState) (card : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand state payer card
  runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)

private def startTrigger (state : GameState) : Option GameState := do
  let [trigger] := state.pendingTriggers | none
  runActions state [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]

-- Flood of Force must reveal a nonmatching card, and can only grant the bonuses after moving a match.
private def revealComboScenario (preceding : String) (hasCard hasCombo : Bool) : Option Bool := do
  let attack := CRU_055_Y
  let revealed := strike "simulation-combo-revealed-card" 3 (if hasCombo then [.combo] else [])
  let base := chainFixture [attack, revealed] [priorLink 1 preceding false]
  let prepared ← if hasCard then (placeCard base payer .deck revealed).map Prod.fst else some base
  let started ← announceLink prepared attack
  let qualifies := ["Rushing River", "Flood of Force"].contains preceding
  let (resolved, events) ← if qualifies then do
    let trigger ← startTrigger started
    let staged ← runActions trigger [⟨.player payer, .pass⟩]
    (step 64 staged ⟨.player opponent, .pass⟩).toOption
    else some (started, [])
  let modified ← resolved.combat.bind CombatChain.activeLink?
  let bonus := qualifies && hasCard && hasCombo
  let revealEvent := events.any fun
    | .revealed player _ card => player == payer && card == revealed.id
    | _ => false
  return revealEvent == (qualifies && hasCard) &&
    (resolved.zone (.player payer .hand)).length == (if bonus then 1 else 0) &&
    (resolved.zone (.player payer .deck)).length == (if hasCard && !bonus then 1 else 0) &&
    linkAttackPower resolved modified == (if bonus then 4 else 1) &&
    linkHasKeyword resolved modified .goAgain == bonus

#guard revealComboScenario "Rushing River" true true == some true
#guard revealComboScenario "Flood of Force" true true == some true
#guard revealComboScenario "Rushing River" true false == some true
#guard revealComboScenario "Test unrelated chain attack" true true == some true
#guard revealComboScenario "Flood of Force" false true == some true

private def defenseCard (name : String) (type : CardType) (basePower : Option Int := none) :
    CardDef :=
  { id := ⟨name⟩
    front := { name, types := [type], defense := some 2, power := basePower
               subtypes := if basePower.isSome then [.attack] else [] } }

-- Heron's Flight also restricts defense reactions played in the following step.
private def chosenDefenseScenario (qualified attackCards : Bool) : Option Bool := do
  let earlier := priorLink 1 (if qualified then "Crane Dance" else "Test unrelated opener") false
  let strike := CRU_056_R
  let attack := defenseCard "Test attacking defender" .action (some 3)
  let normal := defenseCard "Test non-attacking defender" .action
  let reaction := defenseCard "Test defense reaction" .defenseReaction
  let equipment := defenseCard "Test armor" .equipment
  let instant := defenseCard "Test instant" .instant
  let initial := chainFixture [strike, attack, normal, reaction, equipment, instant] [earlier]
  let (withAttack, attacking) ← placeInHand initial opponent attack
  let (withNormal, action) ← placeInHand withAttack opponent normal
  let (withInstant, instantId) ← placeInHand withNormal opponent instant
  let (withArmor, armor) ← placeCard withInstant opponent .head equipment
  let (ready, response) ← placeInHand withArmor opponent reaction
  let started ← announceLink ready strike
  let selected ← if qualified then do
    let trigger ← startTrigger started
    let choosing ← runActions trigger passBoth
    runActions choosing [⟨.player payer, .pickMode (if attackCards then 0 else 1)⟩]
    else some started
  let defending ← runActions selected passBoth
  let current ← defending.combat.bind CombatChain.activeLink?
  let allowed (id : ObjId) := (legalActions defending).contains ⟨.player opponent, .defendCard id⟩
  let reacting ← runActions defending
    (⟨.player opponent, .defendDone⟩ :: (passBoth ++ [⟨.player payer, .pass⟩]))
  let responseAction : Action := ⟨.player opponent, .playCard response⟩
  return linkAttackPower defending current == (if qualified then 5 else 3) &&
    allowed attacking == (!qualified || attackCards) &&
    allowed action == (!qualified || !attackCards) && allowed armor == !qualified &&
    allowed instantId == !qualified && (legalActions reacting).contains responseAction == !qualified &&
    (runActions reacting [responseAction]).isSome == !qualified

#guard chosenDefenseScenario true true == some true
#guard chosenDefenseScenario true false == some true
#guard chosenDefenseScenario false true == some true

-- Crane Dance uses base power and the count of links the attacker controls.
private def basePowerDefenseScenario (strike : CardDef) (power : Nat) (qualified : Bool) : Option Bool := do
  let boundary := defenseCard "Test defending power two" .action (some 2)
  let excess := defenseCard "Test defending power three" .action (some 3)
  let plain := defenseCard "Test defending action without attack" .action
  let earlier := priorLink 2 (if qualified then "Soulbead Strike" else "Test unrelated opener") false
  let other := { priorLink 1 "Test link controlled by the other hero" false with
    attacker := opponent, attackLki := { (priorLink 1 "" false).attackLki with controller := opponent } }
  let start := chainFixture [strike, boundary, excess, plain] [earlier, other]
  let (withBoundary, boundaryId) ← placeInHand start opponent boundary
  let (withExcess, excessId) ← placeInHand withBoundary opponent excess
  let (ready, plainId) ← placeInHand withExcess opponent plain
  let (defending, current) ← beginLink ready strike
  let effect (id : Nat) (target : ObjId) (op : EffectOp) : ContinuousEffect :=
    { id, source := target, controller := opponent, target := .obj target, op, timestamp := ⟨id⟩ }
  let altered := { defending with
    activeEffects := [effect 10 boundaryId (.addPower 3), effect 11 excessId (.subPower 2)] }
  let allowed (state : GameState) (id : ObjId) :=
    (legalActions state).contains ⟨.player opponent, .defendCard id⟩
  let reset := { altered with
    activeEffects := altered.activeEffects ++ [effect 12 excessId (.setBasePower 2)] }
  return current.linkId.n == 3 &&
    linkAttackPower altered current == power + (if qualified then 1 else 0) &&
    linkHasKeyword altered current .goAgain == qualified &&
    allowed altered boundaryId && allowed altered excessId == !qualified &&
    allowed altered plainId && allowed reset excessId

#guard basePowerDefenseScenario CRU_057_R 3 true == some true
#guard basePowerDefenseScenario CRU_058_Y 2 true == some true
#guard basePowerDefenseScenario CRU_059_B 1 true == some true
#guard basePowerDefenseScenario CRU_057_R 3 false == some true

-- Rushing River counts the current hit as well as earlier attacks, without counting a flicked dagger.
private def drawReturnScenario (attack : CardDef) (power : Nat) (qualified hits : Bool) : Option Bool := do
  let opener := if qualified then "Torrent of Tempo" else "Test unrelated attack"
  let held := defenseCard "Test card held before drawing" .action
  let top := defenseCard "Test original top of deck" .action
  let second := defenseCard "Test original second card" .action
  let bottom := defenseCard "Test original third card" .action
  let deck := Zone.player payer .deck
  let hand := Zone.player payer .hand
  let hit := { priorLink 1 "Test earlier hit" true with flickedDaggerHits := [⟨99⟩] }
  let initial := chainFixture [attack, held, top, second, bottom] [priorLink 2 opener false, hit]
  let shielded := if hits then initial else
    (execPrim initial opponent ⟨0⟩ [] (.preventDamageOnce .controller (.const 20))).1
  let (heldState, alreadyHeld) ← placeInHand shielded payer held
  let (withBottom, bottomId) ← placeCard heldState payer .deck bottom
  let (withSecond, _) ← placeCard withBottom payer .deck second
  let (ready, _) ← placeCard withSecond payer .deck top
  let (defending, current) ← beginLink ready attack
  let completed ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let last ← completed.combat.bind CombatChain.activeLink?
  let matchesRule := last.hit == hits && linkHasKeyword defending current .goAgain == qualified &&
    linkAttackPower defending current == power + (if qualified then 1 else 0)
  if !qualified || !hits then
    return matchesRule && completed.pendingTriggers.isEmpty && completed.zone deck == ready.zone deck &&
      completed.zone hand == [alreadyHeld]
  else
    let trigger ← startTrigger completed
    let drawn ← runActions trigger passBoth
    let newest ← (drawn.zone hand).head?
    let older ← (drawn.zone hand)[1]?
    let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
    let first ← runActions drawn [pick (some alreadyHeld)]
    let secondChoice ← runActions first [pick (some newest)]
    let returned ← runActions secondChoice [pick none]
    let sameDeckIds := (returned.zone deck).map (fun id => (returned.cardDefOf? id).map (·.id))
    return matchesRule && drawn.zone deck == [bottomId] &&
      (drawn.cardDefOf? newest).any (·.id == second.id) &&
      (drawn.cardDefOf? older).any (·.id == top.id) &&
      (runActions first [pick none]).isNone &&
      (runActions first [pick (some alreadyHeld)]).isNone &&
      (runActions first [pick (some bottomId)]).isNone &&
      !(legalActions secondChoice).contains (pick (some older)) &&
      returned.zone hand == [older] && sameDeckIds == [some held.id, some second.id, some bottom.id]

#guard drawReturnScenario CRU_060_R 3 true true == some true
#guard drawReturnScenario CRU_061_Y 2 true true == some true
#guard drawReturnScenario CRU_062_B 1 true true == some true
#guard drawReturnScenario CRU_060_R 3 false true == some true
#guard drawReturnScenario CRU_060_R 3 true false == some true

-- CRU064–CRU065 use the current chain link ordinal, even when every prior
-- attack missed (CR 3.5.4, 7.2, 7.7).
private def laterLinkBonusScenario (power : Int) (preceding : Nat) : Option Bool := do
  let base := strike "simulation-later-link-bonus" power []
  let addBonus := Effect.ifThen (.chainLinkAtLeast 3)
    (.grant .self_ (.addPower (.const 2)) .thisChainLink) .nop
  let attack := { base with front := { base.front with
    cost := some { actionPoints := 1, resources := 2 }
    playEffect := some { body := addBonus } } }
  let history := ((List.range preceding).map fun i => priorLink (i + 1) "Test prior miss" false).reverse
  let initial := chainFixture [attack] history
  let (defending, link) ← beginLink initial attack
  let closed := (closeCombatChainStep initial).1
  let (fresh, first) ← beginLink closed attack
  let bonus := if preceding >= 2 then 2 else 0
  return link.linkId.n == preceding + 1 && linkAttackPower defending link == (power + bonus).toNat &&
    (defending.poolOf payer).resources == 0 &&
    first.linkId.n == 1 && linkAttackPower fresh first == power.toNat

#guard laterLinkBonusScenario 4 0 == some true
#guard laterLinkBonusScenario 4 1 == some true
#guard laterLinkBonusScenario 4 2 == some true
#guard laterLinkBonusScenario 3 2 == some true
#guard laterLinkBonusScenario 3 4 == some true

-- CRU066–CRU068 and CRU070–CRU071 grant Go Again to the current link only
-- after positive damage remains after prevention (CR 6.6, 7.5, 7.6.2).
private def goAgainOnHitScenario (power cost prevention : Nat) : Option Bool := do
  let fixture := strike "simulation-hit-returns-action-point" power []
  let attack := { fixture with front := { fixture.front with
    cost := some { actionPoints := 1, resources := cost }
    abilities := [.triggered .onHit false none none
      { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }] } }
  let board := chainFixture [attack] []
  let shielded := (execPrim board opponent ⟨0⟩ []
    (.preventDamageOnce .controller (.const prevention))).1
  let (defending, _) ← beginLink shielded attack
  let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth)
  let damaged ← runActions defending finish
  let before ← damaged.combat.bind CombatChain.activeLink?
  let expectedDamage := power - prevention
  let checked := !linkHasKeyword damaged before .goAgain &&
    before.damageDealt == expectedDamage && damaged.lifeOf opponent == 40 - Int.ofNat expectedDamage &&
    (damaged.poolOf payer).resources == 2 - cost
  if expectedDamage == 0 then
    let finished ← runActions damaged passBoth
    return checked && damaged.pendingTriggers.isEmpty && (finished.poolOf payer).actionPoints == 0
  else
    let [trigger] ← some damaged.pendingTriggers | none
    let ordered ← runActions damaged ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    let finished ← runActions ordered passBoth
    let after ← finished.combat.bind CombatChain.activeLink?
    let (_, next) ← beginLink finished attack
    return checked && some trigger.source == before.attack &&
      linkHasKeyword finished after .goAgain && (finished.poolOf payer).actionPoints == 1 &&
      !next.grantedKeywords.contains .goAgain

#guard goAgainOnHitScenario 4 0 3 == some true
#guard goAgainOnHitScenario 3 0 0 == some true
#guard goAgainOnHitScenario 2 0 0 == some true
#guard goAgainOnHitScenario 4 1 0 == some true
#guard goAgainOnHitScenario 3 1 0 == some true
#guard goAgainOnHitScenario 4 0 4 == some true
#guard goAgainOnHitScenario 3 1 3 == some true

end FabTest.CruNinjaChainSimulations
