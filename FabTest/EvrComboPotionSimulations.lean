module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrComboPotionSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool payer { resources := 6, actionPoints := 5 }

private def strike (name : String) (power : Int := 2) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power,
               defense := some 8, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def enterAttack (s : GameState) (card : ObjId) (mode : List Action := []) : Option GameState :=
  runActions s (⟨.player payer, .playCard card⟩ :: mode ++ passBoth ++ passBoth)

private def hitWindow (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def finishAttack (s : GameState) : Option GameState :=
  hitWindow s >>= fun dealt => runActions dealt passBoth

private def cardIds (s : GameState) (zone : Zone) : List CardId :=
  (s.zone zone).filterMap (fun id => (s.cardDefOf? id).map (·.id))

private def breakTide (preceding : String) (combo : Bool) : Option Bool := do
  let earlier := strike preceding
  let reward := strike "Test Break Tide banished attack"
  let (holdingEarlier, prior) ← placeInHand (board [earlier, reward, EVR_038_Y]) payer earlier
  let (holdingBreak, attack) ← placeInHand holdingEarlier payer EVR_038_Y
  let (ready, _) ← placeCard holdingBreak payer .deck reward
  let first ← enterAttack ready prior >>= finishAttack
  let defending ← enterAttack first attack
  let link ← defending.combat.bind CombatChain.activeLink?
  let hit ← hitWindow defending
  let expected := linkAttackPower defending link == (if combo then 5 else 2) &&
    linkHasKeyword defending link .dominate == combo
  if !combo then return expected && hit.pendingTriggers.isEmpty && cardIds hit (.player payer .deck) == [reward.id]
  let resolved ← resolveSingleTrigger hit
  let banished ← (resolved.zone (.player payer .banished)).head?
  let otherTurn := { resolved.finishTurnEffects with active := some opponent, turn := 4 }
  let nextTurn := { otherTurn.finishTurnEffects with active := some payer, turn := 5 }
  return expected && cardIds resolved (.player payer .banished) == [reward.id] &&
    hasBanishedPlayPermission resolved payer banished && hasBanishedPlayPermission otherTurn payer banished &&
    hasBanishedPlayPermission nextTurn payer banished && !hasBanishedPlayPermission nextTurn.finishTurnEffects payer banished

#guard breakTide "Rushing River" true == some true
#guard breakTide "Flood of Force" true == some true
#guard breakTide "Unrelated attack" false == some true

private def eternity : Option Bool := do
  let earlier := EVR_042_Y
  let (holdingFirst, first) ← placeInHand (board [earlier, EVR_040_B]) payer earlier
  let (holdingSecond, second) ← placeInHand holdingFirst payer earlier
  let (holdingEternity, eternity) ← placeInHand holdingSecond payer EVR_040_B
  let (ready, opposing) ← placeInHand holdingEternity opponent earlier
  let afterFirst ← enterAttack ready first >>= finishAttack
  let afterSecond ← enterAttack afterFirst second >>= finishAttack
  let defending ← enterAttack afterSecond eternity
  let link ← defending.combat.bind CombatChain.activeLink?
  let firstSource ← (defending.combat.map (·.links.getLast?)).join >>= (·.attack)
  let declared ← runActions defending [⟨.player opponent, .defendCard opposing⟩]
  let adjusted := updateSingleObject declared firstSource (fun obj => { obj with controller := opponent })
  let hit ← hitWindow adjusted
  let shuffling ← resolveSingleTrigger hit
  let deck := Zone.player payer .deck
  let next ← runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone deck).reverse⟩]
  return linkAttackPower defending link == 4 && cardIds next deck == [earlier.id, earlier.id] &&
    cardIds next .combatChain == [earlier.id, EVR_040_B.id] &&
    (next.zone .combatChain).any (fun id => (next.obj? id).any (·.owner == opponent))

#guard eternity == some true

private def twins (card : CardDef) (hit : Bool) (mode : Nat) : Option Bool := do
  let attack := strike "Test attack after Twin Twisters" 3
  let (holdingTwins, twins) ← placeInHand (board [card, attack]) payer card
  let (holdingAttack, next) ← placeInHand holdingTwins payer attack
  let (ready, defender) ← placeInHand holdingAttack opponent attack
  let first ← enterAttack ready twins [⟨.player payer, .pickMode mode⟩]
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let guarded ← if hit then some first else runActions first [⟨.player opponent, .defendCard defender⟩]
  let window ← hitWindow guarded
  let reward := hit && mode == 0
  let settled ← if reward then resolveSingleTrigger window else some window
  let between ← runActions settled passBoth
  let same ← enterAttack between next
  let closed ← enterAttack (closeCombatChainStep between).1 next
  let sameLink ← same.combat.bind CombatChain.activeLink?
  let closedLink ← closed.combat.bind CombatChain.activeLink?
  let printed ← card.front.power
  return linkAttackPower first firstLink == (printed + if mode == 1 then 1 else 0).toNat &&
    linkHasKeyword first firstLink .goAgain && window.pendingTriggers.length == (if reward then 1 else 0) &&
    linkAttackPower same sameLink == (3 + if reward then 1 else 0) && linkAttackPower closed closedLink == 3

#guard [EVR_047_R, EVR_048_Y, EVR_049_B].all fun card =>
  [true, false].all fun hit => [0, 1].all fun mode => twins card hit mode == some true

private def dejaVu : Option Bool := do
  let first := strike "Test first pitched card"
  let second := strike "Test second pitched card"
  let existing := strike "Test existing top of deck"
  let (brewing, potion) ← placeCard (board [first, second, existing, EVR_185_B]) payer .permanent EVR_185_B
  let (decked, _) ← placeCard brewing payer .deck existing
  let (pitched, _) ← placeCard decked payer .pitch first
  let (ready, _) ← placeCard pitched payer .pitch second
  let choosing ← runActions ready (⟨.player payer, .activateAbility potion 0⟩ :: passBoth)
  let queued := choosing.zone (.player payer .deck)
  let candidate (name : CardId) := queued.find? (fun id => (choosing.cardDefOf? id).any (·.id == name))
  let a ← candidate first.id
  let b ← candidate second.id
  let unrelated ← candidate existing.id
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let choices := legalActions choosing
  let ordered ← runActions choosing [pick (some b), pick (some a), pick none]
  return choices.contains (pick (some a)) && choices.contains (pick (some b)) &&
    !(choices.contains (pick (some unrelated))) && !(choices.contains (pick none)) &&
    cardIds ordered (.player payer .deck) == [second.id, first.id, existing.id] &&
    (ordered.zone (.player payer .pitch)).isEmpty && ordered.locate potion == none

#guard dejaVu == some true

private def luck (held : Bool) : Option Bool := do
  let spare := strike "Test Potion of Luck draw"
  let arsenal := strike "Test Potion of Luck arsenal"
  let (brewing, potion) ← placeCard (board [spare, arsenal, EVR_187_B]) payer .permanent EVR_187_B
  let (stocked, _) ← placeCard brewing payer .deck spare
  let (stocked, _) ← placeCard stocked payer .deck spare
  let ready ← if held then do
    let (holding, _) ← placeInHand stocked payer spare
    let (set, card) ← placeCard holding payer .arsenal arsenal
    pure (updateSingleObject set card (fun obj => { obj with faceDown := true }))
  else some stocked
  let shuffling ← runActions ready (⟨.player payer, .activateAbility potion 0⟩ :: passBoth)
  let deck := Zone.player payer .deck
  let picked ← runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone deck).reverse⟩]
  return (shuffling.zone (.player payer .hand)).isEmpty && (shuffling.zone (.player payer .arsenal)).isEmpty &&
    (shuffling.zone deck).length == (if held then 4 else 2) &&
    (picked.zone (.player payer .hand)).length == (if held then 2 else 0) &&
    (picked.zone deck).length == 2 && picked.locate potion == none

#guard [true, false].all fun held => luck held == some true

end FabTest.EvrComboPotionSimulations
