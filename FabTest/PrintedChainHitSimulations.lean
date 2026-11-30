module

import FabCards.MON
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MON
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrintedChainHitSimulations

open Fab FabTest.CruSimulationFixtures

private def heldCard := FabCards.WTR.WTR_205_B

private def board (cards : List CardDef) (opener : Option String := none) : GameState :=
  let prior (name : String) : ChainLink :=
    { linkId := ⟨1⟩, attacker := payer, defender := opponent, hit := true,
      attackLki := { cardId := none, name, owner := payer, controller := payer } }
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0],
      combat := opener.map fun name => { step := .resolution, links := [prior name] } }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 10, actionPoints := 1 }

private def stepUntil (stop : GameState → Bool) : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s => do
    if stop s then some s else
      let action ← (legalFrameActions s).find? fun action =>
        match action.kind with | .pass | .defendDone => true | _ => false
      stepUntil stop fuel (← runActions s [action])

private def hitWith (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  let declared ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  stepUntil (fun s => (s.combat.bind CombatChain.activeLink?).any (·.hit)) 20 declared

private def resolveTrigger (s : GameState) (target : Option PlayerId := none) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player trigger.controller, .pickTrigger trigger.id target⟩] ++ passBoth)

private def recoil (card : CardDef) (combo : Bool) : Option Bool := do
  let (s, held) ← placeInHand (board [card, heldCard] (some (if combo then "Head Jab" else "Unrelated")))
    opponent heldCard
  let hit ← hitWith s card
  if !combo then
    return hit.pendingTriggers.isEmpty && hit.zone (.player opponent .hand) == [held]
  else
    let choice ← resolveTrigger hit
    let resolved ← runActions choice [⟨.player opponent, .handToDeckPick held⟩]
    let top ← (resolved.zone (.player opponent .deck)).head?
    return (resolved.zone (.player opponent .hand)).isEmpty &&
      (resolved.cardDefOf? top).any (·.id == heldCard.id)

#guard [FabCards.OUT.OUT_059_R, FabCards.OUT.OUT_060_Y, FabCards.OUT.OUT_061_B].all fun card =>
  recoil card true == some true && recoil card false == some true

private def punch (card : CardDef) (combo : Bool) : Option Bool := do
  let hit ← hitWith (board [card] (some (if combo then "Head Jab" else "Unrelated"))) card
  let combatLife := 30 - card.front.power.getD 0
  if !combo then return hit.lifeOf opponent == combatLife && hit.pendingTriggers.isEmpty
  else
    let resolved ← resolveTrigger hit
    return hit.lifeOf opponent == combatLife && resolved.lifeOf opponent == combatLife - 2

#guard [FabCards.OUT.OUT_080_R, FabCards.OUT.OUT_081_Y, FabCards.OUT.OUT_082_B].all fun card =>
  punch card true == some true && punch card false == some true

private def duo (card : CardDef) (power : Int) : Option Bool := do
  let follow : CardDef :=
    { id := ⟨"duo-followup"⟩
      front :=
        { name := "Duo follow-up"
          types := [.action]
          subtypes := [.attack]
          power := some power
          cost := some { actionPoints := 1 } } }
  let (s, following) ← placeInHand (board [card, follow]) payer follow
  let hit ← hitWith s card
  let prepared ← resolveTrigger hit
  let next : Action := ⟨.player payer, .playCard following⟩
  let ready ← stepUntil (fun s => (legalFrameActions s).contains next) 20 prepared
  let attacking ← runActions ready (next :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let expected := if power ≤ 2 then power + 2 else power
  return link.linkId.n == 2 && linkAttackPower attacking link == expected.toNat

#guard [FabCards.OUT.OUT_071_R, FabCards.OUT.OUT_072_Y, FabCards.OUT.OUT_073_B].all fun card =>
  duo card 2 == some true && duo card 3 == some true

private def herald (card : CardDef) (target : PlayerId) : Option Bool := do
  let hit ← hitWith (board [card]) card
  let completed ← resolveTrigger hit (some target)
  let [id] ← some (completed.zone (.player payer .soul)) | none
  return (completed.cardDefOf? id).any (·.id == card.id) &&
    completed.lifeOf target == hit.lifeOf target - 1 && completed.arcaneDamageDealtTo payer target == 1

#guard [FabCards.MON.MON_017_R, FabCards.MON.MON_018_Y, FabCards.MON.MON_019_B].all fun card =>
  herald card payer == some true && herald card opponent == some true

end FabTest.PrintedChainHitSimulations
