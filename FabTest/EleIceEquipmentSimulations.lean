module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Ice equipment and player-wide cost increases -/

namespace FabTest.EleIceEquipmentSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  (((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }).setPool
    opponent { resources := 5 }

-- ELE144 taxes each opposing play or activation only after resolution.
-- The cost stays with the player for the turn and does not change prevention.
private def heart : Option Bool := do
  let chest ← FabCards.throughEleDB.find? ⟨"ELE_144"⟩
  let instant : CardDef :=
    { id := ⟨"simulation-card-paying-printed-resource"⟩
      front := { name := "Test instant with a printed cost", types := [.instant], cost := some { resources := 1 } } }
  let tool : CardDef :=
    { id := ⟨"simulation-activation-paying-printed-resource"⟩
      front := { name := "Test opposing activated ability", types := [.equipment], subtypes := [.head],
                 abilities := [.activated .instant true { resources := 1 } [] none false { body := .nop }] } }
  let (equipped, source) ← placeCard (board [chest, instant, tool]) payer .chest chest
  let (withTool, gear) ← placeCard equipped opponent .head tool
  let (withOwn, own) ← placeInHand withTool payer instant
  let (withFirst, first) ← placeInHand withOwn opponent instant
  let (ready, second) ← placeInHand withFirst opponent instant
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let spell (who : PlayerId) (id : ObjId) : Action := ⟨.player who, .playCard id⟩
  let useTool : Action := ⟨.player opponent, .activateAbility gear 0 none⟩
  let paid ← runActions ready [activate]
  let whilePending ← runActions paid [⟨.player payer, .pass⟩]
  let before ← runActions whilePending [spell opponent first]
  let after ← runActions paid passBoth
  let beforeReply ← runActions after [⟨.player payer, .pass⟩]
  let cardPaid ← runActions beforeReply [spell opponent first]
  let repeated ← runActions cardPaid [spell opponent second]
  let toolPaid ← runActions beforeReply [useTool]
  let ownPaid ← runActions after [spell payer own]
  let later := beforeReply.finishTurnEffects
  let expired ← runActions later [useTool]
  let (proposed, _, frames) := execPrim after opponent gear [] (.dealDamage .arcane (.seated payer) (.const 2))
  let (deciding, _) ← (advance 64 { proposed with pending := frames ++ after.pending } []).toOption
  let .chooseReplacement chooser .prevention [barrier] true :: _ := deciding.pending | none
  let warded ← runActions deciding [⟨.player payer, .pickReplacement (some barrier)⟩]
  let (defending, moved) ← moveRuleObj after source .combatChain
  let (broken, _) := applyEquipmentWear defending moved
  return (paid.poolOf payer).resources == 3 && (after.poolOf payer).actionPoints == 1 &&
    !(legalActions after).contains activate && (before.poolOf opponent).resources == 4 &&
    (cardPaid.poolOf opponent).resources == 3 && (repeated.poolOf opponent).resources == 1 &&
    (toolPaid.poolOf opponent).resources == 3 && (expired.poolOf opponent).resources == 4 &&
    (ownPaid.poolOf payer).resources == 2 && chooser == payer &&
    warded.lifeOf payer == 29 && (warded.poolOf payer).resources == 2 &&
    (broken.zone (.player payer .chest)).isEmpty &&
    (broken.zone (.player payer .graveyard)).length == 1

#guard heart == some true

-- ELE145 sacrifices the equipment before opponents can respond. Its
-- resolved token is placed under either hero selected by the controller.
private def coat (self : Bool) : Option Bool := do
  let target := if self then payer else opponent
  let aura ← FabCards.throughEleDB.find? ⟨"ELE_111"⟩
  let card ← FabCards.throughEleDB.find? ⟨"ELE_145"⟩
  let hero : CardDef :=
    { id := ⟨"simulation-ice-equipment-hero"⟩, front := { name := "Test targetable hero", types := [.hero] } }
  let (withPayer, payerHero) ← placeCard (board [aura, card, hero]) payer .hero hero
  let (withOpponent, rivalHero) ← placeCard withPayer opponent .hero hero
  let (ready, id) ← placeCard withOpponent payer .chest card
  let activate : Action := ⟨.player payer, .activateAbility id 0 (some (if self then payerHero else rivalHero))⟩
  let paid ← runActions ready [activate]
  let resolved ← runActions paid passBoth
  let effect := fun state : GameState => (state.zone (.player target .permanent)).length
  return (paid.locate id).isNone && effect paid == 0 && (paid.poolOf payer).actionPoints == 0 &&
    effect resolved == 1 && (resolved.poolOf payer).actionPoints == 1 &&
    (resolved.zone (.player target .permanent)).all (fun token => (resolved.cardDefOf? token).any (·.id == aura.id)) &&
    (resolved.zone (.player (if self then opponent else payer) .permanent)).isEmpty &&
    !(legalActions resolved).contains activate

#guard [true, false].all fun self => coat self == some true

end FabTest.EleIceEquipmentSimulations
