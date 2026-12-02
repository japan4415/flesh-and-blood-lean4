module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoUpgradeAndBoulderDropSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def third : PlayerId := ⟨2⟩

private def board (cards : List CardDef) (upf : Bool := false) : GameState :=
  let order := if upf then [payer, opponent, third] else [payer, opponent]
  let config := if upf then { format := .upf, mode := .upf 3 } else GameConfig.ccDuel
  let s : GameState :=
    { config, cards := ⟨cards⟩, active := some payer, turn := 4, turnOrder := order,
      phase := .actionPhase, pending := [.priority payer 0] }
  (order.foldl (fun state p => state.setLife p 30) s).setPool payer { actionPoints := 1, resources := 9 }

private def evo (name : String) (slot : Subtype) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.equipment], subtypes := [.evo, slot], defense := some 1 } }

private def evoBase := evo "Test armor under an Evo" .head
private def evoHead := evo "Test equipped head Evo" .head
private def evoChest := evo "Test equipped chest Evo" .chest

private def action (name : String) (cost defense : Nat) (isAttack : Bool) : CardDef :=
  { id := ⟨name⟩
    front :=
      { name, types := [.action], subtypes := if isAttack then [.attack] else [],
        power := if isAttack then some 7 else none, defense := some defense,
        cost := some { resources := cost, actionPoints := 1 } } }

private def melee := action "Test attacker and defense option" 0 3 true
private def playsAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth ++ passBoth)

private def equipped (s : GameState) (p : PlayerId) : Option (GameState × ObjId × ObjId) := do
  let (s, _) ← placeCard s p .head evoBase
  let (s, head) ← placeCard s p .head evoHead
  let (s, chest) ← placeCard s p .chest evoChest
  let (s, _) ← placeCard s p .banished evoHead
  return (s, head, chest)

private def strength (card : CardDef) : Option Bool := do
  let initial := board [card, evoBase, evoHead, evoChest]
  let (s, _, chest) ← equipped initial payer
  let (s, id) ← placeInHand s payer card
  let attacking ← playsAttack s id
  let link ← attacking.combat.bind CombatChain.activeLink?
  let expected := (card.front.power.getD 0).toNat
  let reduced := (destroyObject attacking chest).1
  return linkAttackPower attacking link == expected + 2 && linkAttackPower reduced link == expected + 1

#guard [FabCards.TCC.TCC_013_R, EVO_068_Y, FabCards.TCC.TCC_024_B].all fun card =>
  strength card == some true

private def street : Option Bool := do
  let card := EVO_060_B
  let initial := board [card, melee, evoBase, evoHead, evoChest]
  let (s, head, chest) ← equipped initial opponent
  let (s, fromHand) ← placeInHand s opponent card
  let (s, attacker) ← placeInHand s payer melee
  let attacking ← playsAttack s attacker
  let defending ← runActions attacking [⟨.player opponent, .defendCard head⟩,
    ⟨.player opponent, .defendCard fromHand⟩]
  let link ← defending.combat.bind CombatChain.activeLink?
  let block ← link.defending.find? fun id => (defending.cardDefOf? id).any (·.id == card.id)
  let reduced := (destroyObject defending chest).1
  return objEffectiveDefense s fromHand == some 1 && objEffectiveDefense defending block == some 3 &&
    linkTotalDefense defending link == 4 && objEffectiveDefense reduced block == some 2

#guard street == some true

private def artillery (card : CardDef) : Option Bool := do
  let cheap := action "Test attack costing one" 1 3 true
  let enough := action "Test attack costing two" 2 3 true
  let utility := action "Test action costing zero" 0 3 false
  let initial := board [card, evoBase, evoHead, evoChest, cheap, enough, utility]
  let (s, _, chest) ← equipped initial payer
  let (s, attacking) ← placeInHand s payer card
  let (s, under) ← placeInHand s opponent cheap
  let (s, exactCost) ← placeInHand s opponent enough
  let (s, nonAttack) ← placeInHand s opponent utility
  let ready ← playsAttack s attacking
  let legal (state : GameState) (id : ObjId) := (legalActions state).contains ⟨.player opponent, .defendCard id⟩
  return !(legal ready under) && legal ready exactCost && legal ready nonAttack &&
    legal (destroyObject ready chest).1 under

#guard [EVO_061_R, EVO_062_Y, EVO_063_B].all fun card => artillery card == some true

private def boulder (card : CardDef) (damage : Nat) : Option Bool := do
  let defender := action "Test damage threshold for Crush" 0 ((card.front.power.getD 0).toNat - damage) false
  let initial := board [card, defender, melee] true
  let (s, attacker) ← placeInHand initial payer card
  let (s, restraint) ← placeInHand s third defender
  let (s, held) ← placeInHand s third melee
  let (s, _) ← placeCard s third .deck defender
  let passes : List Action := s.turnOrder.map fun p => ⟨.player p, .pass⟩
  let attacking ← runActions s ([⟨.player payer, .playCard attacker⟩, ⟨.player payer, .pickHeroTarget third⟩] ++
    passes ++ passes)
  let hit ← runActions attacking ([⟨.player third, .defendCard restraint⟩, ⟨.player third, .defendDone⟩] ++
    passes ++ passes)
  if damage < 4 then
    return hit.pendingTriggers.isEmpty && hit.lifeOf third == 30 - Int.ofNat damage &&
      (hit.zone (.player third .hand)).contains held
  else
    let [trigger] := hit.pendingTriggers | none
    let selecting ← runActions hit ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passes)
    let select (p : PlayerId) : Action := ⟨.player p, .handToDeckPick held⟩
    let done ← runActions selecting [select third]
    let top := (done.zone (.player third .deck)).head?.bind done.cardDefOf?
    return hit.lifeOf third == 30 - Int.ofNat damage && !(legalActions selecting).contains (select opponent) &&
      top.any (·.id == melee.id) && (done.zone (.player third .hand)).isEmpty

#guard [FabCards.TCC.TCC_039_Y, FabCards.TCC.TCC_044_B].all fun card =>
  [3, 4].all fun damage => boulder card damage == some true

end FabTest.EvoUpgradeAndBoulderDropSimulations
