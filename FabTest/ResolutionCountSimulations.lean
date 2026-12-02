module

import FabCards.EVO
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.ResolutionCountSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }

private def rift (x : Nat) : Option Bool := do
  let riftCard := FabCards.EVO.EVO_238_B
  let surge := FabCards.WTR.WTR_075
  let (s, id) ← placeInHand (board [riftCard, surge]) payer riftCard
  let announce ← runActions s [⟨.player payer, .playCard id⟩]
  let choose (n : Nat) : Action := ⟨.player payer, .pickVariableResources (some n)⟩
  let paid ← runActions announce [choose x]
  let done ← runActions paid passBoth
  return !(legalActions announce).contains (choose 4) &&
    (paid.poolOf payer).resources == 3 - x && (paid.poolOf payer).actionPoints == 0 &&
    (done.poolOf payer).actionPoints == 1 && controlledPermanentCount done payer surge.id == x

#guard (List.range 4).all fun x => rift x == some true

private def attack : CardDef :=
  { id := ⟨"Test attack for Spreading Plague"⟩
    front :=
      { name := "Test attack for Spreading Plague", types := [.action], subtypes := [.attack],
        power := some 7, defense := some 2, cost := some { actionPoints := 1 } } }

private def helmet : CardDef :=
  { id := ⟨"Test helmet for Spreading Plague"⟩
    front :=
      { name := "Test helmet for Spreading Plague", types := [.equipment], subtypes := [.head],
        defense := some 1 } }

private def reaction : CardDef :=
  { id := ⟨"Test reaction for Spreading Plague"⟩
    front :=
      { name := "Test reaction for Spreading Plague", types := [.defenseReaction],
        defense := some 1, cost := some {} } }

private def ally : CardDef :=
  { id := ⟨"Test ally for Spreading Plague"⟩
    front := { name := "Test ally for Spreading Plague", types := [.action], subtypes := [.ally], life := some 3 } }

private def addEarlierLink (s : GameState) : Option GameState := do
  let chain ← s.combat
  let current ← chain.activeLink?
  let (s, block) ← addObject s .combatChain
    { kind := .card ⟨s.nextId⟩ attack.id, owner := opponent, controller := opponent,
      timestamp := ⟨0⟩ } .top
  let earlier := { current with attack := none, defending := [block] }
  return { s with combat := some { chain with links := [{ current with linkId := ⟨2⟩ }, earlier] } }

private def plague (lateDefense removed : Bool) (againstAlly : Bool := false) : Option Bool := do
  let plagueCard := FabCards.OUT.OUT_014_Y
  let pox := FabCards.OUT.OUT_234
  let (s, attacker) ← placeInHand (board [plagueCard, pox, attack, helmet, reaction, ally]) payer attack
  let (s, plagueId) ← placeInHand s payer plagueCard
  let (s, blocker) ← placeInHand s opponent attack
  let (s, armor) ← placeCard s opponent .head helmet
  let (s, reply) ← placeInHand s opponent reaction
  let starting ← runActions s (⟨.player payer, .playCard attacker⟩ :: passBoth ++ passBoth)
  let ready ← runActions starting ([⟨.player opponent, .defendCard blocker⟩,
    ⟨.player opponent, .defendCard armor⟩, ⟨.player opponent, .defendDone⟩] ++ passBoth)
  let earlier ← addEarlierLink ready
  let recipient ← if againstAlly then do
    let (s, id) ← placeCard earlier opponent .permanent ally
    let combat := s.combat.map fun chain =>
      chain.updateActiveLink fun link => { link with attackRecipient := some (.ally id) }
    some { s with combat }
    else some earlier
  let cast ← runActions recipient [⟨.player payer, .playCard plagueId⟩]
  let updated := if removed then
    let active := (cast.combat.bind CombatChain.activeLink?).toList.flatMap (·.defending)
    let onChain := active.find? fun id => (cast.cardDefOf? id).any (·.id == attack.id)
    (onChain.map fun id => (destroyObject cast id).1).getD cast
    else cast
  let afterReply ← if lateDefense then
    runActions updated ([⟨.player payer, .pass⟩, ⟨.player opponent, .playCard reply⟩] ++ passBoth.reverse)
    else some updated
  let lastPriority ← runActions afterReply [⟨.player payer, .pass⟩]
  let (done, events) ← (step 64 lastPriority ⟨.player opponent, .pass⟩).toOption
  let expected := 2 + (if lateDefense then 1 else 0) - (if removed then 1 else 0)
  return controlledPermanentCount afterReply opponent pox.id == 0 &&
    controlledPermanentCount done opponent pox.id == expected &&
    controlledPermanentCount done payer pox.id == 0 &&
    events.count (.tokenCreated payer opponent pox.id) == expected

#guard [false, true].all fun lateDefense => [false, true].all fun removed =>
  plague lateDefense removed == some true

#guard plague false false true == some true

end FabTest.ResolutionCountSimulations
