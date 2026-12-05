module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ApexBuster

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"apex fixture strike"⟩
    front := { name := "Strike", types := [.action], subtypes := [.attack], power := some 5 } }

private def guardCard : CardDef :=
  { id := ⟨"apex fixture guard"⟩
    front := { name := "Guard", types := [.block], defense := some 3 } }

private def chainCard (s : GameState) (owner : PlayerId) (card : CardDef) :
    Option (GameState × ObjId) := do
  let (s, id) ← placeInHand s owner card
  moveObj s id .combatChain .top false

private def attackLink (s : GameState) (controller defender : PlayerId) (ordinal : Nat)
    (attack defending : ObjId) : ChainLink :=
  { linkId := ⟨ordinal⟩, attacker := controller, defender, attack := some attack
    attackLki := captureLki s attack controller, defending := [defending] }

private def check (reduceBase : Bool) : Option Bool := do
  let apex := IAR.IAR_039_Y
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[apex, strike, guardCard]⟩, active := some payer
      turn := 5, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 2 }
  let (s, eligibleAttack) ← chainCard s payer apex
  let (s, eligible) ← chainCard s opponent guardCard
  let (s, modifiedAttack) ← chainCard s payer strike
  let (s, modified) ← chainCard s opponent guardCard
  let (s, opponentAttack) ← chainCard s opponent apex
  let (s, opponentBlock) ← chainCard s payer guardCard
  let (s, apexId) ← placeInHand s payer apex
  let boost : ContinuousEffect :=
    { id := 1, source := modifiedAttack, controller := payer, target := .obj modifiedAttack
      op := .addPower 3, duration := .thisTurn, timestamp := ⟨1⟩ }
  let links := [attackLink s payer opponent 3 modifiedAttack modified,
    attackLink s payer opponent 2 eligibleAttack eligible,
    attackLink s opponent payer 1 opponentAttack opponentBlock]
  let ready := { s with
    combat := some { step := .reaction, links }
    activeEffects := [boost]
    nextTimestamp := 2 }
  let choose (id : ObjId) : Action := ⟨.player payer, .activateAbility apexId 0 (some id)⟩
  let legal := legalActions ready
  let (paid, events) ← (step 64 ready (choose eligible)).toOption
  let layer ← (paid.zone .stack).head?
  let weakening := { boost with
    id := 2, target := .obj eligibleAttack, op := .setBasePower 5, timestamp := ⟨2⟩ }
  let adjusted := if reduceBase then
    { paid with activeEffects := weakening :: paid.activeEffects, nextTimestamp := 3 }
    else paid
  let resolved ← runActions adjusted passBoth
  return (ready.characteristics modifiedAttack).any (·.power == some 8) &&
    legal.contains (choose eligible) && !legal.contains (choose modified) &&
    !legal.contains (choose opponentBlock) &&
    events.contains (.targetedDefendingCard layer eligible) &&
    (paid.poolOf payer).resources == 0 &&
    (paid.zone (.player payer .graveyard)).any (fun id => (paid.cardDefOf? id).any (·.id == apex.id)) &&
    (resolved.zone .combatChain).contains eligible == reduceBase &&
    (resolved.zone .combatChain).contains modified &&
    (resolved.zone .combatChain).contains opponentBlock

#guard IAR.IAR_039_Y.wfBool
#guard check false == some true
#guard check true == some true

end FabTest.ApexBuster
