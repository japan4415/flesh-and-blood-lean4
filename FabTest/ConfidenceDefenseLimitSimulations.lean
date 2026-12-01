module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.ConfidenceDefenseLimitSimulations

open Fab FabTest.CruSimulationFixtures

private def confidence := FabCards.SUP.SUP_239
private def attack := FabCards.WTR.WTR_203_R

private def headpiece : CardDef :=
  { id := ⟨"confidence-defense-equipment"⟩
    front := { name := "Equipment fixture", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def block : CardDef :=
  { id := ⟨"confidence-defense-block"⟩
    front := { name := "Block fixture", types := [.block], defense := some 1 } }

private def reaction : CardDef :=
  { id := ⟨"confidence-defense-reaction"⟩
    front := { name := "Reaction fixture", types := [.defenseReaction], defense := some 1 } }

private def suspense : CardDef :=
  { id := ⟨"confidence-suspense-aura"⟩
    front := { name := "Suspense fixture", types := [.action], subtypes := [.aura], keywords := [.suspense] } }

private def board (additional : List CardDef := []) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[confidence, attack, headpiece, block, reaction, suspense] ++ additional⟩
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 8, actionPoints := 1 }

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trig] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player trig.controller, .pickTrigger trig.id⟩] ++ passBoth)

private def afterStart (s : GameState) (token : Bool) : Option GameState := do
  let ready := if token then createTokens s payer confidence.id 1 else s
  let ready := { ready with
    phase := .startPhase
    pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (waiting, _) ← (advance 64 ready []).toOption
  if !token then some waiting else do
    let [trigger] := waiting.pendingTriggers | none
    runActions waiting [⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player trigger.controller, .pickTrigger trigger.id⟩]

private def attackPrepared (token twoNonBlock : Bool) : Option Bool := do
  let ready ← afterStart (board []) token
  let (s, source) ← placeInHand ready payer attack
  let (s, one) ← placeInHand s opponent attack
  let (s, spare) ← placeInHand s opponent attack
  let (s, two) ← placeCard s opponent .head headpiece
  let (s, exempt) ← placeInHand s opponent block
  let (s, respond) ← placeInHand s opponent reaction
  let play : Action := ⟨.player payer, .playCard source⟩
  let defeat id : Action := ⟨.player opponent, .defendCard id⟩
  let began ← runActions s (play :: (passBoth ++ passBoth))
  let declarations := [defeat one] ++ (if twoNonBlock then [defeat two] else [])
  let guarding ← runActions began declarations
  let available := legalActions guarding
  let reactionWindow ← runActions guarding ([defeat exempt, ⟨.player opponent, .defendDone⟩] ++
    passBoth ++ [⟨.player payer, .pass⟩])
  let limited := token && twoNonBlock
  return controlledPermanentCount ready payer confidence.id == 0 &&
    available.contains (defeat spare) == !limited && available.contains (defeat exempt) &&
    (legalActions reactionWindow).contains ⟨.player opponent, .playCard respond⟩ == !limited

#guard [false, true].all fun token => [false, true].all fun two => attackPrepared token two == some true

private def gear (hasAura : Bool) : Option Bool := do
  let equipment := FabCards.SUP.SUP_169
  let (s, id) ← placeCard (board [equipment]) payer .legs equipment
  let prepared ← if hasAura then (placeCard s payer .permanent suspense).map Prod.fst else some s
  let action : Action := ⟨.player payer, .activateAbility id 0⟩
  if !hasAura then return !(legalActions prepared).contains action
  let resolved ← runActions prepared (action :: passBoth)
  return controlledPermanentCount resolved payer confidence.id == 1 && (resolved.locate id).isNone

#guard gear true == some true
#guard gear false == some true

private def bravado (card : CardDef) (hasAura : Bool) : Option Bool := do
  let (s, source) ← placeInHand (board [card]) payer card
  let ready ← if hasAura then (placeCard s payer .permanent suspense).map Prod.fst else some s
  let attacking ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  let result ← if hasAura then resolveTrigger attacking else some attacking
  return controlledPermanentCount result payer confidence.id == (if hasAura then 1 else 0) &&
    result.pendingTriggers.isEmpty

#guard [FabCards.SUP.SUP_178_R, FabCards.SUP.SUP_179_Y, FabCards.SUP.SUP_180_B].all fun card =>
  bravado card true == some true && bravado card false == some true

end FabTest.ConfidenceDefenseLimitSimulations
