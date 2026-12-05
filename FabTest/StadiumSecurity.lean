module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.StadiumSecurity

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"stadium-security-fixture-attack"⟩
    front := { name := "Fixture attack", types := [.action], subtypes := [.attack]
               power := some 5, cost := some { actionPoints := 1 } } }

private def toughness : CardDef := SUP.SUP_241

private def board (card : CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[card, attack, toughness]⟩, active := some opponent
      turnOrder := [payer, opponent], turn := 5, phase := .actionPhase, pending := [.priority opponent 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool opponent { actionPoints := 3, resources := 4 }

private def enterAttack (s : GameState) : Option GameState := do
  let (s, source) ← placeInHand s opponent attack
  runActions s (⟨.player opponent, .playCard source⟩ :: passBoth.reverse ++ passBoth.reverse)

private def creditToughness (s : GameState) (player : PlayerId) : GameState :=
  let (created, events, _) := execPrim s player ⟨0⟩ [] (.createToken .controller toughness.id 1)
  queueRuleEventTriggers created events

private def stadium (card : CardDef) (faceDown : Bool) : Option Bool := do
  let (s, id) ← placeCard (board card) payer .arsenal card
  let (s, held) ← placeInHand s payer card
  let s := updateSingleObject s id (fun object => { object with faceDown })
  let uncredited ← enterAttack (creditToughness s opponent)
  let withToken := creditToughness s payer
  let [token] := withToken.zone (.player payer .permanent) | none
  let gone := (destroyObject withToken token).1
  let live ← enterAttack gone
  let expired ← enterAttack ({ gone with turn := gone.turn + 1 }).startTurnEffects
  let effect : ContinuousEffect :=
    { id := live.nextTimestamp, source := id, controller := opponent, target := .obj id
      op := .loseAllAbilities, duration := .thisTurn, timestamp := ⟨live.nextTimestamp⟩ }
  let stripped := { live with activeEffects := live.activeEffects ++ [effect] }
  let defend : Action := ⟨.player payer, .defendCard id⟩
  let defended ← runActions live [defend]
  let liveLink ← defended.combat.bind CombatChain.activeLink?
  return card.wfBool && !(hasAmbushFromArsenal gone payer held) &&
    !(legalActions uncredited).contains defend && (legalActions live).contains defend &&
    !(legalActions expired).contains defend && !(legalActions stripped).contains defend &&
    liveLink.defending.length == 1 && liveLink.defendingFromHand.isEmpty

#guard [PEN.PEN_294_R, PEN.PEN_295_Y, PEN.PEN_296_B].all fun card =>
  [true, false].all fun faceDown => stadium card faceDown == some true

end FabTest.StadiumSecurity
