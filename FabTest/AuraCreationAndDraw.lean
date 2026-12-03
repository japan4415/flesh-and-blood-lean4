module

import FabCards.MPG
import FabCards.MPW
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabCards.MPW
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.AuraCreationAndDraw

open Fab FabCards FabTest.CruSimulationFixtures

private def aura : CardDef :=
  { id := ⟨"restriction-fixture-aura"⟩
    front := { name := "Restriction fixture aura", types := [.token], subtypes := [.aura] } }

private def item : CardDef :=
  { id := ⟨"restriction-fixture-item"⟩
    front := { name := "Restriction fixture item", types := [.token], subtypes := [.item] } }

private def auraCard : CardDef :=
  { id := ⟨"restriction-fixture-aura-card"⟩
    front := { name := "Restriction fixture aura card", types := [.action], subtypes := [.aura] } }

private def shield : CardDef :=
  { id := ⟨"restriction-fixture-block"⟩
    front := { name := "Restriction fixture block", types := [.block], defense := some 4 } }

private def board : GameState :=
  let start : GameState :=
    { config := .ccDuel, active := some payer, turnOrder := [payer, opponent], turn := 3
      phase := .actionPhase, pending := [.priority payer 0]
      cards := ⟨[aura, item, auraCard, shield, MPW.MPW_144_R, MPG.MPG_034_R, PEN.PEN_289_B]⟩ }
  ((start.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 3 }

private def beginAction (s : GameState) (p : PlayerId) : Option GameState :=
  let before := { s with
    active := some p, turn := s.turn + 1, phase := .startPhase, pending := [.actionPhaseStart p] }
  ((advance 64 before []).toOption).map Prod.fst

private def sanctuary : Option Bool := do
  let card := MPW.MPW_144_R
  let (s, id) ← placeInHand board payer card
  let installed ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let [source] := installed.zone (.player payer .permanent) | none
  let second ← beginAction installed opponent
  let own ← beginAction second payer
  let ended ← resolveSingleTrigger own
  let disabled := updateSingleObject installed source (fun object => { object with faceDown := true })
  let tryCreate (state : GameState) (creator recipient : PlayerId) (token : CardId) :=
    let created := (execPrim state creator source [] (.createToken (.seated recipient) token 1)).1
    controlledPermanentCount created recipient token
  return card.wfBool && (second.locate source).isSome && (ended.locate source).isNone &&
    [payer, opponent].all (fun creator => [payer, opponent].all fun recipient =>
      tryCreate installed creator recipient aura.id == 0 &&
      tryCreate installed creator recipient item.id == 1 &&
      tryCreate ended creator recipient aura.id == 1 &&
      tryCreate disabled creator recipient aura.id == 1)

#guard sanctuary == some true

private def lookInBook (life : Int) : Option Bool := do
  let card := PEN.PEN_289_B
  let (s, id) ← placeInHand (board.setLife opponent life) opponent card
  let (s, _) ← placeCard s payer .deck shield
  let (s, _) ← placeCard s opponent .deck shield
  let window ← runActions s [⟨.player payer, .pass⟩]
  let attempt : Action := ⟨.player opponent, .playCard id true⟩
  let enabled := life < 25
  let installed ← if enabled then runActions window (attempt :: passBoth.reverse) else some window
  let stillPresent ← beginAction installed payer
  let next ← beginAction stillPresent opponent
  let ended ← if enabled then resolveSingleTrigger next else some next
  let testDraw (state : GameState) (player : PlayerId) := (drawOne state player).2.any fun
    | .drawn _ _ => true
    | _ => false
  return card.wfBool && (legalActions window).contains attempt == enabled &&
    (installed.poolOf opponent).actionPoints == 0 &&
    [payer, opponent].all (fun player =>
      testDraw installed player == !enabled && testDraw stillPresent player == !enabled &&
      testDraw { installed with phase := .endPhase } player && testDraw ended player)

#guard [24, 25, 26].all fun life => lookInBook life == some true

private def grandeur (auraController : Option PlayerId) (ordinaryAura : Bool) : Option Bool := do
  let card := MPG.MPG_034_R
  let (s, attack) ← placeInHand board payer card
  let (s, blocker) ← placeInHand s opponent shield
  let (s, _) ← if ordinaryAura then placeCard s opponent .permanent auraCard else some (s, attack)
  let s := (auraController.map (fun controller => createTokens s controller aura.id 1)).getD s
  let declared ← runActions s (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  let link ← declared.combat.bind CombatChain.activeLink?
  let damage ← runActions declared ([⟨.player opponent, .defendCard blocker⟩,
    ⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let crush := auraController == some opponent
  let resolved ← if crush then resolveSingleTrigger damage else some damage
  let next := ({ resolved with active := some opponent, turn := 4 }).startTurnEffects
  let expired := next.finishTurnEffects
  return card.wfBool &&
    linkAttackPower declared link == (if crush then 8 else 7) &&
    damage.pendingTriggers.length == (if crush then 1 else 0) &&
    tokenCreationCount resolved opponent aura.id 1 == 1 &&
    tokenCreationCount next opponent aura.id 1 == (if crush then 0 else 1) &&
    tokenCreationCount next payer aura.id 1 (some opponent) == (if crush then 0 else 1) &&
    tokenCreationCount next opponent aura.id 1 (some payer) == 1 &&
    tokenCreationCount next opponent item.id 1 == 1 &&
    tokenCreationCount expired opponent aura.id 1 == 1

#guard [none, some payer, some opponent].all fun player => [false, true].all fun ordinaryAura =>
  grandeur player ordinaryAura == some true

end FabTest.AuraCreationAndDraw
