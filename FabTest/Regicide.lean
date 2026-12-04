module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.Regicide

open Fab FabCards FabTest.CruSimulationFixtures

private def regicide := DYN.DYN_121_B

private def hero (royal : Bool) : CardDef :=
  let name := if royal then "Fixture Royal Hero" else "Fixture Hero"
  { id := ⟨name⟩, front := {
    name, types := [.hero], life := some 30, supertypes := if royal then [.talent .royal] else [] } }

private def block : CardDef := {
  id := ⟨"Regicide Namesake"⟩, front := {
    name := "Regicide Namesake", types := [.action], subtypes := [.attack],
    defense := some 3, power := some 3, cost := some { actionPoints := 1 } } }

private def reaction : CardDef := {
  id := ⟨"Regicide Defense Reaction"⟩, front := {
    name := "Regicide Defense Reaction", types := [.defenseReaction], defense := some 3, cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[regicide, hero true, hero false, block, reaction]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (action : ActionKind) : Action := ⟨.player payer, action⟩
private def defend (action : ActionKind) : Action := ⟨.player opponent, action⟩
private def done := defend .defendDone

private def getOnChain (s : GameState) (card : ObjId) : Option GameState :=
  runActions s (act (.playCard card) :: passBoth ++ passBoth)

private def resolveCloseTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [act (.pickTriggerStart trigger.controller), ⟨.player trigger.controller, .pickTrigger trigger.id⟩]

private def defeatHero (royal : Bool) : Option Bool := do
  let (s, _) ← placeCard board opponent .hero (hero royal)
  let (s, card) ← placeInHand s payer regicide
  let attacking ← getOnChain s card
  let hit ← runActions attacking ([done] ++ passBoth ++ passBoth)
  let finished ← if royal then resolveSingleTrigger hit else do
    let closing ← runActions hit (passBoth ++ passBoth)
    resolveCloseTrigger closing
  return regicide.wfBool && finished.result == some (.won [if royal then payer else opponent]) &&
    finished.lifeOf (if royal then opponent else payer) == 0

private def blocksSharingNames : Option Bool := do
  let (s, card) ← placeInHand board payer regicide
  let (s, copy) ← placeCard s opponent .banished block
  let (s, armor) ← placeInHand s opponent block
  let (s, hidden) ← placeCard s opponent .banished reaction
  let (s, trick) ← placeInHand s opponent reaction
  let s := updateSingleObject s hidden (fun obj => { obj with faceDown := true })
  let attacking ← getOnChain s card
  let allowed ← runActions (updateSingleObject attacking copy (fun obj => { obj with faceDown := true }))
    [defend (.defendCard armor)]
  let responding ← runActions attacking ([done] ++ passBoth ++ [act .pass])
  let openlyBanished := updateSingleObject responding hidden (fun obj => { obj with faceDown := false })
  return (runActions attacking [defend (.defendCard armor)]).isNone &&
    (allowed.combat.bind CombatChain.activeLink?).any (fun link => link.defending.length == 1) &&
    (runActions responding [defend (.playCard trick)]).isSome &&
    (runActions openlyBanished [defend (.playCard trick)]).isNone

private def defendingNeverTriggers : Option Bool := do
  let (s, attacker) ← placeInHand board payer block
  let (s, blocker) ← placeInHand s opponent regicide
  let attacking ← getOnChain s attacker
  let closed ← runActions attacking ([defend (.defendCard blocker), done] ++ passBoth ++ passBoth ++ passBoth ++ passBoth)
  return closed.combat.isNone && closed.result.isNone && closed.pendingTriggers.isEmpty &&
    closed.lifeOf opponent == 30

#guard defeatHero true == some true
#guard defeatHero false == some true
#guard blocksSharingNames == some true
#guard defendingNeverTriggers == some true

end FabTest.Regicide
