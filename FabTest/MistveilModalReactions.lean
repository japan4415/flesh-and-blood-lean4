module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilModalReactions

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (tiger : Bool) (power : Int) : CardDef := {
  id := ⟨"Modal Attack Fixture"⟩, front := {
    name := if tiger then "Crouching Tiger" else "Fixture Stealth"
    types := [.action], subtypes := [.attack], power := some power, defense := some 3
    keywords := if tiger then [] else [.stealth], cost := some { actionPoints := 1 } } }

private def deckCard : CardDef := {
  id := ⟨"Modal Fixture Deck Card"⟩, front := { name := "Fixture filler", types := [.action] } }

private def board (attack reaction : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, reaction, DYN.DYN_065, deckCard]⟩
    active := some payer, phase := .actionPhase, turn := 3, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def reactionState (tiger : Bool) (basePower : Int) :
    Option (GameState × CardDef × ObjId × ObjId) := do
  let attack := strike tiger basePower
  let card := if tiger then MST.MST_162_Y else MST.MST_105_R
  let (s, attacker) ← placeInHand (board attack card) payer attack
  let (s, reaction) ← placeInHand s payer card
  let (s, _) ← placeCard s opponent .deck deckCard
  let attacking ← runActions s (act (.playCard attacker) :: passBoth ++ passBoth)
  let waiting ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let link ← waiting.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let added : ContinuousEffect := {
    id := waiting.nextTimestamp, controller := payer, source := target, target := .obj target
    op := .addPower 2, duration := .thisChainLink, timestamp := ⟨waiting.nextTimestamp⟩ }
  let boosted := { waiting with activeEffects := added :: waiting.activeEffects, nextTimestamp := waiting.nextTimestamp + 1 }
  return (boosted, card, reaction, target)

private def usesBoth (tiger : Bool) : Option Bool := do
  let (before, card, reaction, target) ← reactionState tiger 1
  let choosing ← runActions before [act (.playCard reaction)]
  let selected ← runActions choosing [act (.pickMode 2)]
  let declared ← runActions selected [act (.pickObjectTarget target), act (.pickObjectTarget target)]
  let resolved ← runActions declared passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  let hitting ← runActions resolved passBoth
  let after ← resolveSingleTrigger hitting
  let toBanish := if tiger then payer else opponent
  let banished := after.zone (.player toBanish .banished)
  return card.wfBool && linkAttackPower resolved link == (if tiger then 6 else 8) &&
    banished.length == (if tiger then 2 else 1) &&
    (!tiger || banished.all (fun id =>
      (after.cardDefOf? id).any (·.id == DYN.DYN_065.id) &&
        after.activeEffects.any (fun effect => effect.target == .obj id &&
          effect.op == .allowBanishedPlay none && effect.duration == .thisTurn)))

private def modesAvailable (tiger : Bool) : Option Bool := do
  let (s, _, reaction, _) ← reactionState tiger 2
  let choosing ← runActions s [act (.playCard reaction)]
  let modes := legalFrameActions choosing
  return !(modes.contains (act (.pickMode 0))) && modes.contains (act (.pickMode 1)) &&
    !(modes.contains (act (.pickMode 2)))

#guard usesBoth true == some true
#guard usesBoth false == some true
#guard modesAvailable true == some true
#guard modesAvailable false == some true

end FabTest.MistveilModalReactions
