module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.StandingOrder

open Fab FabCards FabTest.CruSimulationFixtures

private def standing := HVY.HVY_210_R

private def strike : CardDef := {
  id := ⟨"standing order attack fixture"⟩
  front := {
    name := "Attack", types := [.action], subtypes := [.attack], power := some 4
    cost := some { actionPoints := 1 } } }

private def stored : CardDef := {
  id := ⟨"standing order arsenal fixture"⟩
  front := { name := "Arsenal Card", types := [.instant] } }

private def board (turnPlayer : PlayerId) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[standing, strike, stored]⟩, turn := 4, phase := .actionPhase,
    active := some turnPlayer, pending := [.priority turnPlayer 0], turnOrder := [payer, opponent] }
  ((s.setLife payer 30).setLife opponent 30).setPool turnPlayer { actionPoints := 1 }

private def choose (s : GameState) (arsenal : ObjId) (pay : Bool) : Option GameState :=
  let select : List Action := if pay then [⟨.player payer, .pickShuffleCard (some arsenal)⟩] else []
  runActions s (select ++ [⟨.player payer, .pickShuffleCard none⟩])

private def attack (pay : Bool) : Option Bool := do
  let (s, existing) ← placeCard (board payer) payer .deck stored
  let (s, arsenal) ← placeCard s payer .arsenal stored
  let s := updateSingleObject s arsenal (fun object => { object with faceDown := true })
  let (s, attacking) ← placeInHand s payer standing
  let triggered ← runActions s (⟨.player payer, .playCard attacking⟩ :: passBoth)
  let selecting ← resolveSingleTrigger triggered
  let settled ← choose selecting arsenal pay
  let link ← settled.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let stats ← settled.characteristics source
  let deck := settled.zone (.player payer .deck)
  return standing.wfBool && linkAttackPower settled link == (if pay then 6 else 4) &&
    stats.defense == some (if pay then 5 else 3) &&
    (settled.zone (.player payer .arsenal)).isEmpty == pay && deck.head? == some existing &&
    deck.length == (if pay then 2 else 1)

private def defend (hasArsenal pay : Bool) : Option Bool := do
  let (s, arsenal) ← if hasArsenal then placeCard (board opponent) payer .arsenal stored
    else some (board opponent, ⟨0⟩)
  let (s, held) ← placeInHand s payer standing
  let (s, attacking) ← placeInHand s opponent strike
  let blocking ← runActions s (⟨.player opponent, .playCard attacking⟩ :: passBoth.reverse ++ passBoth.reverse)
  let triggered ← runActions blocking [⟨.player payer, .defendCard held⟩, ⟨.player payer, .defendDone⟩]
  let selecting ← resolveSingleTrigger triggered
  let settled ← if hasArsenal then choose selecting arsenal pay else some selecting
  let link ← settled.combat.bind CombatChain.activeLink?
  let [source] := link.defending | none
  let stats ← settled.characteristics source
  return linkAttackPower settled link == 4 &&
    cardDefenseOnLink settled link source == (if pay then 5 else 3) &&
    stats.power == some (if pay then 6 else 4) &&
    (settled.zone (.player payer .deck)).length == (if pay then 1 else 0)

#guard attack true == some true
#guard attack false == some true
#guard defend true true == some true
#guard defend true false == some true
#guard defend false false == some true

end FabTest.StandingOrder
