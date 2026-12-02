module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrNamesGraveyardSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def board (cards : List CardDef) (active : PlayerId := payer) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some active,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority active 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool active { resources := 6, actionPoints := 5 }

private def card (name : String) (attack : Bool := true) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := if attack then [.attack] else [],
               power := some 2, defense := some 3, cost := some { actionPoints := 1 },
               keywords := [.goAgain] } }

private def ids (s : GameState) (zone : Zone) : List CardId :=
  (s.zone zone).filterMap (fun id => (s.cardDefOf? id).map (·.id))

private def cremation (banishedPlay : Bool) : Option Bool := do
  let target := card "Test name declared by Cremation"
  let other := card "Test unrelated card in graveyard"
  let spell := card "Test spell that can play from banishment" false
  let spell := { spell with front := { spell.front with abilities := [.static_ none .self_ .playableFromBanished] } }
  let (installed, talisman) ← placeCard (board [EVR_189_B, target, other, spell]) payer .permanent EVR_189_B
  let (own, _) ← placeCard installed payer .graveyard target
  let (enemy, _) ← placeCard own opponent .graveyard target
  let (enemy, _) ← placeCard enemy opponent .graveyard target
  let (enemy, _) ← placeCard enemy opponent .graveyard other
  let (ready, source) ← placeCard enemy payer (if banishedPlay then .banished else .hand) spell
  let pending ← runActions ready [⟨.player payer, .playCard source⟩]
  if !banishedPlay then return pending.pendingTriggers.isEmpty && pending.locate talisman == some (.player payer .permanent)
  let naming ← resolveSingleTrigger pending
  let choose := ActionKind.pickMode ((knownCardNames naming).idxOf target.front.name)
  let (finished, events) ← (step 64 naming ⟨.player payer, choose⟩).toOption
  return pending.pendingTriggers.length == 1 && (finished.locate talisman).isNone &&
    ids finished (.player opponent .graveyard) == [other.id] &&
    ids finished (.player opponent .banished) == [target.id, target.id] &&
    (ids finished (.player payer .graveyard)).contains target.id &&
    events.contains (.namedCard payer target.front.name)

#guard [true, false].all fun banishedPlay => cremation banishedPlay == some true

private def echoes (repeats : Bool) : Option Bool := do
  let first := card "Test Echoes repeated spell" false
  let second := if repeats then first else card "Test second spell with another name" false
  let hero := FabCards.WTR.WTR_001
  let (installed, amulet) ← placeCard (board [EVR_177_B, first, second, hero] opponent) payer .permanent EVR_177_B
  let (withOwnHero, ownHero) ← placeCard installed payer .hero hero
  let (withFoe, target) ← placeCard withOwnHero opponent .hero hero
  let (prepared, a) ← placeInHand withFoe opponent first
  let (prepared, b) ← placeInHand prepared opponent second
  let (prepared, discardA) ← placeInHand prepared opponent first
  let (prepared, discardB) ← placeInHand prepared opponent second
  let (ready, spare) ← placeInHand prepared opponent first
  let played ← runActions ready
    ([⟨.player opponent, .playCard a⟩] ++ passBoth.reverse ++
      [⟨.player opponent, .playCard b⟩] ++ passBoth.reverse ++ [⟨.player opponent, .pass⟩])
  let use (id : ObjId) : Action := ⟨.player payer, .activateAbility amulet 0 (some id)⟩
  let choices := legalActions played
  if !repeats then return !(choices.contains (use target))
  let discarding ← runActions played (use target :: passBoth)
  let done ← runActions discarding [⟨.player opponent, .pickDiscardCard discardA⟩,
    ⟨.player opponent, .pickDiscardCard discardB⟩]
  return choices.contains (use target) && !(choices.contains (use ownHero)) && (done.locate amulet).isNone &&
    done.zone (.player opponent .hand) == [spare] && (done.zone (.player opponent .graveyard)).length == 4

#guard [true, false].all fun repeats => echoes repeats == some true

private def oblation (hadEntry expired : Bool) : Option Bool := do
  let attack := card "Test attack targeted by Oblation"
  let previous := card "Test other card entered graveyard"
  let stock := card "Test earlier deck card"
  let (installed, amulet) ← placeCard (board [EVR_181_B, attack, previous, stock]) payer .permanent EVR_181_B
  let (stocked, _) ← placeCard installed payer .deck stock
  let (holding, earlier) ← placeInHand stocked opponent previous
  let ready ← if hadEntry then (moveObj holding earlier (.player opponent .graveyard) .top false).map Prod.fst
    else some holding
  let (ready, target) ← placeInHand ready payer attack
  let pending ← runActions ready [⟨.player payer, .playCard target⟩]
  let layer ← (pending.zone .stack).head?
  let activate : Action := ⟨.player payer, .activateAbility amulet 0 (some layer)⟩
  let legal := (legalActions pending).contains activate
  if !hadEntry then return !legal
  let granted ← runActions pending (activate :: passBoth)
  let timed := if expired then granted.finishTurnEffects else granted
  let defending ← runActions timed (passBoth ++ passBoth)
  let dealt ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let finished := (closeCombatChainStep dealt).1
  let deck := ids finished (.player payer .deck)
  return legal && deck == (if expired then [stock.id] else [stock.id, attack.id]) &&
    ((ids finished (.player payer .graveyard)).contains attack.id) == expired

#guard [true, false].all fun hadEntry => [true, false].all fun expired => oblation hadEntry expired == some true

end FabTest.EvrNamesGraveyardSimulations
