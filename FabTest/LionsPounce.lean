module

import FabCards.MPG
import Fab.Rules.Setup
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import Fab.Rules.Setup
meta import FabTest.CruSimulationFixtures

namespace FabTest.LionsPounce

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩
private def seats : List PlayerId := [payer, opponent, third]
private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩
private def passAll : List Action := seats.map (act · .pass)

private def guardCard : CardDef := {
  id := ⟨"Lion's Pounce test Protector"⟩
  front := {
    name := "Lion's Pounce test Protector", types := [.action], defense := some 2,
    keywords := [.protect] } }

private def otherEvent : CardDef := {
  id := ⟨"Lion's Pounce test Other Event"⟩
  front := { name := "Lion's Pounce test Other Event", types := [.event] } }

private def setup (life : Int) : GameState :=
  let state : GameState := {
    config := { format := .upf, mode := .upf 3, smashPalace := true }
    cards := ⟨[MPG.SMP_028, guardCard, otherEvent]⟩
    active := some payer, turnOrder := seats, phase := .startPhase, turn := 4 }
  seats.foldl (fun s player => s.setLife player life) state

private def flip (s : GameState) (rest : List Frame := []) : Option GameState := do
  let staged ← addPalaceEvents s (s.nextId + 100) [MPG.SMP_028.id, otherEvent.id]
  let turnPlayer ← s.active
  let (opened, _) ← (advance 128 { staged with pending := .actionPhaseStart turnPlayer :: rest } []).toOption
  return opened

private def protection : Option Bool := do
  let (s, protector) ← placeInHand (setup 12) opponent guardCard
  let opened ← flip s
  let .layer := (opened.combat.map (·.step)).getD .close | none
  let attack ← runActions opened passAll
  let link ← attack.combat.bind CombatChain.activeLink?
  let defendingUs ← runActions attack passAll
  let offered ← runActions defendingUs [act payer .defendDone]
  let selected ← runActions offered [act opponent (.defendCard protector), act opponent .defendDone]
  let finished ← runActions selected [act opponent .defendDone, act third .defendDone]
  let damaged ← runActions finished (passAll ++ passAll)
  let struck ← damaged.combat.bind CombatChain.activeLink?
  let closed ← runActions damaged (passAll ++ passAll)
  let deck := (closed.zone .eventDeck).filterMap closed.cardDefOf?
  return MPG.SMP_028.wfBool && link.isPalaceEventAttack && link.attackedHeroes == seats &&
    opened.attacksThisTurn.isEmpty && attack.attacksThisTurn.isEmpty && !link.playedFromHand &&
    damaged.heroesHitByPlayerThisTurn.isEmpty && damaged.combatDamageDealersThisTurn.isEmpty &&
    seats.all (fun player => damaged.heroDamageThisTurn.contains (none, player)) &&
    (legalActions offered).contains (act opponent (.defendCard protector)) &&
    struck.targetDamage == [(.hero payer, 1), (.hero opponent, 3), (.hero third, 3)] &&
    damaged.lifeOf payer == 11 && damaged.lifeOf opponent == 9 && damaged.lifeOf third == 9 &&
    deck.map (·.id) == [otherEvent.id, MPG.SMP_028.id] &&
    (closed.zone .eventDeck).all (fun id => (closed.obj? id).any (·.faceDown))

private def simultaneousDraw : Option Bool := do
  let opened ← flip (setup 3)
  let defending ← runActions opened (passAll ++ passAll)
  let declared ← runActions defending (seats.map (act · .defendDone))
  let hit ← runActions declared (passAll ++ passAll)
  return hit.result == some (.draw .simultaneousHeroDeath) && seats.all (fun p => hit.lifeOf p == 0)

private def cycleAfterElimination : Option Bool := do
  let s := { (setup 12).setLife payer 3 with active := some opponent }
  let clockwise := [opponent, third, payer]
  let choices := clockwise.map (act · .pass)
  let opened ← flip s
  let defending ← runActions opened (choices ++ choices)
  let defended ← runActions defending (clockwise.map (act · .defendDone))
  let damaged ← runActions defended (choices ++ choices)
  let survivors := [act opponent .pass, act third .pass]
  let closed ← runActions damaged (survivors ++ survivors)
  let eventIds := (closed.zone .eventDeck).filterMap (fun id => (closed.cardDefOf? id).map (·.id))
  return damaged.turnOrder == [opponent, third] && damaged.lifeOf payer == 0 &&
    damaged.lifeOf opponent == 9 && damaged.lifeOf third == 9 &&
    closed.result.isNone && eventIds == [otherEvent.id, MPG.SMP_028.id]

private def defeatedTurnPlayer : Option Bool := do
  let opened ← flip ((setup 12).setLife payer 3) [.endPhaseStart payer, .beginTurn]
  let defending ← runActions opened (passAll ++ passAll)
  let defended ← runActions defending (seats.map (act · .defendDone))
  let damaged ← runActions defended (passAll ++ passAll)
  let survivors := [act opponent .pass, act third .pass]
  let next ← runActions damaged (survivors ++ survivors)
  return damaged.result.isNone && damaged.lifeOf payer == 0 && damaged.turnOrder == [opponent, third] &&
    (legalActions damaged).contains (act opponent .pass) && !(legalActions damaged).contains (act payer .pass) &&
    next.active == some opponent && next.turn == 5 && next.combat.isNone &&
    (next.zone .eventDeck).any (fun id => (next.cardDefOf? id).any (·.id == MPG.SMP_028.id))

#guard protection == some true
#guard simultaneousDraw == some true
#guard cycleAfterElimination == some true
#guard defeatedTurnPlayer == some true

end FabTest.LionsPounce
