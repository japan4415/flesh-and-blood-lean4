module

import FabCards.HNT
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.MarkedHeroContracts

open Fab FabCards FabTest.CruSimulationFixtures

private def hero (name : String) : CardDef := {
  id := ⟨"Marked Hero Contracts fixture " ++ name⟩
  front := { name := name ++ ", Fixture", types := [.hero], life := some 30 } }

private def dagger : CardDef := {
  id := ⟨"Marked Hero Contracts fixture dagger"⟩
  front := { name := "Fixture Dagger", types := [.weapon], subtypes := [.dagger, .oneHanded], power := some 1 } }

private def blocker : CardDef := {
  id := ⟨"Marked Hero Contracts fixture block"⟩
  front := { name := "Fixture Block", types := [.action], defense := some 3 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def fixture (card victim : CardDef) (marked : Bool) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, victim, hero "Attacker", dagger, blocker, OUT.OUT_150_B]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    markedPlayers := if marked then [opponent] else [], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 1 }

private def strike (card : CardDef) (name : String) (marked reward : Bool) : Option Bool := do
  let victim := hero name
  let (s, _) ← placeCard (fixture card victim marked) opponent .hero victim
  let (s, _) ← placeCard s payer .deck blocker
  let (s, attack) ← placeInHand s payer card
  let entered ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let hit ← runActions entered (defend .defendDone :: passBoth ++ passBoth)
  let resolved ← if reward then resolveSingleTrigger hit else some hit
  return card.wfBool && hit.lifeOf opponent == 27 && !hit.markedPlayers.contains opponent &&
    hit.pendingTriggers.length == (if reward then 1 else 0) &&
    (resolved.zone (.player payer .hand)).length == (if reward then 1 else 0)

private def flick (card : CardDef) (name : String) : Option Bool := do
  let victim := hero name
  let ownHero := hero "Attacker"
  let (s, _) ← placeCard (fixture card victim true) opponent .hero victim
  let (s, _) ← placeCard s payer .hero ownHero
  let (s, weapon) ← placeCard s payer .weapon dagger
  let (s, _) ← placeCard s payer .deck blocker
  let (s, shield) ← placeInHand s opponent blocker
  let (s, attack) ← placeInHand s payer card
  let (s, hurl) ← placeInHand s payer OUT.OUT_150_B
  let entered ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let blocked ← runActions entered ([defend (.defendCard shield), defend .defendDone] ++ passBoth ++ passBoth ++ passBoth)
  let throwing ← runActions blocked ([act (.playCard hurl), act (.pickMay true)] ++ passBoth)
  let [trigger] := throwing.pendingTriggers | none
  let tossed ← runActions throwing ([act (.pickTriggerStart payer), act (.pickTrigger trigger.id (some opponent) (some weapon))] ++ passBoth)
  let rewarded ← resolveSingleTrigger tossed
  let link ← rewarded.combat.bind CombatChain.activeLink?
  return blocked.markedPlayers.contains opponent && tossed.lifeOf opponent == 29 && !link.hit && link.didHit &&
    tossed.pendingTriggers.length == 1 && !tossed.markedPlayers.contains opponent &&
    (rewarded.zone (.player payer .hand)).length == 1 &&
    rewarded.completedContractsThisTurn.count payer == 1

#guard strike HNT.HNT_030_R "Fang" true true == some true
#guard strike HNT.HNT_030_R "Fang" false false == some true
#guard strike HNT.HNT_030_R "Cindra" true false == some true
#guard strike HNT.HNT_031_R "Cindra" true true == some true
#guard flick HNT.HNT_030_R "Fang" == some true
#guard flick HNT.HNT_031_R "Cindra" == some true

end FabTest.MarkedHeroContracts
