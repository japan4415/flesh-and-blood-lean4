module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.LivingTargetsAndTapEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def arrow := SEA.SEA_092_B
private def bow := ARC.ARC_040
private def cog := SEA.SEA_042
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def hero : CardDef :=
  { id := ⟨"Fixture hero"⟩
    front := { name := "Fixture hero", types := [.hero], life := some 30, intellect := some 4 } }
private def ally : CardDef :=
  { id := ⟨"Fixture ally"⟩
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 4 } }

private def board (cards : List CardDef) : Option (GameState × ObjId × ObjId) := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero :: ally :: arrow :: bow :: cog :: cards⟩,
    turn := 6, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 9 }
  let (s, own) ← placeCard s payer .hero hero
  let (s, their) ← placeCard s opponent .hero hero
  return (s, own, their)

private def tapped (s : GameState) (id : ObjId) : Bool := (s.obj? id).any (·.tapped)

private def shot (card : CardDef) (tapHero accept : Bool) : Option Bool := do
  let (s, _, theirHero) ← board [card]
  let (s, theirAlly) ← placeCard s opponent .permanent ally
  let (s, source) ← placeCard s payer .deck card
  let arsenal := Zone.player payer .arsenal
  let (placed, loaded) ← moveObj s source arsenal .top false
  let queued := queueRuleEventTriggers placed [.moved source loaded (.player payer .deck) arsenal] (before := some s)
  let (ready, _) ← (advance 64 { queued with pending := [.flushTriggers, .priority payer 0] } []).toOption
  let [trigger] := ready.pendingTriggers | none
  let (legal, illegal) := if tapHero then (theirHero, theirAlly) else (theirAlly, theirHero)
  let choices := trigger.targetChoices ready
  let finished ← runActions ready ([act (.pickTriggerStart payer),
    act (.pickTrigger trigger.id none (if accept then some legal else none))] ++ passBoth)
  return choices.contains (none, none) && choices.contains (none, some legal) &&
    !choices.contains (none, some illegal) && tapped finished legal == accept && !tapped finished illegal

#guard [true, false].all fun accept =>
  shot SEA.SEA_107_R true accept == some true && shot SEA.SEA_108_R false accept == some true

private def kelpie (tapHero : Bool) : Option Bool := do
  let card := SEA.SEA_059_Y
  let (s, _, theirHero) ← board [card]
  let (s, source) ← placeCard s payer .permanent card
  let (s, theirAlly) ← placeCard s opponent .permanent ally
  let target := if tapHero then theirHero else theirAlly
  let ready ← runActions s [act (.activateAbility source 1 (some target))]
  let finished ← runActions ready passBoth
  return tapped ready source && !tapped ready target && tapped finished target &&
    (finished.poolOf payer).resources == 8 && (finished.poolOf payer).actionPoints == 3

#guard [true, false].all fun tapHero => kelpie tapHero == some true

private def onyx : Option Bool := do
  let card := SEA.SEA_191_B
  let (s, ourHero, theirHero) ← board [card]
  let (s, ourAlly) ← placeCard s payer .permanent ally
  let (s, theirAlly) ← placeCard s opponent .permanent ally
  let (s, ourCog) ← placeCard s payer .permanent cog
  let (s, amulet) ← placeCard s payer .permanent card
  let paid ← runActions s [act (.activateAbility amulet 0)]
  let sealed ← resolveSingleTrigger paid
  let announced ← runActions sealed [act .pass]
  let (finished, events) ← (step 64 announced (defend .pass)).toOption
  return [ourHero, theirHero, ourAlly, theirAlly].all (tapped finished) && !tapped finished ourCog &&
    events.contains (.tapped payer ourHero) && events.contains (.tapped opponent theirAlly) &&
    finished.locate amulet == none && (finished.poolOf payer).actionPoints == 3

#guard onyx == some true

private def pearl : Option Bool := do
  let card := SEA.SEA_193_B
  let (s, _, theirHero) ← board [card]
  let (s, theirAlly) ← placeCard s opponent .permanent ally
  let (s, amulet) ← placeCard s payer .permanent card
  let waiting := tapObject (tapObject s theirHero) theirAlly
  let paid ← runActions waiting [act (.activateAbility amulet 0 (some theirAlly))]
  let sealed ← resolveSingleTrigger paid
  let resolved ← runActions sealed passBoth
  return !tapped resolved theirAlly && tapped resolved theirHero && resolved.locate amulet == none

#guard pearl == some true

private def anchor : Option Bool := do
  let card := SEA.SEA_100_R
  let (s, ourHero, theirHero) ← board [card]
  let (s, ourAlly) ← placeCard s payer .permanent ally
  let (s, theirAlly) ← placeCard s opponent .permanent ally
  let (s, _) ← placeCard s payer .weapon bow
  let (s, hand) ← placeInHand s payer card
  let (s, ammo) ← placeCard s payer .arsenal arrow
  let prepared ← runActions s (act (.playCard hand) :: passBoth)
  let attacking ← runActions prepared ([act (.playCard ammo), act (.pickHeroTarget opponent)] ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let defending ← runActions attacking passBoth
  let hit ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  let finished ← resolveSingleTrigger hit
  return linkAttackPower attacking link == arrow.front.power.getD 0 + 3 &&
    tapped finished theirHero && tapped finished theirAlly && !tapped finished ourHero && !tapped finished ourAlly

#guard anchor == some true

end FabTest.LivingTargetsAndTapEffects
