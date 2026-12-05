module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaOpposingArcanaSimulations

open Fab FabCards.ROS FabTest.CruSimulationFixtures

private def fixtureHero : CardDef :=
  { id := ⟨"fixture-opposing-hero"⟩, front := { name := "Fixture hero", types := [.hero], life := some 30 } }

private def ally : CardDef :=
  { id := ⟨"fixture-opposing-ally"⟩
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 10 } }

private def earth : CardDef :=
  { id := ⟨"fixture-opposing-earth"⟩
    front := { name := "Fixture Earth", types := [.action], supertypes := [.talent .earth] } }

private def spell (name : String) (body : Effect) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.instant], playEffect := some { body } } }

private def gain := spell "Fixture positive life gain" (.prim (.gainLife .controller (.const 2)))
private def prior := spell "Fixture earlier opposing damage" (.prim (.dealDamage .arcane .opposingHero (.const 1)))
private def self := spell "Fixture earlier self damage" (.prim (.dealDamage .arcane .controller (.const 2)))

private def attack (cost : Nat) : CardDef :=
  let name := "Fixture attack at cost " ++ toString cost
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], power := some 2
      cost := some { actionPoints := 1, resources := cost } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨fixtureHero :: ally :: earth :: gain :: prior :: self :: cards⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 8 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def play (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.playCard id) :: passBoth)

private def verdance (card : CardDef) (threshold : Nat) (ownTurn ready targetHero accept : Bool) : Option Bool := do
  let s := board [card]
  let (s, own) ← placeCard { s with active := some (if ownTurn then payer else opponent) } payer .hero card
  let (s, rival) ← placeCard s opponent .hero fixtureHero
  let (s, friend) ← placeCard s opponent .permanent ally
  let s ← (List.replicate (threshold - 1) earth).foldlM
    (fun state earth => (placeCard state payer .banished earth).map Prod.fst) s
  let (s, last) ← placeCard s payer .banished earth
  let s := if ready then s else updateSingleObject s last (fun object => { object with faceDown := true })
  let (s, healing) ← placeInHand s payer gain
  let healed ← play s healing
  if !(ownTurn && ready) then return healed.pendingTriggers.isEmpty && healed.lifeOf payer == 32
  let [trigger] := healed.pendingTriggers | none
  let choosing ← runActions healed [act (.pickTriggerStart payer)]
  let target (id : ObjId) := act (.pickTrigger trigger.id none (some id))
  let chosen := if targetHero then rival else friend
  let stacked ← runActions choosing [target chosen]
  let offer ← runActions stacked passBoth
  let resolved ← runActions offer [act (.pickMay accept)]
  let expected := if accept then 1 else 0
  return !(legalActions choosing).contains (target own) && (legalActions choosing).contains (target rival) &&
    (legalActions choosing).contains (target friend) && healed.lifeOf payer == 32 &&
    resolved.lifeOf opponent == 30 - (if targetHero then expected else 0) &&
    (livingPermanent? resolved friend).any (fun (_, hp) => hp == 10 - (if targetHero then 0 else expected))

#guard [(ROS_013, 8), (ROS_014, 4)].all fun (hero, threshold) =>
  verdance hero threshold false true true true == some true &&
  verdance hero threshold true false true true == some true &&
  [false, true].all (fun target => [false, true].all fun accept =>
    verdance hero threshold true true target accept == some true)

private def burnUp (melded : Bool) : Option Bool := do
  let card := ROS_012_R
  let strike := attack 0
  let (s, _) ← placeCard (board [card, strike]) payer .hero fixtureHero
  let (s, rival) ← placeCard s opponent .hero fixtureHero
  let (s, casting) ← placeInHand s payer card
  let (s, attacker) ← placeInHand s payer strike
  let declared ← runActions s [act (.playCard casting false (if melded then .both else .left))]
  let aimed ← if melded then runActions declared [act (.pickObjectTarget rival)] else some declared
  let origin ← (aimed.zone .stack).head?
  let first ← runActions aimed passBoth
  let armed ← if melded then runActions first passBoth else some first
  let defending ← runActions armed (act (.playCard attacker) :: passBoth ++ passBoth)
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let resolved ← resolveSingleTrigger hit
  return (armed.poolOf payer).actionPoints == 4 && (if melded then first.delayedTriggers.isEmpty else true) &&
    armed.delayedTriggers.length == 1 && resolved.delayedTriggers.isEmpty &&
    resolved.lifeOf opponent == (if melded then 23 else 24) &&
    resolved.arcaneDamageThisTurn.any (fun damage => damage.source == origin && damage.amount == 4)

#guard burnUp false == some true
#guard burnUp true == some true

private def regrowth (targetHero earlierHit : Bool) : Option Bool := do
  let card := ROS_253_B
  let z := attack 0
  let one := attack 1
  let two := attack 2
  let (s, _) ← placeCard (board [card, z, one, two]) payer .hero fixtureHero
  let (s, rival) ← placeCard s opponent .hero fixtureHero
  let (s, friend) ← placeCard s opponent .permanent ally
  let (s, zeroId) ← placeCard s payer .graveyard z
  let (s, oneId) ← placeCard s payer .graveyard one
  let (s, twoId) ← placeCard s payer .graveyard two
  let (s, zap) ← placeInHand s payer self
  let (s, earlier) ← placeInHand s payer prior
  let (s, casting) ← placeInHand s payer card
  let ownDamage ← play s zap
  let ready ← if earlierHit then play ownDamage earlier else some ownDamage
  let first ← runActions ready
    ([act (.playCard casting false .both), act (.pickObjectTarget (if targetHero then rival else friend))] ++ passBoth)
  let result ← runActions first passBoth
  let bound := (if targetHero then 1 else 0) + (if earlierHit then 1 else 0)
  let pick (id : ObjId) := act (.pickShuffleCard (some id))
  let confirm := act (.pickShuffleCard none)
  let returned ← if bound == 0 then some result else
    runActions result [pick (if bound == 1 then zeroId else oneId), confirm]
  let expected := if bound == 1 then z.id else one.id
  let actual := (returned.zone (.player payer .hand)).any
    (fun id => (returned.cardDefOf? id).any (·.id == expected))
  return !(legalActions result).contains (pick twoId) && !(legalActions result).contains confirm &&
    (legalActions result).contains (pick oneId) == (bound == 2) &&
    actual == (bound != 0) && (returned.poolOf payer).actionPoints == 4

#guard [false, true].all fun targetHero => [false, true].all fun earlierHit =>
  regrowth targetHero earlierHit == some true

end FabTest.RosettaOpposingArcanaSimulations
