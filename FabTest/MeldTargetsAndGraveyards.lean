module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.MeldTargetsAndGraveyards

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"Meld targets hero fixture"⟩
  front := { name := "Meld targets hero", types := [.hero], life := some 40 } }

private def ally : CardDef := {
  id := ⟨"Meld targets ally fixture"⟩
  front := { name := "Meld targets ally", types := [.action], subtypes := [.ally], life := some 8 } }

private def action (cost : Nat) : CardDef := {
  id := ⟨s!"Meld graveyard action fixture {cost}"⟩
  front := { name := "Meld graveyard action", types := [.action], cost := some { resources := cost } } }

private def instant : CardDef := {
  id := ⟨"Meld graveyard instant fixture"⟩
  front := { name := "Meld graveyard instant", types := [.instant], cost := some {} } }

private def aura : CardDef := {
  id := ⟨"Meld graveyard aura fixture"⟩
  front := { name := "Meld graveyard aura", types := [.action], subtypes := [.aura], cost := some {} } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, hero, ally, action 0, action 1, instant, aura]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 5, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def comet (rightToAlly leftToAlly removeAlly : Bool) : Option Bool := do
  let card := ROS.ROS_024_R
  let (s, casting) ← placeInHand (board card) payer card
  let (s, theirHero) ← placeCard s opponent .hero hero
  let (s, theirAlly) ← placeCard s opponent .permanent ally
  let target (toAlly : Bool) := act (.pickObjectTarget (if toAlly then theirAlly else theirHero))
  let paid ← runActions s [act (.playCard casting false .both), target rightToAlly, target leftToAlly]
  let ready := if removeAlly then (execPrim paid opponent theirAlly [] (.destroy .self_)).1 else paid
  let first ← runActions ready passBoth
  let fails := removeAlly && rightToAlly && leftToAlly
  let done ← if fails then some first else runActions first passBoth
  let health (s : GameState) := (s.obj? theirAlly).map (fun obj => obj.life.getD 8)
  return card.wfBool && (paid.poolOf payer).resources == 1 &&
    (first.zone .stack).isEmpty == fails &&
    first.lifeOf opponent == (if rightToAlly then 40 else 39) &&
    done.lifeOf opponent == 40 - (if rightToAlly then 0 else 1) - (if leftToAlly then 0 else 5) &&
    (if removeAlly then (health done).isNone
     else health done == some (8 - (if rightToAlly then 1 else 0) - (if leftToAlly then 5 else 0))) &&
    (done.zone .stack).isEmpty

#guard comet false false false == some true
#guard comet false true false == some true
#guard comet true false true == some true
#guard comet false true true == some true
#guard comet true true true == some true

private def everbloom : Option Bool := do
  let card := SEA.SEA_258_B
  let (s, casting) ← placeInHand (board card) payer card
  let (s, eligible) ← placeCard s opponent .graveyard (action 0)
  let (s, excluded) ← placeCard s payer .graveyard (action 1)
  let first ← runActions s (act (.playCard casting false .both) :: passBoth)
  let done ← runActions first passBoth
  let bottom ← (done.zone (.player opponent .deck)).getLast?
  return card.wfBool && first.lifeOf payer == 41 && (first.poolOf payer).actionPoints == 0 &&
    first.locate eligible == some (.player opponent .graveyard) &&
    done.locate excluded == some (.player payer .graveyard) && done.locate eligible == none &&
    (done.cardDefOf? bottom).any (·.id == (action 0).id) && (done.poolOf payer).actionPoints == 1

#guard everbloom == some true

private def consign : Option Bool := do
  let card := SEA.SEA_259_Y
  let (s, casting) ← placeInHand (board card) payer card
  let (s, theirHero) ← placeCard s opponent .hero hero
  let (s, theirAlly) ← placeCard s opponent .permanent ally
  let (s, first) ← placeCard s opponent .graveyard instant
  let (s, second) ← placeCard s payer .graveyard aura
  let (s, wrong) ← placeCard s opponent .graveyard (action 0)
  let (s, _) ← placeCard s payer .graveyard instant
  let prior : ArcaneDamage := {
    controller := payer, source := casting, target := opponent, amount := 1, permanentTarget := some theirAlly }
  let s := { s with arcaneDamageThisTurn := [prior] }
  let shocked ← runActions s ([act (.playCard casting false .both), act (.pickObjectTarget theirHero)] ++ passBoth)
  let selection ← runActions shocked passBoth
  let pick (id : Option ObjId) := act (.pickShuffleCard id)
  let done ← runActions selection [pick (some first), pick (some second), pick none]
  return card.wfBool && shocked.lifeOf opponent == 39 &&
    (legalActions selection).contains (pick (some first)) && (legalActions selection).contains (pick (some second)) &&
    !(legalActions selection).contains (pick (some wrong)) && !(legalActions selection).contains (pick none) &&
    (done.zone (.player opponent .banished)).length == 1 && (done.zone (.player payer .banished)).length == 1 &&
    done.locate wrong == some (.player opponent .graveyard)

#guard consign == some true

end FabTest.MeldTargetsAndGraveyards
