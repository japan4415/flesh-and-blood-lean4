module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.DigUpDinner

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (power : Int) : CardDef := {
  id := ⟨"Dig Up Dinner fixture " ++ toString power⟩
  front := { name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some power } }

private def nonAttack : CardDef := {
  id := ⟨"Dig Up Dinner fixture nonattack"⟩
  front := { name := "Fixture Non-Attack", types := [.action], power := some 7 } }

private def scenario (sample chooseEligible : Bool) : Option Bool := do
  let card := DTD.DTD_202_B
  let grave := Zone.player payer .graveyard
  let deck := Zone.player payer .deck
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, attack 6, attack 5, nonAttack]⟩
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 1 }
  let (s, eligible) ← placeCard s payer .graveyard (if chooseEligible || sample then attack 6 else attack 5)
  let (s, _) ← placeCard s payer .graveyard nonAttack
  let (s, _) ← if sample then placeCard s payer .graveyard (attack 5) else some (s, eligible)
  let (s, _) ← if sample then placeCard s payer .graveyard nonAttack else some (s, eligible)
  let (s, cast) ← placeInHand s payer card
  let (s, _) ← placeCard s payer .deck nonAttack
  let opened ← runActions s (⟨.player payer, .playCard cast⟩ :: passBoth)
  let processed ← if sample then do
    let .chanceEffect _ _ _ _ first :: _ := opened.pending | none
    if first.length != 4 then none else
    let firstPick ← runActions opened [⟨.chance, .pickMode (if chooseEligible then 3 else 0)⟩]
    let .chanceEffect _ _ _ _ second :: _ := firstPick.pending | none
    if second.length != 3 || firstPick.zone grave != s.zone grave then none else
    let secondPick ← runActions firstPick [⟨.chance, .pickMode 0⟩]
    let .chanceEffect _ _ _ _ final :: _ := secondPick.pending | none
    if final.length != 2 || secondPick.zone grave != s.zone grave then none else
    runActions secondPick [⟨.chance, .pickMode 0⟩]
   else some opened
  let result ← if chooseEligible then
    runActions processed [⟨.chance, .shuffleOrder (processed.zone deck).reverse⟩]
   else some processed
  let banished := result.zone (.player payer .banished)
  return card.wfBool && (processed.pending.head? == some (.chanceShuffle deck)) == chooseEligible &&
    processed.lifeOf payer == 20 && result.lifeOf payer == (if chooseEligible then 21 else 20) &&
    result.zone grave == (if chooseEligible then (s.zone grave).erase eligible else s.zone grave) &&
    (result.zone deck).length == (if chooseEligible then 2 else 1) &&
    banished.any (fun id => (result.cardDefOf? id).any (·.id == card.id)) &&
    (result.poolOf payer).actionPoints == 1

#guard [false, true].all fun sample =>
  [false, true].all fun chooseEligible => scenario sample chooseEligible == some true

end FabTest.DigUpDinner
