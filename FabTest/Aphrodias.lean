module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.Aphrodias

open Fab FabCards FabTest.CruSimulationFixtures

private def orb := OMN.OMN_003
private def hero : CardDef := {
  id := ⟨"Aphrodias Fixture Hero"⟩, front := {
    name := "Fixture Hero", types := [.hero], life := some 30, intellect := some 4 } }
private def aura : CardDef := {
  id := ⟨"Aphrodias Fixture Aura"⟩, front := {
    name := "Fixture Aura", types := [.action], subtypes := [.aura] } }

private def aphrodias : Option Bool := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[orb, hero, aura]⟩, active := some payer, turn := 5
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { resources := 1 }
  let (s, _) ← placeCard s payer .hero hero
  let (s, target) ← placeCard s opponent .hero hero
  let (s, weapon) ← placeCard s payer .weapon orb
  let (s, late) ← placeCard s payer .permanent aura
  let addedAfter := updateSingleObject s late (·.addCounterVal OMN.holoCounter 1)
  let (withOther, rival) ← addObject addedAfter (.player opponent .permanent) {
    kind := .token aura.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩
    extraCounters := [("holo", 1)] }
  let stolen := updateSingleObject withOther rival (fun object => { object with controller := payer })
  let (s, waiting) ← placeCard stolen payer .banished aura
  let enter := Effect.prim (.putCrankPermanent waiting payer (some OMN.holoCounter))
  let (entered, _) ← (advance 64 { s with pending := [.run payer weapon false [] [enter], .priority payer 0] } []).toOption
  let loaded ← (entered.zone (.player payer .permanent)).find? (· != late)
  let transferred := updateSingleObject entered loaded (fun object => { object with controller := opponent })
  let use : Action := ⟨.player payer, .activateAbility weapon 0 (some target)⟩
  let announced ← runActions transferred [use]
  let finished ← runActions announced passBoth
  return orb.wfBool && !(legalActions addedAfter).contains use && !(legalActions stolen).contains use &&
    stolen.holoAuraEnteredThisTurn == [opponent] && transferred.holoAuraEnteredThisTurn.contains payer &&
    (legalActions transferred).contains use && (announced.obj? weapon).any (·.tapped) &&
    (announced.poolOf payer).resources == 0 && finished.lifeOf opponent == 28

#guard aphrodias == some true

end FabTest.Aphrodias
