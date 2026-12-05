module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.BravoStarOfTheShow

open Fab FabCards FabTest.CruSimulationFixtures

private def bravo := EVR.EVR_017
private def hybrid : CardDef := {
  id := ⟨"Bravo Hybrid"⟩, front := {
    name := "Fixture Earth and Ice", types := [.action], supertypes := [.talent .earth, .talent .ice] } }
private def lightning : CardDef := {
  id := ⟨"Bravo Lightning"⟩, front := {
    name := "Fixture Lightning", types := [.action], supertypes := [.talent .lightning] } }
private def attack (cost : Nat) : CardDef := {
  id := ⟨"Bravo Attack " ++ toString cost⟩, front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 2,
    cost := some { actionPoints := 1, resources := cost } } }
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[bravo, hybrid, lightning, attack 2, attack 3]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def offer (s : GameState) (hero : ObjId) : Option GameState := do
  let [.triggered .onStartOfTurn _ _ _ effect] := bravo.front.abilities | none
  let (started, _) ← (advance 64 { s with
    pending := [.run payer hero false [] [effect.body], .priority payer 0] } []).toOption
  return started

private def reveal : Option (GameState × List Event) := do
  let (s, hero) ← placeCard board payer .hero bravo
  let (s, first) ← placeInHand s payer hybrid
  let (s, last) ← placeInHand s payer lightning
  let choosing ← offer s hero
  let one ← runActions choosing [act (.pickShuffleCard (some first))]
  let chosen ← runActions one [act (.pickShuffleCard (some last))]
  (step 64 chosen (act (.pickShuffleCard none))).toOption

private def offeredOnFullCoverage : Option Bool := do
  let (s, hero) ← placeCard board payer .hero bravo
  let (s, first) ← placeInHand s payer hybrid
  let unavailable ← offer s hero
  let (s, _) ← placeInHand s payer lightning
  let choosing ← offer s hero
  let incomplete ← runActions choosing [act (.pickShuffleCard (some first))]
  let (declined, events) ← (step 64 choosing (act (.pickShuffleCard none))).toOption
  return unavailable.pending == [.priority payer 0] && declined.activeEffects.isEmpty && events.isEmpty &&
    (step 64 incomplete (act (.pickShuffleCard none))).isOk == false

private def boost : Option Bool := do
  let (ready, events) ← reveal
  let (s, cheap) ← placeInHand ready payer (attack 2)
  let (s, expensive) ← placeInHand s payer (attack 3)
  let ordinary ← runActions s [act (.playCard cheap)]
  let enhanced ← runActions s [act (.playCard expensive)]
  let cheapLayer ← (ordinary.zone .stack).head?
  let expensiveLayer ← (enhanced.zone .stack).head?
  let first ← ordinary.layerMeta.get? cheapLayer.n
  let second ← enhanced.layerMeta.get? expensiveLayer.n
  return bravo.wfBool && events.countP (fun | .revealed .. => true | _ => false) == 2 &&
    first.attackPowerBonus == 0 && first.attackKeywords.isEmpty &&
    ordinary.activeEffects.length == 3 && enhanced.activeEffects.isEmpty &&
    second.attackPowerBonus == 2 && second.attackKeywords.contains .goAgain &&
    second.attackKeywords.contains .dominate

#guard offeredOnFullCoverage == some true
#guard boost == some true

end FabTest.BravoStarOfTheShow
