module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprChannelBleakExpanse

open Fab FabCards FabTest.CruSimulationFixtures

private def fixture : CardDef := {
  id := ⟨"Bleak fixture"⟩
  front := {
    name := "Bleak Fixture", types := [.action], subtypes := [.attack]
    power := some 4, cost := some { actionPoints := 1 } } }

private def revealCost (optional : Bool) : CardDef :=
  { fixture with
    id := ⟨if optional then "Bleak Optional" else "Bleak Required"⟩
    front := { fixture.front with
      types := [.instant], subtypes := [], cost := some {}
      playEffect := some { extraCosts := [{ cost := .revealHandCard .any, optional }] } } }

private def scenario : Option Bool := do
  let channel := UPR.UPR_138_B
  let required := revealCost false
  let optional := revealCost true
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[channel, fixture, required, optional]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let setup := ((setup.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 1 }
  let (setup, aura) ← placeInHand setup payer channel
  let (setup, mandatory) ← placeInHand setup payer required
  let (setup, voluntary) ← placeInHand setup payer optional
  let (setup, _) ← placeInHand setup payer fixture
  let (setup, first) ← placeCard setup payer .deck fixture
  let (setup, second) ← placeCard setup opponent .deck fixture
  let cast ← runActions setup (⟨.player payer, .playCard aura⟩ :: passBoth)
  let draw := Effect.prim (.draw .controller (.const 1))
  let search := Effect.prim (.searchDeck .controller { nameIn := ["Bleak Fixture"] } (some 1) .hand true none)
  let (blocked, events) ← (advance 64 { cast with pending := [
    .run payer aura false [] [draw, .prim (.draw .opposingHero (.const 1)),
      .prim (.revealHand .controller), .prim (.revealTopToHandIf .controller .any), search],
    .priority payer 0] } []).toOption
  let offered ← runActions cast [⟨.player payer, .playCard voluntary⟩]
  let (rulesDraw, _) := drawOne cast payer
  return channel.wfBool && cast.drawRevealSearchProhibited &&
    (cast.poolOf payer).actionPoints == 1 && !canPlayCard cast payer mandatory &&
    (match offered.pending with | .priority .. :: _ => true | _ => false) &&
    events.isEmpty && blocked.zone (.player payer .deck) == [first] &&
    blocked.zone (.player opponent .deck) == [second] &&
    (match blocked.pending with | .chanceShuffle (.player owner .deck) :: _ => owner == payer | _ => false) &&
    (rulesDraw.zone (.player payer .deck)).isEmpty

#guard scenario == some true

end FabTest.UprChannelBleakExpanse
