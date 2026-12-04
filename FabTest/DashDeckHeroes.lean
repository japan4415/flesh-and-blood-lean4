module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.DashDeckHeroes

open Fab FabCards FabTest.CruSimulationFixtures

private def item (cost : Nat) : CardDef := {
  id := ⟨"Dash fixture item " ++ toString cost⟩,
  front := {
    name := "Test Item", types := [.action], subtypes := [.item],
    supertypes := [.class_ .mechanologist], cost := some { actionPoints := 1, resources := cost } } }

private def payment : CardDef := {
  id := ⟨"Dash fixture blue"⟩, front := { name := "Test Blue", types := [.action], pitch := some 3 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def deckPlay (hero : CardDef) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, payment, item 0, item 1, item 2]⟩,
    turn := 4, active := some opponent, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := (s.setLife payer 30).setLife opponent 30
  let (s, heroId) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s opponent .deck (item 0)
  let (s, second) ← placeCard s payer .deck (item 0)
  let (s, first) ← placeCard s payer .deck (item 1)
  let (s, pitch) ← placeInHand s payer payment
  let play := act (.playCard first true)
  let announce ← runActions s [play]
  let canceled ← runActions announce [act .cancelPlay]
  let paid ← runActions canceled [play, act (.pitchCard pitch)]
  let later := act (.playCard second true)
  let holding := { paid with
    layerMeta := paid.layerMeta.insert heroId.n { controller := payer, deckTopsAtResolution := [(payer, first)] }
    pending := [.finishResolve heroId] }
  let (expensive, costly) ← placeCard s payer .deck (item 2)
  return hero.wfBool && visibleDeckTopId? s payer == some first && (visibleDeckTopId? s opponent).isNone &&
    visibleDeckTopId? announce payer == none && visibleDeckTopId? canceled payer == some first &&
    visibleDeckTopId? paid payer == some second && (visibleDeckTopId? holding payer).isNone &&
    (legalActions s).contains play && !(legalActions s).contains (act (.playCard first)) &&
    !(legalActions s).contains later && !(legalActions paid).contains later &&
    !(legalActions expensive).contains (act (.playCard costly true)) &&
    (paid.poolOf payer).resources == 1 && (paid.poolOf payer).actionPoints == 0

#guard deckPlay EVO.EVO_001 == some true
#guard deckPlay EVO.EVO_002 == some true

end FabTest.DashDeckHeroes
