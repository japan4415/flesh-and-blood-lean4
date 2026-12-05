module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenChooseBoth

open Fab FabCards FabTest.CruSimulationFixtures

private def item : CardDef := {
  id := ⟨"Choose both item"⟩, front := { name := "Fixture Item", types := [.token], subtypes := [.item] } }

private def aura : CardDef := {
  id := ⟨"Choose both aura"⟩
  front := {
    name := "Fixture Aura", types := [.token], subtypes := [.aura], color := some .blue
    keywords := [.ward 1] } }

private def instant : CardDef := {
  id := ⟨"Choose both instant"⟩
  front := { name := "Fixture Instant", types := [.instant], color := some .blue, cost := some {} } }

private def yellow : CardDef := {
  id := ⟨"Choose both yellow"⟩
  front := { name := "Fixture Yellow", types := [.action], color := some .yellow, cost := some {} } }

private def chi : CardDef := {
  id := ⟨"Choose both chi"⟩
  front := { name := "Inner Chi", types := [.resource], subtypes := [.chi] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 3
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 30).setLife opponent 30

private def token (s : GameState) (p : PlayerId) (card : CardDef) : Option (GameState × ObjId) :=
  addObject s (.player p .permanent) {
    kind := .token card.id, owner := p, controller := p, timestamp := ⟨0⟩
    plusPowerCounters := 2, minusDefenseCounters := 1, extraCounters := [("steam", 2), ("verse", 3)] }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def target (id : ObjId) : Action := act (.pickObjectTarget id)
private def chooseBoth (card : ObjId) : List Action := [act (.playCard card), act (.pickMode 2)]

private def counters (s : GameState) (id : ObjId) : List Nat :=
  (s.obj? id).toList.flatMap fun obj =>
    [.plusOnePower, .minusOneDefense, .steam, .named "verse"].map obj.counterCount

private def clearTokens : Option Bool := do
  let card := PEN.PEN_328_B
  let (s, source) ← placeInHand (board [card, item, aura]) payer card
  let (s, first) ← token s payer item
  let (s, second) ← token s opponent aura
  let ready ← runActions s (chooseBoth source)
  let selected ← runActions ready [target first]
  let queued ← runActions selected [target second]
  let resolved ← runActions queued passBoth
  return card.wfBool && (legalActions ready).contains (target first) &&
    !(legalActions ready).contains (target second) && (legalActions selected).contains (target second) &&
    counters resolved first == [0, 0, 0, 0] && counters resolved second == [0, 0, 0, 0]

private def unavailableModes : Option Bool := do
  let card := PEN.PEN_328_B
  let (s, source) ← placeInHand (board [card, aura]) payer card
  let (s, _) ← token s opponent aura
  let choosing ← runActions s [act (.playCard source)]
  let actions := legalActions choosing
  return !(actions.contains (act (.pickMode 0))) && actions.contains (act (.pickMode 1)) &&
    !(actions.contains (act (.pickMode 2)))

private def pilferWithInvalidInstant : Option Bool := do
  let card := PEN.PEN_329_B
  let (s, source) ← placeInHand (board [card, instant, yellow]) payer card
  let (s, first) ← placeCard s opponent .graveyard instant
  let (s, second) ← placeCard s opponent .graveyard yellow
  let (s, own) ← placeCard s payer .graveyard instant
  let choosing ← runActions s (chooseBoth source)
  let stacked ← runActions choosing [target first, target second]
  let (moved, _) ← moveObj stacked first (.player opponent .hand) .top false
  let resolved ← runActions moved passBoth
  let ids := resolved.zone (.player opponent .banished)
  return card.wfBool && !(legalActions choosing).contains (target own) &&
    ids.length == 1 && ids.any (fun id => (resolved.cardDefOf? id).any (·.id == yellow.id)) &&
    resolved.locate own == some (.player payer .graveyard)

private def waxBoth (removeAura takeChi : Bool) : Option Bool := do
  let card := PEN.PEN_263_B
  let (s, source) ← placeInHand (board [card, aura, chi, instant]) payer card
  let (s, permanent) ← token s payer aura
  let (s, matchId) ← placeCard s payer .deck chi
  let (s, other) ← placeCard s payer .deck instant
  let stacked ← runActions s (chooseBoth source ++ [target permanent, target permanent])
  let current ← if removeAura then
      (moveObj stacked permanent (.player payer .graveyard) .top false).map Prod.fst
    else some stacked
  let searching ← runActions current passBoth
  let selection := if takeChi then [act (.pickShuffleCard (some matchId))] else []
  let shuffling ← runActions searching (selection ++ [act (.pickShuffleCard none)])
  let deck := Zone.player payer .deck
  let shuffled ← runActions shuffling [⟨.chance, .shuffleOrder [other, matchId]⟩]
  return card.wfBool && (legalActions searching).contains (act (.pickShuffleCard (some matchId))) &&
    !(legalActions searching).contains (act (.pickShuffleCard (some other))) &&
    shuffling.pending.head? == some (.chanceShuffle deck) &&
    (shuffled.zone deck).head? == some (if takeChi then matchId else other) &&
    (if removeAura then (shuffled.locate permanent).isNone else counters shuffled permanent == [4, 1, 2, 3])

#guard clearTokens == some true
#guard unavailableModes == some true
#guard pilferWithInvalidInstant == some true
#guard waxBoth false true == some true
#guard waxBoth true false == some true

end FabTest.PenChooseBoth
