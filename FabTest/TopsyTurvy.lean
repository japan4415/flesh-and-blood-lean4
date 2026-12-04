module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.TopsyTurvy

open Fab FabCards FabTest.CruSimulationFixtures

private def turvy := PEN.PEN_276
private def seek := MON.MON_251_R

private def filler (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], subtypes := [.attack], power := some 1 } }

private def first := filler "Topsy test first card"
private def second := filler "Topsy test second card"
private def untouched := filler "Topsy test untouched card"
private def payment := filler "Topsy test hand cost"

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def ready : Option (GameState × ObjId) := do
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[turvy, seek, first, second, untouched, payment]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  let s := ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 6 }
  placeCard s payer .head turvy

private def placements : Option Bool := do
  let (s, helmet) ← ready
  let (s, stay) ← placeCard s opponent .deck untouched
  let (s, beginning) ← placeCard s opponent .deck first
  let (s, hand) ← placeInHand s opponent payment
  let active ← runActions s (act (.activateAbility helmet 0) :: passBoth)
  let deck := Zone.player opponent .deck
  let place (pos : DeckPos) := Effect.prim (.moveCard (.declared hand) .deck pos false)
  let resolve (board : GameState) (body : Effect) :=
    (advance 64 { board with pending := Frame.run payer helmet false [] [body] :: board.pending } []).toOption
  let (looked, _) ← resolve active (.prim (.lookAtDeckTop (.seated opponent) .look))
  let (bottomed, _) ← resolve active (place .top)
  let (inserted, _) ← resolve active (place (.index 1))
  let (expired, _) ← resolve active.finishTurnEffects (place .top)
  return turvy.wfBool && turvy.front.keywords.contains (.arcaneBarrier 1) &&
    (active.locate helmet).isNone && looked.zone deck == [beginning, stay] &&
    (bottomed.zone deck).take 2 == [beginning, stay] &&
    ((bottomed.zone deck).getLast?.bind bottomed.cardDefOf?).any (·.id == payment.id) &&
    (inserted.zone deck).head? == some beginning && (inserted.zone deck).getLast? == some stay &&
    ((expired.zone deck).head?.bind expired.cardDefOf?).any (·.id == payment.id)

private def optAndCost : Option Bool := do
  let (s, helmet) ← ready
  let (s, stay) ← placeCard s payer .deck untouched
  let (s, later) ← placeCard s payer .deck second
  let (s, top) ← placeCard s payer .deck first
  let active ← runActions s (act (.activateAbility helmet 0) :: passBoth)
  let (looking, _) ← (advance 64 { active with pending := Frame.optStep payer 2 :: active.pending } []).toOption
  let switching ← runActions looking [act (.optPick true (some later))]
  let (opted, events) ← (step 64 switching (act (.optPick true))).toOption
  let (s, seekCard) ← placeInHand active payer seek
  let (s, cost) ← placeInHand s payer payment
  let paid ← runActions s [act (.playCard seekCard), act (.pickMay true), act (.pickHandCostCard cost)]
  let attacked ← runActions paid (passBoth ++ passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  let deck := Zone.player payer .deck
  return opted.zone deck == [stay, later, top] && events.contains (.opted payer 0 2) &&
    (paid.zone deck).take 3 == [top, later, stay] &&
    ((paid.zone deck).getLast?.bind paid.cardDefOf?).any (·.id == payment.id) &&
    linkHasKeyword attacked link .goAgain

#guard placements == some true
#guard optAndCost == some true

end FabTest.TopsyTurvy
