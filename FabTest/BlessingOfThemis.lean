module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.BlessingOfThemis

open Fab FabCards FabTest.CruSimulationFixtures

private def blessing := PEN.PEN_182_Y

private def splitCard : CardDef := {
  id := ⟨"Themis split fixture"⟩
  front := { name := "Fixture Left", types := [.instant], cost := some {} }
  splitRight := some { name := "Fixture Right", types := [.instant], cost := some {} } }

private def unrelated : CardDef := {
  id := ⟨"Themis unrelated fixture"⟩
  front := { name := "Other Card", types := [.action] } }

private def banishSpell : CardDef := {
  id := ⟨"Themis banish fixture"⟩
  front := {
    name := "Fixture Banish", types := [.instant], cost := some {},
    playEffect := some { body := .prim (.banishTopDeck .controller 1 false) } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[blessing, splitCard, unrelated, banishSpell]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def fixture : Option Bool := do
  let (s, first) ← placeCard board payer .banished splitCard
  let (s, second) ← placeCard s opponent .banished splitCard
  let (s, other) ← placeCard s opponent .banished unrelated
  let (s, _) ← placeCard s payer .deck splitCard
  let (s, spell) ← placeInHand s payer banishSpell
  let (s, card) ← placeInHand s payer blessing
  let entered ← runActions s (act (.playCard card) :: passBoth)
  let naming ← resolveSingleTrigger entered
  let choice := (knownCardNames naming).idxOf "Fixture Right"
  let named ← runActions naming [act (.pickMode choice)]
  let [field] := named.zone (.player payer .permanent) | none
  let firstHidden := (named.obj? first).any (·.faceDown)
  let secondHidden := (named.obj? second).any (·.faceDown)
  let exposed ← runActions named (act (.playCard spell) :: passBoth)
  let [fresh] := (exposed.zone (.player payer .banished)).filter (· != first) | none
  let next ← resolveSingleTrigger exposed
  let (starting, _) ← (advance 64 { next with pending := [.startPhaseWork payer] } []).toOption
  let [trigger] := starting.pendingTriggers | none
  let restored ← runActions starting [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  return blessing.wfBool && firstHidden && secondHidden && (named.obj? other).any (!·.faceDown) &&
    chosenChainCardName named field == some "Fixture Right" &&
    (exposed.obj? fresh).any (!·.faceDown) && (next.obj? fresh).any (·.faceDown) &&
    (restored.zone (.player payer .soul)).any (fun id => (restored.cardDefOf? id).any (·.id == blessing.id))

#guard fixture == some true

end FabTest.BlessingOfThemis
