module

import FabCards.DTD
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.DtdLeviaForms

open Fab FabCards FabTest.CruSimulationFixtures

private def demiHero := DTD.DTD_164
private def original := MON.MON_120

private def debtCard : CardDef := {
  id := ⟨"Demi-hero Blood Debt fixture"⟩
  front := {
    name := "Demi-hero Blood Debt fixture", types := [.action], keywords := [.bloodDebt]
    cost := some { actionPoints := 1 } } }

private def ordinary : CardDef := {
  id := ⟨"Demi-hero deck fixture"⟩
  front := { name := "Demi-hero deck fixture", types := [.action] } }

private def board (life : Int) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[original, demiHero, debtCard, ordinary]⟩
    active := some payer, turn := 4, phase := .actionPhase
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer life).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def addDebts (state : GameState) (count : Nat) : Option GameState :=
  (List.range count).foldlM (fun s _ => (placeCard s payer .banished debtCard).map Prod.fst) state

private def becomeRedeemed : Option Bool := do
  let (s, old) ← placeCard (board 6) payer .hero original
  let (s, inventory) ← placeCard s payer .inventory demiHero
  let (s, held) ← placeInHand s payer debtCard
  let (s, _) ← placeCard s payer .banished ordinary
  let twelve ← addDebts s 12
  let thirteen ← addDebts twelve 1
  let activate := act (.activateAbility inventory 0 none)
  let paid ← runActions thirteen [activate]
  let done ← runActions paid passBoth
  let hero ← done.heroTargetObject? payer
  return demiHero.wfBool && !(legalActions twelve).contains activate &&
    paid.lifeOf payer == 6 && paid.heroTargetObject? payer == some old &&
    (paid.faceUpBanishedContents payer).isEmpty &&
    hero != old && (done.objectFace? hero).any (·.name == "Levia, Redeemed") &&
    done.lifeOf payer == 8 && done.lifeLostThisTurn == paid.lifeLostThisTurn &&
    (done.characteristics held).any (fun card => !card.keywords.contains .bloodDebt) &&
    (done.zone (.player payer .soul)).any (fun id => (done.cardDefOf? id).any (·.id == original.id)) &&
    (done.zone (.player payer .inventory)).isEmpty

private def endPhase (state : GameState) : Option GameState :=
  ((advance 96 { state with pending := [.endPhaseStart payer] } []).toOption).map Prod.fst

private def stackEndPhaseTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]

private def becomeConsumed : Option Bool := do
  let (s, old) ← placeCard (board 14) payer .hero original
  let (s, _) ← placeCard s payer .inventory demiHero
  let (s, alreadyBanished) ← placeCard s payer .banished debtCard
  let (s, secondDebt) ← placeCard s payer .banished debtCard
  let (s, deckCard) ← placeCard s payer .deck ordinary
  let (s, _) ← placeInHand s payer ordinary
  let debt ← endPhase s
  let pending := debt.pendingTriggers
  let firstLoss ← runActions debt (act (.pickTriggerStart payer) ::
    pending.map (fun trigger => act (.pickTrigger trigger.id)))
  let resolving ← stackEndPhaseTrigger firstLoss
  let afterBanishment ← runActions resolving [act (.pickMay true)]
  let hero ← afterBanishment.heroTargetObject? payer
  let hidden ← stackEndPhaseTrigger afterBanishment
  return pending.length == 2 && debt.lifeOf payer == 14 && firstLoss.lifeOf payer == 13 &&
    afterBanishment.lifeOf payer == 13 && hero != old &&
    (afterBanishment.objectFace? hero).any (·.name == "Blasmophet, Levia Consumed") &&
    canPlayFromBanished afterBanishment payer alreadyBanished &&
    (afterBanishment.locate deckCard).isNone &&
    (afterBanishment.faceUpBanishedContents payer).length == 3 &&
    hidden.faceUpBanishedContents payer == [secondDebt, alreadyBanished] &&
    (hidden.zone (.player payer .deck)).isEmpty

private def independentBloodDebt : Option Bool := do
  let (s, concealed) ← placeCard (board 14) payer .banished debtCard
  let (s, moved) ← placeCard s payer .banished debtCard
  let (s, initiallyHidden) ← placeCard s payer .banished debtCard
  let s := updateSingleObject s initiallyHidden (fun card => { card with faceDown := true })
  let opened ← endPhase s
  let hidden := updateSingleObject opened concealed (fun card => { card with faceDown := true })
  let (departed, _) ← moveObj hidden moved (.player payer .graveyard)
  let triggers := departed.pendingTriggers
  let settled ← runActions departed (act (.pickTriggerStart payer) ::
    triggers.map (fun trigger => act (.pickTrigger trigger.id)))
  return triggers.length == 2 && triggers.all (·.source != initiallyHidden) &&
    settled.lifeOf payer == 12

#guard independentBloodDebt == some true
#guard becomeRedeemed == some true
#guard becomeConsumed == some true

end FabTest.DtdLeviaForms
