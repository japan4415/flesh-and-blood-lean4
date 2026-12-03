module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.FifthFromTop

open Fab FabCards FabTest.CruSimulationFixtures

private def filler : CardDef :=
  { id := ⟨"fifth-position-fixture"⟩
    front := { name := "Fifth position fixture", types := [.action], pitch := some 3 } }

private def board (card : CardDef) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[card, filler, WTR.WTR_075]⟩, active := some payer,
    turn := 3, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((state.setLife payer 22).setLife opponent 22).setPool payer { actionPoints := 1 }

private def deck := Zone.player payer .deck
private def hand := Zone.player payer .hand
private def permanent := Zone.player payer .permanent
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def fillDeck (state : GameState) (count : Nat) : Option GameState :=
  (List.range count).foldlM (fun current _ => (placeCard current payer .deck filler).map Prod.fst) state

/-- Check the physical object ID changes while all other cards keep their order. -/
private def putFifth (before after : GameState) (picked : ObjId) : Bool :=
  let cards := before.zone deck
  let settled := after.zone deck
  let index := min 4 cards.length
  settled.length == cards.length + 1 && (after.locate picked).isNone &&
    (settled[index]?).any (fun inserted =>
      (after.obj? inserted).map (·.kind) == (before.obj? picked).map (·.kind) &&
      settled == cards.take index ++ inserted :: cards.drop index)

private def submerge (card : CardDef) (count : Nat) (fromArsenal : Bool) : Option Bool := do
  let (s, attack) ← placeCard (board card) payer (if fromArsenal then .arsenal else .hand) card
  let stocked ← fillDeck s count
  let (ready, payment) ← placeInHand stocked payer filler
  let play := act (.playCard attack)
  let announced ← runActions ready [play]
  let cancelled ← runActions announced [act .cancelPlay]
  let paid ← runActions announced [act (.pickHandCostCard payment)]
  let resolved ← runActions paid passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return card.wfBool && !(legalActions stocked).contains play &&
    (legalActions ready).contains play &&
    (legalActions announced).contains (act (.pickHandCostCard payment)) &&
    (legalActions cancelled).contains play && cancelled.zone deck == ready.zone deck &&
    cancelled.zone hand == ready.zone hand && cancelled.poolOf payer == ready.poolOf payer &&
    putFifth announced paid payment && paid.playRollback.isNone &&
    (paid.poolOf payer).actionPoints == 0 &&
    linkAttackPower resolved link == (card.front.power.getD 0).toNat

#guard [PEN.PEN_174_R, PEN.PEN_175_Y, PEN.PEN_176_B].all fun card =>
  [0, 3, 4, 6].all fun count => [false, true].all fun fromArsenal => submerge card count fromArsenal == some true

private def rumble (card : CardDef) (surges count : Nat) : Option Bool := do
  let (s, spell) ← placeInHand (board card) payer card
  let (s, payment) ← placeInHand s payer filler
  let stocked ← fillDeck s count
  let entered ← runActions stocked (act (.playCard spell) :: passBoth)
  let [aura] := entered.zone permanent | none
  let choosing ← resolveSingleTrigger entered
  let placed ← runActions choosing [act (.handToDeckPick payment)]
  let turn := { placed with turn := placed.turn + 2, pending := [.startPhaseWork payer] }
  let (waiting, _) ← (advance 64 turn []).toOption
  let [trigger] := waiting.pendingTriggers | none
  let done ← runActions waiting [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  return card.wfBool && choosing.zone deck == (stocked.zone deck).drop 1 &&
    (choosing.zone hand).length == (if count == 0 then 1 else 2) &&
    putFifth choosing placed payment && (placed.locate aura).isSome && (done.locate aura).isNone &&
    controlledPermanentCount done payer WTR.WTR_075.id == surges

#guard [(PEN.PEN_023_R, 3), (PEN.PEN_024_Y, 2), (PEN.PEN_025_B, 1)].all fun (card, surges) =>
  [0, 2, 5, 7].all fun count => rumble card surges count == some true

end FabTest.FifthFromTop
