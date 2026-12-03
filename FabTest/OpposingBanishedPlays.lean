module

import FabCards.OUT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.OpposingBanishedPlays

open Fab FabCards FabTest.CruSimulationFixtures

private def sample : CardDef :=
  { id := ⟨"Fixture borrowed attack"⟩
    front := {
      name := "Fixture borrowed attack", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1, resources := 2 }, color := some .red, power := some 3,
      defense := some 3, keywords := [.goAgain] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, sample]⟩, turn := 6, active := some payer,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 6, resources := 6 }

private def controlsBorrowedCard (s : GameState) (id : ObjId) : Bool :=
  (s.obj? id).any (fun obj => obj.owner == opponent && obj.controller == payer) &&
    (s.characteristics id).any (·.controller == payer)

private def infiltrate : Option Bool := do
  let card := OUT.OUT_012_R
  let (s, unrelated) ← placeCard (board card) opponent .banished sample
  let (s, _) ← placeCard s opponent .deck sample
  let (s, id) ← placeInHand s payer card
  let attacking ← runActions s (act (.playCard id) :: passBoth)
  let hit ← runActions attacking
    (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let permitted ← resolveSingleTrigger hit
  let [borrowed, _] := permitted.zone (.player opponent .banished) | none
  let ready ← runActions permitted passBoth
  let previous ← ready.combat.bind CombatChain.activeLink?
  let source ← previous.attack
  let (closed, _) ← (advance 64 { ready with pending := [.combatStep .close source] } []).toOption
  let nextOpponentTurn := { closed with active := some opponent, turn := closed.turn + 1 }
  let nextOwnTurn := { closed with turn := closed.turn + 2 }
  let paid ← runActions closed [act (.playCard borrowed)]
  let [stacked] := paid.zone .stack | none
  let returnedToCombat ← runActions paid passBoth
  let link ← returnedToCombat.combat.bind CombatChain.activeLink?
  let onChain ← link.attack
  let (finished, _) ← (advance 64 { returnedToCombat with pending := [.combatStep .close onChain] } []).toOption
  return card.front.wfBool && borrowed != unrelated &&
    (legalActions closed).contains (act (.playCard borrowed)) &&
    !canPlayFromBanished permitted payer unrelated && !canPlayFromBanished permitted opponent borrowed &&
    canPlayFromBanished closed.finishTurnEffects payer borrowed &&
    canPlayFromBanished nextOpponentTurn.finishTurnEffects payer borrowed &&
    canPlayFromBanished nextOwnTurn payer borrowed && !canPlayFromBanished nextOwnTurn.finishTurnEffects payer borrowed &&
    controlsBorrowedCard paid stacked && controlsBorrowedCard returnedToCombat onChain && link.attacker == payer &&
    (paid.poolOf payer).resources + 2 == (closed.poolOf payer).resources &&
    (finished.zone (.player opponent .graveyard)).any (fun dead =>
      (finished.cardDefOf? dead).any (·.id == sample.id)) &&
    !(finished.zone (.player payer .graveyard)).any (fun dead => (finished.cardDefOf? dead).any (·.id == sample.id))

#guard infiltrate == some true

private def tome : Option Bool := do
  let card := PEN.PEN_277_Y
  let (s, unrelated) ← placeCard (board card) payer .banished sample
  let (s, _) ← placeCard s payer .deck sample
  let (s, _) ← placeCard s opponent .deck sample
  let (s, id) ← placeInHand s payer card
  let resolved ← runActions s (act (.playCard id) :: passBoth)
  let [ours, _] := resolved.zone (.player payer .banished) | none
  let [theirs] := resolved.zone (.player opponent .banished) | none
  let concealed := updateSingleObject resolved theirs Object.conceal
  return card.front.wfBool && ours != unrelated && !canPlayFromBanished resolved payer unrelated &&
    canPlayFromBanished resolved payer ours && canPlayFromBanished resolved payer theirs &&
    !canPlayFromBanished resolved opponent theirs && !canPlayFromBanished concealed payer theirs &&
    !canPlayFromBanished resolved.finishTurnEffects payer ours &&
    !canPlayFromBanished resolved.finishTurnEffects payer theirs

#guard tome == some true

private def tomeClockwise : Option Bool := do
  let card := PEN.PEN_277_Y
  let third : PlayerId := ⟨2⟩
  let s := { board card with
    config := { format := .upf, mode := .upf 3 }
    turnOrder := [third, payer, opponent] }
  let (s, _) ← placeCard (s.setLife third 40) third .deck sample
  let (s, _) ← placeCard s opponent .deck sample
  let (s, _) ← placeCard s payer .deck sample
  let (s, id) ← placeInHand s payer card
  let waiting ← runActions s [act (.playCard id), act .pass, ⟨.player opponent, .pass⟩]
  let (resolved, events) ← (step 64 waiting ⟨.player third, .pass⟩).toOption
  let order := events.filterMap fun
    | .banished owner _ false (some banisher) => if banisher == payer then some owner else none
    | _ => none
  return order == [payer, opponent, third] &&
    order.all (fun owner => (resolved.zone (.player owner .banished)).any (canPlayFromBanished resolved payer ·))

#guard tomeClockwise == some true

end FabTest.OpposingBanishedPlays
