module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.GoreBelching

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (power : Int) : CardDef := {
  id := ⟨"Gore Belching fixture attack " ++ toString power⟩
  front := { name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some power } }

private def instant : CardDef := {
  id := ⟨"Gore Belching fixture instant"⟩
  front := { name := "Fixture Instant", types := [.instant] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (findAttack : Bool) : Option Bool := do
  let card := OUT.OUT_186_R
  let selected := if findAttack then attack 3 else instant
  let bottom := if findAttack then attack 5 else instant
  let deck := Zone.player payer .deck
  let banished := Zone.player payer .banished
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, instant, attack 3, attack 5]⟩
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, lower) ← placeCard s payer .deck bottom
  let (s, middle) ← placeCard s payer .deck selected
  let (s, top) ← placeCard s payer .deck instant
  let (s, incoming) ← placeInHand s payer card
  let attacked ← runActions s (act (.playCard incoming) :: passBoth)
  let [trigger] := attacked.pendingTriggers | none
  let resolving ← runActions attacked [act (.pickTriggerStart payer), act (.pickTrigger trigger.id), act .pass]
  let (awaiting, events) ← (step 64 resolving ⟨.player opponent, .pass⟩).toOption
  let reveals := events.filterMap fun
    | .revealed player id _ => if player == payer then some id else none
    | _ => none
  let expectedOrder := if findAttack then [lower, top] else [lower, middle, top]
  let shuffled ← runActions awaiting [⟨.chance, .shuffleOrder expectedOrder⟩]
  return card.wfBool && reveals == (if findAttack then [top, middle] else [top, middle, lower]) &&
    activeAttackPower? awaiting == some (if findAttack then 4 else 0) &&
    awaiting.pending.head? == some (.chanceShuffle deck) && shuffled.zone deck == expectedOrder &&
    (if findAttack then
      (shuffled.zone banished).any fun id =>
        (shuffled.cardDefOf? id).any (·.id == selected.id) && (shuffled.obj? id).any (! ·.faceDown)
     else (shuffled.zone banished).isEmpty)

#guard scenario true == some true
#guard scenario false == some true

end FabTest.GoreBelching
