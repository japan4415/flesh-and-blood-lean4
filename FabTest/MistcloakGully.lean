module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistcloakGully

open Fab FabCards FabTest.CruSimulationFixtures

private def gully := MST.MST_000
private def strike : CardDef := {
  id := ⟨"Gully Attack"⟩, front := {
    name := "Gully Attack", types := [.action], subtypes := [.attack],
    cost := some { actionPoints := 1 }, power := some 4, defense := some 3 } }

private def blue : CardDef := {
  id := ⟨"Gully Blue"⟩, front := {
    name := "Gully Blue", types := [.action], color := some .blue,
    pitch := some 3, cost := some { actionPoints := 1 }, defense := some 3 } }

private def instant : CardDef := {
  id := ⟨"Gully Instant"⟩, front := {
    name := "Gully Instant", types := [.instant], color := some .blue,
    pitch := some 3, cost := some { resources := 1 } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[gully, strike, blue, instant]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def defend (a : ActionKind) : Action := ⟨.player opponent, a⟩

private def attackPower (s : GameState) (id : ObjId) : Option Int :=
  (s.characteristics id).bind (·.power)

private def firstTarget : Option Bool := do
  let (s, landmark) ← placeCard board opponent .permanent gully
  let (s, first) ← placeInHand s payer strike
  let (s, second) ← placeInHand s payer strike
  let pending ← runActions s [act (.playCard first)]
  let layer ← (pending.zone .stack).head?
  let attacking ← runActions pending (passBoth ++ passBoth)
  let firstLink ← attacking.combat.bind CombatChain.activeLink?
  let (removed, _) ← moveObj attacking landmark (.player opponent .graveyard) .top false
  let resolved ← runActions attacking ([defend .defendDone] ++ passBoth ++ passBoth ++ passBoth)
  let next ← runActions resolved [act (.playCard second)]
  let secondLayer ← (next.zone .stack).head?
  return gully.wfBool && attackPower pending layer == some 3 &&
    pending.firstAttacksTargetingThisTurn.lookup opponent == some layer &&
    linkAttackPower attacking firstLink == 3 && linkAttackPower removed firstLink == 4 &&
    attackPower next secondLayer == some 4

private def endPhase (s : GameState) (turnPlayer : PlayerId) : Option GameState := do
  let (starting, _) ← (advance 64 { s with
    active := some turnPlayer
    pending := [.endPhaseStart turnPlayer] } []).toOption
  let [trigger] := starting.pendingTriggers | none
  runActions starting [⟨.player turnPlayer, .pickTriggerStart trigger.controller⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩]

private def endCheck (pitch play block : Bool) : Option Bool := do
  let (s, card) ← placeInHand board payer gully
  let entered ← runActions s (act (.playCard card) :: passBoth)
  let state := { entered with
    pitchedCardFacesThisTurn := if pitch then [(payer, blue.front)] else []
    cardColorsPlayedThisTurn := if play then [(payer, .blue, ⟨90⟩)] else []
    defendedCardColorsThisTurn := if block then [(payer, .blue)] else [] }
  let finished ← endPhase state opponent
  let stillThere := (finished.zone (.player payer .permanent)).any (fun id =>
    (finished.cardDefOf? id).any (·.id == gully.id))
  let flipped := (finished.zone (.player payer .hand)).any (fun id =>
    (finished.objectFace? id).any (fun face => face.hasSubtype .chi && face.pitchAsset == .chi))
  return (entered.zone (.player payer .permanent)).length == 1 &&
    stillThere == ((pitch || play || block) && !(pitch && play && block)) && flipped == (pitch && play && block)

private def liveHistory : Option Bool := do
  let (s, _) ← placeCard board opponent .permanent gully
  let (s, attack) ← placeInHand s payer strike
  let (s, block) ← placeInHand s opponent blue
  let (s, fuel) ← placeInHand s opponent blue
  let (s, spell) ← placeInHand s opponent instant
  let attacking ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let defending ← runActions attacking [defend (.defendCard block), defend .defendDone, act .pass]
  let paid ← runActions defending [defend (.playCard spell), defend (.pitchCard fuel)]
  let resolved ← runActions paid passBoth.reverse
  let finished ← endPhase resolved payer
  return paid.defendedCardColorsThisTurn.contains (opponent, .blue) &&
    paid.pitchedMatchingThisTurn opponent { color := some .blue } &&
    paid.cardColorsPlayedThisTurn.any (fun (p, color, _) => p == opponent && color == .blue) &&
    (finished.zone (.player opponent .hand)).any (fun id =>
      (finished.objectFace? id).any (·.hasSubtype .chi))

#guard firstTarget == some true
#guard endCheck false false false == some true
#guard endCheck true false false == some true
#guard endCheck false true false == some true
#guard endCheck false false true == some true
#guard endCheck true true false == some true
#guard endCheck true false true == some true
#guard endCheck false true true == some true
#guard endCheck true true true == some true
#guard liveHistory == some true

end FabTest.MistcloakGully
