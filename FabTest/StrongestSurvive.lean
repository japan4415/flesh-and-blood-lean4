module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.StrongestSurvive

open Fab FabCards FabTest.CruSimulationFixtures

private def held (name : String) (power : Option Int := none) (defense : Int := 0) : CardDef :=
  let subtypes := if power.isSome then [Subtype.attack] else []
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes, power, defense := some defense } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 7, phase := .actionPhase
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 3 }

private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def attack (s : GameState) (card : CardDef) (defender : Option ObjId) : Option GameState := do
  let (s, fromHand) ← placeInHand s payer card
  let declared ← runActions s (⟨.player payer, .playCard fromHand⟩ :: passBoth ++ passBoth)
  runActions declared ((defender.toList.map (defend ∘ .defendCard)) ++ [defend .defendDone] ++ passBoth ++ passBoth)

private def exercise (card : CardDef) (power : Int) (block highPower reveal : Bool) : Option Bool := do
  let damage := power - (if block then 2 else 0)
  let stiff := held "Tied revealed power" (some damage)
  let upper := held "Optional reveal" (if highPower then some (damage + 1) else none)
  let guardCard := held "Defense modifier" none 2
  let hand := Zone.player opponent .hand
  let (s, shorter) ← placeInHand (board [card, stiff, upper, guardCard]) opponent stiff
  let (s, higher) ← placeInHand s opponent upper
  let (s, shield) ← placeInHand s opponent guardCard
  let hit ← attack s card (if block then some shield else none)
  let offer ← resolveSingleTrigger hit
  let pick (id : ObjId) : Action := defend (.pickShuffleCard (some id))
  let confirm := defend (.pickShuffleCard none)
  let available := legalActions offer
  let directDiscard := defend (.pickDiscardCard shorter)
  let passed ← if !highPower then some offer
    else if reveal then runActions offer [pick higher] else some offer
  let (next, events) ← if highPower then (step 64 passed confirm).toOption else some (passed, [])
  let success := highPower && reveal
  let done ← if success then some next else runActions next [directDiscard]
  let publiclyRevealed := events.filterMap fun
    | .revealed player id _ => if player == opponent then some id else none
    | _ => none
  return card.wfBool && hit.lifeOf opponent == 40 - damage && !available.contains (pick shorter) &&
    available.contains (pick higher) == highPower && available.contains confirm == highPower &&
    publiclyRevealed == (if success then [higher] else []) &&
    (done.zone hand).contains shorter == success && (done.zone hand).contains higher &&
    (done.zone (.player opponent .graveyard)).length == (if success then 0 else 1)

#guard [(SUP.SUP_135_R, 7), (SUP.SUP_136_Y, 6), (SUP.SUP_137_B, 5)].all fun (card, power) =>
  [false, true].all fun block => exercise card power block true true == some true &&
    exercise card power block true false == some true && exercise card power block false false == some true

private def noHit : Option Bool := do
  let card := SUP.SUP_137_B
  let shield := held "Five defense" none 5
  let (s, block) ← placeInHand (board [card, shield]) opponent shield
  let done ← attack s card (some block)
  return done.pendingTriggers.isEmpty && done.lifeOf opponent == 40

#guard noHit == some true

end FabTest.StrongestSurvive
