module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.VynnsetHeroes

open Fab FabCards FabTest.CruSimulationFixtures

private def actionCard (shadow : Bool) : CardDef :=
  { id := ⟨if shadow then "Vynnset Shadow Fixture" else "Vynnset Generic Fixture"⟩, front := {
      name := "Fixture Action", types := [.action], cost := some { actionPoints := 1 }
      supertypes := if shadow then [.talent .shadow] else [.generic]
      playEffect := some { body := .nop } } }

private def ward : CardDef :=
  { id := ⟨"Vynnset Ward Fixture"⟩, front := {
      name := "Fixture Ward", types := [.equipment], subtypes := [.head], keywords := [.ward 1] } }

private def board (hero : CardDef) : Option GameState := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, actionCard true, actionCard false, ARC.ARC_112, ward]⟩
    active := some payer, phase := .actionPhase, turn := 4, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 4 }
  (placeCard s payer .hero hero).map Prod.fst

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def start (hero : CardDef) (withCard : Bool) : Option Bool := do
  let s ← board hero
  let (s, hand) ← if withCard then (placeInHand s payer (actionCard false)).map (fun (state, id) => (state, some id))
    else some (s, none)
  let start ← (advance 64 { s with pending := [.startPhaseWork payer, .priority payer 0] } []).toOption.map Prod.fst
  let [trigger] := start.pendingTriggers | none
  let selection ← runActions start [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let finished ← match hand with
    | none => some selection
    | some card => do
      let chosen ← runActions selection [act (.pickShuffleCard (some card))]
      match chosen.pending with
      | .chooseShuffleCards .. :: _ => runActions chosen [act (.pickShuffleCard none)]
      | _ => some chosen
  return hero.wfBool &&
    (finished.zone (.player payer .hand)).isEmpty &&
    (finished.zone (.player payer .banished)).length == (if withCard then 1 else 0) &&
    (controlledRunechants finished payer).length == (if withCard then 1 else 0) &&
    (hand.isNone || !(legalFrameActions selection).contains (act (.pickShuffleCard none)))

private def playShadow (s : GameState) (accept : Bool) : Option GameState := do
  let (withCard, held) ← placeInHand s payer (actionCard true)
  let played ← runActions withCard [act (.playCard held)]
  let offered ← resolveSingleTrigger played
  let accepted ← runActions offered [act (.pickMay accept)]
  runActions accepted passBoth

private def damageWithRunechant (s : GameState) : Option GameState := do
  let withToken := createTokens s payer ARC.ARC_112.id 1
  let [token] := controlledRunechants withToken payer | none
  let [.triggered _ _ _ _ printed] := ARC.ARC_112.front.abilities | none
  let effect ← printed.body.bindHeroTarget opponent
  let resolving := { withToken with pending := [.run payer token false [] [effect], .priority payer 0] }
  (advance 64 resolving []).toOption.map Prod.fst

private def stopsPrevention (hero : CardDef) (accept : Bool) : Option Bool := do
  let s ← board hero
  let (withGeneric, held) ← placeInHand s payer (actionCard false)
  let generic ← runActions withGeneric (act (.playCard held) :: passBoth)
  let first ← playShadow generic accept
  let second ← playShadow first accept
  let (warded, _) ← placeCard second opponent .head ward
  let hit ← damageWithRunechant warded
  let (wardedAgain, _) ← placeCard hit opponent .head ward
  let later ← damageWithRunechant wardedAgain
  return generic.pendingTriggers.isEmpty && (controlledRunechants later payer).isEmpty &&
    second.lifeOf payer == (if accept then 18 else 20) &&
    hit.lifeOf opponent == (if accept then 19 else 20) &&
    later.lifeOf opponent == hit.lifeOf opponent &&
    !(hit.activeEffects.any (·.op == .nextRunechantDamageUnpreventable))

#guard [DTD.DTD_133, DTD.DTD_134].all fun hero =>
  [false, true].all fun condition => start hero condition == some true && stopsPrevention hero condition == some true

end FabTest.VynnsetHeroes
