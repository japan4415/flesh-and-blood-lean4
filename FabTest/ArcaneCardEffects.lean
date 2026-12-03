module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArcaneCardEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def spell : CardDef :=
  { id := ⟨"Fixture arcane action"⟩
    front := {
      name := "Fixture arcane action", types := [.action], cost := some { actionPoints := 1 },
      playEffect := some { body := .prim (.dealDamage .arcane (.seated opponent) (.const 3)) } } }

private def filler : CardDef :=
  { id := ⟨"Fixture action without damage"⟩
    front := {
      name := "Fixture action without damage", types := [.action],
      cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def staff : CardDef :=
  { id := ⟨"Fixture Conduit staff"⟩
    front := {
      name := "Fixture Conduit staff", types := [.weapon], subtypes := [.staff],
      abilities := [.activated .instant false {} [] none false {
        body := .prim (.dealDamage .arcane (.seated opponent) (.const 1)) }] } }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[spell, filler, staff, UPR.UPR_125, SEA.SEA_261_B]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 3, actionPoints := 3 }

private def delayedConduit (s : GameState) : Bool :=
  s.activeEffects.any (·.op == .nextArcaneCardDestroysFrozenArsenal)

private def conduit (prevented : Bool) : Option Bool := do
  let (s, frozen) ← placeCard board opponent .arsenal filler
  let s := updateSingleObject s frozen fun obj => { obj with faceDown := true }
  let s := (execPrim s payer frozen [] (.freezeChosenObject frozen)).1
  let (s, wand) ← placeCard s payer .weapon staff
  let (s, source) ← placeCard s payer .arms UPR.UPR_125
  let (s, nonArcane) ← placeInHand s payer filler
  let (s, arcane) ← placeInHand s payer spell
  let (s, other) ← placeInHand s payer spell
  let installed ← runActions s (act payer (.activateAbility source 0) :: passBoth)
  let activation ← runActions installed (act payer (.activateAbility wand 0) :: passBoth)
  let played ← runActions activation (act payer (.playCard nonArcane) :: passBoth)
  let guarded := if prevented then
    (execPrim played opponent frozen [] (.preventNextDamage .controller (.const 3) .thisTurn)).1 else played
  let struck ← runActions guarded (act payer (.playCard arcane) :: passBoth)
  let resolved ← if prevented then some struck else resolveSingleTrigger struck
  let finished ← runActions resolved (act payer (.playCard other) :: passBoth)
  return UPR.UPR_125.front.wfBool && installed.locate source == none &&
    delayedConduit installed && delayedConduit activation && delayedConduit played &&
    activation.lifeOf opponent == 29 && !delayedConduit struck &&
    struck.locate frozen == some (.player opponent .arsenal) &&
    (finished.locate frozen).isSome == prevented && finished.pendingTriggers.isEmpty

#guard conduit false == some true && conduit true == some true

private def compliance (restrict : Bool) : Option Bool := do
  let (s, card) ← placeInHand board payer spell
  let (s, answer) ← placeInHand s opponent SEA.SEA_261_B
  let prepared := (execPrim s payer card [] (.amp .controller 2)).1
  let bonus : ContinuousEffect := {
    id := prepared.nextTimestamp, source := card, controller := payer, target := .player payer,
    op := .addToNextArcaneCard 2, duration := .thisTurn, timestamp := ⟨prepared.nextTimestamp⟩ }
  let s := { prepared with activeEffects := prepared.activeEffects ++ [bonus] }
  let announced ← runActions s [act payer (.playCard card)]
  let [layer] := announced.zone .stack | none
  let ready ← if restrict then
      runActions announced ([act payer .pass, act opponent (.playCard answer),
        act opponent (.pickObjectTarget layer)] ++ passBoth.reverse)
    else some announced
  let finished ← runActions ready passBoth
  return SEA.SEA_261_B.front.wfBool && sourceArcaneIncreasesDenied ready layer == restrict &&
    finished.lifeOf opponent == (if restrict then 27 else 23)

#guard compliance false == some true && compliance true == some true

end FabTest.ArcaneCardEffects
