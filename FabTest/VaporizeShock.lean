module

import FabDriver.DecisionProgress
meta import FabDriver.DecisionProgress

import FabCards.ROS
import FabCards.ARC
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabCards.ARC
meta import FabTest.CruSimulationFixtures

namespace FabTest.VaporizeShock

open Fab FabCards FabTest.CruSimulationFixtures

private def vaporize := ROS.ROS_011_Y
private def runechant := ARC.ARC_112

private def hero : CardDef := {
  id := ⟨"Vaporize fixture hero"⟩
  front := { name := "Test Hero", types := [.hero], life := some 30 } }

private def aura (resources : Nat) : CardDef := {
  id := ⟨"Vaporize fixture aura " ++ toString resources⟩
  front := { name := "Test Aura", types := [.action], subtypes := [.aura], cost := some { resources } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[vaporize, hero, runechant, aura 0, aura 1, aura 2]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  (state.setLife payer 30).setLife opponent 30

private def optionFor (s : GameState) (id : ObjId) : Option Nat := do
  let .chooseModal _ _ _ _ choices _ :: _ := s.pending | none
  choices.findIdx? fun
    | .prim (.destroyCards _ (.chooseCostBoundedAuraAndTokens _ selected)) => selected.getLast? == some id
    | _ => false

private def choose (s : GameState) (id : ObjId) : Option GameState := do
  let i ← optionFor s id
  runActions s [act (.pickMode i)]

private def scenario (melded : Bool) (skip : Bool) : Option Bool := do
  let (s, source) ← placeCard board payer .hero hero
  let (s, target) ← placeCard s opponent .hero hero
  let (s, zero) ← placeCard s payer .permanent (aura 0)
  let (s, one) ← placeCard s opponent .permanent (aura 1)
  let (s, two) ← placeCard s opponent .permanent (aura 2)
  let tokens := createTokens s opponent runechant.id 3
  let auraTokens := (tokens.zone (.player opponent .permanent)).filter fun id =>
    (tokens.cardDefOf? id).any (·.id == runechant.id)
  let [first, second, third] := auraTokens | none
  let (s, card) ← placeInHand tokens payer vaporize
  let discount : ContinuousEffect := {
    id := s.nextTimestamp, source, controller := payer, target := .obj two
    op := .subCostRes 2, timestamp := ⟨s.nextTimestamp⟩ }
  let excludedDamage : List ArcaneDamage := [
    { controller := payer, source, target := payer, amount := 3 },
    { controller := payer, source, target := opponent, permanentTarget := some two, amount := 3 },
    { controller := opponent, source := target, target := payer, amount := 3 } ]
  let ready := { s with activeEffects := [discount], arcaneDamageThisTurn := excludedDamage }
  let declared := act (.playCard card false (if melded then .both else .left))
  let targeting := if melded then [act (.pickObjectTarget target)] else []
  let firstResolution ← runActions ready (declared :: targeting ++ passBoth)
  let selecting ← if melded then runActions firstResolution passBoth else some firstResolution
  let some (.selection 0 limit false ids) := FabDriver.decisionProgress selecting payer [] | none
  guard (limit == (if melded then 2 else 1) && ids.contains zero)
  guard ((FabDriver.decisionProgress selecting opponent []).isNone)
  let correctOptions := (optionFor selecting zero).isSome && (optionFor selecting one).isSome == melded &&
    (optionFor selecting two).isNone && (optionFor selecting first).isSome == melded
  let done ← if skip then runActions selecting [act (.pickMode 0)]
    else if melded then do
      let chosen ← choose selecting one
      let some (.selection 1 2 false remaining) := FabDriver.decisionProgress chosen payer [] | none
      guard (remaining.contains first && !remaining.contains zero)
      if (optionFor chosen zero).isSome || chosen.locate one != some (.player opponent .permanent) then none
      else choose chosen first
    else choose selecting zero
  return vaporize.wfBool && correctOptions && done.lifeOf opponent == (if melded then 29 else 30) &&
    (done.locate zero).isSome == (melded || skip) &&
    (done.locate one).isSome == (!melded || skip) &&
    (done.locate first).isSome == (!melded || skip) &&
    (done.locate second).isSome && (done.locate third).isSome && (done.locate two).isSome

#guard scenario false false == some true
#guard scenario false true == some true
#guard scenario true false == some true
#guard scenario true true == some true

end FabTest.VaporizeShock
