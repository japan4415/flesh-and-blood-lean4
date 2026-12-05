module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.AzvolaiTargets

open Fab FabCards FabTest.CruSimulationFixtures

private def invocation := UPR.UPR_009_R
private def ash := UPR.UPR_043
private def staff := UPR.UPR_003

private def hero : CardDef := {
  id := ⟨"azvolai-hero"⟩
  front := { name := "Target hero", types := [.hero], life := some 24 } }

private def ally : CardDef := {
  id := ⟨"azvolai-ally"⟩
  front := { name := "Target ally", types := [.action], subtypes := [.ally], life := some 3 } }

private def arcaneShield : CardDef := {
  id := ⟨"azvolai-prevention"⟩
  front := { name := "Target shield", types := [.equipment], keywords := [.ward 1] } }

private def start : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[invocation, ash, staff, hero, ally, arcaneShield]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { actionPoints := 2 }

private def act (k : ActionKind) : Action := ⟨.player payer, k⟩

private def setUp : Option (GameState × ObjId × ObjId × ObjId × ObjId × ObjId) := do
  let (s, myHero) ← placeCard start payer .hero hero
  let (s, otherHero) ← placeCard s opponent .hero hero
  let (s, myAlly) ← placeCard s payer .permanent ally
  let (s, otherAlly) ← placeCard s opponent .permanent ally
  let (s, _) ← placeCard s payer .weapon staff
  let (s, hand) ← placeInHand s payer invocation
  let s := createTokens s payer ash.id 1
  let material ← (s.zone (.player payer .permanent)).find? (fun id => (s.cardDefOf? id).any (·.id == ash.id))
  let transformed ← runActions s ([act (.playCard hand), act (.pickObjectTarget material)] ++ passBoth)
  let dragon ← (transformed.zone (.player payer .permanent)).find? (fun id =>
    (transformed.objectFace? id).any (·.name == "Azvolai"))
  if !invocation.wfBool || (transformed.locate material).isSome then none else
  return (transformed, dragon, myHero, otherHero, myAlly, otherAlly)

private def arc (scenario : Nat) : Option Bool := do
  let (s, dragon, myHero, otherHero, myAlly, otherAlly) ← setUp
  let s ← if scenario == 4 then (placeCard s opponent .head arcaneShield).map Prod.fst else some s
  let (_, attackIndex, _, _) ← (availableActivations s payer).find? (fun (source, _, _, _) => source == dragon)
  let announced ← runActions s [act (.activateAbility dragon attackIndex)]
  let aiming ← if announced.pending.any (fun f => match f with | .chooseAttackRecipient .. => true | _ => false)
    then runActions announced [act (if scenario == 3 then .pickObjectTarget otherAlly else .pickHeroTarget opponent)]
    else some announced
  let attacking ← runActions aiming passBoth
  let [trigger] := attacking.pendingTriggers | none
  let choosing ← runActions attacking [act (.pickTriggerStart payer)]
  let (first, second) :=
    if scenario == 0 then (none, none)
    else if scenario == 1 then (some otherHero, none)
    else if scenario == 2 then (some myAlly, some otherAlly)
    else if scenario == 5 then (some myHero, some otherHero)
    else (some otherHero, some otherAlly)
  let action := act (.pickTrigger trigger.id none first second)
  let duplicate := act (.pickTrigger trigger.id none (some otherHero) (some otherHero))
  let (stacked, declared) ← (step 64 choosing action).toOption
  let layer ← (stacked.zone .stack).head?
  let testState := if scenario == 3 then (destroyObject (destroyObject stacked otherAlly).1 dragon).1 else stacked
  let testState := if scenario ≥ 6 then (execPrim testState payer dragon [] (.amp .controller 1)).1 else testState
  let resolving ← runActions testState passBoth
  let dealt ← if scenario ≥ 6 then runActions resolving [act (.pickMode (scenario - 6))] else some resolving
  return !(legalActions choosing).contains duplicate && (legalActions choosing).contains action &&
    declared.filter (fun e => match e with | .targetedLivingCard .. => true | _ => false) ==
      ((first.toList ++ second.toList).map (.targetedLivingCard layer)) &&
    dealt.lifeOf payer == (if scenario == 5 then 23 else 24) &&
    dealt.lifeOf opponent == (if scenario == 6 then 22 else if [1, 3, 5, 7].contains scenario then 23 else 24) &&
    (livingPermanent? dealt myAlly).any (fun (_, life) => life == if scenario == 2 then 2 else 3) &&
    (if scenario == 3 then (dealt.locate otherAlly).isNone else
      (livingPermanent? dealt otherAlly).any (fun (_, life) => life == if scenario == 7 then 1 else if [2, 4, 6].contains scenario then 2 else 3))

#guard (List.range 8).all fun scenario => arc scenario == some true

end FabTest.AzvolaiTargets
