module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.ReactionTaxAndAuraDefense

open Fab FabTest.CruSimulationFixtures
open FabCards.SUP

private def aura (name : String) (class_ : ClassType) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.aura]
      supertypes := [.class_ class_], defense := some 3 } }

private def guardianAura := aura "Guardian aura defense fixture" .guardian
private def otherAura := aura "Other aura defense fixture" .brute

private def hero (name : String) (class_ : ClassType) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.hero], supertypes := [.class_ class_], life := some 24 } }

private def guardianHero := hero "Guardian hero defense fixture" .guardian
private def otherHero := hero "Other hero defense fixture" .brute

private def reaction : CardDef :=
  { id := ⟨"Taxed defense reaction fixture"⟩
    front := {
      name := "Taxed defense reaction fixture", types := [.defenseReaction]
      cost := some {}, defense := some 2 } }

private def response : CardDef :=
  { id := ⟨"Untaxed instant fixture"⟩
    front := { name := "Untaxed instant fixture", types := [.instant], cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨[SUP_000_B, SUP_130_R, guardianHero, otherHero, guardianAura, otherAura, reaction, response]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  (((s.setLife payer 24).setLife opponent 24).setPool payer { actionPoints := 2, resources := 4 })
    |>.setPool opponent { resources := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def authority : Option Bool := do
  let (s, cast) ← placeInHand (board.setPool payer { actionPoints := 2 }) payer SUP_130_R
  let (s, gem) ← placeInHand s payer SUP_000_B
  let (s, defend) ← placeInHand s opponent reaction
  let paid ← runActions s [act (.playCard cast), act (.pitchCard gem)]
  let taxing ← resolveSingleTrigger paid
  let ready ← runActions taxing (passBoth ++ passBoth)
  let reacting ← runActions ready (defAct .defendDone :: passBoth ++ [act .pass])
  let played ← runActions reacting [defAct (.playCard defend)]
  return SUP_000_B.wfBool && paid.activeEffects.isEmpty &&
    (modifiedCardPlayCost taxing opponent reaction).resources == 1 &&
    (modifiedCardPlayCost taxing payer reaction).resources == 0 &&
    (modifiedCardPlayCost taxing opponent response).resources == 0 &&
    paymentResourceSurcharge taxing opponent == 0 && (played.poolOf opponent).resources == 0 &&
    (modifiedCardPlayCost played opponent reaction).resources == 1 &&
    (modifiedCardPlayCost taxing.finishTurnEffects opponent reaction).resources == 0

#guard authority == some true

private def disturb (guardian : Bool) : Option Bool := do
  let (s, _) ← placeCard board opponent .hero (if guardian then guardianHero else otherHero)
  let (s, cast) ← placeInHand s payer SUP_130_R
  let (s, denied) ← placeInHand s opponent guardianAura
  let (s, allowed) ← placeInHand s opponent otherAura
  let (s, toDestroy) ← placeCard s opponent .permanent otherAura
  let (s, ours) ← placeCard s payer .permanent guardianAura
  let ready ← runActions s (act (.playCard cast) :: passBoth ++ passBoth)
  let hit ← runActions ready (defAct (.defendCard allowed) :: defAct .defendDone :: passBoth ++ passBoth)
  let resolved ← if guardian then do
    let choosing ← resolveSingleTrigger hit
    let .chooseModal _ _ _ _ modes (some chooser) :: _ := choosing.pending | none
    if chooser != payer || modes.length != 2 then none else
      let selected ← modes.findIdx? fun
        | .finishDestroyPermanentChoice _ _ id _ _ _ => id == toDestroy
        | _ => false
      runActions choosing [act (.pickMode selected)]
    else some hit
  return SUP_130_R.wfBool && !(legalActions ready).contains (defAct (.defendCard denied)) &&
    (legalActions ready).contains (defAct (.defendCard allowed)) && hit.lifeOf opponent == 21 &&
    hit.pendingTriggers.length == (if guardian then 1 else 0) &&
    (resolved.locate toDestroy).isNone == guardian && (resolved.locate ours).isSome

#guard [false, true].all fun guardian => disturb guardian == some true

end FabTest.ReactionTaxAndAuraDefense
