module

import FabCards.OMN
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.PairedLivingTargets

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"Paired targets test hero"⟩
    front := { name := "Paired targets test hero", types := [.hero], life := some 40, intellect := some 4 } }

private def ally : CardDef :=
  { id := ⟨"Paired targets test ally"⟩
    front := { name := "Paired targets test ally", types := [.action], subtypes := [.ally], life := some 10 } }

private def board (cards : List CardDef) : Option (GameState × ObjId × ObjId) := do
  let s : GameState := {
    config := .ccDuel, turnOrder := [payer, opponent], active := some payer, turn := 4
    phase := .actionPhase, pending := [.priority payer 0], cards := ⟨hero :: ally :: cards⟩ }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 3 }
  let (s, ourHero) ← placeCard s payer .hero hero
  let (s, theirHero) ← placeCard s opponent .hero hero
  return (s, ourHero, theirHero)

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def target (id : ObjId) : Action := act (.pickObjectTarget id)

private def nucleus (same tap illegalFirst illegalSecond : Bool) : Option Bool := do
  let card := OMN.OMN_135_R
  let (s, ourHero, theirHero) ← board [card]
  let (s, creature) ← placeCard s opponent .permanent ally
  let (s, fromHand) ← placeInHand s payer card
  let second := if same then theirHero else creature
  let selecting ← runActions s [act (.playCard fromHand), target theirHero]
  let cancelled ← runActions selecting [act .cancelPlay]
  let stacked ← runActions selecting [target second]
  let [layer] := stacked.zone .stack | none
  let prepared := if illegalSecond then (destroyObject stacked creature).1 else stacked
  let prepared := if illegalFirst then updateSingleObject prepared theirHero (fun object => { object with faceDown := true })
    else prepared
  let resolved ← runActions prepared passBoth
  let hasTap := !illegalFirst && tap
  let done ← if illegalFirst then some resolved else runActions resolved [act (.pickMode (if tap then 1 else 0))]
  let secondHit := hasTap && (!illegalSecond || same)
  return card.wfBool &&
    (legalActions selecting).contains (target theirHero) && (legalActions selecting).contains (target creature) &&
    (cancelled.zone (.player payer .hand)) == [fromHand] && (cancelled.zone .stack).isEmpty &&
    (selecting.poolOf payer).actionPoints == 3 && (stacked.poolOf payer).actionPoints == 2 &&
    (done.obj? ourHero).any (·.tapped == hasTap) && done.arcaneDamageFrom layer == (if illegalFirst then 0 else 3) &&
    done.arcaneDamageFrom ourHero == (if secondHit then 1 else 0) &&
    done.lifeOf opponent == 40 - (if illegalFirst then 0 else 3) - (if secondHit && same then 1 else 0) &&
    (livingPermanent? done creature).map Prod.snd ==
      (if illegalSecond then none else some (if secondHit && !same then 9 else 10))

#guard [false, true].all fun same => [false, true].all fun tap =>
  [false, true].all fun illegalFirst => [false, true].all fun illegalSecond =>
    nucleus same tap illegalFirst illegalSecond == some true

private def titForTat (illegalFirst : Bool) : Option Bool := do
  let card := SEA.SEA_211_B
  let (s, ourHero, theirHero) ← board [card]
  let (s, creature) ← placeCard s opponent .permanent ally
  let (s, fromHand) ← placeInHand s payer card
  let oneHero := updateSingleObject s theirHero (fun object => { object with faceDown := true })
  let ready := updateSingleObject s theirHero (fun object => { object with tapped := true })
  let first ← runActions ready [act (.playCard fromHand)]
  let second ← runActions first [target ourHero]
  let stacked ← runActions second [target theirHero]
  let applying := if illegalFirst then updateSingleObject stacked ourHero (fun object => { object with faceDown := true })
    else stacked
  let done ← runActions applying passBoth
  return card.wfBool && !(legalActions oneHero).contains (act (.playCard fromHand)) &&
    !(legalActions first).contains (target creature) && !(legalActions second).contains (target ourHero) &&
    (legalActions second).contains (target theirHero) &&
    (done.obj? ourHero).any (·.tapped == !illegalFirst) && (done.obj? theirHero).any (!·.tapped) &&
    (done.poolOf payer).actionPoints == 3

#guard [false, true].all fun illegalFirst => titForTat illegalFirst == some true

end FabTest.PairedLivingTargets
