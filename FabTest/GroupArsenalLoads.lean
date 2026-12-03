module

import FabCards.OUT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.GroupArsenalLoads

open Fab FabCards FabTest.CruSimulationFixtures

private def fixture (name : String) (attack : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := if attack then [.attack] else [],
      cost := some { actionPoints := 1 }, power := if attack then some 2 else none } }

private def strike := fixture "Arsenal batch attack" true
private def decoy := fixture "Arsenal batch decoy"
private def otherStrike := fixture "Arsenal batch other attack" true
private def filler := fixture "Arsenal batch discard"

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, strike, decoy, otherStrike, filler, DYN.DYN_244, OUT.OUT_234, OUT.OUT_235, OUT.OUT_236]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 4 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def loaded (s : GameState) (owner : PlayerId) (card : CardDef) : Bool :=
  (s.zone (.player owner .arsenal)).any fun id =>
    (s.obj? id).any (·.faceDown) && (s.cardDefOf? id).any (·.id == card.id)

private def tokens (s : GameState) (disease : CardDef) : Bool :=
  controlledPermanentCount s payer DYN.DYN_244.id == 1 &&
    controlledPermanentCount s opponent disease.id == 1 &&
    controlledPermanentCount s payer disease.id == 0

private def hasFullArsenal (s : GameState) (full : Bool) : Option GameState :=
  if full then (placeCard s opponent .arsenal decoy).map Prod.fst else some s

private def inertia (full empty : Bool) : Option Bool := do
  let card := OUT.OUT_161_Y
  let (s, spell) ← placeInHand (board card) payer card
  let (s, _) ← placeInHand s payer filler
  let (s, targetHand) ← placeInHand s opponent filler
  let (s, _) ← placeCard s payer .deck strike
  let s ← hasFullArsenal s full
  let s ← if empty then some s else (placeCard s opponent .deck otherStrike).map Prod.fst
  let done ← runActions s (play spell :: passBoth)
  let targetLoads := !full && !empty
  return card.wfBool && tokens done OUT.OUT_236 && loaded done payer strike &&
    loaded done opponent otherStrike == targetLoads &&
    (done.locate targetHand == none) == targetLoads &&
    (done.zone (.player payer .hand)).isEmpty

#guard [false, true].all fun full => [false, true].all fun empty => inertia full empty == some true

private def bloodrot (full : Bool) : Option Bool := do
  let card := OUT.OUT_159_Y
  let (s, spell) ← placeInHand (board card) payer card
  let (s, own) ← placeInHand s payer filler
  let (s, theirs) ← placeInHand s opponent decoy
  let s ← hasFullArsenal s full
  let choosing ← runActions s (play spell :: passBoth)
  let confirm (who : PlayerId) (card : ObjId) :=
    [Action.mk (.player who) (.pickShuffleCard (some card)), Action.mk (.player who) (.pickShuffleCard none)]
  let first ← runActions choosing (confirm payer own)
  let done ← if full then some first else runActions first (confirm opponent theirs)
  return card.wfBool && tokens done OUT.OUT_234 && loaded first payer filler &&
    first.locate theirs == some (.player opponent .hand) &&
    loaded done opponent decoy == !full &&
    ((done.zone (.player opponent .hand)).contains theirs) == full

#guard [false, true].all fun full => bloodrot full == some true

private def frailty : Option Bool := do
  let card := OUT.OUT_160_Y
  let (s, spell) ← placeInHand (board card) payer card
  let (s, ours) ← placeInHand s payer filler
  let (s, theirs) ← placeInHand s opponent filler
  let (s, decoyId) ← placeCard s payer .graveyard decoy
  let (s, _) ← placeCard s payer .graveyard strike
  let (s, _) ← placeCard s payer .graveyard otherStrike
  let (s, chosen) ← placeCard s opponent .graveyard strike
  let (s, _) ← placeCard s opponent .graveyard otherStrike
  let choosing ← runActions s (play spell :: passBoth)
  let first ← runActions choosing [⟨.player payer, .pickMode 1⟩]
  let finished ← runActions first [⟨.player opponent, .pickMode 1⟩]
  return card.wfBool && tokens finished OUT.OUT_235 && loaded first payer strike &&
    first.locate ours == some (.player payer .hand) && first.locate theirs == some (.player opponent .hand) &&
    first.locate chosen == some (.player opponent .graveyard) &&
    loaded finished opponent strike && finished.locate decoyId == some (.player payer .graveyard) &&
    finished.locate ours == none && finished.locate theirs == none

#guard frailty == some true

private def concoct (card : CardDef) (full : Bool) : Option Bool := do
  let (s, source) ← placeInHand (board card) payer card
  let (s, _) ← placeCard s payer .deck strike
  let (s, _) ← placeCard s opponent .deck otherStrike
  let (s, holding) ← placeInHand s opponent filler
  let s ← hasFullArsenal s full
  let queued ← runActions s (play source :: passBoth)
  let done ← resolveSingleTrigger queued
  let link ← done.combat.bind CombatChain.activeLink?
  return card.wfBool && loaded done payer strike && loaded done opponent otherStrike == !full &&
    linkHasKeyword done link .goAgain == !full && done.locate holding == some (.player opponent .hand)

#guard [PEN.PEN_279_R, PEN.PEN_280_Y, PEN.PEN_281_B].all fun card =>
  [false, true].all fun full => concoct card full == some true

end FabTest.GroupArsenalLoads
