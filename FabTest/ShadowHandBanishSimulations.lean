module

import FabCards.ARC
import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.ARC
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShadowHandBanishSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def material (runeblade shadow : Bool) : CardDef :=
  { id := ⟨"chosen-shadow-material"⟩
    front := {
      name := "Shadow reward fixture", types := [.action]
      supertypes := (if runeblade then [.class_ .runeblade] else []) ++
        (if shadow then [.talent .shadow] else []) } }

private def state (source paid : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[source, paid, ARC.runechantToken, IAR.IAR_222]⟩
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 15 }

private def prepareSelection (s : GameState) (target : ObjId) (optional : Bool) : Option GameState := do
  let [.chooseShuffleCards chooser 1 [eligible] [] false (some choice)] := s.pending.take 1 | none
  if chooser == payer && eligible == target && choice.mayFail == optional then some s else none

private def banish (s : GameState) (target : ObjId) (accept : Bool) : Option GameState :=
  let actions := if accept then [Action.mk (.player payer) (.pickShuffleCard (some target))] else []
  runActions s (actions ++ [⟨.player payer, .pickShuffleCard none⟩])

private def become (runeblade shadow : Bool) : Option Bool := do
  let card := IAR.IAR_113_B
  let paid := material runeblade shadow
  let (s, chosen) ← placeInHand (state card paid) payer paid
  let (s, source) ← placeInHand s payer card
  let choosing ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let choosing ← prepareSelection choosing chosen false
  let final ← banish choosing chosen true
  let [banished] := final.zone (.player payer .banished) | none
  return banished != chosen && (final.cardDefOf? banished).any (·.id == paid.id) &&
    controlledPermanentCount final payer ARC.runechantToken.id == (if runeblade then 1 else 0) &&
    controlledPermanentCount final payer IAR.IAR_222.id == (if shadow then 1 else 0)

private def embrace (card : CardDef) (runeblade shadow accept : Bool) : Option Bool := do
  let paid := material runeblade shadow
  let (s, chosen) ← placeInHand (state card paid) payer paid
  let (s, source) ← placeInHand s payer card
  let attacking ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let [trigger] := attacking.pendingTriggers | none
  let choosing ← runActions attacking ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let choosing ← prepareSelection choosing chosen true
  let final ← banish choosing chosen accept
  let link ← final.combat.bind CombatChain.activeLink?
  return (final.zone (.player payer .banished)).length == (if accept then 1 else 0) &&
    (final.zone (.player payer .hand)).contains chosen == !accept &&
    controlledPermanentCount final payer ARC.runechantToken.id == (if runeblade && accept then 1 else 0) &&
    controlledPermanentCount final payer IAR.IAR_222.id == 0 &&
    linkHasKeyword final link .goAgain == (shadow && accept)

#guard [false, true].all fun runeblade =>
  [false, true].all fun shadow => become runeblade shadow == some true

#guard [IAR.IAR_129_R, IAR.IAR_130_Y, IAR.IAR_131_B].all fun card =>
  [false, true].all fun accept => [false, true].all fun runeblade =>
    [false, true].all fun shadow => embrace card runeblade shadow accept == some true

end FabTest.ShadowHandBanishSimulations
