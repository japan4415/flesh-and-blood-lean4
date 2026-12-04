module

import FabCards.EVO
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoSteelSoul

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"Steel Soul fixture hero"⟩,
  front := { name := "Test Hero", types := [.hero], life := some 30, intellect := some 4 } }

private def evoHero : CardDef := {
  id := ⟨"Steel Soul fixture Evo hero"⟩,
  front := { name := "Test Evo Hero", types := [.demiHero], subtypes := [.evo], life := some 30 } }

private def attack (power : Int) : CardDef := {
  id := ⟨"Steel Soul fixture attack " ++ toString power⟩,
  front := { name := "Test Attack", types := [.action], subtypes := [.attack], power := some power } }

private def fixture (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards.eraseDups⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 8 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def cast (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def memory (base : CardDef) (qualifies : Bool) : Option Bool := do
  let card := EVO.EVO_026_B
  let (s, _) ← placeCard (fixture [base, card, hero]) payer .hero hero
  let (s, _) ← placeCard s payer .head base
  let upgraded ← cast s card
  let done ← if qualifies then resolveSingleTrigger upgraded else some upgraded
  return card.wfBool && upgraded.pendingTriggers.length == (if qualifies then 1 else 0) &&
    done.intellectOf payer == (if qualifies then 5 else 4)

private def processor : Option Bool := do
  let card := EVO.EVO_027_B
  let replacement := EVO.EVO_043_R
  let (s, _) ← placeCard (fixture [card, replacement]) payer .chest card
  let transformed ← cast s replacement
  let done ← resolveSingleTrigger transformed
  return card.wfBool && (done.poolOf payer).resources == 8 &&
    (transformed.pendingTriggers.head?).any (fun trigger => trigger.sourceLki.cardId == some card.id)

private def controller (deckCount : Nat) : Option Bool := do
  let card := EVO.EVO_028_B
  let base := EVO.EVO_044_R
  let (s, _) ← placeCard (fixture [card, base, attack 3, attack 6, attack 7]) payer .arms base
  let (s, correct) ← placeCard s payer .graveyard (attack 6)
  let (s, _) ← placeCard s payer .graveyard (attack 7)
  let s ← (List.range deckCount).foldlM (fun current _ =>
    (placeCard current payer .deck (attack 3)).map Prod.fst) s
  let queued ← cast s card
  let choosing ← resolveSingleTrigger queued
  let .chooseModal _ _ _ _ [.nop, .prim (.moveCard (.declared eligible) .deck (.index 4) true)] _ :: _
    := choosing.pending | none
  let done ← runActions choosing [act (.pickMode 1)]
  let inserted ← (done.zone (.player payer .deck))[min 4 deckCount]?
  return card.wfBool && eligible == correct &&
    (done.cardDefOf? inserted).any (·.id == (attack 6).id) &&
    (done.zone (.player payer .graveyard)).length == 1

private def tower : Option Bool := do
  let card := EVO.EVO_029_B
  let base := EVO.EVO_045_R
  let (s, _) ← placeCard (fixture [card, base]) payer .legs base
  let queued ← cast s card
  let done ← resolveSingleTrigger queued
  return card.wfBool && (done.poolOf payer).actionPoints == 2

private def heroTransformation : Option Bool := do
  let card := EVO.EVO_027_B
  let (before, old) ← placeCard (fixture [card, evoHero]) payer .chest card
  let (after, new) ← placeCard before payer .hero evoHero
  let (after, _) ← attachTransformationMaterial after old new
  let queued := queueRuleEventTriggers after [.transformedCard old new] (before := some before)
  return queued.pendingTriggers.length == 2 &&
    queued.pendingTriggers.all (fun trigger => trigger.source == old && trigger.sourceLki.cardId == some card.id)

#guard memory TCC.TCC_003 false == some true
#guard memory EVO.EVO_026_B false == some true
#guard memory EVO.EVO_042_R true == some true
#guard processor == some true
#guard controller 6 == some true
#guard controller 2 == some true
#guard tower == some true
#guard heroTransformation == some true

end FabTest.EvoSteelSoul
