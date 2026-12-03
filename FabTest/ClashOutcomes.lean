module

import FabCards.MPG
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.ClashOutcomes

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"clash-hero"⟩
    front := { name := "Clash Hero", types := [.hero], life := some 40, intellect := some 4 } }

private def attack (power : Int) : CardDef :=
  { id := ⟨"clash-attack-" ++ toString power⟩
    front := {
      name := "Clash Attack", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some power, defense := some 2 } }

private def aura : CardDef :=
  { id := ⟨"clash-aura"⟩, front := { name := "Clash Aura", types := [.action], subtypes := [.aura] } }

private def board (cards : List CardDef) : Option GameState := do
  let s : GameState := {
    config := .ccDuel, turnOrder := [payer, opponent], active := some payer, turn := 5,
    phase := .actionPhase, pending := [.priority payer 0], cards := ⟨hero :: aura :: cards⟩ }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 3, resources := 12 }
  let (s, _) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  return s

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def beginAttack (s : GameState) (card : ObjId) : Option GameState :=
  runActions s (act (.playCard card) :: passBoth ++ passBoth)

private def boast : Option Bool := do
  let card := HVY.HVY_060_B
  let big := attack 7
  let small := attack 3
  let s ← board [card, big, small]
  let (s, _) ← placeCard s payer .deck small
  let (s, _) ← placeCard s opponent .deck big
  let (s, incoming) ← placeInHand s payer big
  let (s, boasting) ← placeInHand s opponent card
  let clash := Effect.prim (.clash (.seated payer) .destroyLosersAura)
  let (trained, _) ← (advance 64 { s with pending := .run opponent boasting false [] [clash, clash] :: s.pending }
    []).toOption
  let ready ← beginAttack trained incoming
  let defended ← runActions ready [defend (.defendCard boasting)]
  let link ← defended.combat.bind CombatChain.activeLink?
  return card.wfBool && trained.clashesWonThisTurn == [opponent, opponent] &&
    objEffectiveDefense trained boasting == some 3 && linkTotalDefense defended link == 7

#guard boast == some true

private def bravado (power : Int) : Option Bool := do
  let card := MPG.MPG_015_Y
  let big := attack 7
  let comparison := attack power
  let s ← board [card, big, comparison]
  let (s, friendly) ← placeCard s opponent .permanent aura
  let (s, first) ← placeCard s payer .permanent aura
  let (s, second) ← placeCard s payer .permanent aura
  let (s, _) ← placeCard s payer .deck big
  let (s, _) ← placeCard s opponent .deck comparison
  let (s, incoming) ← placeInHand s payer big
  let (s, blocker) ← placeInHand s opponent card
  let blocking ← beginAttack s incoming
  let queued ← runActions blocking [defend (.defendCard blocker), defend .defendDone]
  let outcome ← resolveSingleTrigger queued
  let modes := [defend (.pickMode 0), defend (.pickMode 1)]
  let settled ← if power > 7 then runActions outcome [defend (.pickMode 1)] else some outcome
  return card.wfBool && (modes.all (legalActions outcome).contains) == (power > 7) &&
    (settled.locate friendly).isNone == (power < 7) &&
    ([first, second].filter fun id => (settled.locate id).isNone).length == (if power > 7 then 1 else 0)

#guard [6, 7, 8].all fun power => bravado power == some true

private def pecPerfect : Option Bool := do
  let card := MPG.MPG_017_R
  let big := attack 9
  let small := attack 1
  let mid := attack 5
  let s ← board [card, big, small, mid]
  let (s, maximum) ← placeCard s opponent .deck big
  let (s, minimum) ← placeCard s opponent .deck small
  let (s, middle) ← placeCard s payer .deck mid
  let (s, incoming) ← placeInHand s payer card
  let (s, first) ← placeInHand s opponent small
  let (s, second) ← placeInHand s opponent small
  let blocking ← beginAttack s incoming
  let queued ← runActions blocking [defend (.defendCard first), defend (.defendCard second), defend .defendDone]
  let [earlier, later] := queued.pendingTriggers | none
  let stacked ← runActions queued [act (.pickTriggerStart payer), act (.pickTrigger earlier.id),
    act (.pickTrigger later.id)]
  let afterFirst ← runActions stacked passBoth
  let done ← runActions afterFirst passBoth
  return card.wfBool && afterFirst.clashesWonThisTurn == [payer] &&
    done.clashesWonThisTurn == [opponent, payer] &&
    (done.zone (.player payer .deck)).isEmpty && (done.zone (.player opponent .deck)) == [maximum] &&
    (done.zone (.player payer .graveyard)).any (fun id => (done.cardDefOf? id).any (·.id == mid.id)) &&
    (done.zone (.player opponent .graveyard)).any (fun id => (done.cardDefOf? id).any (·.id == small.id)) &&
    (done.locate minimum).isNone && (done.locate middle).isNone

#guard pecPerfect == some true

private def dailyGrind : Option Bool := do
  let card := MPG.MPG_022_B
  let big := attack 6
  let small := attack 2
  let s ← board [card, big, small]
  let (s, grind) ← placeCard s opponent .permanent card
  let (s, _) ← placeCard s payer .deck big
  let (s, top) ← placeCard s opponent .deck small
  let (s, incoming) ← placeInHand s payer big
  let (s, defense) ← placeInHand s opponent small
  let blocking ← beginAttack s incoming
  let queued ← runActions blocking [defend (.defendCard defense), defend .defendDone]
  let afterDefense ← resolveSingleTrigger queued
  let beginning := { afterDefense with
    active := some opponent, phase := .startPhase, combat := none
    pending := [.startPhaseWork opponent, .priority opponent 0] }
  let (started, _) ← (advance 64 beginning []).toOption
  let [trigger] := started.pendingTriggers | none
  let done ← runActions started ([defend (.pickTriggerStart opponent), defend (.pickTrigger trigger.id)]
    ++ passBoth.reverse)
  return card.wfBool && trigger.source == grind && (afterDefense.locate top).isNone &&
    (afterDefense.locate grind).isSome && (done.locate grind).isNone

#guard dailyGrind == some true

private def fixTheMatch : Option Bool := do
  let card := SUP.SUP_082_Y
  let big := attack 7
  let small := attack 3
  let s ← board [card, big, small, TCC.TCC_105]
  let (s, _) ← placeCard s opponent .deck small
  let (s, chosen) ← placeCard s payer .deck big
  let (s, other) ← placeCard s payer .deck small
  let (s, incoming) ← placeInHand s payer card
  let (s, defense) ← placeInHand s opponent small
  let attacking ← runActions s (act (.playCard incoming) :: passBoth)
  let selecting ← resolveSingleTrigger attacking
  let actions := legalActions selecting
  let picking := act (.pickShuffleCard (some chosen))
  let declining := act (.pickShuffleCard none)
  let selected ← runActions selecting [picking]
  let (shuffling, events) ← (step 64 selected declining).toOption
  let shuffled ← runActions shuffling [⟨.chance, .shuffleOrder [other, chosen]⟩]
  let queued ← runActions shuffled (passBoth ++ [defend (.defendCard defense), defend .defendDone])
  let might ← resolveSingleTrigger queued
  return card.wfBool && actions.contains picking && !actions.contains declining &&
    !(events.any fun | .revealed _ _ _ => true | _ => false) &&
    (shuffled.zone (.player payer .deck)) == [chosen, other] &&
    controlledPermanentCount might payer TCC.TCC_105.id == 1

#guard fixTheMatch == some true

private def stampede (opposingPower : Int) (bottomFirst bottomSecond : Bool) : Option Bool := do
  let card := SUP.SUP_127_R
  let ours := attack 6
  let theirs := attack opposingPower
  let small := attack 1
  let s ← board [card, ours, theirs, small]
  let (s, ourTail) ← placeCard s payer .deck small
  let (s, ourTop) ← placeCard s payer .deck ours
  let (s, theirTail) ← placeCard s opponent .deck small
  let (s, theirTop) ← placeCard s opponent .deck theirs
  let (s, incoming) ← placeInHand s payer card
  let (s, defense) ← placeInHand s opponent small
  let attacking ← beginAttack s incoming
  let queued ← runActions attacking [defend (.defendCard defense), defend .defendDone]
  let choosing ← resolveSingleTrigger queued
  let done ← runActions choosing [act (.pickMay bottomFirst), defend (.pickMay bottomSecond)]
  return card.wfBool && done.lifeOf payer == (if opposingPower > 6 then 39 else 40) &&
    done.lifeOf opponent == (if opposingPower < 6 then 39 else 40) &&
    (done.zone (.player payer .deck)) == (if bottomFirst then [ourTail, ourTop] else [ourTop, ourTail]) &&
    (done.zone (.player opponent .deck)) == (if bottomSecond then [theirTail, theirTop] else [theirTop, theirTail])

#guard [5, 6, 7].all fun power => [true, false].all fun first => [true, false].all fun second =>
  stampede power first second == some true

end FabTest.ClashOutcomes
