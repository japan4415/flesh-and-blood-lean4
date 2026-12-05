module

import FabCards.HNT
import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DelayedAttackCosts

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"Shuriken target hero"⟩
  front := { name := "Shuriken target hero", types := [.hero], life := some 20 } }

private def attack : CardDef := {
  id := ⟨"Shuriken following attack"⟩
  front := {
    name := "Shuriken following attack", types := [.action], subtypes := [.attack]
    cost := some { actionPoints := 1 }, defense := some 3, power := some 3 } }

private def block : CardDef := {
  id := ⟨"Shuriken block"⟩
  front := { name := "Shuriken block", types := [.block], defense := some 3 } }

private def armor : CardDef := {
  id := ⟨"Shuriken equipment blocker"⟩
  front := {
    name := "Shuriken equipment blocker", types := [.equipment], subtypes := [.arms], defense := some 3
    abilities := [.activated .defenseReaction false {} [] none false { body := .nop }] } }

private def reaction : CardDef := {
  id := ⟨"Shuriken defense reaction"⟩
  front := { name := "Shuriken defense reaction", types := [.defenseReaction], cost := some {}, defense := some 3 } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, hero, attack, block, armor, reaction]⟩, active := some payer
    turnOrder := [payer, opponent], phase := .actionPhase, turn := 4, pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 4, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def schedules (s : GameState) (source : ObjId) : Bool :=
  s.delayedTriggers.any (fun trigger => trigger.source == source && trigger.watch == .combatClose)

private def finishClose (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]

private def kunai (reEquip : Bool) : Option Bool := do
  let card := HNT.HNT_056
  let (s, source) ← placeCard (board card) payer .weapon card
  let paid ← runActions s [act (.attackWeapon source)]
  let attacking ← runActions paid (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let resolved ← runActions attacking (defend .defendDone :: passBoth ++ passBoth)
  let (ready, replacement) ← if reEquip then do
    let gone := (destroyObject resolved source).1
    let [old] := gone.zone (.player payer .graveyard) | none
    moveObj gone old (.player payer .weapon)
  else some (resolved, source)
  let closed ← runActions ready (passBoth ++ passBoth) >>= finishClose
  return card.wfBool && schedules paid source && !schedules closed source &&
    link.attackSource == some source && linkHasKeyword attacking link .goAgain &&
    closed.combat.isNone && (closed.locate replacement).isSome == reEquip

#guard [false, true].all fun reEquip => kunai reEquip == some true

private def evasive : Option Bool := do
  let card := OMN.OMN_232_B
  let (s, cast) ← placeInHand (board card) payer card
  let (s, gear) ← placeCard s opponent .arms armor
  let (s, legalBlock) ← placeInHand s opponent block
  let (s, late) ← placeInHand s opponent reaction
  let installed ← runActions s (act (.playCard cast) :: passBoth)
  let [source] := installed.zone (.player payer .permanent) | none
  let paid ← runActions installed [act (.activateAbility source 0)]
  let attacking ← runActions paid (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let responding ← runActions attacking (defend .defendDone :: passBoth ++ [act .pass])
  return card.wfBool && schedules paid source && (paid.obj? source).any (·.tapped) &&
    (paid.poolOf payer).resources == 3 && link.attackSource == some source &&
    attacking.weaponAttacksThisTurn.isEmpty && linkHasKeyword attacking link .goAgain &&
    (legalActions attacking).contains (defend (.defendCard legalBlock)) &&
    !(legalActions attacking).contains (defend (.defendCard gear)) &&
    !(legalActions responding).contains (defend (.playCard late)) &&
    (legalActions responding).contains (defend (.activateAbility gear 0))

#guard evasive == some true

private def hit (s : GameState) (source : ObjId) : Option GameState := do
  let attacking ← runActions s (act (.activateAbility source 0) :: passBoth ++ passBoth)
  let pending ← runActions attacking (defend .defendDone :: passBoth ++ passBoth)
  resolveSingleTrigger pending

private def stun : Option Bool := do
  let card := OMN.OMN_234_B
  let (s, target) ← placeCard (board card) opponent .hero hero
  let (s, source) ← placeCard s payer .permanent card
  let struck ← hit s source
  return card.wfBool && struck.lifeOf opponent == 19 && (struck.obj? target).any (·.tapped)

#guard stun == some true

private def razor : Option Bool := do
  let card := OMN.OMN_233_B
  let (s, source) ← placeCard (board card) payer .permanent card
  let (s, attackCard) ← placeInHand s payer attack
  let (s, first) ← placeInHand s opponent attack
  let (s, second) ← placeInHand s opponent attack
  let (s, nonAction) ← placeInHand s opponent block
  let struck ← hit s source
  let ready ← runActions struck passBoth
  let attacking ← runActions ready (act (.playCard attackCard) :: passBoth ++ passBoth)
  let defended ← runActions attacking [
    defend (.defendCard nonAction), defend (.defendCard first), defend (.defendCard second), defend .defendDone]
  let chain ← defended.combat
  let link ← chain.activeLink?
  return card.wfBool && chain.links.length == 2 &&
    link.defending.map (cardDefenseOnLink defended link) == [3, 2, 3] &&
    defended.activeEffects.any (fun effect => effect.duration == .thisTurn && effect.op == .addDefense (-1))

#guard razor == some true

end FabTest.DelayedAttackCosts
