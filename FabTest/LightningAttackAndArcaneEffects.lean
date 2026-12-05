module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.LightningAttackAndArcaneEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"Fixture lightning hero"⟩
    front := { name := "Fixture lightning hero", types := [.hero], life := some 30 } }

private def ally : CardDef :=
  { id := ⟨"Fixture lightning ally"⟩
    front := { name := "Fixture lightning ally", types := [.action], subtypes := [.ally], life := some 5 } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, hero, ally, OMN.OMN_203]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 2 }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def path (card : CardDef) (prevented : Bool) : Option Bool := do
  let (s, hand) ← placeInHand (board card) payer card
  let s := if prevented then
    (execPrim s opponent hand [] (.preventNextDamage .controller (.const 1) .thisTurn)).1 else s
  let attacked ← runActions s (act payer (.playCard hand) :: passBoth)
  let result ← resolveSingleTrigger attacked
  let before ← result.combat.bind CombatChain.activeLink?
  let source ← before.attack
  let boosted ← if prevented then
    runActions result (act payer (.activateAbility source 1) :: passBoth) else some result
  let after ← boosted.combat.bind CombatChain.activeLink?
  return card.front.wfBool &&
    (linkHasKeyword result before .goAgain == !prevented) &&
    (result.lifeOf opponent == if prevented then 30 else 29) && linkHasKeyword boosted after .goAgain

#guard [OMN.OMN_065_R, OMN.OMN_066_Y, OMN.OMN_067_B].all fun card =>
  path card true == some true && path card false == some true

private def enion (card : CardDef) (damage : Nat) (take alreadyTapped hitAlly blocked : Bool) : Option Bool := do
  let (s, ours) ← placeCard (board card) payer .hero hero
  let (s, theirs) ← placeCard s opponent (if hitAlly then .permanent else .hero) (if hitAlly then ally else hero)
  let s := if alreadyTapped then tapObject s ours else s
  let (s, hand) ← placeInHand s payer card
  let s := if blocked then
    (execPrim s opponent theirs [] (.preventNextDamage .controller (.const damage) .thisTurn)).1 else s
  let resolved ← runActions s ([act payer (.playCard hand), act payer (.pickObjectTarget theirs)] ++ passBoth)
  let offers := !alreadyTapped && !blocked
  let selected ← if offers then runActions resolved [act payer (.pickMode (if take then 1 else 0))]
    else some resolved
  let created := offers && take
  let correctDamage := if hitAlly then
      (livingPermanent? selected theirs).any (fun (_, life) => life == 5 - Int.ofNat damage)
    else selected.lifeOf opponent == (if blocked then 30 else 30 - Int.ofNat damage)
  return card.front.wfBool && correctDamage &&
    (selected.obj? ours).any (·.tapped == (alreadyTapped || created)) &&
    controlledPermanentCount selected payer OMN.OMN_203.id == (if created then 1 else 0)

#guard [(OMN.OMN_112_R, 3), (OMN.OMN_113_Y, 2), (OMN.OMN_114_B, 1)].all fun (card, damage) =>
  enion card damage true false false false == some true &&
  enion card damage false false false false == some true &&
  enion card damage true true false false == some true &&
  enion card damage true false true false == some true &&
  enion card damage true false false true == some true

private def flowing (card : CardDef) (basePower : Nat) : Option Bool := do
  let (s, hand) ← placeInHand (board card) payer card
  let active ← runActions s (act payer (.playCard hand) :: passBoth)
  let link ← active.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let increase := act payer (.activateAbility source 0)
  let buffed ← runActions active (increase :: passBoth ++ increase :: passBoth)
  let link ← buffed.combat.bind CombatChain.activeLink?
  let defending ← runActions buffed passBoth
  let hit ← runActions defending (act opponent .defendDone :: passBoth ++ passBoth)
  let resolved ← resolveSingleTrigger hit
  return card.front.wfBool &&
    !(legalActions buffed).contains increase && linkAttackPower buffed link == basePower + 2 &&
    resolved.lifeOf opponent == 30 - Int.ofNat (basePower + 2) &&
    controlledPermanentCount resolved payer OMN.OMN_203.id == 1

#guard [(OMN.OMN_152_R, 4), (OMN.OMN_153_R, 5), (OMN.OMN_154_R, 6)].all fun (card, power) =>
  flowing card power == some true

end FabTest.LightningAttackAndArcaneEffects
