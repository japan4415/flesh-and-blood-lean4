module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.SeaBarbedBarrage

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩
private def threePasses := passBoth ++ [Action.mk (.player third) .pass]
private def act (kind : ActionKind) (player : PlayerId := payer) : Action := ⟨.player player, kind⟩

private def blocker : CardDef := {
  id := ⟨"Barbed Barrage Test Blocker"⟩
  front := { name := "Barbed Barrage Test Blocker", types := [.action], defense := some 3 } }

private def targetAlly (ward : Bool) : CardDef := {
  id := ⟨"Barbed Barrage Test Ally"⟩
  front := {
    name := "Barbed Barrage Test Ally"
    types := [.action]
    subtypes := [.ally]
    life := some 3
    keywords := if ward then [.ward 2] else [] } }

private def board (card : CardDef) (extra : List CardDef := []) (upf : Bool := false) :
    Option (GameState × ObjId) := do
  let bow := ARC.ARC_040
  let s : GameState := {
    config := if upf then { format := .upf, mode := .upf 3 } else .ccDuel
    cards := ⟨[card, bow, blocker] ++ extra⟩
    turn := 5, active := some payer, phase := .actionPhase
    turnOrder := if upf then [payer, opponent, third] else [payer, opponent]
    pending := [.priority payer 0] }
  let s := (((s.setLife payer 20).setLife opponent 20).setLife third 20).setPool payer {
    actionPoints := 2, resources := 6 }
  let (s, _) ← placeCard s payer .weapon bow
  placeCard s payer .arsenal card

private def noExtraTarget : Option Bool := do
  let card := SEA.SEA_098_R
  let (s, arrow) ← board card
  let declared ← runActions s [act (.playCard arrow)]
  let attack ← runActions declared passBoth
  let link ← attack.combat.bind CombatChain.activeLink?
  return card.wfBool && !(legalActions declared).contains (act (.pickMay true)) &&
    link.attackRecipients == [.hero opponent] && (attack.poolOf payer).resources == 5

private def declineExtraTarget : Option Bool := do
  let ally := targetAlly false
  let (s, arrow) ← board SEA.SEA_098_R [ally]
  let (s, _) ← placeCard s opponent .permanent ally
  let offered ← runActions s [act (.playCard arrow)]
  let declared ← runActions offered [act (.pickMay false), act (.pickHeroTarget opponent)]
  let attack ← runActions declared passBoth
  let link ← attack.combat.bind CombatChain.activeLink?
  return (legalActions offered).contains (act (.pickMay true)) &&
    link.attackRecipients == [.hero opponent] && (attack.poolOf payer).resources == 5

private def heroAndAlly (ward allyFirst : Bool) : Option Bool := do
  let card := SEA.SEA_098_R
  let ally := targetAlly ward
  let (s, arrow) ← board card [ally]
  let (s, allyId) ← placeCard s opponent .permanent ally
  let (s, defense) ← placeInHand s opponent blocker
  let chosen ← runActions s [act (.playCard arrow), act (.pickMay true), act (.pickObjectTarget allyId)]
  let attacking ← runActions chosen (act (.pickHeroTarget opponent) :: passBoth)
  let entered ← attacking.combat.bind CombatChain.activeLink?
  let defending ← runActions attacking passBoth
  let cards := if ward then [] else [act (.defendCard defense) opponent]
  let ordering ← runActions defending (cards ++ [act .defendDone opponent] ++ passBoth ++ passBoth)
  let chosenTarget := if allyFirst then act (.pickObjectTarget allyId) else act (.pickHeroTarget opponent)
  let damaged ← runActions ordering [chosenTarget]
  let link ← damaged.combat.bind CombatChain.activeLink?
  let allyDamage := if ward && !allyFirst then 0 else 5
  let heroDamage := if ward then 3 else 2
  let expected : List (AttackTarget × Nat) := if allyFirst then [(.ally allyId, allyDamage), (.hero opponent, heroDamage)]
    else [(.hero opponent, heroDamage), (.ally allyId, allyDamage)]
  return !(legalActions chosen).contains (act (.pickObjectTarget allyId)) &&
    entered.attackRecipients == [.ally allyId, .hero opponent] &&
    (attacking.poolOf payer).resources == 2 && !(legalActions ordering).contains (act .cancelPlay) &&
    damaged.lifeOf opponent == 20 - heroDamage && link.hit && link.targetDamage == expected &&
    damaged.locate allyId == none

private def twoDefendingHeroes (bonus : Bool) : Option Bool := do
  let raw := SEA.SEA_098_R
  let card := { raw with front := { raw.front with
      abilities := [.triggered .onHitHero false none none { body := .prim (.gainLife .controller (.const 1)) }] } }
  let (s, arrow) ← board card [] true
  let (s, wall) ← placeInHand s opponent blocker
  let (s, otherWall) ← placeInHand s third blocker
  let gained : ContinuousEffect := {
    id := s.nextTimestamp
    source := arrow
    controller := payer
    target := .attacksTargetingHero opponent
    op := .addPower 2
    duration := .thisTurn
    timestamp := ⟨s.nextTimestamp⟩ }
  let s := if bonus then { s with activeEffects := [gained], nextTimestamp := s.nextTimestamp + 1 } else s
  let attacking ← runActions s ([act (.playCard arrow), act (.pickMay true),
    act (.pickHeroTarget third), act (.pickHeroTarget opponent)] ++ threePasses)
  let first ← runActions attacking threePasses
  let blocked ← runActions first [act (.defendCard wall) opponent]
  let second ← runActions blocked [act .defendDone opponent]
  let defended ← runActions second [act (.defendCard otherWall) third, act .defendDone third]
  let damaged ← runActions defended (threePasses ++ threePasses)
  let link ← damaged.combat.bind CombatChain.activeLink?
  let damage := if bonus then 4 else 2
  return link.targetDamage == [(.hero opponent, damage), (.hero third, damage)] &&
    damaged.lifeOf opponent == 20 - Int.ofNat damage && damaged.lifeOf third == 20 - Int.ofNat damage &&
    damaged.pendingTriggers.length == 2

private def globalDefenseLimit (keyword : KeywordInst) : Option Bool := do
  let raw := SEA.SEA_098_R
  let card := { raw with front := { raw.front with keywords := keyword :: raw.front.keywords } }
  let (s, arrow) ← board card [] true
  let (s, firstBlocker) ← placeInHand s opponent blocker
  let (s, secondBlocker) ← placeInHand s third blocker
  let attacking ← runActions s ([act (.playCard arrow), act (.pickMay true),
    act (.pickHeroTarget opponent), act (.pickHeroTarget third)] ++ threePasses)
  let defending ← runActions attacking threePasses
  let other ← runActions defending [act (.defendCard firstBlocker) opponent, act .defendDone opponent]
  let damaged ← runActions other ([act .defendDone third] ++ threePasses ++ threePasses)
  let link ← damaged.combat.bind CombatChain.activeLink?
  return !(legalActions other).contains (act (.defendCard secondBlocker) third) &&
    link.targetDamage == [(.hero opponent, 2), (.hero third, 5)]

private def mandatorySpectraTarget : Option Bool := do
  let card := SEA.SEA_098_R
  let aura : CardDef := {
    id := ⟨"Barbed Barrage Test Spectra"⟩
    front := {
      name := "Barbed Barrage Test Spectra"
      types := [.instant]
      subtypes := [.aura]
      keywords := [.spectra]
      abilities := [.static_ none .self_ .mustBeAttackTarget] } }
  let (s, arrow) ← board card [aura]
  let (s, spectra) ← placeCard s opponent .permanent aura
  let choosing ← runActions s [act (.playCard arrow), act (.pickMay true)]
  let declared ← runActions choosing [act (.pickObjectTarget spectra), act (.pickHeroTarget opponent)]
  let destroyed ← resolveSingleTrigger declared
  let attacking ← runActions destroyed passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return !(legalActions choosing).contains (act (.pickHeroTarget opponent)) &&
    destroyed.locate spectra == none && link.attackRecipients == [.hero opponent]

private def lethalHeroThenAlly : Option Bool := do
  let ally := targetAlly false
  let (s, arrow) ← board SEA.SEA_098_R [ally]
  let (s, allyId) ← placeCard (s.setLife opponent 4) opponent .permanent ally
  let attacking ← runActions s ([act (.playCard arrow), act (.pickMay true),
    act (.pickHeroTarget opponent), act (.pickObjectTarget allyId)] ++ passBoth)
  let defending ← runActions attacking passBoth
  let ordering ← runActions defending ([act .defendDone opponent] ++ passBoth ++ passBoth)
  let (damaged, events) ← (step 64 ordering (act (.pickHeroTarget opponent))).toOption
  return damaged.result.isSome && events.contains (.damageDealt opponent .physical 5) &&
    events.contains (.damageDealtToLivingCard allyId .physical 5)

#guard lethalHeroThenAlly == some true

private def equipmentDefenseRecipient : Option Bool := do
  let armor := WTR.WTR_116
  let (s, arrow) ← board SEA.SEA_098_R [armor] true
  let (s, equipment) ← placeCard s opponent .arms armor
  let attacking ← runActions s ([act (.playCard arrow), act (.pickMay true),
    act (.pickHeroTarget opponent), act (.pickHeroTarget third)] ++ threePasses)
  let combat ← attacking.combat
  let reaction := { attacking with
    combat := some { combat with step := .reaction }
    pending := [.run opponent equipment false [] [.defendWithSourceEquipment .mandatory]] }
  let offered ← ((advance 64 reaction []).toOption).map Prod.fst
  let finished ← runActions offered [act (.pickHeroTarget third) opponent]
  let link ← finished.combat.bind CombatChain.activeLink?
  let equipped ← link.defending.head?
  return (legalActions offered).contains (act (.pickHeroTarget opponent) opponent) &&
    link.defendersAgainst (.hero opponent) == [] && link.defendersAgainst (.hero third) == [equipped]

#guard equipmentDefenseRecipient == some true
#guard mandatorySpectraTarget == some true
#guard noExtraTarget == some true
#guard declineExtraTarget == some true
#guard heroAndAlly false true == some true
#guard heroAndAlly true true == some true
#guard heroAndAlly true false == some true
#guard twoDefendingHeroes false == some true
#guard twoDefendingHeroes true == some true
#guard globalDefenseLimit .dominate == some true
#guard globalDefenseLimit .overpower == some true

end FabTest.SeaBarbedBarrage
