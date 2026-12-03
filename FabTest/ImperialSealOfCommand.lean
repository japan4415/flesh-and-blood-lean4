module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.ImperialSealOfCommand

open Fab FabCards FabTest.CruSimulationFixtures

private def sealCard := HNT.HNT_228_R

private def hero (royal : Bool) : CardDef := {
  id := ⟨if royal then "Imperial Seal fixture Royal hero" else "Imperial Seal fixture hero"⟩
  front := {
    name := "Fixture Hero", types := [.hero], life := some 30,
    supertypes := if royal then [.talent .royal] else [] } }

private def attack : CardDef := {
  id := ⟨"Imperial Seal fixture attack"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 2,
    cost := some { actionPoints := 1 } } }

private def reaction : CardDef := {
  id := ⟨"Imperial Seal fixture reaction"⟩
  front := { name := "Fixture Reaction", types := [.defenseReaction], defense := some 3, cost := some {} } }

private def device : CardDef := {
  id := ⟨"Imperial Seal fixture reaction ability"⟩
  front := {
    name := "Fixture Reaction Equipment", types := [.equipment], subtypes := [.arms],
    abilities := [
      .static_ none .self_ .extraArsenalWithFaceUpCard,
      .activated .defenseReaction false {} [] none false {}] } }

private def dagger : CardDef := {
  id := ⟨"Imperial Seal fixture dagger"⟩
  front := { name := "Fixture Dagger", types := [.weapon], subtypes := [.dagger, .oneHanded], power := some 1 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def start (royal : Bool) : Option GameState := do
  let base : GameState := {
    config := .ccDuel, cards := ⟨[sealCard, hero royal, attack, reaction, device, dagger]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((base.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, _) ← placeCard s payer .hero (hero royal)
  let (s, item) ← placeCard s payer .permanent sealCard
  runActions s (act (.activateAbility item 0 none) :: passBoth)

private def scenario (royal : Bool) : Option Bool := do
  let active ← start royal
  let (s, swing) ← placeInHand active payer attack
  let (s, spell) ← placeInHand s opponent reaction
  let (s, equipment) ← placeCard s opponent .arms device
  let (s, _) ← placeCard s opponent .arsenal attack
  let (s, _) ← placeCard s opponent .arsenal reaction
  let blocking ← runActions s (act (.playCard swing) :: passBoth ++ passBoth)
  let window ← runActions blocking (defend .defendDone :: passBoth ++ [act .pass])
  let hit ← runActions window [defend .pass]
  let result ← if royal then resolveSingleTrigger hit else some hit
  return sealCard.wfBool && !(canPlayCard window opponent spell) &&
    (legalActions window).contains (defend (.activateAbility equipment 1 none)) &&
    canPlayCard (window.expireEffects .thisTurn) opponent spell &&
    result.lifeOf opponent == 28 && (result.zone (.player opponent .arsenal)).length == (if royal then 0 else 2)

private def flickConsumes : Option Bool := do
  let active ← start true
  let (s, first) ← placeCard active payer .weapon dagger
  let (s, second) ← placeCard s payer .weapon dagger
  let observed := queueRuleEventTriggers s
    [.flickedDaggerHit payer opponent first, .flickedDaggerHit payer opponent second]
  let [trigger] := observed.pendingTriggers | none
  return observed.delayedTriggers.isEmpty && trigger.effect ==
    .prim (.destroyArsenal (.seated opponent))

#guard scenario false == some true
#guard scenario true == some true
#guard flickConsumes == some true

end FabTest.ImperialSealOfCommand
