module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.ValorChargeActivation

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"valor-fixture-hero"⟩
    front := { name := "Fixture hero", types := [.hero], life := some 40
               abilities := [.triggered .onCharge false none none { body := .prim (.gainLife .controller (.const 1)) }] } }

private def attack : CardDef :=
  { id := ⟨"valor-fixture-attack"⟩
    front := { name := "Fixture attack", types := [.action], subtypes := [.attack], power := some 3 } }

private def handCard : CardDef :=
  { id := ⟨"valor-fixture-payment"⟩,
    front := { name := "Fixture payment", types := [.action], color := some .blue, pitch := some 3 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def playValor (card : CardDef) (bonus : Nat) (pitch : Bool) : Option Bool := do
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[card, hero, attack, handCard]⟩, active := some payer, turn := 5
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((initial.setLife payer 40).setLife opponent 40).setPool payer
    { actionPoints := 2, resources := if pitch then 0 else 1 }
  let (s, _) ← placeCard s payer .hero hero
  let (s, auraCard) ← placeInHand s payer card
  let (s, selected) ← placeInHand s payer handCard
  let (s, payment) ← placeInHand s payer handCard
  let (s, handAttack) ← placeInHand s payer attack
  let entered ← runActions s (act (.playCard auraCard) :: passBoth)
  let [aura] := entered.zone (.player payer .permanent) | none
  let defending ← runActions entered (act (.playCard handAttack) :: passBoth ++ passBoth)
  let reaction ← runActions defending ([⟨.player opponent, .defendDone⟩] ++ passBoth)
  let link ← reaction.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let activate := act (.activateAbility aura 0 (some target))
  let choosing ← runActions reaction [activate]
  let rolledBack ← runActions choosing [act .cancelPlay]
  let reserved ← runActions choosing [act (.pickHandCostCard selected)]
  let paid ← if pitch then runActions reserved [act (.pitchCard payment)] else some reserved
  let afterCharge ← resolveSingleTrigger paid
  let resolved ← runActions afterCharge passBoth
  let resolvedLink ← resolved.combat.bind CombatChain.activeLink?
  return card.wfBool && (rolledBack.locate aura).isSome && (rolledBack.locate selected).isSome &&
    rolledBack.chargedThisTurn.isEmpty && (paid.locate aura).isNone &&
    (paid.zone (.player payer .soul)).length == 1 &&
    paid.chargedThisTurn == [payer] && paid.lifeOf payer == 40 && afterCharge.lifeOf payer == 41 &&
    (paid.poolOf payer).resources == (if pitch then 2 else 0) &&
    (!pitch || !(legalActions reserved).contains (act (.pitchCard selected))) &&
    linkAttackPower resolved resolvedLink == 3 + bonus

#guard [(DTD.DTD_060_R, 3), (DTD.DTD_061_Y, 2), (DTD.DTD_062_B, 1)].all fun (card, bonus) =>
  [false, true].all fun pitch => playValor card bonus pitch == some true

end FabTest.ValorChargeActivation
