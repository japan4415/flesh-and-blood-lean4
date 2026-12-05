module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.DtdSoulRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def plain := WTR.WTR_203_R
private def yellow := FabCards.MON.MON_015_Y
private def hero := WTR.WTR_001
private def rune := ARC.runechantToken

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[plain, yellow, hero, rune, DYN.DYN_244] ++ cards⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent],
      phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { resources := 4, actionPoints := 2 }

private def act (choice : ActionKind) : Action := ⟨.player payer, choice⟩

private def prayer (matchesColor chargeNew : Bool) : Option Bool := do
  let card := DTD.DTD_053_Y
  let top := if matchesColor then yellow else plain
  let (s, prayer) ← placeInHand (board [card]) payer card
  let (s, original) ← placeInHand s payer plain
  let (s, _) ← placeCard s payer .deck top
  let deciding ← runActions s (act (.playCard prayer) :: passBoth)
  let select (chosen : Option ObjId) := act (.pickShuffleCard chosen)
  let after ← if !matchesColor then some deciding else do
    let fresh ← (deciding.zone (.player payer .hand)).find? fun id => (deciding.cardDefOf? id).any (·.id == yellow.id)
    runActions deciding [select (some (if chargeNew then fresh else original)), select none]
  return card.wfBool && after.chargedThisTurn.contains payer == matchesColor &&
    (after.zone (.player payer .soul)).length == (if matchesColor then 1 else 0) &&
    (after.zone (.player payer .deck)).length == (if matchesColor then 0 else 1) &&
    (after.zone (.player payer .hand)).length == 1 &&
    after.activeEffects.any (fun effect => effect.target == .nextAttack .any && effect.op == .addPower 2)

#guard [true, false].all fun matchesColor => [true, false].all fun chargeNew =>
  prayer matchesColor chargeNew == some true

private def scepter (aimAlly : Bool) (amp prevent : Nat) : Option Bool := do
  let card := DTD.DTD_210
  let ally : CardDef :=
    { id := ⟨"pain-fixture-ally"⟩
      front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 7 } }
  let (s, source) ← placeCard (board [card, ally]) payer .weapon card
  let (s, ally) ← placeCard s opponent .permanent ally
  let (s, friendly) ← placeCard s payer .hero hero
  let (s, rival) ← placeCard s opponent .hero hero
  let s := if amp == 0 then s else (execPrim s payer source [] (.amp .controller amp)).1
  let s := if prevent == 0 then s else
    (execPrim s opponent rival [] (.preventNextDamage .controller (.const prevent) .thisTurn)).1
  let activate (target : ObjId) := act (.activateAbility source 0 (some target))
  let resolved ← runActions s (activate (if aimAlly then ally else rival) :: passBoth)
  let amount := 1 + amp - if aimAlly then 0 else prevent
  let injured := if aimAlly then
    (resolved.obj? ally).any (fun o => o.life == some (7 - Int.ofNat amount)) && resolved.lifeOf opponent == 40
    else resolved.lifeOf opponent == 40 - Int.ofNat amount
  return card.wfBool && !(legalActions s).contains (activate friendly) && injured &&
    controlledPermanentCount resolved payer rune.id == amount && (resolved.poolOf payer).resources == 2

#guard scepter false 0 0 == some true && scepter false 0 1 == some true &&
  scepter false 2 0 == some true && scepter true 2 0 == some true

private def diadem (accept : Bool) : Option Bool := do
  let card := DTD.DTD_217
  let ward : CardDef :=
    { id := ⟨"diadem-fixture-ward"⟩
      front := { name := "Fixture ward", types := [.action], subtypes := [.aura], keywords := [.ward 1] } }
  let (s, equipment) ← placeCard (board [card, ward]) payer .head card
  let (s, aura) ← placeCard s payer .permanent ward
  let destroy (s : GameState) (id : ObjId) : Option GameState :=
    let work := Frame.run payer equipment false [] [.prim (.destroy (.declared id))]
    (advance 64 { s with pending := work :: .flushTriggers :: s.pending } []).toOption.map Prod.fst
  let destroyed ← destroy s aura
  let payable ← resolveSingleTrigger destroyed
  let settled ← runActions payable [act (.pickMay accept)]
  let next ← destroy settled equipment
  return card.wfBool && destroyed.pendingTriggers.length == 1 && next.pendingTriggers.isEmpty &&
    (next.poolOf payer).resources == (if accept then 3 else 4) &&
    controlledPermanentCount next payer DYN.DYN_244.id == (if accept then 1 else 0)

#guard [true, false].all fun accept => diadem accept == some true

end FabTest.DtdSoulRewards
