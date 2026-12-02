module

import FabCards.EVO
import FabCards.MST
import FabCards.OMN
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.MST
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoEquippingSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def baseFor (slot : Subtype) : CardDef :=
  { id := ⟨"fixture-base"⟩
    front := {
      name := "Fixture Base", types := [.equipment], subtypes := [.base, slot]
      defense := some 1, keywords := [.battleworn] } }

private def hero : CardDef :=
  { id := ⟨"fixture-evo-hero"⟩
    front := { name := "Fixture hero", types := [.hero], life := some 40, intellect := some 4 } }

private def attack : CardDef :=
  { id := ⟨"fixture-evo-attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      power := some 5, cost := some { actionPoints := 1, resources := 3 }
      defense := some 3 } }

private def destroyEvo : CardDef :=
  { id := ⟨"fixture-destroy-evo"⟩
    front := { name := "Fixture destroy Evo", types := [.instant], playEffect := some {
      body := .destroyPermanentChoice .controller { subtypes := [.evo] } false .nop .nop } } }

private def fixture (cards : List CardDef) : GameState :=
  let game : GameState := {
    config := .ccDuel, cards := ⟨[hero, attack, destroyEvo, DYN.DYN_246] ++ cards⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((game.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 6, resources := 15 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def cast (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def transform (card : CardDef) (zone : ZoneKind) (slot : EquipSlot) (tag : Subtype) : Option Bool := do
  let base := baseFor tag
  let start := fixture [base, card]
  let (inventory, reserve) ← placeCard start payer .inventory card
  let (withBase, before) ← placeCard start payer zone base
  let worn := updateSingleObject withBase before (·.addCounterVal .minusOneDefense 1)
  let equipped ← cast worn card
  let [id] := equipped.zone (.player payer zone) | none
  let [under] := underlyingEquipment equipped payer slot | none
  let noBase ← cast start card
  let cleared ← cast equipped destroyEvo
  return loadoutCanAddDeck inventory payer reserve && (loadoutEquipDest? inventory payer reserve).isNone &&
    (equipped.locate before).isNone && under != before &&
    (equipped.obj? under).any (fun o => o.minusDefenseCounters == 0 && o.subCardOf == some id) &&
    (equipped.cardDefOf? id).any (·.id == card.id) &&
    (noBase.zone (.player payer zone)).isEmpty && (noBase.zone (.player payer .graveyard)).length == 1 &&
    (cleared.zone (.player payer zone)).isEmpty && (cleared.zone (.player payer .subcards)).isEmpty &&
    (cleared.zone (.player payer .graveyard)).countP (fun card =>
      (cleared.cardDefOf? card).any (·.id == base.id)) == 1

#guard [
  (EVO.EVO_042_R, ZoneKind.head, EquipSlot.head, Subtype.head),
  (EVO.EVO_043_R, .chest, .chest, .chest),
  (EVO.EVO_044_R, .arms, .arms, .arms),
  (EVO.EVO_045_R, .legs, .legs, .legs)
].all fun (card, zone, slot, tag) => transform card zone slot tag == some true

private def zoom (accept : Bool) : Option Bool := do
  let card := EVO.EVO_050_Y
  let base := baseFor .head
  let (s, _) ← placeCard (fixture [base, card]) payer .head base
  let (s, drawId) ← placeCard s payer .deck attack
  let (s, choice) ← placeInHand s payer attack
  let equipped ← cast s card
  let choosing ← resolveSingleTrigger equipped
  let selected ← if accept then runActions choosing [act (.pickShuffleCard (some choice))] else some choosing
  let done ← runActions selected [act (.pickShuffleCard none)]
  return (done.zone (.player payer .banished)).length == (if accept then 1 else 0) &&
    (done.locate choice).isNone == accept && (done.locate drawId).isNone == accept &&
    (done.zone (.player payer .hand)).length == 1

#guard [false, true].all fun accept => zoom accept == some true

private def buzz : Option Bool := do
  let card := EVO.EVO_051_Y
  let sentry := EVO.EVO_043_R
  let base := baseFor .chest
  let (s, _) ← placeCard (fixture [base, card, sentry]) payer .chest base
  let first ← cast s sentry
  let [previous] := first.zone (.player payer .chest) | none
  let second ← cast first card
  let finished ← resolveSingleTrigger second
  let materials := underlyingEquipment finished payer .chest
  return (finished.locate previous).isNone && materials.length == 2 &&
    materials.any (fun id => (finished.cardDefOf? id).any (·.id == sentry.id)) &&
    materials.any (fun id => (finished.cardDefOf? id).any (·.id == base.id)) &&
    (finished.poolOf payer).resources == 14

#guard buzz == some true

private def targetAttack (card : CardDef) (tag : Subtype) (zone : ZoneKind) (isPower choose : Bool) : Option Bool := do
  let base := baseFor tag
  let (s, _) ← placeCard (fixture [base, card]) payer zone base
  let attacking ← cast s attack
  let id ← (attacking.combat.bind CombatChain.activeLink?).bind (·.attack)
  let equipped ← cast attacking card
  let [trigger] := equipped.pendingTriggers | none
  let stacked ← runActions equipped [act (.pickTriggerStart payer),
    act (.pickTrigger trigger.id none (if choose then some id else none))]
  let finished ← runActions stacked passBoth
  let link ← finished.combat.bind CombatChain.activeLink?
  return (trigger.targetChoices equipped).contains (none, none) &&
    (trigger.targetChoices equipped).contains (none, some id) &&
    linkAttackPower finished link == (if choose && isPower then 6 else 5) &&
    linkHasKeyword finished link .goAgain == (choose && !isPower)

#guard [false, true].all fun choose =>
  targetAttack EVO.EVO_052_Y .arms .arms true choose == some true &&
  targetAttack EVO.EVO_053_Y .legs .legs false choose == some true

private def heartdrive : Option Bool := do
  let card := MST.MST_229_B
  let base := baseFor .chest
  let (s, _) ← placeCard (fixture [base, card]) payer .chest base
  let equipped ← cast s card
  let charged ← resolveSingleTrigger equipped
  let attacking ← cast charged attack
  let finished ← runActions attacking (passBoth ++ [other .defendDone] ++ passBoth ++ passBoth ++ passBoth)
  let next ← cast finished attack
  return (attacking.poolOf payer).resources == 13 && (next.poolOf payer).resources == 10

#guard heartdrive == some true

private def shortcircuit : Option Bool := do
  let card := MST.MST_230_B
  let base := baseFor .arms
  let (s, _) ← placeCard (fixture [base, card]) payer .arms base
  let (s, target) ← placeCard s opponent .hero hero
  let equipped ← cast s card
  let [trigger] := equipped.pendingTriggers | none
  let stacked ← runActions equipped [act (.pickTriggerStart payer), act (.pickTrigger trigger.id none (some target))]
  let finished ← runActions stacked passBoth
  return finished.lifeOf opponent == 39

#guard shortcircuit == some true

private def arcbane : Option Bool := do
  let card := OMN.OMN_236_B
  let base := baseFor .arms
  let (s, _) ← placeCard (fixture [base, card]) payer .arms base
  let equipped ← cast s card
  let finished ← resolveSingleTrigger equipped
  return (finished.zone (.player payer .permanent)).any fun id =>
    (finished.cardDefOf? id).any (·.id == DYN.DYN_246.id)

#guard arcbane == some true


private def transformDefendingBase : Option Bool := do
  let card := EVO.EVO_051_Y
  let base := baseFor .chest
  let (s, baseId) ← placeCard (fixture [base, card]) opponent .chest base
  let (s, evoId) ← placeInHand s opponent card
  let starting ← cast s attack
  let defending ← runActions starting passBoth
  let guarded ← runActions defending [other (.defendCard baseId), other .defendDone]
  let window ← if (legalActions guarded).contains (other (.playCard evoId)) then some guarded
    else runActions guarded [act .pass]
  let announced ← runActions window [other (.playCard evoId)]
  let passes := if (legalActions announced).contains (act .pass) then passBoth else passBoth.reverse
  let equipped ← runActions announced passes
  let link ← equipped.combat.bind CombatChain.activeLink?
  let [newEvo] := equipped.zone (.player opponent .chest) | none
  let finished ← resolveSingleTrigger equipped
  return (finished.locate baseId).isNone && linkTotalDefense equipped link == 0 &&
    (finished.cardDefOf? newEvo).any (·.id == card.id) &&
    (underlyingEquipment finished opponent .chest).length == 1

#guard transformDefendingBase == some true

private def costlyEvo (id : String) (slot : EquipSlot) (tag : Subtype) : CardDef :=
  { id := ⟨id⟩
    front := {
      name := "Fixture costly Evo", types := [.action, .equipment], subtypes := [.evo, tag]
      cost := some { actionPoints := 1, resources := 2 }
      playEffect := some { body := .prim (.equipEvo slot) } } }

private def betaDiscount (card : CardDef) (zone : ZoneKind) (slot : EquipSlot) (tag : Subtype) : Option Bool := do
  let base := baseFor tag
  let next := costlyEvo "fixture-next-evo" slot tag
  let different := costlyEvo "fixture-other-evo" (if slot == .arms then .head else .arms)
    (if tag == .arms then .head else .arms)
  let (s, _) ← placeCard (fixture [base, card, next, different]) payer zone base
  let initial ← cast s card
  let [top] := initial.zone (.player payer zone) | none
  let upgraded ← cast initial next
  let buried := underlyingEquipment upgraded payer slot
  return (initial.poolOf payer).resources == 15 &&
    (modifiedCardPlayCost initial payer different).resources == 2 &&
    (modifiedCardPlayCost initial opponent next).resources == 2 &&
    (upgraded.poolOf payer).resources == 14 &&
    (upgraded.locate top).isNone && buried.length == 2 &&
    buried.any (fun id => (upgraded.cardDefOf? id).any (·.id == card.id)) &&
    (modifiedCardPlayCost upgraded payer next).resources == 2

#guard [
  (PEN.PEN_068_B, ZoneKind.head, EquipSlot.head, Subtype.head),
  (PEN.PEN_069_B, .chest, .chest, .chest),
  (PEN.PEN_070_B, .arms, .arms, .arms),
  (PEN.PEN_071_B, .legs, .legs, .legs)
].all fun (card, zone, slot, tag) => betaDiscount card zone slot tag == some true

private def mechAttack : CardDef :=
  { attack with id := ⟨"fixture-mech-attack"⟩
                front := { attack.front with supertypes := [.class_ .mechanologist] } }

private def recallBanished (accept : Bool) : Option Bool := do
  let card := MST.MST_228_B
  let base := baseFor .head
  let (s, _) ← placeCard (fixture [base, card, mechAttack]) payer .head base
  let (s, oldTop) ← placeCard s payer .deck attack
  let (s, selected) ← placeCard s payer .banished mechAttack
  let (s, hidden) ← placeCard s payer .banished mechAttack
  let (s, wrongClass) ← placeCard s payer .banished attack
  let (s, theirCard) ← placeCard s opponent .banished mechAttack
  let s := updateSingleObject s hidden fun object => { object with faceDown := true }
  let equipped ← cast s card
  let choice ← resolveSingleTrigger equipped
  let .chooseShuffleCards _ 1 [candidate] [] false (some options) :: _ := choice.pending | none
  let picked ← if accept then runActions choice [act (.pickShuffleCard (some selected))] else some choice
  let done ← runActions picked [act (.pickShuffleCard none)]
  let deck := done.zone (.player payer .deck)
  return candidate == selected && options.mayFail && !options.shuffleAfter &&
    (if accept then deck.length == 2 && deck[1]? == some oldTop &&
      deck.head?.any (fun id => (done.cardDefOf? id).any (·.id == mechAttack.id))
     else deck == [oldTop]) &&
    (done.locate selected).isNone == accept &&
    (done.zone (.player payer .banished)).contains hidden &&
    (done.zone (.player payer .banished)).contains wrongClass &&
    (done.zone (.player opponent .banished)).contains theirCard

#guard [false, true].all fun accept => recallBanished accept == some true

private def speedslip (printedBoost extraCost accept cancel : Bool) : Option Bool := do
  let card := MST.MST_231_B
  let base := baseFor .legs
  let follow : CardDef := { attack with
    id := ⟨"fixture-speedslip-attack"⟩
    front := { attack.front with
      keywords := if printedBoost then [.boost] else []
      playEffect := if extraCost then
        some { extraCosts := [{ cost := .payResources 1, optional := true }], body := .nop } else none } }
  let nonAttackAction : CardDef := {
    id := ⟨"fixture-speedslip-nonattack"⟩
    front := { name := "Fixture action", types := [.action], cost := some { actionPoints := 1 } } }
  let (s, _) ← placeCard (fixture [base, card, mechAttack, follow, nonAttackAction]) payer .legs base
  let (s, _) ← placeCard s payer .deck mechAttack
  let (s, _) ← placeCard s payer .deck mechAttack
  let (s, _) ← placeCard s payer .deck mechAttack
  let equipped ← cast s card
  let charged ← resolveSingleTrigger equipped
  let nonAttack ← cast charged nonAttackAction
  let (s, id) ← placeInHand nonAttack payer follow
  let announced ← runActions s [act (.playCard id)]
  let choice ← if cancel then runActions announced [act .cancelPlay, act (.playCard id)] else some announced
  let .chooseOptionalPlayCost _ _ _ _ _ (.boost offers) :: _ := choice.pending | none
  let boostChoices := List.replicate (if printedBoost then 2 else 1) (act (.pickMay accept))
  let paid ← runActions choice (boostChoices ++ (if extraCost then [act (.pickMay true)] else []))
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let completed ← runActions attacking (passBoth ++ [other .defendDone] ++ passBoth ++ passBoth ++ passBoth)
  let (withNext, nextId) ← placeInHand completed payer attack
  let next ← runActions withNext [act (.playCard nextId)]
  let nextOffersBoost := match next.pending with
    | .chooseOptionalPlayCost _ _ _ _ _ (.boost _) :: _ => true
    | _ => false
  return offers == (if printedBoost then 2 else 1) &&
    (attacking.zone (.player payer .banished)).length == (if accept then offers else 0) &&
    linkHasKeyword attacking link .goAgain == accept &&
    (paid.poolOf payer).resources == (if extraCost then 11 else 12) && !nextOffersBoost

#guard [false, true].all fun printedBoost => [false, true].all fun extraCost =>
  [false, true].all fun accept => [false, true].all fun cancel =>
    speedslip printedBoost extraCost accept cancel == some true

end FabTest.EvoEquippingSimulations
