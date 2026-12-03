module

import FabCards.HNT
import FabCards.PEN
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.PEN
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.EquipmentJoinsDefense

open Fab FabCards FabTest.CruSimulationFixtures

private def attacker (keyword : Option KeywordInst) : CardDef :=
  { id := ⟨"Equipment defense test attack"⟩
    front := {
      name := "Equipment defense test attack", types := [.action], subtypes := [.attack]
      power := some 6, defense := some 2, cost := some { actionPoints := 1 }, keywords := keyword.toList } }

private def held (reaction : Bool) : CardDef :=
  let typ := if reaction then CardType.attackReaction else .action
  { id := ⟨if reaction then "Test reaction defender" else "Test action defender"⟩
    front := {
      name := "Defense effect test choice", types := [typ], defense := some 3
      abilities := [.triggered .onDefend false none none {
        body := .prim (.gainLife .controller (.const 1)) }] } }

private def exercise (equipment : CardDef) (slot : ZoneKind) (origin : ZoneKind) (take block : Bool) :
    Option Bool := do
  let fromHand := origin == .hand
  let card := held fromHand
  let other := held (!fromHand)
  let attack := attacker (if !block then none else if fromHand then some .dominate else some .overpower)
  let s : GameState := {
    config := .ccDuel, cards := ⟨[equipment, card, other, attack]⟩, turn := 3, active := some payer
    turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 8, actionPoints := 3 }
  let (s, gear) ← placeCard s opponent slot equipment
  let (s, good) ← placeCard s opponent origin card
  let (s, wrong) ← placeCard s opponent .hand other
  let (s, earlier) ← placeCard s opponent .hand attack
  let (s, source) ← placeInHand s payer attack
  let s := if fromHand then s else updateSingleObject s good (fun object => { object with faceDown := true })
  let use : Action := ⟨.player opponent, .activateAbility gear 0⟩
  let pick (target : Option ObjId) : Action := ⟨.player opponent, .pickShuffleCard target⟩
  let declared ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth ++ passBoth)
  let defend := if block then [⟨.player opponent, .defendCard earlier⟩] else []
  let reacting ← runActions declared (defend ++ [⟨.player opponent, .defendDone⟩] ++ passBoth)
  let priority ← runActions reacting [⟨.player payer, .pass⟩]
  let selecting ← runActions priority (use :: passBoth.reverse)
  let selected ← if take then runActions selecting [pick (some good)] else some selecting
  let done ← runActions selected [pick none]
  let link ← done.combat.bind CombatChain.activeLink?
  let joined := link.defending.find? fun id => (done.cardDefOf? id).any (·.id == card.id)
  let success := take && !block
  let defenderRecorded := joined.any fun id => link.defendingFromHand.contains id
  let eventTrigger := joined.any fun id => done.pendingTriggers.any (·.source == id)
  return equipment.wfBool && !(legalActions declared).contains use &&
    !(legalActions selecting).contains (pick (some wrong)) && (legalActions selecting).contains (pick (some good)) &&
    (done.locate gear).isNone && (done.locate wrong) == some (.player opponent .hand) &&
    (done.locate good).isNone == success && joined.isSome == success &&
    defenderRecorded == (success && fromHand) && eventTrigger == success &&
    link.defendedActionCount == (if block || (success && !fromHand) then 1 else 0)

#guard [(HNT.HNT_220, .head, .arsenal), (PEN.PEN_316, .chest, .arsenal), (MPW.MPW_138, .arms, .hand)].all
  fun (equipment, slot, origin) => [false, true].all fun take => [false, true].all fun block =>
    exercise equipment slot origin take block == some true

end FabTest.EquipmentJoinsDefense
