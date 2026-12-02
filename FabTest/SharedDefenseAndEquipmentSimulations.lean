module

import FabCards.EVO
import FabCards.PEN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.PEN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.SharedDefenseAndEquipmentSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attack := WTR.WTR_203_R

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨attack :: cards⟩, active := some payer, turn := 5
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let funded := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 12 }
  funded.setPool opponent { resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def startAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def openReactions (s : GameState) : Option GameState :=
  runActions s (defend .defendDone :: passBoth ++ [act .pass])

private def shieldWall (card : CardDef) (offHandOwner : PlayerId) (guardian : Bool) : Option Bool := do
  let shield :=
    { DYN.DYN_027 with front := { DYN.DYN_027.front with
      supertypes := if guardian then [.class_ .guardian] else [.generic] } }
  let (s, gear) ← placeCard (board [shield, card]) offHandOwner .weapon shield
  let (s, strike) ← placeInHand s payer attack
  let (s, reaction) ← placeInHand s opponent card
  let guarding ← startAttack s strike
  let reacting ← openReactions guarding
  let resolved ← runActions reacting (defend (.playCard reaction) :: passBoth.reverse)
  let link ← resolved.combat.bind CombatChain.activeLink?
  let base ← card.front.defense.map Int.toNat
  let (unarmed, _) ← moveRuleObj resolved gear (.player offHandOwner .graveyard)
  return linkTotalDefense resolved link == base + (if guardian && offHandOwner == opponent then 4 else 0) &&
    linkTotalDefense unarmed link == base

#guard [DYN.DYN_036_R, DYN.DYN_037_Y, DYN.DYN_038_B].all fun card =>
  [payer, opponent].all fun owner =>
    [false, true].all fun guardian => shieldWall card owner guardian == some true

private def cortex (driverOwner : PlayerId) : Option Bool := do
  let card := PEN.PEN_059
  let driver := EVO.EVO_234
  let (s, gear) ← placeCard (board [card, driver]) opponent .chest card
  let (s, item) ← placeCard s driverOwner .permanent driver
  let (s, strike) ← placeInHand s payer attack
  let guarding ← startAttack s strike
  let blocked ← runActions guarding [defend (.defendCard gear)]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let defenderId ← link.defending.head?
  let (withoutDriver, _) ← moveRuleObj blocked item (.player driverOwner .graveyard)
  return objEffectiveDefense s gear == some (if driverOwner == opponent then 2 else 0) &&
    linkTotalDefense blocked link == (if driverOwner == opponent then 2 else 0) &&
    linkTotalDefense withoutDriver link == 0 &&
    (blocked.characteristics defenderId).any (·.keywords.contains .guardwell)

#guard [payer, opponent].all fun owner => cortex owner == some true

private def seeds : Option Bool := do
  let card := ROS.ROS_035_B
  let hazard : CardDef := {
    id := ⟨"fixture-seeds-damage"⟩
    front := { name := "Fixture damage", types := [.instant], playEffect := some {
      body := .seqL [.prim (.dealDamage .arcane .controller (.const 3)),
        .prim (.dealDamage .generic .controller (.const 4))] } } }
  let (s, casting) ← placeInHand (board [card, hazard]) payer card
  let (s, spell) ← placeInHand s payer hazard
  let (s, _) ← placeCard s payer .deck hazard
  let start := act (.playCard casting)
  let (withArsenal, stored) ← placeCard s payer .arsenal attack
  let withArsenal := updateSingleObject withArsenal stored fun obj => { obj with faceDown := true }
  let announced ← runActions withArsenal [start]
  let paid ← runActions announced [act (.pickHandCostCard stored)]
  let exact := ((paid.zone (.player payer .deck)).getLast?).bind paid.cardDefOf?
  let ready ← runActions paid passBoth
  let result ← runActions ready (act (.playCard spell) :: passBoth)
  return !(legalActions s).contains start && (paid.zone (.player payer .arsenal)).isEmpty &&
    exact.any (·.id == attack.id) && ready.lifeOf payer == 30 && result.lifeOf payer == 28

#guard seeds == some true

private def aura : CardDef := {
  id := ⟨"fixture-facade-aura"⟩
  front := { name := "Fixture aura", types := [.action], subtypes := [.aura], defense := some 2 } }

private def facade (accept : Bool) : Option Bool := do
  let card := ROS.ROS_216_R
  let (s, ownAura) ← placeCard (board [card, aura]) payer .permanent aura
  let (s, otherAura) ← placeCard s opponent .permanent aura
  let (s, auraBlock) ← placeInHand s opponent aura
  let (s, normalBlock) ← placeInHand s opponent attack
  let (s, strike) ← placeInHand s payer card
  let guarding ← startAttack s strike
  let hit ← runActions guarding (defend .defendDone :: passBoth ++ passBoth)
  let choice ← resolveSingleTrigger hit
  let done ← runActions choice [act (.pickMode (if accept then 1 else 0))]
  return !(legalActions guarding).contains (defend (.defendCard auraBlock)) &&
    (legalActions guarding).contains (defend (.defendCard normalBlock)) &&
    done.lifeOf opponent == 23 && (done.locate ownAura).isSome && (done.locate otherAura).isNone == accept

#guard [false, true].all fun accept => facade accept == some true

private def nomDePlume : Option Bool := do
  let card := TCC.TCC_051
  let (s, gear) ← placeCard (board [card]) payer .head card
  let (s, _) ← placeCard s payer .deck attack
  let (s, _) ← placeCard s opponent .deck attack
  let paid ← runActions s [act (.activateAbility gear 0)]
  let resolved ← runActions paid passBoth
  return (paid.locate gear).isNone && (paid.poolOf payer).actionPoints == 2 &&
    (paid.zone (.player payer .hand)).isEmpty && (paid.zone (.player opponent .hand)).isEmpty &&
    (resolved.zone (.player payer .hand)).length == 1 && (resolved.zone (.player opponent .hand)).length == 1 &&
    (resolved.poolOf payer).actionPoints == 3

#guard nomDePlume == some true

end FabTest.SharedDefenseAndEquipmentSimulations
