module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.ElectromagneticSomersault

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (resources : Nat) : CardDef := {
  id := ⟨"Electromagnetic Somersault fixture attack " ++ toString resources⟩
  front := {
    name := "Fixture Attack " ++ toString resources, types := [.action], subtypes := [.attack],
    power := some 6, defense := some 1, cost := some { actionPoints := 1, resources } } }

private def defense : CardDef := {
  id := ⟨"Electromagnetic Somersault fixture non-attack"⟩
  front := {
    name := "Fixture Non-Attack", types := [.action], defense := some 1,
    cost := some { actionPoints := 1, resources := 2 } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def block (card : ObjId) : Action := ⟨.player opponent, .defendCard card⟩

private def field (spell : CardDef) : Option (GameState × ChainLink) := do
  let base : GameState := {
    config := .ccDuel, cards := ⟨[spell, attack 0, attack 1, attack 2, defense]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((base.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 2 }
  let (s, incoming) ← placeInHand s payer (attack 2)
  let (s, instant) ← placeInHand s payer spell
  let (s, zero) ← placeInHand s opponent (attack 0)
  let (s, one) ← placeInHand s opponent (attack 1)
  let (s, nonAttack) ← placeInHand s opponent defense
  let blocking ← runActions s (act (.playCard incoming) :: passBoth ++ passBoth)
  let reaction ← runActions blocking
    ([block zero, block one, block nonAttack, ⟨.player opponent, .defendDone⟩] ++ passBoth)
  let link ← reaction.combat.bind CombatChain.activeLink?
  let selecting ← runActions reaction (act (.playCard instant) :: passBoth)
  return (selecting, link)

private def scenario (spell : CardDef) (minimum : Nat) (decline : Bool) : Option Bool := do
  let (selecting, link) ← field spell
  let .chooseModal _ _ _ _ choices _ :: _ := selecting.pending | none
  let chosen ← runActions selecting [act (.pickMode (if decline then 0 else 1))]
  let selected ← if decline || minimum == 2 then some chosen else do
    let .chooseModal _ _ _ _ choices _ :: _ := chosen.pending | none
    let index ← choices.findIdx? fun
      | .prim (.chooseDefendingCardMove (.returnAtLinkResolution [_, defender] false) _) =>
        (chosen.cardDefOf? defender).any (·.id == (attack minimum).id)
      | _ => false
    runActions chosen [act (.pickMode index)]
  let [source] := link.attack.toList | none
  let watched := selected.delayedTriggers.any (·.watch == .combatLinkResolves link.linkId)
  let resolving ← runActions selected (passBoth ++ passBoth)
  let settled ← if decline then some resolving else resolveSingleTrigger resolving
  let current ← settled.combat.bind CombatChain.activeLink?
  let waiting := settled.delayedTriggers.any (·.watch == .combatLinkResolves link.linkId)
  let ownersCard := fun player card =>
    (settled.zone (.player player .hand)).any (fun id => (settled.cardDefOf? id).any (·.id == card))
  return spell.wfBool && choices.length == 4 - minimum && watched == !decline &&
    (selected.zone .combatChain).contains source && (selected.zone (.player opponent .hand)).isEmpty &&
    !waiting && current.linkId == link.linkId && current.damageDealt == 3 &&
    (settled.lifeOf opponent == 17) &&
    ownersCard payer (attack 2).id == !decline &&
    (settled.zone (.player opponent .hand)).length == (if decline || minimum == 2 then 0 else 1) &&
    (minimum == 2 || decline || ownersCard opponent (attack minimum).id)

private def chainClosesEarly : Option Bool := do
  let (selecting, link) ← field ROS.ROS_085_R
  let selected ← runActions selecting [act (.pickMode 2), act (.pickMode 0)]
  let liveAttack ← link.attack
  let (broken, _) := destroyManyObjs selected [liveAttack]
  let closed ← runActions broken (passBoth ++ passBoth)
  return closed.combat.isNone && (closed.zone (.player opponent .hand)).isEmpty &&
    !(closed.delayedTriggers.any (·.watch == .combatLinkResolves link.linkId)) &&
    (closed.zone (.player opponent .graveyard)).length == 3

#guard scenario ROS.ROS_085_R 0 false == some true
#guard scenario ROS.ROS_086_Y 1 false == some true
#guard scenario ROS.ROS_087_B 2 false == some true
#guard scenario ROS.ROS_085_R 0 true == some true
#guard chainClosesEarly == some true

end FabTest.ElectromagneticSomersault
