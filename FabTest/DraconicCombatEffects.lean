module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DraconicCombatEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def draconic : Supertype := .talent .draconic
private def spreading := UPR.UPR_049_R

private def small : CardDef :=
  { id := ⟨"fixture-spreading-small"⟩
    front := { name := "Fixture small Draconic attack", types := [.action], subtypes := [.attack]
               supertypes := [draconic], power := some 1 } }

private def neutral : CardDef :=
  { id := ⟨"fixture-brand-neutral"⟩
    front := { name := "Fixture neutral attack", types := [.action], subtypes := [.attack]
               power := some 1 } }

private def sword : CardDef :=
  { id := ⟨"fixture-brand-sword"⟩
    front := { name := "Fixture sword", types := [.weapon], subtypes := [.sword], power := some 1 } }

private def initial (extra : List CardDef := []) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨extra ++ [spreading, small, neutral, sword]⟩
    active := some payer, turnOrder := [payer, opponent], turn := 6, phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def enter (s : GameState) (card : CardDef) : Option (GameState × ChainLink) := do
  let (ready, layer) ← addObject s .stack {
    kind := .card ⟨s.nextId⟩ card.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (attacking, _, _) := enterAttackStep ready layer payer
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (attacking, link)

private def brand (card : CardDef) (weapon : Bool) : Option Bool := do
  let (s, weaponId) ← placeCard (initial [card]) payer .weapon sword
  let (ready, held) ← placeInHand s payer card
  let triggered ← runActions ready (act (.playCard held) :: passBoth)
  let resolved ← resolveSingleTrigger triggered
  let (advanced, tagged) ← if weapon then
    let (ready, layer) ← addObject resolved .stack {
      kind := .attackProxy weaponId (some (captureLki resolved weaponId payer))
      controller := payer, owner := payer, timestamp := ⟨0⟩ } .top
    let (attacking, _, _) := enterAttackStep ready layer payer
    let link ← attacking.combat.bind CombatChain.activeLink?
    some (attacking, link)
    else enter resolved neutral
  let (later, ordinary) ← enter advanced neutral
  let (closed, _) := closeCombatChainStep resolved
  let (otherChain, nextChain) ← enter closed neutral
  return card.front.wfBool &&
    tagged.attackLki.supertypes.contains draconic &&
    advanced.linkHasSupertype tagged draconic &&
    advanced.controlledChainLinkCount payer draconic == 2 &&
    !((advanced.characteristics weaponId).any (·.supertypes.contains draconic)) &&
    !later.linkHasSupertype ordinary draconic &&
    !otherChain.linkHasSupertype nextChain draconic

#guard [UPR.UPR_060_R, UPR.UPR_061_Y, UPR.UPR_062_B].all fun card =>
  brand card false == some true && brand card true == some true

private def flames : Option Bool := do
  let (first, original) ← enter (initial []) spreading
  let (second, vulnerable) ← enter first small
  let (third, _) ← enter second neutral
  let (fourth, _) ← enter third small
  let lost ← vulnerable.attack
  let (reduced, _) := destroyManyObjs fourth [lost]
  let (fifth, active) ← enter reduced small
  let provider ← original.attack
  let flame ← fifth.obj? provider
  let gains := belowChainCountPowerChanges fifth active
  let (extinguished, _) := destroyManyObjs fifth [provider]
  return spreading.front.wfBool && linkAttackPower first original == 3 &&
    linkAttackPower second vulnerable == 2 &&
    linkAttackPower fourth original == 3 &&
    fifth.controlledChainLinkCount payer draconic == 4 &&
    linkAttackPower fifth original == 4 &&
    linkAttackPower fifth active == 2 &&
    gains == [((provider, flame.timestamp, 1), 1)] &&
    (belowChainCountPowerChanges extinguished active).isEmpty &&
    linkAttackPower extinguished active == 1

#guard flames == some true

end FabTest.DraconicCombatEffects
