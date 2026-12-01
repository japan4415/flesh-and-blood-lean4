module

import FabCards.HNT
import FabCards.MPG
import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.MPG
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.ReactiveArmorAndDraconicSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [HNT.HNT_167, SUP.SUP_241, TCC.TCC_107]⟩
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 35).setLife opponent 35).setPool payer { actionPoints := 4, resources := 10 }

private def play (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def resolveOne (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def dragonPower (attack : CardDef) (giveFealty : Bool) : Option Bool := do
  let pledge := HNT.HNT_164_R
  let (s, cast) ← placeInHand (board [attack, pledge]) payer pledge
  let (s, strike) ← placeInHand s payer attack
  let prepared ← play s cast
  let [fealty] := prepared.zone (.player payer .permanent) | none
  let armed ← if giveFealty then
      runActions prepared (⟨.player payer, .activateAbility fealty 0⟩ :: passBoth)
    else some prepared
  let attacking ← play armed strike
  let resolved ← resolveOne attacking
  let link ← resolved.combat.bind CombatChain.activeLink?
  return linkAttackPower resolved link == (attack.front.power.getD 0).toNat + (if giveFealty then 3 else 0) &&
    resolved.linkHasSupertype link (.talent .draconic) == giveFealty

#guard [HNT.HNT_077_R, HNT.HNT_078_Y, HNT.HNT_079_B].all fun attack =>
  dragonPower attack true == some true && dragonPower attack false == some true

private def discardCrowd : Option Bool := do
  let card := SUP.SUP_006_B
  let (s, id) ← placeInHand (board [card]) payer card
  let resolve ← runActions s (⟨.player payer, .activateAbility id 0⟩ :: passBoth)
  return (resolve.zone (.player payer .hand)).isEmpty &&
    (resolve.zone (.player payer .graveyard)).any (fun moved =>
      (resolve.cardDefOf? moved).any (·.id == card.id)) &&
    controlledPermanentCount resolve payer SUP.SUP_241.id == 1 &&
    controlledPermanentCount resolve payer TCC.TCC_107.id == 1

#guard discardCrowd == some true

private def weaponless (guardian : Bool) : CardDef :=
  { id := ⟨"armor-payoff-attack-" ++ toString guardian⟩
    front := {
      name := "Fixture strike", types := [.action], subtypes := [.attack]
      supertypes := if guardian then [.class_ .guardian] else [.generic]
      cost := some { actionPoints := 1 }, power := some 2 } }

private def boulder (guardian : Bool) : Option Bool := do
  let gauntlet := MPG.MPG_007
  let attack := weaponless guardian
  let (s, source) ← placeCard (board [gauntlet, attack]) payer .arms gauntlet
  let (s, strike) ← placeInHand s payer attack
  let prepared ← runActions s (⟨.player payer, .activateAbility source 0⟩ :: passBoth)
  let attacking ← play prepared strike
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (prepared.locate source).isNone && (prepared.poolOf payer).resources == 7 &&
    linkAttackPower attacking link == (if guardian then 4 else 2)

#guard boulder true == some true
#guard boulder false == some true

private def breakRobe : Option Bool := do
  let robe := PEN.PEN_108
  let destroyer : CardDef := {
    id := ⟨"armor-payoff-destroyer"⟩
    front := {
      name := "Fixture destroyer", types := [.instant]
      playEffect := some { body := .destroyPermanentChoice .controller { subtypes := [.chest] } false .nop .nop } } }
  let (s, source) ← placeCard (board [robe, destroyer]) payer .chest robe
  let (s, id) ← placeInHand s payer destroyer
  let destroyed ← play s id
  let rewarded ← resolveOne destroyed
  return (rewarded.locate source).isNone && (rewarded.poolOf payer).resources == 12

#guard breakRobe == some true

end FabTest.ReactiveArmorAndDraconicSimulations
