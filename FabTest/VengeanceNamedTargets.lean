module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.VengeanceNamedTargets

open Fab FabCards FabTest.CruSimulationFixtures

private def arakni : CardDef :=
  { id := ⟨"vengeance-arakni"⟩, front := { name := "Arakni, First Agent", types := [.hero], life := some 20 } }

private def anotherArakni : CardDef :=
  { arakni with id := ⟨"vengeance-new-agent"⟩, front := { arakni.front with name := "Arakni, Second Agent" } }

private def otherHero : CardDef :=
  { arakni with id := ⟨"vengeance-other-hero"⟩, front := { arakni.front with name := "Other Hero" } }

private def strike : CardDef :=
  { id := ⟨"vengeance-fixture-attack"⟩
    front := { name := "Vengeance fixture attack", types := [.action], subtypes := [.attack]
               cost := some { actionPoints := 1 }, power := some 3 } }

private def ally : CardDef :=
  { id := ⟨"vengeance-fixture-ally"⟩
    front := { name := "Vengeance fixture ally", types := [.action], subtypes := [.ally], life := some 3 } }

private def board : GameState :=
  let state : GameState :=
    { cards := ⟨[arakni, anotherArakni, otherHero, strike, ally, HNT.HNT_144, HNT.HNT_146, HNT.HNT_147]⟩
      config := .ccDuel, active := some payer, phase := .actionPhase, turn := 2
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

private def reactionWindow (state : GameState) (attack : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard attack⟩ ::
    (passBoth ++ passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth))

private def vow (replacement : Option CardDef) : Option Bool := do
  let equipment := HNT.HNT_144
  let (state, equip) ← placeCard board payer .head equipment
  let (state, ownHero) ← placeCard state payer .hero otherHero
  let (state, target) ← placeCard state opponent .hero arakni
  let (state, attack) ← placeInHand state payer strike
  let ready ← reactionWindow state attack
  let attempt : Action := ⟨.player payer, .activateAbility equip 0 (some target)⟩
  let wrongName : Action := ⟨.player payer, .activateAbility equip 0 (some ownHero)⟩
  let stacked ← runActions ready [attempt]
  let changed ← match replacement with
    | none => some stacked
    | some next => do
      let (state, _) ← moveObj stacked target (.player opponent .graveyard)
      let (state, _) ← placeCard state opponent .hero next
      some state
  let resolved ← runActions changed passBoth
  return equipment.wfBool && (legalActions ready).contains attempt &&
    !(legalActions ready).contains wrongName && (stacked.locate equip).isNone &&
    isPlayerMarked resolved opponent == (replacement.all (·.front.matchesHeroName "Arakni"))

#guard [none, some anotherArakni, some otherHero].all fun replacement => vow replacement == some true

private def improvement (equipment : CardDef) (zone : ZoneKind) (defendingHero : CardDef)
    (againstAlly : Bool) : Option Bool := do
  let (state, equip) ← placeCard board payer zone equipment
  let (state, _) ← placeCard state opponent .hero defendingHero
  let (state, allyId) ← placeCard state opponent .permanent ally
  let (state, attack) ← placeInHand state payer strike
  let pick := if againstAlly then ActionKind.pickObjectTarget allyId else .pickHeroTarget opponent
  let afterAttack ← runActions state ([⟨.player payer, .playCard attack⟩, ⟨.player payer, pick⟩] ++ passBoth ++ passBoth)
  let ready ← if againstAlly then some afterAttack else
    runActions afterAttack (⟨.player opponent, .defendDone⟩ :: passBoth)
  let link ← ready.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let act : Action := ⟨.player payer, .activateAbility equip 0 (some target)⟩
  let valid := !againstAlly && defendingHero.front.matchesHeroName "Arakni"
  let resolved ← if valid then runActions ready (act :: passBoth) else some ready
  let link ← resolved.combat.bind CombatChain.activeLink?
  return equipment.wfBool && (legalActions ready).contains act == valid &&
    (resolved.locate equip).isNone == valid &&
    linkAttackPower resolved link == (if valid && zone == .arms then 4 else 3) &&
    linkHasKeyword resolved link .goAgain == (valid && zone == .legs)

#guard [(HNT.HNT_146, ZoneKind.arms), (HNT.HNT_147, .legs)].all fun (equipment, zone) =>
  [arakni, otherHero].all fun hero => [true, false].all fun againstAlly =>
    improvement equipment zone hero againstAlly == some true

end FabTest.VengeanceNamedTargets
