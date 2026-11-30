module

import FabCards.CRU
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackOrdinalAndEarthloreSimulations

open Fab FabTest.CruSimulationFixtures

private def ordinary := FabCards.WTR.WTR_203_R

private def guardian : CardDef := { ordinary with
  id := ⟨"earthlore-guardian-attack"⟩
  front := { ordinary.front with
    supertypes := [.class_ .guardian]
    cost := some { resources := 2, actionPoints := 1 }
    abilities := []
    keywords := []
    power := some 3 } }

private def setup (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 6, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 20, actionPoints := 4 }

private def play (source : ObjId) : Action := ⟨.player payer, .playCard source⟩

private def startAttack (s : GameState) (source : ObjId) : Option GameState :=
  runActions s (play source :: (passBoth ++ passBoth))

private def completeAttack (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

private def flyingKick (card : CardDef) (preceding : Nat) : Option Bool := do
  let opener := { ordinary with
    id := ⟨"flying-kick-setup"⟩
    front := { ordinary.front with keywords := [.goAgain] } }
  let (s, source) ← placeInHand (setup [card, opener]) payer card
  let after ← (List.range preceding).foldlM (fun state _ => do
    let (withOpener, id) ← placeInHand state payer opener
    startAttack withOpener id >>= completeAttack) s
  let attacking ← startAttack after source
  let link ← attacking.combat.bind CombatChain.activeLink?
  let base := (card.front.power.getD 0).toNat
  return link.linkId.n == preceding + 1 && linkAttackPower attacking link == base + (if preceding >= 2 then 2 else 0)

#guard [FabCards.CRU.CRU_064_Y, FabCards.CRU.CRU_065_B].all
  fun card => [0, 1, 2, 3].all fun previous => flyingKick card previous == some true

private def resolvePending (s : GameState) : Option GameState := do
  let count := s.pendingTriggers.length
  let stacked ← runActions s (⟨.player payer, .pickTriggerStart payer⟩ ::
    s.pendingTriggers.map (fun trigger => ⟨.player payer, .pickTrigger trigger.id⟩))
  if s.phase == .startPhase then some stacked
  else runActions stacked (List.replicate count passBoth).flatten

private def earthlore (card : CardDef) (power : Nat) : Option Bool := do
  let surge := FabCards.WTR.WTR_075
  let (s, source) ← placeInHand (setup [card, surge, ordinary, guardian]) payer card
  let entered ← runActions s (play source :: passBoth)
  let withSurge ← resolvePending entered
  let (rival, _) ← (advance 64 { withSurge with
    active := some opponent
    pending := [.startPhaseWork opponent, .priority opponent 0] } []).toOption
  let (start, _) ← (advance 64 { withSurge with
    turn := 8
    pending := [.startPhaseWork payer, .actionPhaseStart payer] } []).toOption
  let returned ← resolvePending start
  let actionPhase ← resolvePending returned
  let (s, unrelated) ← placeInHand actionPhase payer ordinary
  let (s, target) ← placeInHand s payer guardian
  let (s, second) ← placeInHand s payer guardian
  let plain ← startAttack s unrelated
  let plainLink ← plain.combat.bind CombatChain.activeLink?
  let (ready, _) ← (advance 64 { s with pending := [.priority payer 0] } []).toOption
  let buffed ← startAttack ready target
  let link ← buffed.combat.bind CombatChain.activeLink?
  let after ← completeAttack buffed
  let next ← startAttack after second
  let nextLink ← next.combat.bind CombatChain.activeLink?
  let base := (guardian.front.power.getD 0).toNat
  return controlledPermanentCount withSurge payer card.id == 1 &&
    controlledPermanentCount withSurge payer surge.id == 1 && rival.pendingTriggers.isEmpty &&
    controlledPermanentCount actionPhase payer surge.id == 0 &&
    controlledPermanentCount actionPhase payer card.id == 0 &&
    linkAttackPower plain plainLink == (ordinary.front.power.getD 0).toNat &&
    linkAttackPower buffed link == base + power && linkAttackPower next nextLink == base &&
    (ready.poolOf payer).resources - (buffed.poolOf payer).resources ==
      (guardian.front.cost.getD {}).resources - 1

#guard [(FabCards.PEN.PEN_026_R, 3), (FabCards.PEN.PEN_027_Y, 2), (FabCards.PEN.PEN_028_B, 1)].all
  fun (card, power) => earthlore card power == some true

private def cloudCover (card : CardDef) (amount : Nat) (arcane : Bool) : Option Bool := do
  let (s, source) ← placeInHand (setup [card]) payer card
  let layered ← runActions s (play source :: passBoth)
  let first := if arcane then DamageKind.arcane else .physical
  let second := if arcane then DamageKind.physical else .arcane
  let effect (kind : DamageKind) : Effect := .prim (.dealDamage kind (.seated payer) (.const 4))
  let (damaged, events) ← (advance 64 { layered with pending :=
    [.run opponent ⟨0⟩ false [] [effect first, effect second]] } []).toOption
  return damaged.lifeOf payer == 22 + Int.ofNat amount && damaged.activeReplacements.isEmpty &&
    events.contains (.damageDealt payer first (4 - amount)) && events.contains (.damageDealt payer second 4)

#guard [(FabCards.PEN.PEN_246_R, 3), (FabCards.PEN.PEN_248_B, 1)].all fun (card, amount) =>
  [true, false].all fun arcane => cloudCover card amount arcane == some true

end FabTest.AttackOrdinalAndEarthloreSimulations
