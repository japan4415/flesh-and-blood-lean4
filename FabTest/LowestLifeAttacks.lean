module

import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.LowestLifeAttacks

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩
private def defeated : PlayerId := ⟨3⟩
private def rok := PEN.PEN_285_B
private def energy := PEN.PEN_286_Y
private def suspense := SUP.SUP_175_R

private def plainAura : CardDef :=
  { id := ⟨"lowest-life-fixture-aura"⟩
    front := { name := "Fixture aura", types := [.action], subtypes := [.aura] } }

private def board : GameState :=
  let s : GameState :=
    { config := { format := .upf, mode := .upf 4 }, cards := ⟨[rok, energy, suspense, plainAura]⟩
      turn := 3, active := some payer, turnOrder := [payer, opponent, third, defeated]
      phase := .actionPhase, pending := [.priority payer 0] }
  let withLife := ((s.setLife payer 25).setLife opponent 30).setLife third 35
  withLife.setPool payer { actionPoints := 3, resources := 6 }

private def rokInZone (zone : ZoneKind) : Option Bool := do
  let (s, card) ← placeCard board payer zone rok
  let base (state : GameState) := (state.characteristics card).bind (·.basePower)
  let tied := s.setLife third 25
  let between := tied.setLife third 20
  return rok.wfBool && base s == some 6 && base tied == some 0 && base between == some 0 &&
    base (between.setLife third 0) == some 6

#guard [ZoneKind.deck, .hand, .arsenal, .graveyard].all fun zone => rokInZone zone == some true

private def powerWithSuspense : Option Bool := do
  let (s, aura) ← placeCard board payer .permanent suspense
  let (s, _) ← placeCard s third .permanent suspense
  let (s, borrowed) ← placeCard s opponent .permanent suspense
  let (s, _) ← placeCard s payer .permanent plainAura
  let s := updateSingleObject s borrowed (fun obj => { obj with controller := payer })
  let (s, card) ← placeInHand s payer energy
  let announced ← runActions s [⟨.player payer, .playCard card⟩]
  let target : Action := ⟨.player payer, (AttackTarget.hero opponent).selection⟩
  let ready ← if (legalActions announced).contains target then runActions announced [target] else some announced
  let entered ← runActions ready (passBoth ++ [⟨.player third, .pass⟩, ⟨.player defeated, .pass⟩])
  let link ← entered.combat.bind CombatChain.activeLink?
  let (withoutAura, _) ← moveObj entered aura (.player payer .graveyard)
  let tied := entered.setLife third 25
  return energy.wfBool && linkBasePower entered link == 6 && linkAttackPower entered link == 8 &&
    linkAttackPower withoutAura link == 7 && linkAttackPower tied link == 6

#guard powerWithSuspense == some true

end FabTest.LowestLifeAttacks
