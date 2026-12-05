module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.AetherBlessing

open Fab FabTest.CruSimulationFixtures

private def blessings := [FabCards.DYN.DYN_200_R, FabCards.DYN.DYN_201_Y, FabCards.DYN.DYN_202_B]

private def spell : CardDef :=
  { id := ⟨"fixture-blessing-arcane-spell"⟩
    front := {
      name := "Fixture arcane spell", types := [.action], cost := some { actionPoints := 1 }, keywords := [.goAgain]
      playEffect := some { body := .prim (.dealDamage .arcane (.seated opponent) (.const 2)) } } }

private def blank : CardDef :=
  { id := ⟨"fixture-blessing-non-arcane-spell"⟩
    front := { name := "Fixture non-arcane instant", types := [.instant], cost := some {} } }

private def device : CardDef :=
  { id := ⟨"fixture-blessing-device"⟩
    front := { name := "Fixture device", types := [.action], subtypes := [.item]
               abilities := [.activated .instant false {} [] none false {
                 body := .prim (.gainResource .controller (.const 1)) }] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def delayedBonus (s : GameState) (amount : Nat) : Bool :=
  s.activeEffects.any (fun e => e.op == .addToNextArcaneCard amount .any true)

private def verify (aura : CardDef) (amount : Nat) (filler : Bool) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨blessings ++ [spell, blank, device]⟩
    turn := 6, active := some payer, phase := .startPhase, turnOrder := [payer, opponent]
    pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (s, source) ← placeCard ((s.setLife payer 40).setLife opponent 40) payer .permanent aura
  let (s, item) ← placeCard s payer .permanent device
  let (start, _) ← (advance 64 s []).toOption
  let [trigger] := start.pendingTriggers | none
  let ready ← runActions start [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let activated ← runActions ready (act (.activateAbility item 0) :: passBoth)
  let first ← if filler then play activated blank else some activated
  let damage ← play first spell
  let followup ← play damage spell
  let expected := if filler then 2 else 2 + Int.ofNat amount
  return aura.front.wfBool && ready.locate source == none &&
    delayedBonus ready amount && delayedBonus activated amount &&
    delayedBonus first amount == !filler && !delayedBonus damage amount &&
    damage.lifeOf opponent == 40 - expected && followup.lifeOf opponent == 38 - expected

#guard (blessings.zip [3, 2, 1]).all fun (aura, amount) =>
  [false, true].all fun filler => verify aura amount filler == some true

end FabTest.AetherBlessing
