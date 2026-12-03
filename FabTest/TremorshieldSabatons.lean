module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.TremorshieldSabatons

open Fab FabCards FabTest.CruSimulationFixtures

private def boots := HNT.HNT_247

private def scenario (controlled : Bool) : Option Bool := do
  let base : GameState := {
    config := .ccDuel, cards := ⟨[boots, WTR.WTR_075]⟩, active := some payer, turn := 3,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := (base.setLife payer 20).setLife opponent 20
  let (s, gear) ← placeCard s payer .legs boots
  let s := if controlled then
    queueRuleEventTriggers (createTokens s payer WTR.WTR_075.id 1)
      [.tokenCreated payer payer WTR.WTR_075.id] (before := some s)
    else s
  let gone := (destroyManyObjs s (s.zone (.player payer .permanent))).1
  let shielded ← runActions gone (⟨.player payer, .activateAbility gear 0 none⟩ :: passBoth)
  let ordinary := (applyDamageWithPrevention shielded payer .generic 1).1
  let first := (applyDamageWithPrevention ordinary payer .arcane 1).1
  let second := (applyDamageWithPrevention first payer .arcane 2).1
  return boots.wfBool && (gone.zone (.player payer .permanent)).isEmpty &&
    !(second.zone (.player payer .legs)).contains gear && second.lifeOf payer == (if controlled then 18 else 17) &&
    ordinary.lifeOf payer == 19 && first.lifeOf payer == 19

#guard scenario true == some true
#guard scenario false == some true

end FabTest.TremorshieldSabatons
