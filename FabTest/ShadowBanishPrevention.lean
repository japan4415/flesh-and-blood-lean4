module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShadowBanishPrevention

open Fab FabCards FabTest.CruSimulationFixtures

private def armorCases : List (CardDef × ZoneKind) := [
  (DTD.DTD_165, .head), (DTD.DTD_166, .chest), (DTD.DTD_167, .arms), (DTD.DTD_168, .legs) ]

private def testArmor (card : CardDef) (zone : ZoneKind) (kind : DamageKind)
    (amount : Nat) (accept preventable : Bool) : Option Bool := do
  let base : GameState := {
    config := .ccDuel, cards := ⟨[card]⟩, active := some opponent, turn := 6
    phase := .actionPhase, turnOrder := [opponent, payer] }
  let (ready, source) ← placeCard ((base.setLife payer 30).setLife opponent 30) payer zone card
  let .arcaneDamage _ effects damage .offer _ ←
    damagePreventionFrame? ready payer kind amount (preventable := preventable) | none
  let [effect] := effects | none
  let (prompt, _) := advanceArcaneDamage ready payer effects damage .offer []
  let .chooseReplacement chooser .prevention [candidate] true :: _ := prompt.pending | none
  let choice := if accept then some candidate else none
  let (afterwards, events) ← (step 64 prompt ⟨.player payer, .pickReplacement choice⟩).toOption
  let expected := if accept && preventable then amount - 2 else amount
  let banishments := events.filterMap fun
    | .banished _ id false who => some (id, who)
    | _ => none
  let afterDebt := applyBloodDebt afterwards payer
  return chooser == payer && effect.source == source && effect.action == .banishPrevent 2 &&
    effect.optional && afterwards.lifeOf payer == 30 - (Int.ofNat expected) &&
    (afterwards.locate source).isNone == accept &&
    banishments.length == (if accept then 1 else 0) &&
    banishments.all (fun (id, player) =>
      player == some payer && afterwards.locate id == some (.player payer .banished) &&
        (afterwards.obj? id).any (!·.faceDown)) &&
    afterDebt.1.lifeOf payer == afterwards.lifeOf payer - (if accept then 1 else 0) &&
    (damagePreventionFrame? afterwards payer kind 3).isNone == accept

#guard armorCases.all fun (card, zone) =>
  [DamageKind.physical, .arcane, .generic].all fun kind =>
    [1, 3].all fun amount => [false, true].all fun accept => [false, true].all fun preventable =>
      testArmor card zone kind amount accept preventable == some true

end FabTest.ShadowBanishPrevention
