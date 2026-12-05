module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprArcaneFusionSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.UPR

private def hero : CardDef :=
  { id := ⟨"Test living hero for Uprising spells"⟩
    front := { name := "Target hero", types := [.hero], life := some 30 } }

private def ally : CardDef :=
  { id := ⟨"Test living ally for Uprising spells"⟩
    front := { name := "Target ally", types := [.action], subtypes := [.ally], life := some 9 } }

private def witness : CardDef :=
  { id := ⟨"Test Ice Fusion material"⟩
    front := { name := "Ice witness", types := [.action], supertypes := [.talent .ice] } }

private def handCard : CardDef :=
  { id := ⟨"Test Icevein discard choice"⟩
    front := { name := "Discard choice", types := [.action] } }

private def board (spell : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[spell, hero, ally, witness, handCard, FabCards.ELE.ELE_111]⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  let ready := ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 1 }
  ready.setPool opponent { resources := 2 }

private def cast (spell : CardDef) (chooseFusion : Option Bool) (toAlly : Bool) (shield : Nat) :
    Option (GameState × ObjId × ObjId) := do
  let (s, id) ← placeInHand (board spell) payer spell
  let (s, fusion) ← placeInHand s payer witness
  let (s, discard) ← placeInHand s opponent handCard
  let (s, recipient) ← if toAlly then placeCard s opponent .permanent ally else placeCard s opponent .hero hero
  let guarded := (execPrim s opponent recipient [] (.preventNextDamage .controller (.const shield) .thisTurn (some .arcane))).1
  let declared ← runActions guarded [⟨.player payer, .playCard id⟩, ⟨.player payer, .pickObjectTarget recipient⟩]
  let paid ← match chooseFusion with
    | none => some declared
    | some false => runActions declared [⟨.player payer, .pickMay false⟩]
    | some true => runActions declared [⟨.player payer, .pickMay true⟩, ⟨.player payer, .pickHandCostCard fusion⟩]
  let done ← runActions paid passBoth
  return (done, recipient, discard)

private def polar (card : CardDef) (amount : Nat) (fused toAlly : Bool) (shield : Nat) : Option Bool := do
  let (done, target, _) ← cast card (some fused) toAlly shield
  let expected := if toAlly then amount else amount - shield
  let tokens := controlledPermanentCount done opponent FabCards.ELE.ELE_111.id
  let healthOk := if toAlly then (done.obj? target).bind (·.life) == some (9 - Int.ofNat expected)
    else done.lifeOf opponent == 30 - Int.ofNat expected
  return healthOk && tokens == (if fused && !toAlly && expected > 0 then 1 else 0) &&
    controlledPermanentCount done payer FabCards.ELE.ELE_111.id == 0

#guard [(UPR_122_R, 4), (UPR_123_Y, 3), (UPR_124_B, 2)].all fun (card, amount) =>
  [false, true].all fun fused => [false, true].all fun toAlly =>
    [0, 1, amount].all fun shield => polar card amount fused toAlly shield == some true

private def icevein (card : CardDef) (amount : Nat) (fused toAlly pay : Bool) (shield : Nat) : Option Bool := do
  let (prompt, _, discard) ← cast card (some fused) toAlly shield
  let hasConsequence := fused && !toAlly && shield < amount
  let answer : Action := ⟨.player opponent, .pickMay pay⟩
  let responded ← if hasConsequence then runActions prompt [answer] else some prompt
  let done ← match responded.pending.head? with
    | some (.chooseDiscard ..) => runActions responded [⟨.player opponent, .pickDiscardCard discard⟩]
    | _ => some responded
  return (legalActions prompt).contains answer == hasConsequence &&
    (done.zone (.player opponent .hand)).contains discard == (!hasConsequence || pay) &&
    (done.poolOf opponent).resources == (if hasConsequence && pay then 0 else 2)

#guard [(UPR_113_R, 5), (UPR_114_Y, 4), (UPR_115_B, 3)].all fun (card, amount) =>
  [false, true].all fun fused => [false, true].all fun toAlly => [false, true].all fun pay =>
    [0, 1, amount].all fun shield => icevein card amount fused toAlly pay shield == some true

private def shieldFromDamage (card : CardDef) (amount : Nat) (toAlly : Bool) (shield : Nat) : Option Bool := do
  let (done, _, _) ← cast card none toAlly shield
  let dealt := if toAlly then amount else amount - shield
  let (hit, _) := applyDamageWithPrevention done payer .physical 1
  let (first, _) := applyDamageWithPrevention hit payer .arcane 1
  let (second, _) := applyDamageWithPrevention first payer .arcane amount
  let (expired, _) ← microStep { done with pending := [.endTurnCleanup payer] }
  let (afterExpiry, _) := applyDamageWithPrevention expired payer .arcane amount
  return hit.lifeOf payer == 29 && second.lifeOf payer == 29 - Int.ofNat (amount + 1 - dealt) &&
    afterExpiry.lifeOf payer == 30 - Int.ofNat amount

#guard [(UPR_170_R, 4), (UPR_171_Y, 3), (UPR_172_B, 2)].all fun (card, amount) =>
  [false, true].all fun toAlly => [0, 1, amount].all fun shield =>
    shieldFromDamage card amount toAlly shield == some true

end FabTest.UprArcaneFusionSimulations
