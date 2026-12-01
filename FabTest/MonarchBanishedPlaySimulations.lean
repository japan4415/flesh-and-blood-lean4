module

import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.MonarchBanishedPlaySimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def preparation : CardDef := {
  id := ⟨"monarch-banish-fixture-preparation"⟩
  front := {
    name := "Fixture preparation", types := [.action], cost := some { actionPoints := 1 }
    keywords := [.goAgain] }
}

private def table (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, preparation]⟩, active := some payer, turn := 9,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 3, resources := 10 }

private def play (card : ObjId) : Action := ⟨.player payer, .playCard card⟩

private def resolvePlayedTrigger (s : GameState) (hero : Option PlayerId := none) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id hero⟩] ++ passBoth)

private def bind (card : CardDef) (fromBanishment : Bool) : Option Bool := do
  let zone := if fromBanishment then ZoneKind.banished else .hand
  let (s, source) ← placeCard (table card) payer zone card
  let (s, first) ← placeInHand s payer preparation
  let (s, second) ← placeInHand s payer preparation
  let prepared ← runActions s (play first :: passBoth ++ (play second :: passBoth))
  let announced ← runActions prepared [play source]
  let paid ← if fromBanishment then resolvePlayedTrigger announced else some announced
  let active ← runActions paid passBoth
  let link ← active.combat.bind CombatChain.activeLink?
  let power ← card.front.power
  return announced.pendingTriggers.isEmpty == !fromBanishment && link.playedFromBanished == fromBanishment &&
    (active.nonAttackActionsThisTurn.count payer) == 2 &&
    linkAttackPower active link == power.toNat + (if fromBanishment then 2 else 0)

#guard [MON.MON_174_R, MON.MON_175_Y, MON.MON_176_B].all fun card =>
  [true, false].all fun origin => bind card origin == some true

private def torment (card : CardDef) (fromBanishment : Bool) (target : PlayerId) : Option Bool := do
  let zone := if fromBanishment then ZoneKind.banished else .hand
  let (s, source) ← placeCard (table card) payer zone card
  let announced ← runActions s [play source]
  let paid ← if fromBanishment then resolvePlayedTrigger announced (some target) else some announced
  let active ← runActions paid passBoth
  let link ← active.combat.bind CombatChain.activeLink?
  let other := if target == payer then opponent else payer
  return announced.pendingTriggers.isEmpty == !fromBanishment && link.playedFromBanished == fromBanishment &&
    active.arcaneDamageDealtTo payer target == (if fromBanishment then 1 else 0) &&
    active.lifeOf target == (if fromBanishment then 24 else 25) && active.lifeOf other == 25

#guard [MON.MON_177_R, MON.MON_178_Y, MON.MON_179_B].all fun card =>
  [true, false].all fun origin => [payer, opponent].all fun target => torment card origin target == some true

end FabTest.MonarchBanishedPlaySimulations
