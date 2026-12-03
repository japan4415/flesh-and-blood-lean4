module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.EquipmentClashEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def body (guardian : Bool) : CardDef :=
  { id := ⟨"Fixture clash attack"⟩
    front := {
      name := "Fixture clash attack", types := [.action], subtypes := [.attack],
      supertypes := if guardian then [.class_ .guardian] else [],
      cost := some { actionPoints := 1 }, power := some 6 } }

private def hero : CardDef :=
  { id := ⟨"Fixture clash hero"⟩
    front := { name := "Fixture clash hero", types := [.hero], life := some 30 } }

private def deckCard (name : String) (power : Nat) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], subtypes := [.attack], power := some (Int.ofNat power) } }

private def armor (kind : Subtype) : CardDef :=
  { id := ⟨"Fixture clash equipment"⟩
    front := { name := "Fixture clash equipment", types := [.equipment], subtypes := [kind], defense := some 1 } }

private def act (p : PlayerId) (action : ActionKind) : Action := ⟨.player p, action⟩

private def verify (card : CardDef) (slot : ZoneKind) (subtype : Subtype)
    (guardian haveEquipment : Bool) (winner : Option PlayerId) : Option Bool := do
  let attacking := body guardian
  let defenderPower := if winner == some payer then 1 else 4
  let attackerPower := if winner == some opponent then 1 else 4
  let topAttacker := deckCard "Fixture clash attacker top" attackerPower
  let topDefender := deckCard "Fixture clash defender top" defenderPower
  let equipment := armor subtype
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[card, attacking, hero, equipment, topAttacker, topDefender]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let setup := ((setup.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, _) ← placeCard setup payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, _) ← placeCard s payer .deck topAttacker
  let (s, _) ← placeCard s opponent .deck topDefender
  let loser := if winner == some opponent then payer else opponent
  let (s, owned) ← if haveEquipment then do
      let (state, id) ← placeCard s loser slot equipment
      some (state, some id)
    else some (s, none)
  let (s, strike) ← placeInHand s payer attacking
  let (s, block) ← placeInHand s opponent card
  let defense ← runActions s (act payer (.playCard strike) :: passBoth ++ passBoth)
  let ready ← runActions defense [act opponent (.defendCard block), act opponent .defendDone]
  let settled ← if guardian then resolveSingleTrigger ready else some ready
  let applies := guardian && winner.isSome
  return card.front.wfBool && (owned.bind settled.obj?).all
      (fun obj => obj.minusDefenseCounters == (if applies then 1 else 0)) &&
    settled.lifeOf loser == (if applies && !haveEquipment then 29 else 30) &&
    settled.lifeOf (if loser == payer then opponent else payer) == 30

#guard [(MPG.MPG_047_Y, .head, .head), (MPG.MPG_048_Y, .chest, .chest),
  (MPG.MPG_049_Y, .arms, .arms), (MPG.MPG_050_Y, .legs, .legs), (MPG.MPG_051_Y, .weapon, .offHand)].all
  fun (card, slot, subtype) =>
    [none, some payer, some opponent].all fun winner =>
      [true, false].all fun hasEquipment =>
        verify card slot subtype true hasEquipment winner == some true &&
        verify card slot subtype false hasEquipment winner == some true

end FabTest.EquipmentClashEffects
