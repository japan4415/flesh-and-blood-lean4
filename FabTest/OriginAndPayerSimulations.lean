module

import FabCards.ELE
import FabCards.MON
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.MON
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.OriginAndPayerSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def plain : CardDef :=
  { id := ⟨"origin-fixture-attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 3 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨plain :: cards⟩
    active := some payer, turn := 7, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let funded := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 12 }
  funded.setPool opponent { resources := 4 }

private def demigon (card : CardDef) (banished : Bool) : Option Bool := do
  let origin := if banished then ZoneKind.banished else .hand
  let (s, id) ← placeCard (board [card]) payer origin card
  let play : Action := ⟨.player payer, .playCard id⟩
  let allowed := { s with nonAttackActionsThisTurn := [payer] }
  let attacking ← runActions allowed (play :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (legalActions s).contains play == !banished &&
    linkAttackPower attacking link == (card.front.power.getD 0).toNat + (if banished then 1 else 0)

#guard [MON.MON_168_R, MON.MON_169_Y, MON.MON_170_B].all fun card =>
  demigon card true == some true && demigon card false == some true

private def polar (spell : CardDef) (amount : Nat) (pays fromArsenal : Bool) : Option Bool := do
  let origin := if fromArsenal then ZoneKind.arsenal else .hand
  let (s, id) ← placeCard (board [spell]) payer origin spell
  let (s, attack) ← placeInHand s payer plain
  let (s, _) ← placeCard s payer .deck plain
  let play : Action := ⟨.player payer, .playCard id⟩
  let choices ← runActions s ([play, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth)
  let paid ← runActions choices [⟨.player opponent, .pickMay pays⟩]
  let attacking ← runActions paid (⟨.player payer, .playCard attack⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return linkHasKeyword attacking link .dominate == !pays &&
    (paid.poolOf opponent).resources == (if pays then 4 - amount else 4) &&
    (paid.zone (.player payer .hand)).length == (if fromArsenal then 2 else 1)

#guard [(ELE.ELE_166_R,3), (ELE.ELE_167_Y,2), (ELE.ELE_168_B,1)].all fun (spell, amount) =>
  polar spell amount true false == some true && polar spell amount false true == some true

private def moon (opposingTurn : Bool) : Option Bool := do
  let weapon := UPR.UPR_165
  let (s, source) ← placeCard (board [weapon, WTR.WTR_002]) payer .weapon weapon
  let (s, hero) ← placeCard s opponent .hero WTR.WTR_002
  let ability : Action := ⟨.player payer, .activateAbility source 0 (some hero)⟩
  let permitted := { s with
    nonAttackActionsThisTurn := [payer]
    active := if opposingTurn then some opponent else some payer }
  let acted ← runActions permitted (ability :: passBoth)
  return !(legalActions s).contains ability && !(legalActions acted).contains ability &&
    acted.lifeOf opponent == (if opposingTurn then 27 else 28)

#guard moon false == some true
#guard moon true == some true

end FabTest.OriginAndPayerSimulations
