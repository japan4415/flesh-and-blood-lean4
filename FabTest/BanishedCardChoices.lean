module

import FabCards.DTD
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.BanishedCardChoices

open Fab FabCards FabTest.CruSimulationFixtures

private def sample (name : String) (power : Int) (color : ColorStrip := .red) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], power := some power, color := some color,
      defense := some 3, cost := some { actionPoints := 1 },
      abilities := [.static_ none .self_ .playableFromBanished] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := (initial.setLife payer 30).setLife opponent 30
  s.setPool payer { actionPoints := 3, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scrap (card : CardDef) (paid : Bool) : Option Bool := do
  let good := sample "Fixture one-power attack" 1
  let weapon : CardDef :=
    { good with
      id := ⟨"Fixture one-power sword"⟩
      front := { good.front with name := "Fixture one-power sword", types := [.weapon], subtypes := [.sword] } }
  let other := sample "Fixture two-power attack" 2
  let (s, attack) ← placeInHand (board [card, good, weapon, other]) payer card
  let (s, okay) ← placeCard s payer .graveyard good
  let (s, sword) ← placeCard s payer .graveyard weapon
  let (s, invalid) ← placeCard s payer .graveyard other
  let choosing ← runActions s [act (.playCard attack)]
  let select (object : Option ObjId) := act (.pickGraveyardCost object)
  let attacking ← runActions choosing (select (if paid then some sword else none) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return card.front.wfBool &&
    (legalActions choosing).contains (select (some okay)) &&
    !(legalActions choosing).contains (select (some invalid)) &&
    linkAttackPower attacking link == (card.front.power.getD 0).toNat + (if paid then 1 else 0) &&
    linkHasKeyword attacking link .goAgain == paid &&
    (attacking.locate sword).isNone == paid && (attacking.locate okay).isSome

#guard [OUT.OUT_195_R, OUT.OUT_196_Y, OUT.OUT_197_B].all fun card =>
  scrap card false == some true && scrap card true == some true

private def hunger (card : CardDef) : Option Bool := do
  let first := sample "Fixture soul first" 1
  let second := sample "Fixture soul second" 1
  let (empty, attacker) ← placeCard (board [card, first, second]) payer .banished card
  let (own, _) ← placeCard empty payer .soul first
  let (s, stay) ← placeCard own opponent .soul first
  let (s, move) ← placeCard s opponent .soul second
  let hidden := updateSingleObject s attacker (fun object => { object with faceDown := true })
  let play := act (.playCard attacker)
  let attacking ← runActions s (play :: passBoth)
  let hit ← runActions attacking (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger hit
  let resolved ← runActions choosing [act (.pickShuffleCard (some move)), act (.pickShuffleCard none)]
  return card.front.wfBool && !(legalActions empty).contains play && !(legalActions own).contains play &&
    !(legalActions hidden).contains play && (legalActions s).contains play &&
    resolved.locate stay == some (.player opponent .soul) &&
    (resolved.zone (.player opponent .banished)).any (fun id => (resolved.cardDefOf? id).any (·.id == second.id))

#guard [DTD.DTD_172_R, DTD.DTD_173_Y, DTD.DTD_174_B].all fun card => hunger card == some true

private def beseech (card : CardDef) (bonus : Nat) : Option Bool := do
  let marked := sample "Fixture chosen attack" 3
  let untouched := sample "Fixture other attack" 3
  let hidden := sample "Fixture concealed attack" 3
  let (s, action) ← placeInHand (board [card, marked, untouched, hidden]) payer card
  let (s, attack) ← placeCard s payer .banished marked
  let (s, other) ← placeCard s payer .banished untouched
  let (s, concealed) ← placeCard s payer .banished hidden
  let s := updateSingleObject s concealed (fun object => { object with faceDown := true })
  let choosing ← runActions s (act (.playCard action) :: passBoth)
  let modified ← runActions choosing [act (.pickMode 1)]
  let attacking ← runActions modified (act (.playCard attack) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return card.front.wfBool && !(legalActions choosing).contains (act (.pickMode 2)) &&
    ((modified.characteristics attack).bind (·.power)) == some (Int.ofNat (3 + bonus)) &&
    ((modified.characteristics other).bind (·.power)) == some 3 &&
    linkAttackPower attacking link == 3 + bonus

#guard [(DTD.DTD_187_R, 3), (DTD.DTD_188_Y, 2), (DTD.DTD_189_B, 1)].all fun (card, bonus) =>
  beseech card bonus == some true

private def tear (card : CardDef) (color : ColorStrip) : Option Bool := do
  let matching := sample "Fixture matching color" 3 color
  let wrong := sample "Fixture wrong color" 3 (if color == .red then .blue else .red)
  let (s, action) ← placeInHand (board [card, matching, wrong]) payer card
  let (s, good) ← placeCard s payer .banished matching
  let (s, bad) ← placeCard s payer .banished wrong
  let supported ← runActions s (act (.playCard action) :: passBoth)
  let attacking ← runActions supported (act (.playCard good) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return card.front.wfBool && (supported.characteristics good).any (·.keywords.contains .goAgain) &&
    !(supported.characteristics bad).any (·.keywords.contains .goAgain) &&
    linkHasKeyword attacking link .goAgain

#guard [(DTD.DTD_190_R, .red), (DTD.DTD_191_Y, .yellow), (DTD.DTD_192_B, .blue)].all fun (card, color) =>
  tear card color == some true

end FabTest.BanishedCardChoices
