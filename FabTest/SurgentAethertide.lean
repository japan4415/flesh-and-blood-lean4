module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SurgentAethertide

open Fab FabCards FabTest.CruSimulationFixtures

private def staff := DYN.DYN_192
private def pulse : CardDef := {
  id := ⟨"Surgent Aethertide fixture"⟩
  front := {
    name := "Fixture Arcane Spell", types := [.instant], cost := some {},
    playEffect := some { body := .prim (.dealDamage .arcane .opposingHero (.const 1)) } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[staff, pulse]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def play (id : ObjId) : List Action := act (.playCard id) :: passBoth

private def sequence (staffFirst : Bool) : Option Bool := do
  let (s, source) ← placeCard board payer .weapon staff
  let (s, one) ← placeInHand s payer pulse
  let (s, two) ← placeInHand s payer pulse
  let use := act (.activateAbility source 0) :: passBoth
  let first ← runActions s (if staffFirst then use else play one)
  let second ← runActions first (if staffFirst then play one else use)
  let third ← runActions second (play two)
  return staff.wfBool && first.lifeOf opponent == 29 &&
    second.lifeOf opponent == (if staffFirst then 27 else 28) &&
    third.lifeOf opponent == (if staffFirst then 26 else 27) &&
    third.arcaneDamageFrom source == 1 && (third.poolOf payer).actionPoints == 1

private def alreadyPlayed : Option Bool := do
  let (s, source) ← placeCard board payer .weapon staff
  let (s, spell) ← placeInHand s payer pulse
  let stacked ← runActions s [act (.playCard spell)]
  let [layer] := stacked.zone .stack | none
  let (charged, _, _) := execPrim stacked payer source [] (.dealDamage .arcane .opposingHero (.const 1))
  let resolved ← runActions charged passBoth
  return firstArcaneCardDamageBonus stacked layer == 0 &&
    firstArcaneCardDamageBonus charged layer == 1 && resolved.lifeOf opponent == 27

#guard sequence true == some true
#guard sequence false == some true
#guard alreadyPlayed == some true

end FabTest.SurgentAethertide
