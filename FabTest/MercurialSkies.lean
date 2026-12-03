module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.MercurialSkies

open Fab FabCards FabTest.CruSimulationFixtures

private def quick : CardDef := {
  id := ⟨"Mercurial Skies fixture non-attack"⟩
  front := {
    name := "Fixture Non-Attack", types := [.action], supertypes := [.talent .lightning],
    keywords := [.goAgain], cost := some { actionPoints := 1 } } }

private def sourceAttack (tag : Supertype) : CardDef := {
  id := ⟨"Mercurial Skies fixture attack"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], supertypes := [tag],
    power := some 2, cost := some { actionPoints := 1 },
    abilities := [.triggered .onAttack false none none {
      body := .prim (.dealDamage .generic .defendingHero (.const 1)) }] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def finishedDefense : Action := ⟨.player opponent, .defendDone⟩

private def scenario (spell : CardDef) (tag : Supertype) (reward : Int) (accept : Bool) : Option Bool := do
  let attack := sourceAttack tag
  let base : GameState := {
    config := .ccDuel, cards := ⟨[spell, attack, quick, OMN.OMN_203]⟩, active := some payer, turn := 3,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((base.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let s := createTokens s payer OMN.OMN_203.id 2
  let s := createTokens s opponent OMN.OMN_203.id 1
  let (s, enable) ← placeInHand s payer spell
  let (s, nonAttack) ← placeInHand s payer quick
  let (s, strike) ← placeInHand s payer attack
  let next ← runActions s (act (.playCard enable) :: passBoth ++ (act (.playCard nonAttack) :: passBoth))
  let attacking ← runActions next (act (.playCard strike) :: passBoth)
  let hit ← resolveSingleTrigger attacking
  let choosing ← resolveSingleTrigger hit
  let chosen ← runActions choosing [act (.pickMode (if accept then 1 else 0))]
  let settled ← runActions chosen (passBoth ++ [finishedDefense] ++ passBoth ++ passBoth ++ passBoth)
  let link ← settled.combat.bind CombatChain.activeLink?
  return spell.wfBool && link.goAgainGranted && (settled.poolOf payer).actionPoints == 1 &&
    hit.lifeOf opponent == 19 && settled.lifeOf opponent == 17 - (if accept then reward else 0) &&
    settled.pendingTriggers.isEmpty &&
    controlledPermanentCount settled payer OMN.OMN_203.id == (if accept then 1 else 2) &&
    controlledPermanentCount settled opponent OMN.OMN_203.id == 1

#guard scenario OMN.OMN_059_R (.talent .lightning) 3 true == some true
#guard scenario OMN.OMN_060_Y (.class_ .runeblade) 2 true == some true
#guard scenario OMN.OMN_061_B (.talent .lightning) 1 true == some true
#guard scenario OMN.OMN_061_B (.class_ .runeblade) 1 false == some true

end FabTest.MercurialSkies
