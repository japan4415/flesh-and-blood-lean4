module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrismGearSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def plainHero : CardDef :=
  { id := ⟨"Prism gear hero fixture"⟩
    front := {
      name := "Prism gear hero fixture"
      types := [.hero]
      abilities := [.activated .instant false { resources := 3 } [] none false {
        body := .prim (.gainLife .controller (.const 1)) }] } }

private def herald (named : Bool) : CardDef :=
  let name := if named then "Fixture Herald of Light" else "Fixture Dawn Attack"
  { id := ⟨name⟩
    front := {
      name
      types := [.action]
      subtypes := [.attack]
      power := some 2
      cost := some { actionPoints := 1 } } }

private def angel : CardDef :=
  { id := ⟨"Test Angel ally"⟩
    front := {
      name := "Test Angel ally"
      types := [.token]
      subtypes := [.ally, .angel]
      power := some 2
      life := some 2
      abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .allyAttack }] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[plainHero, herald true, herald false, angel] ++ cards⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2, resources := 9 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def rapture (usedFirst rightName ownTurn : Bool) : Option Bool := do
  let card := DTD.DTD_004
  let (s, hero) ← placeCard (board [card]) payer .hero plainHero
  let (s, gear) ← placeCard s payer .chest card
  let (s, candidate) ← placeInHand s payer (herald rightName)
  let activate := act (.activateAbility hero 0)
  let waiting ← if usedFirst then runActions s (activate :: passBoth) else some s
  let (charged, soul) ← moveRuleObj waiting candidate (.player payer .soul)
  let (spent, _) ← moveRuleObj charged soul (.player payer .banished)
  let ready := if ownTurn then spent else { spent with active := some opponent }
  let plan ← activationPlan? ready payer hero 0 none
  let finished ← if ownTurn then runActions ready (activate :: passBoth) else some ready
  let warded ← if ownTurn then runActions finished (act (.activateAbility gear 1) :: passBoth) else some finished
  let qualifies := !usedFirst && rightName && ownTurn
  let expected := if qualifies then 1 else 3
  return card.wfBool && plan.cost.resources == expected &&
    (if ownTurn then
      (warded.poolOf payer).resources + expected + 1 == (ready.poolOf payer).resources &&
        (warded.characteristics gear).any (·.keywords.contains (.ward 1)) &&
        warded.heroAbilityActivatedThisTurn.contains payer
     else true)

#guard [true, false].all fun usedFirst => [true, false].all fun rightName =>
  [true, false].all fun ownTurn => rapture usedFirst rightName ownTurn == some true

private def luminaris (useAngel useHerald : Bool) : Option Bool := do
  let card := DTD.DTD_003
  let (s, weapon) ← placeCard (board [card]) payer .weapon card
  let (s, source) ← if useAngel then placeCard s payer .permanent angel
    else placeInHand s payer (herald useHerald)
  let attack := if useAngel then .activateAbility source 0 else .playCard source
  let announced ← runActions s (act attack :: passBoth)
  let damaged ← runActions announced (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let link ← damaged.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let activate := act (.activateAbility weapon 0 (some target))
  if !(useAngel || useHerald) then return !(legalActions damaged).contains activate
  let granted ← runActions damaged (activate :: passBoth)
  let active ← granted.combat.bind CombatChain.activeLink?
  let result ← runActions granted passBoth
  return card.wfBool && linkHasKeyword granted active .goAgain &&
    (result.poolOf payer).actionPoints == 2 && (result.poolOf payer).resources == 7

#guard [true, false].all fun useAngel => [true, false].all fun useHerald =>
  luminaris useAngel useHerald == some true

end FabTest.PrismGearSimulations
