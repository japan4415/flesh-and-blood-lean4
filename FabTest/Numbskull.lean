module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.Numbskull

open Fab FabCards FabTest.CruSimulationFixtures

private def numb := DTD.DTD_201_R
private def attacker : CardDef := {
  id := ⟨"Numbskull Attacker"⟩, front := {
    name := "Numbskull Attacker", types := [.action], subtypes := [.attack], power := some 6,
    cost := some { actionPoints := 1 },
    abilities := [.static_ none .self_ (.modifyMatchingDefendersDefense .any (-5))] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[numb, attacker]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def defend (a : ActionKind) : Action := ⟨.player opponent, a⟩

private def modifier (index : Nat) (target : EffectTarget) (op : EffectOp) : ContinuousEffect :=
  { id := index, source := ⟨0⟩, controller := payer, target, timestamp := ⟨index⟩, op }

private def fixedInZone (zone : ZoneKind) : Option Bool := do
  let (s, card) ← placeCard board payer zone numb
  let s := { s with activeEffects := [
    modifier 1 (.obj card) (.setBasePower 9),
    modifier 2 (.obj card) (.addPower (-3)),
    modifier 3 (.obj card) (.addDefense 7),
    modifier 4 (.obj card) (.addCostRes 5) ] }
  let chars ← s.characteristics card
  return chars.fixedCombatValues && chars.power == some (6 : Int) && chars.basePower == some (6 : Int) &&
    chars.defense == some (3 : Int) && chars.baseDefense == some (3 : Int) && (chars.cost.map (·.resources)) == some 2

private def fixedWhenAttacking : Option Bool := do
  let (s, card) ← placeInHand board payer numb
  let extra := modifier 1 (.player payer) (.addCostRes 7)
  let discount := modifier 2 (.cardPlaysBy payer .any true) (.subCostRes 1)
  let power := modifier 3 (.nextAttack .attackAction) (.addPower 7)
  let costs := { s with activeEffects := [extra, power] }
  let lower := { s with activeEffects := [discount] }
  let paid ← runActions costs [act (.playCard card)]
  let layer ← (paid.zone .stack).head?
  let attack ← runActions paid (passBoth ++ passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  let damaged ← runActions attack ([defend .defendDone] ++ passBoth ++ passBoth)
  return numb.wfBool && (modifiedCardPlayCost lower payer numb (source := some card)).resources == 2 &&
    (paid.poolOf payer).resources == 0 && !(attacksAboveBasePower paid).contains layer &&
    linkAttackPower attack link == 6 && damaged.lifeOf opponent == 24

private def fixedWhenDefending : Option Bool := do
  let (s, card) ← placeInHand board payer attacker
  let (s, block) ← placeInHand s opponent numb
  let attack ← runActions s (act (.playCard card) :: passBoth ++ passBoth)
  let defended ← runActions attack [defend (.defendCard block)]
  let link ← defended.combat.bind CombatChain.activeLink?
  let defender ← link.defending.head?
  let modified := { defended with activeEffects := [modifier 1 (.obj defender) (.addDefense (-4))] }
  let damaged ← runActions modified ([defend .defendDone] ++ passBoth ++ passBoth)
  return cardDefenseOnLink modified link defender == 3 && damaged.lifeOf opponent == 27

#guard [.hand, .arsenal, .deck, .graveyard, .banished].all (fun zone => fixedInZone zone == some true)
#guard fixedWhenAttacking == some true
#guard fixedWhenDefending == some true

end FabTest.Numbskull
