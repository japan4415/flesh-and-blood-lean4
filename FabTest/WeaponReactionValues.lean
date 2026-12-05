module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.WeaponReactionValues

open Fab FabCards FabTest.CruSimulationFixtures

private def weapon (name : String) (subtype : Subtype := .sword) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.weapon], subtypes := [subtype], power := some 3
      abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .weaponAttack }] } }

private def mitts : CardDef :=
  { id := ⟨"Weapon reaction test mitts"⟩
    front := { name := "Weapon reaction test mitts", types := [.equipment], subtypes := [.arms], defense := some 1 } }

private def defenseReaction : CardDef :=
  { id := ⟨"Weapon reaction test defense reaction"⟩
    front := {
      name := "Weapon reaction test defense reaction", types := [.defenseReaction]
      defense := some 1, cost := some {} } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 8, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def start (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.attackWeapon id) :: passBoth ++ passBoth)

private def endAttack (s : GameState) : Option GameState := do
  let resolved ← runActions s (defAct .defendDone :: passBoth ++ passBoth ++ passBoth)
  return (closeCombatChainStep resolved).1

private def swing (declared additional : Bool) : Option Bool := do
  let card := MPW.MPW_024_Y
  let axe := weapon "Weapon reaction test axe" .axe
  let (s, source) ← placeCard (board [card, axe, mitts, defenseReaction]) payer .weapon axe
  let (s, equipment) ← placeCard s opponent .arms mitts
  let (s, late) ← placeInHand s opponent defenseReaction
  let (s, react) ← placeInHand s payer card
  let defense ← start s source
  let defending := if declared then [defAct (.defendCard equipment)] else []
  let ready ← runActions defense (defending ++ [defAct .defendDone] ++ passBoth)
  let pending ← runActions ready [act (.playCard react)]
  let cost := if declared then 1 else 0
  let answered ← if additional then
      runActions pending ([act .pass, defAct (.playCard late)] ++ passBoth.reverse)
    else some pending
  let boosted ← runActions answered passBoth
  let link ← boosted.combat.bind CombatChain.activeLink?
  let count := cost + (if additional then 1 else 0)
  return card.wfBool && (pending.poolOf payer).resources == 8 - cost &&
    (boosted.poolOf payer).resources == 8 - cost && boosted.liveDefenderCount link == count &&
    linkAttackPower boosted link == 4 + 2 * count

#guard [false, true].all fun declared => [false, true].all fun additional =>
  swing declared additional == some true

private def escalation (sameSword : Bool) : Option Bool := do
  let card := MPW.MPW_025_Y
  let blade := weapon "Weapon reaction test sword"
  let (s, original) ← placeCard (board [card, blade]) payer .weapon blade
  let (s, alternate) ← placeCard s payer .weapon blade
  let (s, reaction) ← placeInHand s payer card
  let first ← start s (if sameSword then original else alternate)
  let afterFirst ← endAttack first
  let otherHeroHistory := { afterFirst with
    weaponSourcesAttackedThisTurn := original :: afterFirst.weaponSourcesAttackedThisTurn
    weaponAttacksThisTurn := (opponent, [.sword]) :: afterFirst.weaponAttacksThisTurn }
  let second ← start otherHeroHistory original
  let reacting ← runActions second (defAct .defendDone :: passBoth)
  let boosted ← runActions reacting (act (.playCard reaction) :: passBoth)
  let link ← boosted.combat.bind CombatChain.activeLink?
  let count := if sameSword then 2 else 1
  return card.wfBool && afterFirst.combat.isNone && boosted.attacksWithWeaponThisTurn payer original == count &&
    boosted.attacksWithWeaponThisTurn opponent original == 1 && linkAttackPower boosted link == 3 + 2 * count

#guard [false, true].all fun same => escalation same == some true

end FabTest.WeaponReactionValues
