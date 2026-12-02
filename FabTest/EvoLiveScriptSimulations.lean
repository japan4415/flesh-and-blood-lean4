module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoLiveScriptSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def sample (name : String) (mech : Bool) (types : List CardType := [.action]) : CardDef :=
  let subtypes := if types.contains .action then [Subtype.attack] else []
  let supertypes := if mech then [Supertype.class_ .mechanologist] else [.generic]
  { id := ⟨name⟩
    front := {
      name, types, subtypes, supertypes,
      power := some 4, defense := some 3, cost := some { actionPoints := 1 } } }

private def mechAttack := sample "Script test attack" true
private def genericAttack := sample "Script test generic attack" false
private def equipment := sample "Script test equipment" false [.equipment]
private def secondBlock := sample "Script test second defender" false

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [mechAttack, genericAttack, equipment, secondBlock]⟩,
    active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    turn := 5, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 10 }

private def play (card : ObjId) : Action := ⟨.player payer, .playCard card⟩
private def block (card : ObjId) : Action := ⟨.player opponent, .defendCard card⟩
private def done : Action := ⟨.player opponent, .defendDone⟩

private def boostedAttack (mech : Bool) : Option Bool := do
  let attack := if mech then mechAttack else genericAttack
  let (s, penetration) ← placeCard (board [EVO_079_Y, EVO_096_R, EVO_097_Y]) payer .permanent EVO_079_Y
  let (s, overload) ← placeCard s payer .permanent EVO_096_R
  let (s, speed) ← placeCard s payer .permanent EVO_097_Y
  let (s, id) ← placeInHand s payer attack
  let (s, first) ← placeInHand s opponent genericAttack
  let (s, second) ← placeInHand s opponent secondBlock
  let pending ← runActions s [play id]
  let layer ← (pending.zone .stack).head?
  let layerChars ← pending.characteristics layer
  let defending ← runActions pending (passBoth ++ passBoth)
  let blocked ← runActions defending [block first]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let noPower := (destroyObject blocked penetration).1
  let noOverpower := (destroyObject noPower overload).1
  let noGoAgain := (destroyObject noOverpower speed).1
  return layerChars.power == some (if mech then 5 else 4) &&
    layerChars.keywords.contains .overpower == mech && layerChars.keywords.contains .goAgain == mech &&
    linkAttackPower blocked link == (if mech then 5 else 4) &&
    linkAttackPower noPower link == 4 &&
    (legalActions blocked).contains (block second) == !mech &&
    (legalActions noOverpower).contains (block second) &&
    linkHasKeyword blocked link .goAgain == mech && !linkHasKeyword noGoAgain link .goAgain

#guard [false, true].all fun mech => boostedAttack mech == some true

private def defenseScripts (mechAttacker : Bool) : Option Bool := do
  let attack := if mechAttacker then mechAttack else genericAttack
  let (s, polarity) ← placeCard (board [EVO_078_R, EVO_080_B]) payer .permanent EVO_078_R
  let (s, security) ← placeCard s opponent .permanent EVO_080_B
  let (s, id) ← placeInHand s payer attack
  let (s, blocker) ← placeInHand s opponent mechAttack
  let (s, gear) ← placeCard s opponent .chest equipment
  let defending ← runActions s (play id :: passBoth ++ passBoth)
  let blocked ← runActions defending [block blocker, block gear]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let attackId ← link.attack
  let actionBlock ← link.defending.find? fun defender => (blocked.cardDefOf? defender).any (·.id == mechAttack.id)
  let noPolarity := (destroyObject blocked polarity).1
  let noSecurity := (destroyObject blocked security).1
  let attackChars ← blocked.characteristics attackId
  return attackChars.defense == some 3 &&
    cardDefenseOnLink blocked link actionBlock == (if mechAttacker then 3 else 4) &&
    cardDefenseOnLink blocked link gear == 3 &&
    cardDefenseOnLink noPolarity link actionBlock == 4 &&
    cardDefenseOnLink noSecurity link actionBlock == (if mechAttacker then 2 else 3)

#guard [false, true].all fun mech => defenseScripts mech == some true

private def autosave (mech removeScriptBeforeHit : Bool) : Option Bool := do
  let attack := if mech then mechAttack else genericAttack
  let (s, script) ← placeCard (board [EVO_098_B]) payer .permanent EVO_098_B
  let (s, _) ← placeCard s payer .deck secondBlock
  let (s, id) ← placeInHand s payer attack
  let (s, idBlock) ← placeInHand s opponent genericAttack
  let defending ← runActions s (play id :: passBoth ++ passBoth)
  let blocked ← runActions defending [block idBlock]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let ready := if removeScriptBeforeHit then (destroyObject blocked script).1 else blocked
  let damaged ← runActions ready (done :: passBoth ++ passBoth)
  let triggers := mech && !removeScriptBeforeHit
  let resolved ← if triggers then resolveSingleTrigger (destroyObject damaged script).1 else some damaged
  return damaged.lifeOf opponent == 29 && damaged.pendingTriggers.length == (if triggers then 1 else 0) &&
    (resolved.locate source == some .combatChain) == !triggers &&
    ((resolved.zone (.player payer .deck)).getLast?.bind resolved.cardDefOf?).any (·.id == attack.id) == triggers

#guard [false, true].all fun mech =>
  [false, true].all fun remove => autosave mech remove == some true

private def forcefield (card : CardDef) (startingSteam : Nat) (crank : Bool) (remaining damage : Nat) :
    Option Bool := do
  let (s, casting) ← placeInHand (board [card]) payer card
  let offered ← runActions s (play casting :: passBoth)
  let entered ← runActions offered [⟨.player payer, .pickMay crank⟩]
  let [shield] := entered.zone (.player payer .permanent) | none
  let steam := startingSteam - (if crank then 1 else 0)
  let ready := updateSingleObject entered shield (·.removeCounterVal .steam (steam - remaining))
  let live ← ready.characteristics shield
  let (settled, _) := applyDamageWithPrevention ready payer .physical damage
  return ((entered.obj? shield).map (·.counterCount .steam)) == some steam &&
    live.keywords.contains (.ward remaining) &&
    (settled.locate shield).isNone == (damage > 0) &&
    settled.lifeOf payer == 30 - Int.ofNat (damage - remaining)

#guard [(EVO_093_R, 4), (EVO_094_Y, 3), (EVO_095_B, 2)].all fun (card, steam) =>
  [false, true].all fun crank =>
    forcefield card steam crank 0 5 == some true &&
    forcefield card steam crank 1 0 == some true &&
    forcefield card steam crank 1 5 == some true &&
    forcefield card steam crank 1 1 == some true

end FabTest.EvoLiveScriptSimulations
