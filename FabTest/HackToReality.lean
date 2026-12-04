module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.HackToReality

open Fab FabCards FabTest.CruSimulationFixtures

private def hack := DTD.DTD_229_Y
private def ponder := DYN.DYN_244

private def aura (name : String) (cost : Option Nat := none) : CardDef := {
  id := ⟨"Hack to Reality fixture " ++ name⟩
  front := { name, types := [.action], subtypes := [.aura], cost := cost.map fun resources => { resources } } }

private def stolen := aura "Fixture Stolen" (some 3)
private def cheap := aura "Fixture Cheap" (some 1)
private def expensive := aura "Fixture Expensive" (some 4)
private def noCost := aura "Fixture No Cost"

private def strike : CardDef := {
  id := ⟨"Hack to Reality attack fixture"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack]
    power := some 2, cost := some { actionPoints := 1 } } }

private def dagger : CardDef := {
  id := ⟨"Hack to Reality dagger fixture"⟩
  front := { name := "Fixture Dagger", types := [.weapon], subtypes := [.dagger, .oneHanded], power := some 1 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hack, stolen, cheap, expensive, noCost, ponder, strike, dagger]⟩
    active := some payer, turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 1, actionPoints := 1 }

private def start (s : GameState) : Option GameState := do
  let (s, held) ← placeInHand s payer hack
  runActions s (act (.playCard held) :: passBoth)

private def damageCase : Option Bool := do
  let (s, underControl) ← placeCard board opponent .permanent stolen
  let (s, underControl) ← moveObj s underControl (.player payer .permanent)
  let s := updateSingleObject s underControl (fun obj => { obj with controller := payer })
  let (s, other) ← placeCard s opponent .permanent cheap
  let (s, tooCostly) ← placeCard s opponent .permanent expensive
  let (s, lacksCost) ← placeCard s opponent .permanent noCost
  let (s, wrongOwner) ← placeCard s payer .permanent cheap
  let s := createTokens s opponent ponder.id 1
  let armed ← start s
  let (s, held) ← placeInHand armed payer strike
  let attacking ← runActions s (act (.playCard held) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let covered := (execPrim attacking opponent other []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .physical))).1
  let hit ← runActions covered (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger hit
  let .chooseModal chooser _ _ _ choices _ :: _ := choosing.pending | none
  let destroy (id : ObjId) := Effect.prim (.destroy (.declared id))
  let chosen ← choices.findIdx? (· == destroy underControl)
  let settled ← runActions choosing [act (.pickMode chosen)]
  return hack.wfBool && chooser == payer && linkAttackPower attacking link == 4 && hit.lifeOf opponent == 27 &&
    choices.length == 2 && choices.contains (destroy other) &&
    [tooCostly, lacksCost, wrongOwner].all (fun id => !(choices.contains (destroy id))) &&
    (settled.locate underControl).isNone && (settled.locate other).isSome &&
    (settled.zone (.player opponent .graveyard)).length == 1 && settled.delayedTriggers.isEmpty

private def flick : Option Bool := do
  let (s, id) ← placeCard board payer .weapon dagger
  let armed ← start s
  let hits := [Event.flickedDaggerHit payer opponent id 2, .flickedDaggerHit payer opponent id 4]
  let (waiting, fired) := firstDelayedFlickedDaggerHits armed hits armed.delayedTriggers
  let [(trigger, _)] := fired | none
  return waiting.isEmpty && trigger.effect ==
    .prim (.destroyCards (.seated opponent) (.ownedAuraForHit (some 2)))

#guard damageCase == some true
#guard flick == some true

end FabTest.HackToReality
