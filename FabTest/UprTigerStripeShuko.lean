module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprTigerStripeShuko

open Fab FabCards FabTest.CruSimulationFixtures

private def striker (name : String) (power : Int) : CardDef :=
  { id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.attack], keywords := [.goAgain],
    power := some power, defense := some 3, cost := some { actionPoints := 1 } } }

private def ward : CardDef :=
  { id := ⟨"Shuko Ward"⟩, front := {
    name := "Shuko Ward", types := [.action], subtypes := [.aura], keywords := [.ward 4] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def attack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def undefended (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)

private def scenario : Option Bool := do
  let weak := striker "Shuko Low" 2
  let stronger := striker "Shuko High" 3
  let shuko := UPR.UPR_158
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[shuko, weak, stronger, ward]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let initial := ((setup.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (equipped, gear) ← placeCard initial payer .arms shuko
  let first ← attack equipped weak
  let firstCombat ← first.combat.bind CombatChain.activeLink?
  let firstResolved ← undefended first
  let firstClosed ← runActions firstResolved (passBoth ++ passBoth)
  let higher ← attack firstClosed stronger
  let higherCombat ← higher.combat.bind CombatChain.activeLink?
  let higherResolved ← undefended higher
  let higherClosed ← runActions higherResolved (passBoth ++ passBoth)
  let (withWard, aura) ← placeCard higherClosed opponent .permanent ward
  let second ← attack withWard weak
  let secondCombat ← second.combat.bind CombatChain.activeLink?
  let (withoutShuko, _) ← moveObj second gear (.player payer .graveyard)
  let secondResolved ← undefended second
  let secondClosed ← runActions secondResolved (passBoth ++ passBoth)
  let third ← attack secondClosed weak
  let thirdCombat ← third.combat.bind CombatChain.activeLink?
  return shuko.wfBool && firstClosed.combat.isNone && higherClosed.combat.isNone &&
    linkAttackPower first firstCombat == 2 && linkDamagePreventable first firstCombat &&
    linkAttackPower higher higherCombat == 3 && linkDamagePreventable higher higherCombat &&
    linkAttackPower second secondCombat == 3 && !linkDamagePreventable second secondCombat &&
    linkAttackPower withoutShuko secondCombat == 2 && linkDamagePreventable withoutShuko secondCombat &&
    secondResolved.lifeOf opponent == 22 && secondResolved.locate aura == none &&
    linkAttackPower third thirdCombat == 2 && linkDamagePreventable third thirdCombat

#guard scenario == some true

end FabTest.UprTigerStripeShuko
