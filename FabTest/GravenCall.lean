module

import FabCards.EVR
import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.GravenCall

open Fab FabCards FabCards.HVY FabTest.CruSimulationFixtures

private def silver := EVR.EVR_195
private def fillingWeapon : CardDef :=
  { id := ⟨"Graven Call fixture weapon"⟩
    front := { name := "Greatsword", types := [.weapon], subtypes := [.sword, .twoHanded], power := some 4 } }

private def board : GameState :=
  let state : GameState :=
    { config := .ccDuel, cards := ⟨[HVY_245, silver, fillingWeapon]⟩, active := some payer
      turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def recuperate (twice packed : Bool) : Option Bool := do
  let ready ← if packed then (placeCard board payer .weapon fillingWeapon).map Prod.fst else some board
  let (ready, fromGrave) ← placeCard ready payer .graveyard HVY_245
  let (ready, unrelated) ← placeCard ready payer .graveyard HVY_245
  let paidBoard := createTokens ready payer silver.id (if twice then 4 else 2)
  let activation := act (.activateAbility fromGrave 1 none none)
  let pick := fun id => act (.pickObjectTarget id)
  let [first, second] ← some ((paidBoard.zone (.player payer .permanent)).take 2) | none
  let announced ← runActions paidBoard [activation, pick first, pick second]
  let waiting ← if twice then do
    let [third, fourth] ← some (announced.zone (.player payer .permanent)) | none
    runActions announced [activation, pick third, pick fourth]
  else some announced
  let resolved ← runActions waiting (if twice then passBoth ++ passBoth else passBoth)
  let graven := (resolved.zone (.player payer .weapon)).find? fun id => (resolved.cardDefOf? id).any (·.id == HVY_245.id)
  let correct := (legalActions paidBoard).contains activation && !(legalActions ready).contains activation &&
    (resolved.zone (.player payer .graveyard)).contains unrelated &&
    (resolved.zone (.player payer .permanent)).isEmpty
  if packed then
    return correct && graven.isNone && (resolved.zone (.player payer .graveyard)).contains fromGrave
  else
    let weapon ← graven
    let attacking ← runActions resolved (act (.attackWeapon weapon) :: passBoth)
    let link ← attacking.combat.bind CombatChain.activeLink?
    return correct && (resolved.obj? weapon).any (·.plusPowerCounters == 1) &&
      !(legalActions resolved).contains (act (.activateAbility weapon 1 none none)) &&
      linkAttackPower attacking link == 2 && linkHasKeyword attacking link .goAgain

#guard HVY_245.wfBool
#guard recuperate false false == some true
#guard recuperate true false == some true
#guard recuperate false true == some true

end FabTest.GravenCall
