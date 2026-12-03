module

import FabCards.DYN
import FabCards.HVY
import FabCards.MPW
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.HVY
meta import FabCards.MPW
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.WagerPrizes

open Fab FabCards FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243
private def might := TCC.TCC_105
private def vigor := TCC.TCC_107
private def doubleDown := HVY.HVY_176_R
private def rake := MPW.MPW_033_B
private def olympia := HVY.HVY_093

private def multipleWagers : CardDef :=
  { id := ⟨"fixture-wager-prize-attack"⟩
    front := {
      name := "Fixture wager prize attack", types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 3
      abilities := [.triggered .onAttackHero false none none { body := .seqL [
        .prim (.wager .self_ (.tokens [gold.id, might.id, vigor.id])),
        .prim (.wager .self_ (.tokens [gold.id])) ] }] } }

private def wall : CardDef :=
  { id := ⟨"fixture-wager-prize-wall"⟩
    front := { name := "Fixture wager prize wall", types := [.block], defense := some 20 } }

private def sword : CardDef :=
  { id := ⟨"fixture-wager-prize-sword"⟩
    front := {
      name := "Fixture wager prize sword", types := [.weapon], subtypes := [.sword, .oneHanded]
      power := some 3
      abilities := [.activated .action true { actionPoints := 1 } [] none false { body := .prim .weaponAttack }] } }

private def chest : CardDef :=
  { id := ⟨"fixture-wager-prize-chest"⟩
    front := { name := "Fixture wager prize chest", types := [.equipment], subtypes := [.chest] } }

private def initial (extra : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨extra ++ [gold, might, vigor, doubleDown, rake, olympia,
      multipleWagers, wall, sword, chest]⟩
    active := some payer, turnOrder := [payer, opponent], turn := 6, phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def combatDamage (started : GameState) (hits : Bool) : Option GameState := do
  let opened ← runActions started passBoth
  let guarded ← if hits then some opened else do
    let (ready, defend) ← placeInHand opened opponent wall
    runActions ready [other (.defendCard defend)]
  runActions guarded (other .defendDone :: passBoth ++ passBoth)

private def tokenCount (s : GameState) (winner : PlayerId) (token : CardDef) : Nat :=
  (s.zone (.player winner .permanent)).countP fun id => (s.obj? id).any (·.kind == .token token.id)

private def doublesPrize (hits : Bool) : Option Bool := do
  let (s, _) ← placeCard (initial []) payer .hero olympia
  let (s, modifier) ← placeInHand s payer doubleDown
  let (s, attack) ← placeInHand s payer multipleWagers
  let primed ← runActions s (act (.playCard modifier) :: passBoth)
  let declaring ← runActions primed (act (.playCard attack) :: passBoth)
  let wagering ← resolveSingleTrigger declaring
  let link ← wagering.combat.bind CombatChain.activeLink?
  let resolved ← combatDamage wagering hits
  let ordered ← runActions resolved (act (.pickTriggerStart payer) ::
    resolved.pendingTriggers.map (fun trigger => act (.pickTrigger trigger.id)))
  let first ← runActions ordered passBoth
  let afterHero ← if hits then resolveSingleTrigger first else some first
  let awarded ← runActions afterHero passBoth
  let winner := if hits then payer else opponent
  return doubleDown.front.wfBool && link.pendingWagers.length == 2 &&
    linkAttackPower wagering link == 6 && linkHasKeyword wagering link .overpower &&
    tokenCount awarded winner gold == (if hits then 5 else 4) &&
    tokenCount awarded winner might == 2 && tokenCount awarded winner vigor == 2 &&
    awarded.activeEffects.any (fun effect => effect.op == .wagerTokenBonus 1)

#guard [true, false].all fun hits => doublesPrize hits == some true

private def recoversEquipment (hits accepts : Bool) : Option Bool := do
  let winner := if hits then payer else opponent
  let (s, weapon) ← placeCard (initial [HVY.HVY_051]) payer .weapon sword
  let (s, payment) ← placeCard s payer .weapon HVY.HVY_051
  let (s, _) ← placeCard s winner .graveyard wall
  let (s, _) ← placeCard s winner .graveyard chest
  let (s, held) ← placeInHand s payer rake
  let paid ← runActions s ([act (.playCard held), act (.pickMay true), act (.pickObjectTarget payment)] ++ passBoth)
  let declaring ← runActions paid (act (.attackWeapon weapon) :: passBoth)
  let wagering ← resolveSingleTrigger declaring
  let link ← wagering.combat.bind CombatChain.activeLink?
  let damaged ← combatDamage wagering hits
  let choosing ← resolveSingleTrigger damaged
  let .chooseModal chooser _ _ _ options _ :: _ := choosing.pending | none
  let chestMode := if hits then 2 else 1
  let awarded ← runActions choosing [⟨.player winner, .pickMode (if accepts then chestMode else 0)⟩]
  return rake.front.wfBool && paid.locate payment == none &&
    linkAttackPower wagering link == 5 && chooser == winner && options.length ==
      (if hits then 3 else 2) &&
    (awarded.zone (.player winner .chest)).length == (if accepts then 1 else 0)

#guard [true, false].all fun hits =>
  recoversEquipment hits true == some true && recoversEquipment hits false == some true

end FabTest.WagerPrizes
