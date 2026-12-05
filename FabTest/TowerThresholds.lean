module

import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.TowerThresholds

open Fab FabTest.CruSimulationFixtures
open FabCards.TCC

private def gear (name : String) (slot : Subtype) (defense : Option Int) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.equipment], subtypes := [slot], defense } }

private def head := gear "Tower threshold head" .head (some 2)
private def chest := gear "Tower threshold chest" .chest (some 1)
private def arms := gear "Tower threshold arms" .arms (some 2)
private def legs := gear "Tower threshold legs" .legs none
private def block : CardDef := {
  id := ⟨"Tower threshold block"⟩
  front := { name := "Tower threshold block", types := [.action], defense := some 3 } }

private def board (attack : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, head, chest, arms, legs, block]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 8 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def withPower (s : GameState) (bonus : Int) : GameState :=
  { s with combat := s.combat.map fun chain =>
      chain.updateActiveLink fun link => { link with powerBonus := bonus } }

private def colossal (tower : Bool) : Option Bool := do
  let card := TCC_034_R
  let (s, cast) ← placeInHand (board card) payer card
  let (s, lowered) ← placeCard s opponent .head head
  let (s, one) ← placeCard s opponent .chest chest
  let (s, high) ← placeCard s opponent .arms arms
  let (s, missing) ← placeCard s opponent .legs legs
  let (s, own) ← placeCard s payer .chest chest
  let s := updateSingleObject s lowered (fun obj => obj.addCounterVal .minusOneDefense 1)
  let ready ← runActions s (act (.playCard cast) :: passBoth ++ passBoth)
  let fromHit ← runActions (withPower ready (if tower then 5 else 4))
    (defAct .defendDone :: passBoth ++ passBoth)
  if !tower then
    return card.wfBool && fromHit.lifeOf opponent == 18 &&
      (withPower fromHit 5).pendingTriggers.isEmpty
  let choosing ← resolveSingleTrigger (withPower fromHit 0)
  let .chooseModal _ _ _ _ modes (some chooser) :: _ := choosing.pending | none
  let targets := modes.filterMap fun
    | .finishDestroyPermanentChoice _ _ id _ _ _ => some id
    | _ => none
  let selected ← targets.idxOf? lowered
  let done ← runActions choosing [act (.pickMode selected)]
  return card.wfBool && chooser == payer && fromHit.lifeOf opponent == 17 &&
    targets.length == 2 && targets.contains lowered && targets.contains one &&
    [one, high, missing, own].all (fun id => (done.locate id).isSome) &&
    (done.locate lowered).isNone && (done.zone (.player opponent .graveyard)).length == 1

#guard [false, true].all fun tower => colossal tower == some true

private def layDown : Option Bool := do
  let card := TCC_035_R
  let (s, cast) ← placeInHand (board card) payer card
  let (s, held) ← placeInHand s opponent block
  let (s, equipped) ← placeCard s opponent .chest chest
  let ready ← runActions s (act (.playCard cast) :: passBoth ++ passBoth)
  let defended ← runActions ready [defAct (.defendCard held), defAct (.defendCard equipped), defAct .defendDone]
  let link ← defended.combat.bind CombatChain.activeLink?
  let below := withPower defended 5
  let tower := withPower below 6
  let back := withPower tower 4
  let defense (state : GameState) := (state.combat.bind CombatChain.activeLink?).map (linkTotalDefense state)
  let towerLink ← tower.combat.bind CombatChain.activeLink?
  return card.wfBool && link.defending.length == 2 &&
    defense below == some 4 && defense tower == some 3 && defense back == some 4 &&
    cardDefenseOnLink tower towerLink equipped == 1

#guard layDown == some true

end FabTest.TowerThresholds
