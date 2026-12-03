module

import FabCards.MPW
import FabDriver.BrowserDuel
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabDriver.BrowserDuel
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShoveOff

open Fab FabCards FabTest.CruSimulationFixtures

private def weapon (name : String) (subtype : Subtype) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.weapon], subtypes := [subtype], power := some 3
      abilities := [WTR.weaponAttackAbility 0] } }

private def gear : CardDef :=
  { id := ⟨"ShoveOffGear"⟩
    front := { name := "Shove Off test gear", types := [.equipment, .action], subtypes := [.arms], defense := some 1 } }

private def guardCard : CardDef :=
  { id := ⟨"ShoveOffGuard"⟩
    front := { name := "Shove Off test guard", types := [.action], defense := some 1 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 6, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def start (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.attackWeapon id) :: passBoth ++ passBoth)

private def shove (removeWeapon foreignOwner : Bool) : Option Bool := do
  let card := MPW.MPW_052_B
  let sword := weapon "ShoveOffSword" .sword
  let axe := weapon "ShoveOffAxe" .axe
  let (s, blade) ← placeCard (board [card, sword, axe, gear, guardCard]) payer .weapon sword
  let (s, alternative) ← placeCard s payer .weapon axe
  let (s, equipment) ← placeCard s opponent .arms gear
  let (s, first) ← placeInHand s opponent guardCard
  let (s, second) ← placeInHand s opponent guardCard
  let (ready, reaction) ← placeInHand s payer card
  let opened ← start ready blade
  let firstDefended ← runActions opened ([defAct (.defendCard equipment), defAct (.defendCard first),
    defAct .defendDone] ++ passBoth ++ passBoth ++ passBoth)
  let earlier ← firstDefended.combat.bind CombatChain.activeLink?
  let [firstGuard] := earlier.defending.filter (· != equipment) | none
  let owning := if foreignOwner then payer else opponent
  let subsequent := updateSingleObject firstDefended firstGuard (fun obj => { obj with owner := owning })
  let subsequent := if removeWeapon then (destroyObject subsequent blade).1
    else updateSingleObject subsequent blade (fun obj => { obj with controller := opponent })
  let next ← start subsequent alternative
  let reacted ← runActions next ([defAct (.defendCard second), defAct .defendDone] ++ passBoth)
  let choice ← runActions reacted (act (.playCard reaction) :: passBoth)
  let prompt := FabDriver.browserDuelView { game := choice, rng := ⟨1⟩ } 0
  let rows := (prompt.splitOn "\n").filter (fun row => row.startsWith "a\t")
  let returns := rows.filter (fun row => (row.splitOn "\t")[2]? == some "returnDefender")
  let finished ← runActions choice [act (.pickMode 0)]
  let chain ← finished.combat
  let previous ← chain.links.find? (·.linkId == earlier.linkId)
  let latest ← chain.activeLink?
  return card.wfBool && (legalActions choice).contains (act (.pickMode 0)) &&
    !(legalActions choice).contains (act (.pickMode 1)) &&
    returns.length == 1 && returns.all (fun row => (row.splitOn "\t")[3]? == some (toString firstGuard.n)) &&
    !(previous.defending.contains firstGuard) && previous.defending.contains equipment &&
    latest.defending.length == 1 && (finished.zone (.player owning .hand)).length == 1 &&
    (finished.zone (.player (if foreignOwner then opponent else payer) .hand)).isEmpty &&
    (finished.locate blade).isNone == removeWeapon

#guard [false, true].all fun remove => [false, true].all fun foreign =>
  shove remove foreign == some true

end FabTest.ShoveOff
