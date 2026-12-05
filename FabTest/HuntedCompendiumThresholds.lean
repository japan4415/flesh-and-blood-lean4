module

import FabCards.HNT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.HuntedCompendiumThresholds

open Fab FabCards FabTest.CruSimulationFixtures

private def blade := WTR.WTR_078
private def fealty := HNT.HNT_167
private def agility := HVY.HVY_240
private def shuriken : CardDef :=
  { id := ⟨"Fixture Shuriken item"⟩
    front := { name := "Fixture Shuriken item", types := [.action], subtypes := [.item, .shuriken] } }
private def arrow : CardDef :=
  { id := ⟨"Fixture arrow"⟩
    front := { name := "Fixture arrow", types := [.action], subtypes := [.arrow, .attack], power := some 1 } }
private def flash : CardDef :=
  { id := ⟨"Fixture instant"⟩
    front := { name := "Fixture instant", types := [.instant], cost := some {} } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [blade, fealty, agility, shuriken, arrow, flash]⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def react (s : GameState) : Option GameState := do
  let (s, weapon) ← placeCard s payer .weapon blade
  runActions s (act (.attackWeapon weapon) :: (passBoth ++ passBoth ++ [defend .defendDone] ++ passBoth))

private def hunt (count : Nat) : Option Bool := do
  let card := HNT.HNT_101_R
  let s := createTokens (createTokens (board [card]) opponent fealty.id 3) payer fealty.id count
  let (s, id) ← placeInHand s payer card
  let ready ← react s
  let play := act (.playCard id)
  if count < 3 then return !(legalActions ready).contains play
  let done ← runActions ready (play :: passBoth)
  let link ← done.combat.bind CombatChain.activeLink?
  return linkAttackPower done link == 5

#guard [2, 3].all fun count => hunt count == some true

private def chainHistory (s : GameState) (ownHits : Nat) : GameState :=
  let old : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attackLki := captureLki s ⟨0⟩ payer, hit := true }
  let more := { old with linkId := ⟨2⟩, attacker := if ownHits == 2 then payer else opponent }
  { s with combat := some { step := .resolution, links := [old, more] } }

private def hitGear (card : CardDef) (zone : ZoneKind) (hits : Nat) : Option Bool := do
  let (s, gear) ← placeCard (board [card]) payer zone card
  let s := chainHistory s hits
  let ability := act (.activateAbility gear 0)
  if hits == 1 then return !(legalActions s).contains ability
  let paid ← runActions s (ability :: passBoth)
  let (closed, _) := closeCombatChainStep s
  let reward := if card.id == PEN.PEN_031.id then (paid.poolOf payer).resources == 9
    else controlledPermanentCount paid payer agility.id == 1
  return reward && (paid.locate gear).isNone && !(legalActions closed).contains ability

#guard [1, 2].all fun hits =>
  hitGear PEN.PEN_031 .chest hits == some true && hitGear PEN.PEN_033 .legs hits == some true

private def wind (hits : Nat) : Option Bool := do
  let card := PEN.PEN_029
  let (s, gear) ← placeCard (board [card]) payer .arms card
  let (s, candidate) ← placeCard s payer .deck shuriken
  let (s, _) ← placeCard s payer .deck arrow
  let ready ← react (chainHistory s hits)
  let ability := act (.activateAbility gear 0)
  if hits == 1 then return !(legalActions ready).contains ability
  let choosing ← runActions ready (ability :: passBoth)
  let picks := legalActions choosing
  let chosen ← runActions choosing [act (.pickShuffleCard (some candidate)), act (.pickShuffleCard none)]
  return (choosing.obj? gear).any (·.tapped) && (choosing.poolOf payer).resources == 6 &&
    picks.contains (act (.pickShuffleCard (some candidate))) &&
    controlledPermanentCount chosen payer shuriken.id == 1 &&
    (chosen.zone (.player payer .deck)).length == 1

#guard [1, 2].all fun hits => wind hits == some true

private def quiver (faceUp : Bool) : Option Bool := do
  let card := HNT.HNT_252
  let (s, gear) ← placeCard (board [card]) payer .weapon card
  let (s, stored) ← placeCard s payer .arsenal arrow
  let s := if faceUp then s else updateSingleObject s stored Object.conceal
  let shield ← runActions s (act (.activateAbility gear 0) :: passBoth)
  let physical := (applyDamageWithPrevention shield payer .physical 1).1
  let arcane := (applyDamageWithPrevention physical payer .arcane 3).1
  return (shield.locate gear).isNone && physical.lifeOf payer == 19 &&
    arcane.lifeOf payer == (if faceUp then 18 else 17)

#guard [false, true].all fun faceUp => quiver faceUp == some true

private def vanguard : Option Bool := do
  let card := PEN.PEN_240
  let (s, gear) ← placeCard (board [card]) payer .head card
  let (s, instant) ← placeInHand s payer flash
  let ability := act (.activateAbility gear 0)
  let played ← runActions s (act (.playCard instant) :: passBoth)
  let shield ← runActions played (ability :: passBoth)
  let damaged := (applyDamageWithPrevention shield payer .physical 3).1
  return !(legalActions s).contains ability && (legalActions played).contains ability &&
    (shield.locate gear).isNone && damaged.lifeOf payer == 19

#guard vanguard == some true

private def solforge (blocked : Bool) : Option Bool := do
  let card := PEN.PEN_179
  let (s, gear) ← placeCard (board [card]) payer .arms card
  let (s, defense) ← if blocked then moveObj s gear .combatChain .top false else some (s, gear)
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := opponent, defender := payer, attackLki := captureLki s ⟨0⟩ opponent,
    defending := if blocked then [defense] else [] }
  let s := { s with
    active := some opponent
    combat := some { step := .resolution, links := [link] }
    pending := [.combatStep .close ⟨0⟩] }
  let (queued, _) ← (advance 64 s []).toOption
  if !blocked then return queued.pendingTriggers.isEmpty && queued.locate gear == some (.player payer .arms)
  let [trigger] ← some queued.pendingTriggers | none
  let done ← runActions queued [defend (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  return (done.zone (.player payer .soul)).any (fun id => (done.cardDefOf? id).any (·.id == card.id))

#guard [false, true].all fun blocked => solforge blocked == some true

end FabTest.HuntedCompendiumThresholds
