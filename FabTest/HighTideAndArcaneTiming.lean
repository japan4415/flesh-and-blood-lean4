module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.HighTideAndArcaneTiming

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"High Tide test attack"⟩
    front := {
      name := "High Tide test attack", types := [.action], subtypes := [.attack]
      power := some 5, cost := some { actionPoints := 1 } } }

private def blue : CardDef :=
  { id := ⟨"High Tide blue pitch"⟩
    front := { name := "High Tide blue pitch", color := some .blue, types := [.action], pitch := some 3 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 3, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def gloves : Option Bool := do
  let card := PEN.PEN_167
  let (s, gauntlets) ← placeCard (board [card, attack, blue]) opponent .arms card
  let (s, incoming) ← placeInHand s payer attack
  let (s, _) ← placeCard s opponent .pitch blue
  let (s, late) ← placeInHand s opponent blue
  let opened ← runActions s (act (.playCard incoming) :: passBoth ++ passBoth)
  let defending ← runActions opened [defAct (.defendCard gauntlets)]
  let (high, _, _) ← pitchOne defending opponent late
  let (equippedHigh, _, _) ← pitchOne s opponent late
  let (returned, _) := applyEquipmentWear defending gauntlets
  let (destroyed, events) := applyEquipmentWear high gauntlets
  let defense (state : GameState) := (state.characteristics gauntlets).bind (·.defense)
  let bladeBreak (state : GameState) :=
    (state.characteristics gauntlets).any (fun chars => chars.keywords.contains .bladeBreak)
  return card.wfBool && defense s == some 0 && !bladeBreak s &&
    defense defending == some 0 && !bladeBreak defending &&
    defense high == some 3 && bladeBreak high && defense equippedHigh == some 3 && bladeBreak equippedHigh &&
    returned.locate gauntlets == some (.player opponent .arms) && destroyed.locate gauntlets == none &&
    events.contains (.destroyed gauntlets)

#guard gloves == some true

private def hero : CardDef :=
  { id := ⟨"Strike Twice test hero"⟩
    front := { name := "Strike Twice test hero", types := [.hero], life := some 40 } }

private def ally : CardDef :=
  { id := ⟨"Strike Twice test ally"⟩
    front := { name := "Strike Twice test ally", types := [.action], subtypes := [.ally], life := some 5 } }

private def strike (asInstant againstAlly : Bool) : Option Bool := do
  let card := PEN.PEN_238_R
  let (s, ourHero) ← placeCard (board [card, hero, ally]) payer .hero hero
  let (s, theirHero) ← placeCard s opponent .hero hero
  let (s, creature) ← placeCard s opponent .permanent ally
  let (s, id) ← placeInHand s payer card
  let damage : ArcaneDamage := { controller := payer, source := ourHero, target := opponent, amount := 1 }
  let offTurn : GameState := { s with active := some opponent, pending := [.priority payer 1] }
  let ready := if asInstant then { offTurn with arcaneDamageThisTurn := [damage] } else s
  let play := act (.playCard id asInstant)
  let selecting ← runActions ready [play]
  let targets := legalActions selecting
  let chosen := if againstAlly then creature else theirHero
  let stacked ← runActions selecting [act (.pickObjectTarget chosen)]
  let settled ← runActions stacked passBoth
  let fails (history : List ArcaneDamage) :=
    !(legalActions { offTurn with arcaneDamageThisTurn := history }).contains (act (.playCard id true))
  return card.wfBool && fails [] && fails [{ damage with target := payer }] &&
    fails [{ damage with permanentTarget := some creature }] &&
    fails [{ damage with amount := 0 }] &&
    [ourHero, theirHero, creature].all (fun target => targets.contains (act (.pickObjectTarget target))) &&
    (stacked.poolOf payer).resources == 2 &&
    (stacked.poolOf payer).actionPoints == (if asInstant then 1 else 0) &&
    settled.lifeOf opponent == (if againstAlly then 40 else 37) &&
    (livingPermanent? settled creature).map Prod.snd == some (if againstAlly then 2 else 5)

#guard [false, true].all fun asInstant => [false, true].all fun againstAlly =>
  strike asInstant againstAlly == some true

end FabTest.HighTideAndArcaneTiming
