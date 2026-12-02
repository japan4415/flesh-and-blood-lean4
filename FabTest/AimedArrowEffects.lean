module

import FabCards.OUT
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.AimedArrowEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def arrow : CardDef :=
  { id := ⟨"fixture-aimed-arrow"⟩
    front := {
      name := "Fixture arrow", types := [.action], subtypes := [.attack, .arrow]
      power := some 4, cost := some { actionPoints := 1 } } }

private def normalAttack : CardDef :=
  { arrow with
    id := ⟨"fixture-nonarrow-attack"⟩
    front := { arrow.front with name := "Fixture ordinary attack", subtypes := [.attack] } }

private def blocker (name : String) (color : Option ColorStrip) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], defense := some 3, color } }

private def fixture (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[arrow, normalAttack, SEA.SEA_084] ++ cards⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 6, resources := 20 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def setup (s : GameState) (card : CardDef) : Option GameState := do
  let (s, _) ← placeCard s payer .weapon SEA.SEA_084
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def fire (s : GameState) (aims : Nat) : Option GameState := do
  let (s, id) ← placeCard s payer .arsenal arrow
  let s := updateSingleObject s id (·.addCounterVal .aim aims)
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def fletch (card : CardDef) (color : ColorStrip) (power aims : Nat) : Option Bool := do
  let same := blocker "Fixture matching defense" (some color)
  let different := blocker "Fixture different defense" (some (if color == .red then .blue else .red))
  let neutral := blocker "Fixture colorless defense" none
  let s ← setup (fixture [card, same, different, neutral]) card
  let (s, otherAttack) ← placeInHand s payer normalAttack
  let first ← runActions s (act (.playCard otherAttack) :: passBoth ++ passBoth)
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let ended ← runActions first (other .defendDone :: passBoth ++ passBoth ++ passBoth ++ passBoth)
  let (ended, matching) ← placeInHand ended opponent same
  let (ended, mismatched) ← placeInHand ended opponent different
  let (ended, colorless) ← placeInHand ended opponent neutral
  let shooting ← fire ended aims
  let defending ← runActions shooting ([
    other (.defendCard matching), other (.defendCard mismatched), other (.defendCard colorless), other .defendDone ])
  let link ← defending.combat.bind CombatChain.activeLink?
  let defenses := link.defending.filterMap fun id =>
    (defending.cardDefOf? id).map fun c => (c.id, cardDefenseOnLink defending link id)
  return linkAttackPower first firstLink == 4 && linkAttackPower defending link == 4 + power &&
    defenses.contains (same.id, if aims == 0 then 3 else 2) &&
    defenses.contains (different.id, 3) && defenses.contains (neutral.id, 3)

#guard [(OUT.OUT_109_R, ColorStrip.red, 4), (OUT.OUT_110_Y, .yellow, 3), (OUT.OUT_111_B, .blue, 2)].all
  fun (card, color, power) => [0, 1, 2].all fun aims => fletch card color power aims == some true

private def melts (power : Int) (oneHanded aimed : Bool) : Option Bool := do
  let card := OUT.OUT_105_R
  let weapon : CardDef := {
    id := ⟨"fixture-melting-point-weapon"⟩
    front := {
      name := "Fixture weapon", types := [.weapon], power := some power
      subtypes := if oneHanded then [.oneHanded] else [.twoHanded] } }
  let (s, target) ← placeCard (fixture [card, weapon]) opponent .weapon weapon
  let raised : ContinuousEffect := {
    id := 0, source := target, controller := opponent, target := .obj target, op := .addPower 4,
    duration := .thisTurn, timestamp := ⟨0⟩ }
  let prepared ← setup { s with activeEffects := [raised] } card
  let shooting ← fire prepared (if aimed then 1 else 0)
  let link ← shooting.combat.bind CombatChain.activeLink?
  let hit ← runActions shooting ([other .defendDone] ++ passBoth ++ passBoth)
  let finished ← if aimed then resolveSingleTrigger hit else some hit
  let expected := aimed && oneHanded && power == 1
  return linkAttackPower shooting link == 8 && (finished.locate target).isNone == expected &&
    ((finished.zone (.player opponent .graveyard)).any fun id =>
      (finished.cardDefOf? id).any (·.id == weapon.id)) == expected

#guard [1, 2].all fun power => [false, true].all fun oneHanded => [false, true].all fun aimed =>
  melts power oneHanded aimed == some true

end FabTest.AimedArrowEffects
