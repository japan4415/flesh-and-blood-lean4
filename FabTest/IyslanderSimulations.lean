module

import FabCards.UPR
import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.IyslanderSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR FabCards.UPR

private def board (hero : CardDef) (cards : List CardDef) (offTurn : Bool) : Option (GameState × ObjId) :=
  let active := if offTurn then opponent else payer
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨hero :: FabCards.ELE.ELE_111 :: cards⟩, turn := 3, active := some active,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 18).setLife opponent 40).setPool payer
    { resources := 3, actionPoints := if offTurn then 0 else 1 }
  placeCard funded payer .hero hero

private def card (color : ColorStrip) (ice attack : Bool) (kind : CardType := .action) : CardDef :=
  { id := ⟨"Test card played by Iyslander"⟩
    front := { name := "Test card played by Iyslander", color := some color,
               types := [kind], subtypes := if attack then [.attack] else [],
               supertypes := if ice then [.talent .ice] else [.generic],
               cost := some { resources := 1, actionPoints := if kind == .action then 1 else 0 } } }

private def timing (hero : CardDef) (color : ColorStrip) (ice attack fromArsenal offTurn loseAbilities : Bool) :
    Option Bool := do
  let spell := card color ice attack
  let (initial, heroId) ← board hero [spell] offTurn
  let suppression : ContinuousEffect :=
    { source := heroId, controller := opponent, target := .obj heroId, op := .loseAllAbilities,
      id := 0, duration := .thisTurn, timestamp := ⟨0⟩ }
  let installed := if loseAbilities then { initial with activeEffects := [suppression] } else initial
  let (ready, id) ← placeCard installed payer (if fromArsenal then .arsenal else .hand) spell
  let asInstant : Action := ⟨.player payer, .playCard id true⟩
  let legal := fromArsenal && offTurn && color == .blue && !attack && !loseAbilities
  return canPlayCard ready payer id true == legal && (legalActions ready).contains asInstant == legal

#guard [EVR_120, UPR_102].all fun hero => [ColorStrip.blue, .red, .yellow].all fun color =>
  [true, false].all fun ice => [true, false].all fun attack => [true, false].all fun arsenal =>
    [true, false].all fun offTurn => [true, false].all fun disabled =>
      timing hero color ice attack arsenal offTurn disabled == some true

private def frostbite (hero : CardDef) (offTurn ice instant : Bool) : Option Bool := do
  let spell := card (if instant then .red else .blue) ice false (if instant then .instant else .action)
  let (initial, _) ← board hero [spell] offTurn
  let (ready, id) ← placeCard initial payer (if instant then .hand else .arsenal) spell
  let paid ← runActions ready [⟨.player payer, .playCard id (offTurn && !instant)⟩]
  let shouldTrigger := offTurn && ice
  let resolved ← if !shouldTrigger then some paid else do
    let [trigger] := paid.pendingTriggers | none
    runActions paid ([⟨.player opponent, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let tokens := (resolved.zone (.player opponent .permanent)).filterMap resolved.cardDefOf?
  return paid.pendingTriggers.length == (if shouldTrigger then 1 else 0) &&
    tokens.map (·.id) == (if shouldTrigger then [FabCards.ELE.ELE_111.id] else []) &&
    (paid.poolOf payer).actionPoints == (if !offTurn && instant then 1 else 0) &&
    (paid.poolOf payer).resources == 2

#guard [EVR_120, UPR_102].all fun hero => [true, false].all fun offTurn =>
  [true, false].all fun ice => [true, false].all fun instant => frostbite hero offTurn ice instant == some true

end FabTest.IyslanderSimulations
