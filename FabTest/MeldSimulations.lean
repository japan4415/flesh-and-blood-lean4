module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.MeldSimulations

open Fab FabTest.CruSimulationFixtures

private def seeds := FabCards.ROS.ROS_006_R
private def chant := FabCards.ARC.runechantToken

private def board (priority : PlayerId := payer) (ap : Nat := 1) : GameState :=
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[seeds, chant]⟩, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority priority 0] }
  ((start.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := ap }

private def playedSide (mode : MeldMode) : Option Bool := do
  let (ready, id) ← placeInHand board payer seeds
  let declaration : Action := ⟨.player payer, .playCard id false mode⟩
  let (onStack, _) ← (step 64 ready declaration).toOption
  let [layer] ← some (onStack.zone .stack) | none
  let face ← onStack.objectFace? layer
  let final ← runActions onStack (if mode == .both then passBoth ++ passBoth else passBoth)
  let [grave] ← some (final.zone (.player payer .graveyard)) | none
  let both ← final.objectFace? grave
  return (legalFrameActions ready).contains declaration &&
    face.hasType .action == (mode != .right) &&
    face.hasType .instant == (mode != .left) &&
    onStack.cardNamesPlayedThisTurn.contains (payer, "Arcane Seeds") == (mode != .right) &&
    onStack.cardNamesPlayedThisTurn.contains (payer, "Life") == (mode != .left) &&
    cardFaceMatches { nameIn := ["Life"] } both &&
    both.hasType .action && both.hasType .instant && both.name == "Arcane Seeds // Life" &&
    (final.obj? grave).all (·.splitPlay.isNone) &&
    final.lifeOf payer == (if mode == .left then 20 else 21) &&
    (final.zone (.player payer .permanent)).length == (if mode == .right then 0 else 2) &&
    (final.poolOf payer).actionPoints == 1

#guard [MeldMode.left, .right, .both].all fun mode => playedSide mode == some true

private def timing : Option Bool := do
  let (ready, id) ← placeInHand (board payer 0) opponent seeds
  let (own, ownId) ← placeInHand (board payer 0) payer seeds
  let response ← runActions ready [⟨.player payer, .pass⟩]
  let choices := legalFrameActions response
  let ownChoices := legalFrameActions own
  return choices.contains ⟨.player opponent, .playCard id false .right⟩ &&
    !choices.contains ⟨.player opponent, .playCard id false .left⟩ &&
    !choices.contains ⟨.player opponent, .playCard id false .both⟩ &&
    ownChoices.contains ⟨.player payer, .playCard ownId false .right⟩ &&
    !ownChoices.contains ⟨.player payer, .playCard ownId false .both⟩

#guard timing == some true

private def meldOrder : Option Bool := do
  let left : EffectDef := { body := .prim (.gainLife .controller (.const 2)) }
  let distinct := { seeds with front := { seeds.front with playEffect := some left } }
  let start := { board with cards := ⟨[distinct]⟩ }
  let (ready, id) ← placeInHand start payer distinct
  let paid ← runActions ready [⟨.player payer, .playCard id false .both⟩]
  let passed ← runActions paid [⟨.player payer, .pass⟩]
  let (between, rightEvents) ← (step 64 passed ⟨.player opponent, .pass⟩).toOption
  let nextPass ← runActions between [⟨.player payer, .pass⟩]
  let (final, leftEvents) ← (step 64 nextPass ⟨.player opponent, .pass⟩).toOption
  let lifeGains (events : List Event) := events.filterMap fun event =>
    match event with
    | .lifeGained _ amount => some amount
    | _ => none
  return lifeGains rightEvents == [1] && lifeGains leftEvents == [2] &&
    between.zone .stack == paid.zone .stack && final.zone .stack == [] &&
    (between.poolOf payer).actionPoints == 0 && (final.poolOf payer).actionPoints == 1

#guard meldOrder == some true

private def expensive : CardDef :=
  let left : AssetCost := { actionPoints := 1, resources := 2 }
  let right : AssetCost := { resources := 2 }
  { seeds with
    front := { seeds.front with cost := some left }
    splitRight := seeds.splitRight.map fun face => { face with cost := some right } }

private def paidResources (mode : MeldMode) : Option Nat := do
  let start := { board with cards := ⟨[expensive]⟩ }
  let funded := start.setPool payer { resources := 5, actionPoints := 1 }
  let (ready, id) ← placeInHand funded payer expensive
  let paid ← runActions ready [⟨.player payer, .playCard id false mode⟩]
  return (paid.poolOf payer).resources

#guard paidResources .left == some 3
#guard paidResources .right == some 3
#guard paidResources .both == some 1

private def cancelMeld : Option Bool := do
  let start := { board with cards := ⟨[expensive]⟩ }
  let (withPitch, _) ← placeInHand start payer expensive
  let (ready, id) ← placeInHand withPitch payer expensive
  let announced ← runActions ready [⟨.player payer, .playCard id false .both⟩]
  let cancelled ← runActions announced [⟨.player payer, .cancelPlay⟩]
  return cancelled.snapshot == ready.snapshot && cancelled.pending == ready.pending

#guard cancelMeld == some true

end FabTest.MeldSimulations
