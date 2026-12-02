module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrBowUsesSimulations

open Fab FabTest.CruSimulationFixtures

private def sharedBowUses : Option Bool := do
  let tri := FabCards.EVR.EVR_089_B
  let bow : CardDef :=
    { id := ⟨"simulation-tri-shot-bow"⟩
      front := { name := "Test bow with multiple limits", types := [.weapon], subtypes := [.bow]
                 activationLimits := [(1, 2)]
                 abilities := [
                   .activated .action true { resources := 1, actionPoints := 1 } [] none false { body := .nop },
                   .activated .instant false { resources := 1 } [] none false { body := .nop },
                   .activated .instant false {} [] none false { body := .nop }] } }
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[tri, bow]⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let start := ((initial.setLife payer 35).setLife opponent 35).setPool payer
    { resources := 6, actionPoints := 2 }
  let (equipped, selected) ← placeCard start payer .weapon bow
  let (twoBows, unselected) ← placeCard equipped payer .weapon bow
  let (opposingBow, other) ← placeCard twoBows opponent .weapon bow
  let (ready, source) ← placeInHand opposingBow payer tri
  let declaring ← runActions ready [⟨.player payer, .playCard source⟩]
  let pick (id : ObjId) : Action := ⟨.player payer, .pickWeaponTarget id⟩
  let buffed ← runActions declaring (pick selected :: passBoth)
  let activate (id : ObjId) (index : Nat) : Action := ⟨.player payer, .activateAbility id index⟩
  let use (s : GameState) (index : Nat) := runActions s (activate selected index :: passBoth)
  let usedAction ← use buffed 0
  let usedOneInstant ← use usedAction 1
  let usedTwoInstants ← use usedOneInstant 1
  let extraAction ← use usedTwoInstants 3
  let extraInstant ← use extraAction 4
  let oneExtraInstant ← use usedTwoInstants 4
  let twoFromOne ← use oneExtraInstant 4
  let otherTurn := { usedTwoInstants with active := some opponent }
  let expired := usedTwoInstants.expireEffects .thisTurn
  let possible (s : GameState) (index : Nat) := (legalActions s).contains (activate selected index)
  return (legalActions declaring).contains (pick selected) &&
    (legalActions declaring).contains (pick unselected) && !(legalActions declaring).contains (pick other) &&
    (buffed.poolOf payer).actionPoints == 2 && !possible buffed 3 && !possible buffed 4 &&
    !(legalActions buffed).contains (activate unselected 3) && !possible usedAction 4 &&
    possible usedAction 3 && !possible usedOneInstant 4 && possible usedTwoInstants 4 &&
    !possible otherTurn 3 && possible otherTurn 4 && !possible usedTwoInstants 5 &&
    !possible expired 3 && !possible expired 4 &&
    !possible extraInstant 3 && !possible extraInstant 4 && possible extraInstant 2 &&
    !possible twoFromOne 3 && !possible twoFromOne 4 &&
    extraInstant.extraBowActivationsUsed.length == 2 && twoFromOne.extraBowActivationsUsed.length == 2 &&
    extraInstant.activatedThisTurn.count (selected, 0) == 1 &&
    extraInstant.activatedThisTurn.count (selected, 1) == 2 &&
    (extraInstant.poolOf payer).resources == 1 && (extraInstant.poolOf payer).actionPoints == 0

#guard sharedBowUses == some true

end FabTest.EvrBowUsesSimulations
