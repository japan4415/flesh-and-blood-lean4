module

import FabCards.MPA
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.CureSimulations

open Fab FabTest.CruSimulationFixtures

private def silver := FabCards.EVR.EVR_195
private def pox := FabCards.OUT.OUT_234
private def frailty := FabCards.OUT.OUT_235
private def inertia := FabCards.OUT.OUT_236

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨silver :: pox :: frailty :: inertia :: cards⟩
      phase := .actionPhase, active := some payer, turn := 4
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 16).setLife opponent 30).setPool payer { actionPoints := 1 }

private def matchesDiseaseChoice (id : ObjId) : Effect → Bool
  | .prim (.finishCure _ _ chosen) | .prim (.selectCure _ chosen) => chosen.getLast? == some id
  | _ => false

private def chooseDisease (s : GameState) (id : ObjId) : Option (GameState × List Event) := do
  let some (.chooseModal _ _ _ _ choices _) := s.pending.head? | none
  let index ← choices.findIdx? (matchesDiseaseChoice id)
  (step 64 s ⟨.player payer, .pickMode index⟩).toOption

private def panacea (hasDisease : Bool) : Option Bool := do
  let card := FabCards.MPA.MPA_132
  let (ready, source) ← placeCard (board [card]) payer .weapon card
  let (ready, other) ← placeCard ready opponent .permanent inertia
  let (s, target) ← if hasDisease then placeCard ready payer .permanent pox else some (ready, other)
  let (s, _) ← if hasDisease then placeCard s payer .permanent frailty else some (s, other)
  let waiting ← runActions s (⟨.player payer, .activateAbility source 0 none⟩ :: passBoth)
  let (done, events) ← if hasDisease then chooseDisease waiting target else some (waiting, [])
  return (done.zone (.player payer .weapon)).isEmpty &&
    done.poolOf payer == ready.poolOf payer && (done.obj? other).isSome &&
    done.lifeOf payer == (if hasDisease then 17 else 16) &&
    (if hasDisease then
      (done.obj? target).isNone && events.contains (.cured payer target) &&
        controlledPermanentCount done payer frailty.id == 1
    else true)

#guard panacea true == some true
#guard panacea false == some true

private def emergency (finishEarly : Bool) : Option Bool := do
  let card := FabCards.MPA.MPA_069_B
  let (s, reaction) ← placeInHand (board [card]) payer card
  let (s, own) ← placeCard s payer .permanent frailty
  let (s, target) ← placeCard s opponent .permanent frailty
  let (s, duplicate) ← placeCard s opponent .permanent frailty
  let (s, other) ← placeCard s opponent .permanent pox
  let waiting ← runActions s (⟨.player payer, .playCard reaction⟩ :: passBoth)
  if finishEarly then
    let done ← runActions waiting [⟨.player payer, .pickMode 0⟩]
    return controlledPermanentCount done payer silver.id == 0 && (done.obj? target).isSome
  let (selected, earlyEvents) ← chooseDisease waiting target
  let (done, events) ← chooseDisease selected other
  return earlyEvents.isEmpty && (chooseDisease selected duplicate).isNone &&
    (chooseDisease waiting own).isNone && controlledPermanentCount selected payer silver.id == 0 &&
    (done.obj? target).isNone && (done.obj? other).isNone && (done.obj? duplicate).isSome &&
    (done.obj? own).isSome && controlledPermanentCount done payer silver.id == 4 &&
    events.contains (.cured opponent target) && events.contains (.cured opponent other)

#guard emergency false == some true
#guard emergency true == some true

end FabTest.CureSimulations
