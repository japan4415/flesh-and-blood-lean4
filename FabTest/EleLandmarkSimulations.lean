module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Landmark rules -/

namespace FabTest.EleLandmarkSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 1 }

private def stage (state : GameState) (controller : PlayerId) (source : ObjId) (effects : List Effect) :
    Option (GameState × List Event) :=
  (advance 64 { state with pending := .run controller source false [] effects :: state.pending } []).toOption

private def placeBonus (state : GameState) (site : ObjId) (keep : Bool) : Option GameState := do
  let finish := { state with pending := [.endPhaseStart (state.active.getD payer)] }
  if keep then (microStep finish).map Prod.fst
  else (microStep { finish with pending := .run payer site false [] [.prim (.destroy .self_)] :: finish.pending }).map Prod.fst

-- ELE000 uses the official tournament text. Each reveal operation can
-- grant one choice, and an unused next-attack or defense modifier is not a gain.
private def landmarkScenario (mode : Nat) (reveal consume opposing : Bool) : Option Bool := do
  let site : CardDef :=
    { id := ⟨"simulation-elemental-landmark"⟩
      front := { name := "Test reveal reward landmark", types := [.action], subtypes := [.landmark]
                 keywords := [.legendary, .goAgain], cost := some { actionPoints := 1, resources := 1 } } }
  let previous : CardDef := { site with id := ⟨"simulation-superseded-landmark"⟩ }
  let attack : CardDef :=
    { id := ⟨"simulation-landmark-attack-action"⟩
      front := { name := "Test qualifying attack action", types := [.action], subtypes := [.attack]
                 cost := some { actionPoints := 1 }, power := some 3, defense := some 2,
                 color := some .blue, pitch := some 3 } }
  let defenseFace := { attack.front with name := "Test non-attack defender", subtypes := [], power := none }
  let defender := { attack with id := ⟨"simulation-landmark-nonattack-defender"⟩, front := defenseFace }
  let revealPlayer := if opposing then opponent else payer
  let (held, card) ← placeInHand (table [site, previous, attack, defender]) payer site
  let (withPrevious, previousId) ← placeCard held opponent .permanent previous
  let (withAttack, strike) ← placeInHand withPrevious payer (if mode == 3 then defender else attack)
  let (withFirst, _) ← placeCard withAttack revealPlayer .deck attack
  let (ready, _) ← placeCard withFirst revealPlayer .deck attack
  let installed ← runActions ready (⟨.player payer, .playCard card⟩ :: passBoth)
  let [id] ← some (installed.zone (.player payer .permanent)) | none
  let afterSetup := if mode == 3 then
    { installed with turn := installed.turn + 1, active := some opponent, pending := [.priority opponent 0] }
    else installed
  let report : Effect := .bindRevealTopCount .controller 2 .any ⟨0⟩ .nop
  let (noted, events) ← if reveal then stage afterSetup revealPlayer id [report] else some (afterSetup, [])
  let number := events.countP fun | .revealed player _ _ => player == revealPlayer | _ => false
  let options := Effect.chooseOne (.ofList
    [.prim (.gainResource .controller (.const 1)), .prim (.gainLife .controller (.const 1)),
     .grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn,
     .grant (.nextDefend { types := [.action] }) (.addDefense (.const 1)) .thisTurn])
  let (waiting, _) ← if number > 0 then stage noted revealPlayer id [options] else some (noted, [])
  let choose : Action := ⟨.player revealPlayer, .pickMode mode⟩
  let rewarded ← if reveal then runActions waiting [choose] else some waiting
  let (result, gained) ←
    if mode == 2 && reveal && consume && !opposing then do
      let attacking ← runActions rewarded
        (⟨.player payer, .playCard strike⟩ :: (passBoth ++ passBoth))
      let link ← attacking.combat.bind CombatChain.activeLink?
      some (attacking, linkAttackPower attacking link == 4)
    else if mode == 3 && reveal && consume && !opposing then do
      let readyToAttack := rewarded.setPool opponent { actionPoints := 1 }
      let (holding, attacker) ← placeInHand readyToAttack opponent attack
      let passes := passBoth.reverse
      let defending ← runActions holding (⟨.player opponent, .playCard attacker⟩ :: (passes ++ passes))
      let defended ← runActions defending [⟨.player payer, .defendCard strike⟩]
      let link ← defended.combat.bind CombatChain.activeLink?
      some (defended, linkTotalDefense defended link == 3)
    else some (rewarded, false)
  let used := gained || (rewarded.poolOf revealPlayer).resources > (installed.poolOf revealPlayer).resources ||
    rewarded.lifeOf revealPlayer > installed.lifeOf revealPlayer
  let finished ← placeBonus result id used
  let expected := reveal && (mode < 2 || (consume && !opposing))
  return used == expected && (installed.locate previousId).isNone &&
    (installed.zone (.player opponent .graveyard)).length == 1 &&
    (installed.poolOf payer).actionPoints == 1 && (installed.poolOf payer).resources == 0 &&
    number == (if reveal then 2 else 0) &&
    (legalActions waiting).contains choose == reveal &&
    !(legalActions rewarded).contains choose &&
    noted.zone (.player revealPlayer .deck) == installed.zone (.player revealPlayer .deck) &&
    (finished.locate id).isSome == expected

#guard [0, 1, 2, 3].all fun mode => [true, false].all fun reveal =>
  [true, false].all fun consume => [true, false].all fun opposing => landmarkScenario mode reveal consume opposing == some true

end FabTest.EleLandmarkSimulations
