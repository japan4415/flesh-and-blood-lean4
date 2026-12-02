module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprPhoenixSupportSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.UPR

private def marker (name : String) (color : ColorStrip) (attack : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front :=
      { name, color := some color, types := [.action], subtypes := if attack then [.attack] else [],
        power := if attack then some 3 else none, keywords := [.goAgain], cost := some { actionPoints := 1 } } }

private def red := marker "Test red setup" .red
private def blue := marker "Test blue setup" .blue
private def swing := marker "Test red attack" .red true

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨UPR_101_R :: red :: blue :: swing :: cards⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def prepareColor (s : GameState) (wantRed : Bool) : Option GameState := do
  let (s, id) ← placeInHand s payer (if wantRed then red else blue)
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def beginAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth ++ passBoth)

private def handHasFlame (s : GameState) (p : PlayerId) : Bool :=
  (s.zone (.player p .hand)).any fun id => (s.cardDefOf? id).any (·.id == UPR_101_R.id)

private def heatWave : Option Bool := do
  let (s, gloves) ← placeCard (board [UPR_047]) payer .arms UPR_047
  let (s, attack) ← placeInHand s payer UPR_101_R
  let (s, theirs) ← placeInHand s opponent UPR_101_R
  let lit ← runActions s (⟨.player payer, .activateAbility gloves 0 none⟩ :: passBoth)
  let attacking ← beginAttack lit attack
  let link ← attacking.combat.bind CombatChain.activeLink?
  let aged ← (microStep { attacking with pending := [.endTurnFinish] }).map Prod.fst
  return (lit.locate gloves).isNone && (lit.characteristics theirs).any (·.power == some 0) &&
    linkAttackPower attacking link == 1 && linkAttackPower aged link == 0

#guard heatWave == some true

private def furnace (playedRed removeRed : Bool) : Option Bool := do
  let card := UPR_084
  let ready ← prepareColor (board [card]) playedRed
  let (s, source) ← placeCard ready payer .chest card
  let (s, target) ← placeCard s payer .pitch red
  let (s, _) ← placeCard s payer .pitch red
  let (s, _) ← placeCard s payer .pitch blue
  let (s, _) ← placeCard s opponent .pitch red
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  if !playedRed then return !(legalActions s).contains activate else
    let stack ← runActions s [activate]
    let resolving ← if removeRed then (moveRuleObj stack target (.player payer .graveyard) .top false).map Prod.fst
      else some stack
    let done ← runActions resolving passBoth
    return (stack.poolOf payer).resources == 3 &&
      (done.poolOf payer).resources == (if removeRed then 4 else 5) &&
      !(legalActions done).contains activate

#guard [false, true].all fun playedRed => [false, true].all fun removed => furnace playedRed removed == some true

private def flameborn (damage : Bool) (choose : Bool) : Option Bool := do
  let card := UPR_095_R
  let (s, attacking) ← placeInHand (board [card]) payer swing
  let (s, blocking) ← placeInHand s opponent card
  let (s, flame) ← placeCard s opponent .graveyard UPR_101_R
  let ready := if damage then (applyDamageWithPrevention s opponent .arcane 1).1 else s.loseLife opponent 1
  let defend ← beginAttack ready attacking
  let blocked ← runActions defend [⟨.player opponent, .defendCard blocking⟩, ⟨.player opponent, .defendDone⟩]
  if !damage then return blocked.pendingTriggers.isEmpty else
    let frame ← resolveSingleTrigger blocked
    let pick (id : Option ObjId) : Action := ⟨.player opponent, .pickShuffleCard id⟩
    let done ← runActions frame (if choose then [pick (some flame), pick none] else [pick none])
    return handHasFlame done opponent == choose && !handHasFlame done payer

#guard [false, true].all fun damage => [false, true].all fun choose => flameborn damage choose == some true

private def redAttackReward (searchDeck useRed choose : Bool) : Option Bool := do
  let card := if searchDeck then UPR_096_R else UPR_097_R
  let start ← prepareColor (board [card]) useRed
  let (s, id) ← placeInHand start payer card
  let (s, flame) ← placeCard s payer (if searchDeck then .deck else .graveyard) UPR_101_R
  let opened ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  if !useRed then return opened.pendingTriggers.isEmpty else
    let pending ← resolveSingleTrigger opened
    let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
    let done ← if searchDeck then
      let prompted ← runActions pending [⟨.player payer, .pickMay choose⟩]
      if choose then runActions prompted [pick (some flame), pick none, ⟨.chance, .shuffleOrder []⟩]
      else some prompted
    else runActions pending (if choose then [pick (some flame), pick none] else [pick none])
    return handHasFlame done payer == choose

#guard [false, true].all fun search => [false, true].all fun redPlayed => [false, true].all fun choose =>
  redAttackReward search redPlayed choose == some true

private def stoke (recover : Bool) : Option Bool := do
  let card := UPR_100_R
  let (s, id) ← placeInHand (board [card]) payer card
  let (s, flame) ← placeCard s payer .graveyard UPR_101_R
  let combat ← beginAttack s id
  let hit ← runActions combat (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger hit
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let done ← runActions choosing (if recover then [pick (some flame), pick none] else [pick none])
  let link ← done.combat.bind CombatChain.activeLink?
  return handHasFlame done payer == recover && linkHasKeyword done link .goAgain == recover

#guard [false, true].all fun recover => stoke recover == some true

end FabTest.UprPhoenixSupportSimulations
