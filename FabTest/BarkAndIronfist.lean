module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.BarkAndIronfist

open Fab FabCards FabTest.CruSimulationFixtures

private def guardian : CardDef := {
  id := ⟨"Bark Guardian fixture"⟩
  front := { name := "Bark Guardian fixture", types := [.hero], supertypes := [.class_ .guardian] } }

private def brute : CardDef := {
  id := ⟨"Bark Brute fixture"⟩
  front := { name := "Bark Brute fixture", types := [.hero], supertypes := [.class_ .brute] } }

private def ally : CardDef := {
  id := ⟨"Bark Ally fixture"⟩
  front := { name := "Bark Ally fixture", types := [.action], subtypes := [.ally], life := some 9 } }

private def strike : CardDef := {
  id := ⟨"Bark attack fixture"⟩
  front := {
    name := "Bark attack fixture", types := [.action], subtypes := [.attack], power := some 5
    cost := some { actionPoints := 1 } } }

private def sword : CardDef := {
  id := ⟨"Bark Sword fixture"⟩
  front := {
    name := "Bark Sword fixture", types := [.weapon], subtypes := [.sword, .oneHanded], power := some 3
    abilities := [WTR.weaponAttackAbility 0] } }

private def crushCard : CardDef := {
  strike with id := ⟨"Ironfist Crush fixture"⟩, front := {
    strike.front with name := "Ironfist Crush fixture", keywords := [.crush] } }

private def board (players : List PlayerId) : GameState :=
  let config := if players.length == 2 then GameConfig.ccDuel else
    { GameConfig.ccDuel with format := .upf, mode := .upf players.length }
  let s : GameState := {
    config, cards := ⟨[SUP.SUP_167_R, SUP.SUP_168, guardian, brute, ally, strike, sword, crushCard]⟩
    active := some payer, turn := 4, turnOrder := players, phase := .actionPhase, pending := [.priority payer 0] }
  (players.foldl (fun state player => state.setLife player 30) s).setPool payer { actionPoints := 5 }

private def asPayer (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def asOpponent (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def currentPower (s : GameState) : Option Nat :=
  (s.combat.bind CombatChain.activeLink?).map (linkAttackPower s)

private def hasBark (s : GameState) : Bool := s.activeEffects.any fun effect =>
  effect.target == .nextAttackTargetingHeroClass .guardian && effect.controller == payer

private def target (useWeapon : Bool) (recipient : Nat) : Option Bool := do
  let third : PlayerId := ⟨2⟩
  let passes := passBoth ++ [⟨.player third, .pass⟩]
  let (s, _) ← placeCard (board [payer, opponent, third]) opponent .hero guardian
  let (s, _) ← placeCard s third .hero brute
  let (s, pet) ← placeCard s opponent .permanent ally
  let (s, bark) ← placeInHand s payer SUP.SUP_167_R
  let (s, source) ← if useWeapon then placeCard s payer .weapon sword else placeInHand s payer strike
  let prepared ← runActions s (asPayer (.playCard bark) :: passes)
  let choice := if recipient == 0 then .pickHeroTarget opponent
    else if recipient == 1 then .pickHeroTarget third else .pickObjectTarget pet
  let attack := if useWeapon then .attackWeapon source else .playCard source
  let paid ← runActions prepared [asPayer attack, asPayer choice]
  let underWay ← runActions paid (passes ++ passes)
  let expected := (if useWeapon then 3 else 5) + if recipient == 0 then 4 else 0
  return SUP.SUP_167_R.wfBool && hasBark prepared && hasBark paid &&
    currentPower underWay == some expected && hasBark underWay == (recipient != 0)

#guard [false, true].all fun useWeapon => [0, 1, 2].all fun recipient =>
  target useWeapon recipient == some true

private def ironfist (matching faceDown accept : Bool) : Option Bool := do
  let arsenalCard := if matching then crushCard else strike
  let (s, arsenal) ← placeCard (board [payer, opponent]) opponent .arsenal arsenalCard
  let s := updateSingleObject s arsenal fun card => { card with faceDown }
  let (s, gear) ← placeCard s opponent .arms SUP.SUP_168
  let (s, attack) ← placeInHand s payer strike
  let defending ← runActions s (asPayer (.playCard attack) :: passBoth ++ passBoth)
  let triggered ← runActions defending [asOpponent (.defendCard gear), asOpponent .defendDone]
  let offered ← resolveSingleTrigger triggered
  let mayTurn := matching && faceDown
  let choices := legalActions offered
  let revealed ← if mayTurn then runActions offered [asOpponent (.pickMode (if accept then 1 else 0))]
    else some offered
  let object ← revealed.obj? arsenal
  return SUP.SUP_168.wfBool && choices.contains (asOpponent (.pickMode 1)) == mayTurn &&
    object.faceDown == (faceDown && !(mayTurn && accept)) &&
    object.counterCount .plusOnePower == (if mayTurn && accept then 1 else 0)

#guard [false, true].all fun matching => [false, true].all fun faceDown => [false, true].all fun accept =>
  ironfist matching faceDown accept == some true

end FabTest.BarkAndIronfist
