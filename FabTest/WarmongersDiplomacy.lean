module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.WarmongersDiplomacy

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩

private def action (attacks : Bool) : CardDef := {
  id := ⟨if attacks then "Diplomacy fixture attack" else "Diplomacy fixture nonattack"⟩
  front := {
    name := "Fixture Action", types := [.action], cost := some { actionPoints := 1 }
    subtypes := if attacks then [.attack] else [], power := if attacks then some 3 else none
    instantTiming := some .afterHeroLifeLoss } }

private def instant : CardDef := {
  id := ⟨"Diplomacy fixture instant"⟩
  front := { name := "Fixture Instant", types := [.instant], cost := some {} } }

private def weapon : CardDef := {
  id := ⟨"Diplomacy fixture weapon"⟩
  front := {
    name := "Fixture Weapon", types := [.weapon], subtypes := [.oneHanded], power := some 1
    abilities := [WTR.weaponAttackAbility 0, .activated .action false { actionPoints := 1 } [] none false { body := .nop }] } }

private def ally : CardDef := {
  id := ⟨"Diplomacy fixture ally"⟩
  front := {
    name := "Fixture Ally", types := [.action], subtypes := [.ally], power := some 2, life := some 2
    abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim (.arenaAttack .ally) }] } }

private def item : CardDef := {
  id := ⟨"Diplomacy fixture item"⟩
  front := {
    name := "Fixture Item", types := [.action], subtypes := [.item]
    abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .nop },
      .activated .instant false {} [] none false { body := .nop }] } }

private def affected (s : GameState) (player : PlayerId) (war : Bool) : Option Bool := do
  let (s, attack) ← placeInHand s player (action true)
  let (s, other) ← placeInHand s player (action false)
  let (s, quick) ← placeInHand s player instant
  let (s, blade) ← placeCard s player .weapon weapon
  let (s, companion) ← placeCard s player .permanent ally
  let (s, tool) ← placeCard s player .permanent item
  let ready := { s with
    active := some player
    phase := .actionPhase
    pending := [.priority player 0]
    lifeLostThisTurn := [player] }
  let next := ({ ready with turn := 4 }).startTurnEffects
  let isLegal (state : GameState) (kind : ActionKind) := (legalActions state).contains ⟨.player player, kind⟩
  let available (kinds : List ActionKind) (expected : Bool) := kinds.all (fun kind => isLegal next kind == expected)
  return (ready.activeEffects.filter (·.target == .player player)).all (·.waitsForNextTurn) &&
    available [.playCard attack, .attackWeapon blade, .activateAbility blade 1, .activateAbility companion 0] war &&
    available [.playCard other, .playCard other true, .activateAbility tool 0] (!war) &&
    available [.playCard quick, .activateAbility tool 1] true &&
    isLegal next.finishTurnEffects (.playCard attack) && isLegal next.finishTurnEffects (.playCard other)

private def scenario : Option Bool := do
  let card := DTD.DTD_230_B
  let players := [payer, opponent, third]
  let base : GameState := {
    config := { format := .upf, mode := .upf 3 }, cards := ⟨[card, action true, action false, instant, weapon, ally, item]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := players, pending := [.priority payer 0] }
  let s := players.foldl (fun state player => (state.setLife player 30).setPool player { actionPoints := 2 }) base
  let (s, cast) ← placeInHand s payer card
  let act (player : PlayerId) (kind : ActionKind) := Action.mk (.player player) kind
  let choosing ← runActions s (act payer (.playCard cast) :: players.map (act · .pass))
  let otherChoice := act opponent (.pickMode 1)
  let thirdChoice := act third (.pickMode 0)
  let ownChoice := act payer (.pickMode 0)
  let middle ← runActions choosing [otherChoice]
  let last ← runActions middle [thirdChoice]
  let resolved ← runActions last [ownChoice]
  let checks ← [payer, opponent, third].mapM fun player => affected resolved player (player != opponent)
  return card.wfBool && (legalActions choosing).contains otherChoice &&
    !(legalActions choosing).contains ownChoice && (legalActions middle).contains thirdChoice &&
    (legalActions last).contains ownChoice && !resolved.prohibitsActionCategory payer false && checks.all id

#guard scenario == some true

end FabTest.WarmongersDiplomacy
