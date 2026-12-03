module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.WeaponCounterSpells

open Fab FabCards FabTest.CruSimulationFixtures

private def sword : CardDef :=
  { id := ⟨"Counter spell Sword"⟩
    front := {
      name := "Counter spell Sword", types := [.weapon], subtypes := [.sword, .oneHanded],
      power := some 2, abilities := [WTR.weaponAttackAbility 0] } }

private def actionAttack : CardDef :=
  { id := ⟨"Counter spell attack"⟩
    front := {
      name := "Counter spell attack", types := [.action], subtypes := [.attack], power := some 2,
      cost := some { actionPoints := 1 } } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, sword, actionAttack, MPW.MPW_134, MPW.MPW_135]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def counterReaction (card token : CardDef) (counter : Bool) : Option Bool := do
  let (s, active) ← placeCard (board card) payer .weapon sword
  let (s, inactive) ← placeCard s payer .weapon sword
  let (s, drawn) ← placeCard s payer .deck actionAttack
  let (s, reaction) ← placeInHand s payer card
  let s := if counter then updateSingleObject s active (·.addCounterVal .plusOnePower 2) else s
  let s := updateSingleObject s inactive (·.addCounterVal .plusOnePower 1)
  let defending ← runActions s (act (.attackWeapon active) :: (passBoth ++ passBoth))
  let window ← runActions defending (defend .defendDone :: passBoth)
  let link ← window.combat.bind CombatChain.activeLink?
  let declaring ← runActions window [act (.playCard reaction)]
  let actions := legalActions declaring
  let settled ← runActions declaring (act (.pickObjectTarget active) :: passBoth)
  let resolvedLink ← settled.combat.bind CombatChain.activeLink?
  return card.wfBool && actions.contains (act (.pickObjectTarget active)) &&
    !actions.contains (act (.pickObjectTarget inactive)) &&
    link.attack.all (fun id => !actions.contains (act (.pickObjectTarget id))) &&
    (settled.obj? active).any (fun obj => obj.counterCount .plusOnePower == if counter then 1 else 0) &&
    (settled.obj? inactive).any (fun obj => obj.counterCount .plusOnePower == 1) &&
    linkAttackPower settled resolvedLink == (if counter then 3 else 2) &&
    controlledPermanentCount settled payer token.id == (if counter then 1 else 0) &&
    (settled.locate drawn == none) == counter &&
    (settled.zone (.player payer .hand)).length == (if counter then 1 else 0)

#guard [(MPW.MPW_046_B, MPW.MPW_135), (MPW.MPW_047_B, MPW.MPW_134)].all fun (card, token) =>
  [true, false].all fun counter => counterReaction card token counter == some true

private def retort (weapon counter accept : Bool) : Option Bool := do
  let card := MPW.MPW_013
  let (s, helmet) ← placeCard (board card) opponent .head card
  let (s, src) ← if weapon then placeCard s payer .weapon sword else placeInHand s payer actionAttack
  let s := if counter then updateSingleObject s src (·.addCounterVal .plusOnePower 2) else s
  let attack := if weapon then .attackWeapon src else .playCard src
  let window ← runActions s (act attack :: (passBoth ++ passBoth))
  let guarded ← runActions window [defend (.defendCard helmet), defend .defendDone]
  let offered ← if weapon then resolveSingleTrigger guarded else some guarded
  let settled ← if weapon && counter then runActions offered [defend (.pickMay accept)] else some offered
  return card.wfBool && guarded.pendingTriggers.length == (if weapon then 1 else 0) &&
    (if weapon then (settled.obj? src).any (fun obj => obj.counterCount .plusOnePower ==
      (if !counter then 0 else if accept then 1 else 2)) else true)

#guard [true, false].all fun weapon =>
  [true, false].all fun counter => [true, false].all fun accept => retort weapon counter accept == some true

end FabTest.WeaponCounterSpells
