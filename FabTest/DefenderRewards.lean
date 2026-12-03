module

import FabCards.HVY
import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.DefenderRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Defender rewards incoming attack"⟩
    front := {
      name := "Defender rewards incoming attack", types := [.action], subtypes := [.attack]
      power := some 5, defense := some 0, cost := some { actionPoints := 1 } } }

private def filler (color : ColorStrip) : CardDef :=
  let name := "Defender rewards " ++ reprStr color
  { id := ⟨name⟩
    front := { name, color := some color, types := [.action], defense := some 0 } }

private def hero (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.hero], life := some 40 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 4, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def attune (asDefender blue : Bool) : Option Bool := do
  let card := MST.MST_075_B
  let target := if blue then filler .blue else filler .red
  let contrast := if blue then filler .red else filler .blue
  let targetHero := hero "Defender rewards target"
  let ownHero := hero "Defender rewards controller"
  let look := if asDefender then payer else opponent
  let owner := if asDefender then opponent else payer
  let (s, _) ← placeCard (board [card, attack, target, contrast, targetHero, ownHero]) look .hero targetHero
  let (s, _) ← placeCard s owner .hero ownHero
  let (s, _) ← placeCard s look .deck target
  let (s, _) ← placeCard s owner .deck contrast
  let (s, hand) ← placeInHand s owner card
  let (s, incoming) ← placeInHand s payer attack
  let resolved ← if asDefender then do
      let opened ← runActions s (act (.playCard incoming) :: passBoth ++ passBoth)
      let ready ← runActions opened [defAct (.defendCard hand), defAct .defendDone]
      resolveSingleTrigger ready
    else do
      let ready ← runActions s (act (.playCard hand) :: passBoth)
      resolveSingleTrigger ready
  let link ← resolved.combat.bind CombatChain.activeLink?
  let id ← if asDefender then link.defending.head? else link.attack
  let chars ← resolved.characteristics id
  let boost : Int := if blue then 3 else 0
  return card.wfBool && chars.power == some (2 + boost) && chars.defense == some (2 + boost) &&
    (if asDefender then cardDefenseOnLink resolved link id == 2 + boost && linkAttackPower resolved link == 5
      else linkAttackPower resolved link == (if blue then 5 else 2) && linkTotalDefense resolved link == 0)

#guard [false, true].all fun defending => [false, true].all fun blue => attune defending blue == some true

private def rowdy (hasDiscard useDefenders : Bool) : Option Bool := do
  let card := MST.MST_191_B
  let red := filler .red
  let (s, hand) ← placeInHand (board [card, red]) payer card
  let (s, own) ← if hasDiscard then placeInHand s payer red else some (s, ⟨0⟩)
  let (s, their) ← placeInHand s opponent red
  let (s, _) ← placeInHand s opponent red
  let (s, first) ← placeInHand s opponent red
  let (s, second) ← placeInHand s opponent red
  let opened ← runActions s (act (.playCard hand) :: passBoth ++ passBoth)
  let cards := if useDefenders then [defAct (.defendCard first), defAct (.defendCard second)] else []
  let defended ← runActions opened (cards ++ [defAct .defendDone])
  let link ← defended.combat.bind CombatChain.activeLink?
  let hit ← runActions defended (passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger hit
  let finished ← if hasDiscard then
    runActions choosing [act (.pickDiscardCard own), defAct (.pickDiscardCard their)]
    else some choosing
  return card.wfBool && linkAttackPower defended link == (if useDefenders then 4 else 2) &&
    finished.locate their == (if hasDiscard then none else some (.player opponent .hand)) &&
    (finished.zone (.player payer .graveyard)).length == (if hasDiscard then 1 else 0)

#guard [false, true].all fun hasCard => [false, true].all fun defenders => rowdy hasCard defenders == some true

private def hotStreak (qualified : Bool) : Option Bool := do
  let card := HVY.HVY_095
  let nonAttack := filler .red
  let (s, first) ← placeCard (board [card, attack, nonAttack]) payer .weapon card
  let (s, second) ← placeCard s payer .weapon card
  let (s, blocker) ← placeInHand s opponent (if qualified then attack else nonAttack)
  let opened ← runActions s (act (.attackWeapon first) :: passBoth ++ passBoth)
  let defended ← runActions opened [defAct (.defendCard blocker), defAct .defendDone]
  let ready ← if qualified then resolveSingleTrigger defended else some defended
  let link ← ready.combat.bind CombatChain.activeLink?
  let other := { link with attackSource := some second }
  return card.wfBool && defended.pendingTriggers.length == (if qualified then 1 else 0) &&
    linkHasKeyword ready link .goAgain == qualified && !linkHasKeyword ready other .goAgain &&
    ready.activeEffects.countP (fun effect => effect.target == .weaponAttacks first &&
      effect.op == .grantKeyword .goAgain && effect.duration == .thisTurn) == (if qualified then 1 else 0)

#guard [false, true].all fun blocked => hotStreak blocked == some true

end FabTest.DefenderRewards
