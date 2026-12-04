module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.LuminarisAngelsGlow

open Fab FabCards FabTest.CruSimulationFixtures

private def glow := HVY.HVY_254
private def herald : CardDef := {
  id := ⟨"Fixture Herald of Triumph"⟩, front := {
    name := "Fixture Herald of Triumph", types := [.action], subtypes := [.attack],
    power := some 2, cost := some { actionPoints := 1 } } }
private def yellow : CardDef := {
  id := ⟨"Fixture Yellow Pitch"⟩, front := {
    name := "Fixture Yellow Pitch", types := [.action], color := some .yellow,
    pitch := some 2, cost := some { actionPoints := 1 } } }
private def spell : CardDef := {
  id := ⟨"Fixture Pitch Now"⟩, front := {
    name := "Fixture Pitch Now", types := [.instant], cost := some { resources := 1 } } }
private def angel : CardDef := {
  id := ⟨"Fixture Angel"⟩, front := {
    name := "Fixture Angel", types := [.token], subtypes := [.ally, .angel], life := some 2, power := some 2,
    abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .allyAttack }] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[glow, herald, yellow, spell, angel]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4 }

private def act (action : ActionKind) : Action := ⟨.player payer, action⟩
private def done : Action := ⟨.player opponent, .defendDone⟩
private def openLink (s : GameState) (action : ActionKind) : Option GameState :=
  runActions s (act action :: passBoth ++ passBoth)
private def currentGoAgain (s : GameState) : Bool :=
  (s.combat.bind CombatChain.activeLink?).any fun link => linkHasKeyword s link .goAgain

private def latePitchAndIndependentFirsts : Option Bool := do
  let (s, weapon) ← placeCard board payer .weapon glow
  let (s, first) ← placeInHand s payer herald
  let (s, next) ← placeInHand s payer herald
  let (s, pitch) ← placeInHand s payer yellow
  let (s, instant) ← placeInHand s payer spell
  let (s, ally) ← addObject s (.player payer .permanent)
    { kind := .token angel.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let attacking ← openLink s (.playCard first)
  let reacting ← runActions attacking [done, act (.playCard instant), act (.pitchCard pitch)]
  let (weaponGone, _) ← moveObj reacting weapon (.player payer .graveyard) .top false
  let resolved ← runActions reacting (passBoth ++ passBoth ++ passBoth ++ passBoth)
  let second ← openLink resolved (.playCard next)
  let closed ← runActions second ([done] ++ passBoth ++ passBoth ++ passBoth)
  let firstAngel ← openLink closed (.activateAbility ally 0)
  let closedAngel ← runActions firstAngel ([done] ++ passBoth ++ passBoth ++ passBoth)
  let secondAngel ← openLink closedAngel (.activateAbility ally 0)
  return glow.wfBool && !currentGoAgain attacking && currentGoAgain reacting &&
    !currentGoAgain weaponGone && (resolved.poolOf payer).actionPoints == 4 &&
    !currentGoAgain second && currentGoAgain firstAngel && !currentGoAgain secondAngel

private def losingNamesRemovesGrant : Option Bool := do
  let (s, _) ← placeCard board payer .weapon glow
  let (s, _) ← placeCard s payer .pitch yellow
  let (s, card) ← placeInHand s payer herald
  let announced ← runActions s [act (.playCard card)]
  let layer ← (announced.zone .stack).head?
  let attack ← openLink s (.playCard card)
  let loss : ContinuousEffect := {
    id := 1, source := ⟨0⟩, controller := opponent, timestamp := ⟨0⟩,
    target := .player payer, op := .loseOwnedNames }
  let nameless := { attack with activeEffects := loss :: attack.activeEffects }
  return (announced.characteristics layer).any (·.keywords.contains .goAgain) &&
    currentGoAgain attack && !currentGoAgain nameless

#guard latePitchAndIndependentFirsts == some true
#guard losingNamesRemovesGrant == some true

end FabTest.LuminarisAngelsGlow
