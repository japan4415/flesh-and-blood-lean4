module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.DeckPitchAndCogs

open Fab FabCards FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243
private def cog := SEA.SEA_042
private def drawCard (name : String) (color : ColorStrip) (value : Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, color := some color, pitch := some value, types := [.action] } }
private def yellow := drawCard "Fixture yellow" .yellow 2
private def blue := drawCard "Fixture blue" .blue 3
private def red := drawCard "Fixture red" .red 1

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, gold, cog, yellow, blue, red]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 6, actionPoints := 3 }

private def chart (bottom : CardDef) (pitch : Bool) : Option Bool := do
  let card := SEA.SEA_048_B
  let (s, deeper) ← placeCard (board card) payer .deck red
  let (s, second) ← placeCard s payer .deck bottom
  let (s, first) ← placeCard s payer .deck yellow
  let (s, spell) ← placeInHand s payer card
  let looking ← runActions s (act (.playCard spell) :: passBoth)
  let .chooseShuffleCards chooser 1 choices _ _ (some view) :: _ := looking.pending | none
  let selecting ← if pitch then runActions looking [act (.pickShuffleCard (some second))] else some looking
  let (result, events) ← (step 64 selecting (act (.pickShuffleCard none))).toOption
  return chooser == payer && view.viewedCards == some [first, second] && !view.reveal &&
    choices == (if bottom.id == blue.id then [second] else []) &&
    (result.poolOf payer).resources == (if pitch then 9 else 6) &&
    result.zone (.player payer .deck) == [deeper] &&
    (result.zone (.player payer .pitch)).length == (if pitch then 1 else 0) &&
    result.controlledGoldCount payer == (if bottom.id == yellow.id then 2 else 1) &&
    events.all (fun | .revealed _ _ _ => false | _ => true)

#guard chart blue true == some true && chart blue false == some true && chart yellow false == some true

private def steam (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .steam)).getD 0

private def workshop : Option Bool := do
  let card := SEA.SEA_014_B
  let state := createTokens (board card) payer cog.id 2
  let [first, second] := state.zone (.player payer .permanent) | none
  let (s, spell) ← placeInHand state payer card
  let crank ← runActions s (act (.playCard spell) :: passBoth)
  let choosing ← runActions crank [act (.pickMode 0)]
  let [built] := (choosing.zone (.player payer .permanent)).filter (fun id => id != first && id != second) | none
  let one ← runActions choosing [act (.pickShuffleCard (some first))]
  let finished ← runActions one [act (.pickShuffleCard (some built)), act (.pickShuffleCard none)]
  return !(legalActions one).contains (act (.pickShuffleCard (some first))) &&
    (legalActions one).contains (act (.pickShuffleCard none)) &&
    steam finished first == 2 && steam finished built == 2 && steam finished second == 1

#guard workshop == some true

private def upgrade (s : GameState) (attacking cogId : ObjId) (mode : Nat) : Option GameState :=
  runActions s (act (.activateAbility attacking 1 (some cogId)) :: passBoth ++ [act (.pickMode mode)])

private def dovetail : Option Bool := do
  let card := SEA.SEA_011_R
  let s := createTokens (createTokens (board card) payer cog.id 4) opponent cog.id 1
  let [one, two, three, last] := s.zone (.player payer .permanent) | none
  let [theirs] := s.zone (.player opponent .permanent) | none
  let (s, hand) ← placeInHand (tapObject s theirs) payer card
  let active ← runActions s (act (.playCard hand) :: passBoth)
  let attack ← (active.combat.bind CombatChain.activeLink?).bind (·.attack)
  let a ← upgrade active attack one 0
  let b ← upgrade a attack two 1
  let used ← upgrade b attack three 0
  let link ← used.combat.bind CombatChain.activeLink?
  let defending ← runActions used passBoth
  let hit ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  let finished ← resolveSingleTrigger hit
  return !(legalActions used).contains (act (.activateAbility attack 1 (some last))) &&
    linkAttackPower used link == 7 && linkHasKeyword used link .goAgain &&
    [one, two, three, last].all (fun id => (finished.obj? id).any (!·.tapped)) &&
    (finished.obj? theirs).any (·.tapped)

#guard dovetail == some true

end FabTest.DeckPitchAndCogs
