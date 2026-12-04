module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.HeavyHittersVariableCards

open Fab FabCards FabCards.HVY FabTest.CruSimulationFixtures

private def trap : CardDef :=
  { id := ⟨"Reel In fixture trap"⟩
    front := { name := "Trap", types := [.defenseReaction], subtypes := [.trap] } }

private def aura (cost : Nat) : CardDef :=
  { id := ⟨s!"Sonata fixture aura {cost}"⟩
    front :=
      { name := s!"Aura {cost}", types := [.action], subtypes := [.aura]
        supertypes := [.class_ .runeblade], cost := some { actionPoints := 1, resources := cost } } }

private def board (cards : List CardDef) (resources : Nat) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer
      turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def chooseX (amount : Nat) : Action := act (.pickVariableResources (some amount))
private def choose (card : ObjId) : Action := act (.pickShuffleCard (some card))
private def done : Action := act (.pickShuffleCard none)
private def shuffle (state : GameState) : Option GameState :=
  runActions state [⟨.chance, .shuffleOrder (state.zone (.player payer .deck)).reverse⟩]

private def raiseArmy (chosen : Nat) : Option Bool := do
  let gold := DYN.DYN_243
  let starting := board [HVY_105_Y, HVY_134, gold, trap] 0
  let (state, first) ← addObject starting (.player payer .permanent) (enteringToken starting payer gold.id false)
  let (state, second) ← addObject state (.player payer .permanent) (enteringToken state payer gold.id false)
  let (state, _) ← addObject state (.player opponent .permanent) (enteringToken state opponent gold.id false)
  let (state, army) ← placeInHand state payer HVY_105_Y
  let amount ← runActions state [act (.playCard army)]
  let selecting ← runActions amount [chooseX chosen]
  let paid ← runActions selecting (([first, second].take chosen).map fun obj => act (.pickObjectTarget obj))
  let resolved ← runActions paid passBoth
  return !(legalActions amount).contains (chooseX 3) &&
    (resolved.poolOf payer).actionPoints == 1 && (resolved.poolOf payer).resources == 0 &&
    controlledPermanentCount resolved payer gold.id == 2 - chosen &&
    controlledPermanentCount resolved opponent gold.id == 1 &&
    controlledPermanentCount resolved payer HVY_134.id == chosen

private def reelIn (decline : Bool) : Option Bool := do
  let state := board [HVY_250_B, trap, aura 1] 1
  let (state, outside) ← placeCard state payer .deck trap
  let (state, unselectable) ← placeCard state payer .deck (aura 1)
  let (state, inside) ← placeCard state payer .deck trap
  let (state, reel) ← placeInHand state payer HVY_250_B
  let looked ← runActions state ([act (.playCard reel), chooseX 1] ++ passBoth)
  let privateChoices := match looked.pending with
    | .chooseShuffleCards player _ candidates [] false (some selection) :: _ =>
      player == payer && candidates == [inside] && selection.viewedCards == some [inside, unselectable] &&
        !selection.searchesDeck
    | _ => false
  let selected ← runActions looked ((if decline then [] else [choose inside]) ++ [done])
  let reloaded ← shuffle selected
  let finished ← if decline then some reloaded else do
    let [revealed] := reloaded.zone (.player payer .hand) | none
    runActions reloaded [act (.arsenalPut revealed)]
  return privateChoices && !(legalActions looked).contains (choose outside) &&
    (finished.zone (.player payer .deck)).length == (if decline then 3 else 2) &&
    (finished.zone (.player payer .arsenal)).length == (if decline then 0 else 1)

private def sonata (value : Nat) : Option Bool := do
  let rune := ARC.runechantToken
  let state := board [HVY_251_R, aura 1, aura 3, rune] 3
  let state := createTokens state payer rune.id 1
  let (state, expensive) ← placeCard state payer .deck (aura 3)
  let (state, low) ← placeCard state payer .deck (aura 1)
  let (state, card) ← placeInHand state payer HVY_251_R
  let announcing ← runActions state [act (.playCard card)]
  let paid ← runActions announcing [chooseX value]
  let layer ← (paid.zone .stack).head?
  let goAgainOnStack := (paid.characteristics layer).any (·.keywords.contains .goAgain)
  let search ← runActions paid passBoth
  let selection ← runActions search [choose low, done]
  let finished ← shuffle selection
  return !(legalActions announcing).contains (chooseX 3) &&
    !(legalActions search).contains (choose expensive) &&
    (paid.poolOf payer).resources == 3 - (2 * value - 1) &&
    goAgainOnStack == (value == 2) && (finished.poolOf payer).actionPoints == (if value == 2 then 1 else 0) &&
    (finished.zone (.player payer .permanent)).any fun id => (finished.cardDefOf? id).any (·.id == (aura 1).id)

#guard [HVY_105_Y, HVY_250_B, HVY_251_R].all CardDef.wfBool
#guard raiseArmy 0 == some true
#guard raiseArmy 2 == some true
#guard reelIn false == some true
#guard reelIn true == some true
#guard sonata 1 == some true
#guard sonata 2 == some true

end FabTest.HeavyHittersVariableCards
