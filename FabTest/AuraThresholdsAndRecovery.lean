module

import FabCards.MPW
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.AuraThresholdsAndRecovery

open Fab FabCards FabTest.CruSimulationFixtures

private def plain := WTR.WTR_203_R
private def hero := WTR.WTR_001

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[plain, hero, TCC.TCC_105] ++ cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2, resources := 9 }

private def act (choice : ActionKind) : Action := ⟨.player payer, choice⟩

private def goon (card : CardDef) (count : Nat) : Option Bool := do
  let (s, rival) ← placeCard (board [card]) opponent .hero hero
  let (s, top) ← placeCard s opponent .deck plain
  let (s, hand) ← placeInHand s payer card
  let s := createTokens (createTokens s payer TCC.TCC_105.id count) opponent TCC.TCC_105.id 3
  let attacking ← runActions s (act (.playCard hand) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let damage ← runActions attacking (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let qualifies := count ≥ 3
  let result ← if qualifies then resolveSingleTrigger damage else some damage
  let expected := (card.front.power.getD 0).toNat + (if qualifies then 3 else 0)
  return card.wfBool && linkAttackPower attacking link == expected &&
    damage.pendingTriggers.length == (if qualifies then 1 else 0) &&
    (result.obj? rival).any (·.tapped) == (qualifies && card.id == SUP.SUP_104_B.id) &&
    (result.locate top).isNone == (qualifies && card.id == SUP.SUP_106_B.id)

#guard [SUP.SUP_104_B, SUP.SUP_106_B].all fun card =>
  [0, 2, 3, 4].all fun count => goon card count == some true

private def reaction (name suffix : String) : CardDef :=
  { id := ⟨"lesson-reaction-" ++ suffix⟩, front := { name, types := [.attackReaction], defense := some 2 } }

private def lessons (decline : Bool) : Option Bool := do
  let card := MPW.MPW_036_B
  let a := reaction "First lesson" "a"
  let b := reaction "First lesson" "b"
  let c := reaction "Second lesson" "c"
  let (s, first) ← placeCard (board [card, a, b, c]) payer .graveyard a
  let (s, duplicate) ← placeCard s payer .graveyard b
  let (s, second) ← placeCard s payer .graveyard c
  let (s, ineligible) ← placeCard s payer .graveyard plain
  let (s, _) ← placeCard s payer .deck plain
  let (s, source) ← placeInHand s payer card
  let choosing ← runActions s (act (.playCard source) :: passBoth)
  let select (choice : Option ObjId) := act (.pickShuffleCard choice)
  let picked ← runActions choosing [select (some first)]
  let eligible := !(legalActions choosing).contains (select (some ineligible)) &&
    !(legalActions picked).contains (select (some duplicate)) &&
    (legalActions picked).contains (select (some second))
  let shuffled ← if decline then runActions choosing [select none]
    else runActions picked [select (some second), select none]
  let deck := Zone.player payer .deck
  let result ← match shuffled.pending.head? with
    | some (.chanceShuffle _) => runActions shuffled [⟨.chance, .shuffleOrder (shuffled.zone deck).reverse⟩]
    | _ => some shuffled
  return card.wfBool && eligible && (result.zone deck).length == (if decline then 1 else 3) &&
    result.locate duplicate == some (.player payer .graveyard) &&
    (result.locate first).isNone == !decline && (result.locate second).isNone == !decline

#guard [true, false].all fun decline => lessons decline == some true

end FabTest.AuraThresholdsAndRecovery
