module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.CoerciveTendency

open Fab FabCards FabTest.CruSimulationFixtures

private def attack := DYN.DYN_120_R

private def bait (color : ColorStrip) : CardDef :=
  { id := ⟨"Coercive Tendency fixture " ++ reprStr color⟩, front :=
    { name := "Contract Bait", types := [.action], color := some color } }

private def ally : CardDef :=
  { id := ⟨"Coercive Tendency fixture ally"⟩, front :=
    { name := "Fixture Ally", subtypes := [.ally], life := some 3 } }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def analysisBoard (earlier : Bool) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, HVY.HVY_246_B, bait .red, bait .yellow, bait .blue, ally]⟩
    active := some payer, phase := .actionPhase, turn := 4, turnOrder := [payer, opponent]
    pending := [.priority payer 0], completedContractsThisTurn := if earlier then [payer] else [] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 2 }

private def beginReaction (s : GameState) (allyTarget : Bool) : Option (GameState × ObjId) := do
  let (s, attackCard) ← placeInHand s payer attack
  let (s, reaction) ← placeInHand s payer HVY.HVY_246_B
  let defending ← runActions s ([act payer (.playCard attackCard)] ++ passBoth ++ passBoth)
  let reacting ← runActions defending ([act opponent .defendDone] ++ passBoth)
  let living : Object :=
    { kind := .card ⟨reacting.nextId⟩ ally.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ }
  let (reacting, target) ← if allyTarget then addObject reacting (.player opponent .permanent) living
    else some (reacting, ⟨0⟩)
  let reacting := if allyTarget then
    { reacting with combat := reacting.combat.map fun chain =>
        chain.updateActiveLink fun link => { link with attackRecipient := some (.ally target) } }
    else reacting
  return (reacting, reaction)

private def choosing (success earlier : Bool) : Option Bool := do
  let (s, fourth) ← placeCard (analysisBoard earlier) opponent .deck (bait .red)
  let (s, third) ← placeCard s opponent .deck (bait .blue)
  let (s, second) ← placeCard s opponent .deck (bait .red)
  let (s, first) ← placeCard s opponent .deck (bait .yellow)
  let (reacting, reaction) ← beginReaction s false
  let viewed ← runActions reacting (act payer (.playCard reaction) :: passBoth)
  let .chooseShuffleCards viewer 3 candidates [] _ (some selection) :: _ := viewed.pending | none
  let order := if success then [second, third, first] else [first, third, second]
  let pick (id : Option ObjId) := act payer (.pickShuffleCard id)
  let result ← runActions viewed (order.map (pick ∘ some) ++ [pick none])
  let [banished] := result.zone (.player opponent .banished) | none
  let link ← result.combat.bind CombatChain.activeLink?
  let previous := if earlier then 1 else 0
  return viewer == payer && candidates == [first, second, third] &&
    selection.viewedCards == some candidates && !(legalFrameActions viewed).contains (pick (some fourth)) &&
    !(legalFrameActions viewed).contains (pick none) &&
    (result.cardDefOf? banished).map (·.id) == some (bait (if success then .red else .yellow)).id &&
    result.zone (.player opponent .deck) == order.drop 1 ++ [fourth] &&
    result.completedContractsThisTurn.count payer == previous + (if success then 1 else 0) &&
    linkHasKeyword result link .goAgain == success

private def noDefendingHero : Option Bool := do
  let (s, top) ← placeCard (analysisBoard false) opponent .deck (bait .red)
  let (reacting, reaction) ← beginReaction s true
  let done ← runActions reacting (act payer (.playCard reaction) :: passBoth)
  return done.zone (.player opponent .deck) == [top] &&
    (done.zone (.player opponent .banished)).isEmpty && done.completedContractsThisTurn.isEmpty

#guard HVY.HVY_246_B.wfBool
#guard choosing true true == some true
#guard choosing false true == some true
#guard noDefendingHero == some true

end FabTest.CoerciveTendency
