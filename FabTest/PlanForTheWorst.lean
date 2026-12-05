module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.PlanForTheWorst

open Fab FabCards FabTest.CruSimulationFixtures

private def plan := ROS.ROS_247_B

private def hero : CardDef := {
  id := ⟨"Plan fixture hero"⟩
  front := { name := "Test Hero", types := [.hero], life := some 30 } }

private def trap : CardDef := {
  id := ⟨"Plan fixture trap"⟩
  front := { name := "Test Trap", types := [.defenseReaction], subtypes := [.trap] } }

private def filler : CardDef := {
  id := ⟨"Plan fixture filler"⟩
  front := { name := "Test Hand Card", types := [.action] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[plan, hero, trap, filler]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def scenario (takeTrap : Bool) (handCount : Nat) : Option Bool := do
  let (s, _) ← placeCard board payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, action) ← placeInHand s payer plan
  let (s, opposingHand) ← placeInHand s opponent filler
  let (s, opposingArsenal) ← placeCard s opponent .arsenal filler
  let (s, deckTrap) ← placeCard s payer .deck trap
  let (s, nonTrap) ← placeCard s payer .deck filler
  let stocked ← (List.range handCount).foldlM (fun current _ =>
    (placeInHand current payer filler).map Prod.fst) s
  let offered ← runActions stocked ([act (.playCard action), act (.pickHeroTarget opponent)] ++ passBoth)
  let observing ← runActions offered [act (.pickMay true)]
  let .chooseShuffleCards viewer _ [] [] _ (some inspection) :: _ := observing.pending | none
  let finding ← runActions observing [act (.pickShuffleCard none)]
  let searchChoices := legalActions finding
  let search := (if takeTrap then [act (.pickShuffleCard (some deckTrap))] else []) ++
    [act (.pickShuffleCard none)]
  let found ← runActions finding search
  let returning := found.zone (.player payer .hand)
  let picked := returning.take 2
  let required := if picked.isEmpty then true else !(legalActions found).contains (act (.pickShuffleCard none))
  let shuffled ← if picked.isEmpty then some found else
    runActions found ((picked.map fun id => act (.pickShuffleCard (some id))) ++ [act (.pickShuffleCard none)])
  let deck := shuffled.zone (.player payer .deck)
  let .chanceShuffle zone :: _ := shuffled.pending | none
  let normal ← runActions shuffled [⟨.chance, .shuffleOrder deck.reverse⟩]
  let (ourEnd, _) ← microStep { normal with pending := [.endPhaseStart payer] }
  let (theirEnd, _) ← (advance 64 { normal with active := some opponent, pending := [.endPhaseStart opponent] } []).toOption
  let [trigger] := theirEnd.pendingTriggers | none
  let ended ← runActions theirEnd [
    ⟨.player opponent, .pickTriggerStart payer⟩, act (.pickTrigger trigger.id)]
  return plan.wfBool && viewer == payer && inspection.viewedCards == some [opposingHand, opposingArsenal] &&
    searchChoices.contains (act (.pickShuffleCard (some deckTrap))) &&
    !(searchChoices.contains (act (.pickShuffleCard (some nonTrap)))) && required &&
    (returning.length == handCount + (if takeTrap then 1 else 0)) &&
    zone == .player payer .deck && (normal.zone (.player payer .deck)) == deck.reverse &&
    ourEnd.pendingTriggers.isEmpty && (ended.zone (.player opponent .graveyard)).length == 2

#guard scenario true 2 == some true
#guard scenario false 1 == some true
#guard scenario false 0 == some true

end FabTest.PlanForTheWorst
