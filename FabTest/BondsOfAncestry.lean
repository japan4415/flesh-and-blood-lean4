module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.BondsOfAncestry

open Fab FabCards FabTest.CruSimulationFixtures

private def fixture (id name : String) (keywords : List KeywordInst) : CardDef := {
  id := ⟨id⟩
  front := {
    name, types := [.action], subtypes := [.attack], power := some 1, keywords
    cost := some { actionPoints := 1 } } }

private def matching := fixture "Ancestry matching predecessor" "Rising Gustwave Adept" [.goAgain]
private def other := fixture "Ancestry other predecessor" "Rising Gustwaves Adept" [.goAgain]
private def grave := fixture "Ancestry graveyard variant" "Named Combo fixture" [.combo]
private def found := fixture "Ancestry deck variant" "Named Combo fixture" [.combo]
private def wrong := fixture "Ancestry other search result" "Different Combo fixture" [.combo]

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, matching, other, grave, found, wrong]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def scenario (card : CardDef) (combo choose pickMatch : Bool) : Option Bool := do
  let (s, first) ← placeInHand (board card) payer (if combo then matching else other)
  let (s, bonds) ← placeInHand s payer card
  let (s, graveyard) ← placeCard s payer .graveyard grave
  let (s, same) ← placeCard s payer .deck found
  let (s, different) ← placeCard s payer .deck wrong
  let attacking ← runActions s (act (.playCard first) :: passBoth ++ passBoth)
  let completed ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  let linkState ← runActions completed (act (.playCard bonds) :: passBoth)
  let link ← linkState.combat.bind CombatChain.activeLink?
  let good := card.wfBool && linkHasKeyword linkState link .goAgain == combo &&
    (linkState.poolOf payer).resources == (if combo then 2 else 0)
  if !combo then return good && linkState.pendingTriggers.isEmpty
  let choosing ← resolveSingleTrigger linkState
  let offer := (legalActions choosing).contains (pick (some graveyard))
  let selected ← if choose then runActions choosing [pick (some graveyard), pick none]
    else runActions choosing [pick none]
  if !choose then return good && offer && selected.locate graveyard == some (.player payer .graveyard)
  let opts := legalActions selected
  let search ← if pickMatch then runActions selected [pick (some same), pick none] else runActions selected [pick none]
  let deck := search.zone (.player payer .deck)
  let shuffled ← runActions search [⟨.chance, .shuffleOrder deck.reverse⟩]
  let banished := (shuffled.zone (.player payer .banished)).find? fun id =>
    (shuffled.cardDefOf? id).any (·.id == found.id)
  let afterClose := (closeCombatChainStep shuffled).1
  return good && offer && opts.contains (pick (some same)) && !opts.contains (pick (some different)) &&
    banished.isSome == pickMatch && banished.all (fun id =>
      hasBanishedPlayPermission shuffled payer id false && !hasBanishedPlayPermission afterClose payer id false) &&
    shuffled.zone (.player payer .deck) == deck.reverse

#guard [OUT.OUT_056_R, OUT.OUT_057_Y, OUT.OUT_058_B].all fun card =>
  scenario card false false false == some true && scenario card true false false == some true &&
  scenario card true true false == some true && scenario card true true true == some true

end FabTest.BondsOfAncestry
