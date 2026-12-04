module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PulsewaveHarpoon

open Fab FabCards FabTest.CruSimulationFixtures

private def action (code : String) (defense : Option Int) : CardDef := {
  id := ⟨code⟩
  front := { name := code, types := [.action], defense, cost := some { actionPoints := 1 } } }

private def ready : GameState :=
  let state : GameState := {
    config := .ccDuel, active := some payer, turn := 4, phase := .actionPhase
    turnOrder := [payer, opponent], pending := [.priority payer 0]
    cards := ⟨[DYN.DYN_090_R, action "Zero Defense" (some 0), action "High Defense" (some 3),
      action "No Defense" none]⟩ }
  ((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 2 }

private def pick (player : PlayerId) (card : Option ObjId) : Action :=
  ⟨.player player, .pickShuffleCard card⟩

private def scenario (boost : Bool) : Option Bool := do
  let source := DYN.DYN_090_R
  let zero := action "Zero Defense" (some 0)
  let high := action "High Defense" (some 3)
  let missing := action "No Defense" none
  let (s, harpoon) ← placeInHand ready payer source
  let (s, deckCard) ← placeCard s payer .deck high
  let (s, eligible) ← placeInHand s opponent zero
  let (s, unchosen) ← placeInHand s opponent high
  let (s, noDefense) ← placeInHand s opponent missing
  let attacked ← runActions s ([⟨.player payer, .playCard harpoon⟩, ⟨.player payer, .pickMay boost⟩] ++ passBoth)
  let afterTrigger ← resolveSingleTrigger attacked
  if !boost then
    return !(afterTrigger.pending.head?).any (fun f => match f with | .chooseShuffleCards .. => true | _ => false) &&
      afterTrigger.zone (.player opponent .hand) == [noDefense, unchosen, eligible]
  else
    let (chosen, _) ← (step 64 afterTrigger (pick opponent (some eligible))).toOption
    let (offered, events) ← (step 64 chosen (pick opponent none)).toOption
    let choice := legalActions offered
    let added ← runActions offered [pick payer (some eligible), pick payer none]
    let link ← added.combat.bind CombatChain.activeLink?
    let [defender] := link.defending | none
    return source.wfBool && attacked.locate deckCard == none && attacked.boostsOnChain.count payer == 1 &&
      events.contains (.revealed opponent eligible zero.id) &&
      !(events.any (fun | .revealed _ id _ => id == unchosen || id == noDefense | _ => false)) &&
      choice.contains (pick payer (some eligible)) && !(choice.contains (pick payer none)) &&
      !(choice.contains (pick payer (some unchosen))) && !(choice.contains (pick opponent (some eligible))) &&
      link.earlierDefenders == [defender] && link.defendingFromHand == [defender] &&
      (added.cardDefOf? defender).any (·.id == zero.id) &&
      added.zone (.player opponent .hand) == [noDefense, unchosen]

#guard scenario false == some true
#guard scenario true == some true

end FabTest.PulsewaveHarpoon
