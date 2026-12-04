module

import FabCards.EVR
import FabCards.EVO
import FabCards.PEN
import FabCards.SUP
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.EVO
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrTalismanRecompense

open Fab FabCards FabTest.CruSimulationFixtures

private def talisman := EVR.EVR_191_Y
private def paidAttack : CardDef := {
  id := ⟨"Talisman payment attack"⟩, front := {
    name := "Talisman payment attack", types := [.action], subtypes := [.attack],
    cost := some { resources := 3, actionPoints := 1 }, power := some 2, defense := some 2 } }
private def red := WTR.WTR_206_R
private def yellow := WTR.WTR_207_Y

private def start : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[talisman, paidAttack, red, yellow]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 })


private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def paysRealCost : Option Bool := do
  let (s, item) ← placeCard start payer .permanent talisman
  let (s, attack) ← placeInHand s payer paidAttack
  let (s, first) ← placeInHand s payer red
  let (s, second) ← placeInHand s payer red
  let before := potentialResourceEnergy s payer (some attack)
  let after ← runActions s [act (.playCard attack), act (.pitchCard first)]
  return before == 4 && after.locate item == none &&
    (after.zone (.player payer .graveyard)).any (fun id => (after.cardDefOf? id).any (·.id == talisman.id)) &&
    after.itemsDestroyedThisTurn.contains payer && (after.poolOf payer).resources == 0 &&
    after.locate second == some (.player payer .hand) &&
    (after.zone .stack).any (fun id => (after.cardDefOf? id).any (·.id == paidAttack.id))

private def otherYieldDoesNotDestroy : Option Bool := do
  let (s, item) ← placeCard start payer .permanent talisman
  let (s, nonRed) ← placeInHand s payer yellow
  let (s, _) ← placeInHand s payer red
  let (moved, _, events) ← pitchOne s payer nonRed
  return talisman.wfBool && potentialResourceEnergy s payer == 5 &&
    moved.locate item == some (.player payer .permanent) && (moved.poolOf payer).resources == 2 &&
    !(events.contains (.destroyed item))

private def pickSource (id : ObjId) : Action := act (.pickReplacement (some id.n))

private def selectsOneTalisman (cancel : Bool) : Option Bool := do
  let (s, first) ← placeCard start payer .permanent talisman
  let (s, second) ← placeCard s payer .permanent talisman
  let (s, attack) ← placeInHand s payer paidAttack
  let (s, payment) ← placeInHand s payer red
  let waiting ← runActions s [act (.playCard attack), act (.pitchCard payment)]
  let choices := legalActions waiting
  let done ← runActions waiting [if cancel then act .cancelPlay else pickSource first]
  return choices.contains (pickSource first) && choices.contains (pickSource second) &&
    choices.contains (act .cancelPlay) &&
    !(choices.contains (act (.pickReplacement none))) &&
    !(choices.contains ⟨.player opponent, .pickReplacement (some first.n)⟩) &&
    waiting.locate payment == some (.player payer .hand) &&
    (done.locate first).isSome == cancel && (done.locate second).isSome &&
    (done.locate payment).isSome == cancel &&
    (done.zone .stack).isEmpty == cancel

private def vestigeOrder (talismanFirst : Bool) : Option Bool := do
  let vestige := MON.MON_060
  let pitch := { red with front := { red.front with supertypes := [.talent .light] } }
  let attack := { paidAttack with front := { paidAttack.front with
    cost := some { resources := 2, actionPoints := 1 } } }
  let s := { start with cards := ⟨[talisman, vestige, pitch, attack]⟩, cardsEnteredSoulThisTurn := [payer] }
  let (s, trinket) ← placeCard s payer .permanent talisman
  let (s, armor) ← placeCard s payer .chest vestige
  let (s, swing) ← placeInHand s payer attack
  let (s, payment) ← placeInHand s payer pitch
  let waiting ← runActions s [act (.playCard swing), act (.pitchCard payment)]
  let choices := legalActions waiting
  let done ← runActions waiting [pickSource (if talismanFirst then trinket else armor)]
  return potentialResourceEnergy s payer (some swing) == 4 &&
    choices.contains (pickSource trinket) && choices.contains (pickSource armor) &&
    (done.locate trinket).isNone == talismanFirst &&
    (done.poolOf payer).resources == (if talismanFirst then 2 else 0)


private def mustChooseReplacement (s : GameState) (first second : ObjId) : Bool :=
  let choices := legalActions s
  choices.contains (pickSource first) && choices.contains (pickSource second) &&
    !(choices.contains (act .cancelPlay)) && !(choices.contains (act (.pickReplacement none)))

private def strongRed : CardDef :=
  { red with front := { red.front with power := some 6 } }

private def drawsAndPitchesFromHand : Option Bool := do
  let card := PEN.PEN_008_Y
  let probe := { paidAttack with front := { paidAttack.front with cost := some { actionPoints := 1 } } }
  let board := { start with cards := ⟨[card, talisman, strongRed, yellow, probe]⟩ }
  let board := board.setPool payer { actionPoints := 1, resources := 1 }
  let (s, first) ← placeCard board payer .permanent talisman
  let (s, second) ← placeCard s payer .permanent talisman
  let (s, action) ← placeInHand s payer card
  let (s, held) ← placeInHand s payer strongRed
  let (s, _) ← placeCard s payer .deck yellow
  let shuffled ← runActions s (act (.playCard action) :: passBoth)
  let [drawn] := (shuffled.zone (.player payer .hand)).filter (· != held) | none
  let waiting ← runActions shuffled [⟨.chance, .shuffleOrder [held, drawn]⟩]
  let done ← runActions waiting [pickSource second]
  let (s, attack) ← placeInHand done payer probe
  let attacking ← runActions s (act (.playCard attack) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return mustChooseReplacement waiting first second &&
    waiting.locate held == some (.player payer .hand) && done.locate second == none &&
    done.locate first == some (.player payer .permanent) && (done.poolOf payer).resources == 3 &&
    (done.zone (.player payer .pitch)).length == 1 && linkAttackPower attacking link == 5

private def tuffnutChoosesWhileLookingAtDeck : Option Bool := do
  let hero := SUP.SUP_001
  let board := { start with cards := ⟨[hero, talisman, strongRed, SUP.SUP_241]⟩ }
  let (s, source) ← placeCard board payer .hero hero
  let (s, first) ← placeCard s payer .permanent talisman
  let (s, second) ← placeCard s payer .permanent talisman
  let (s, top) ← placeCard s payer .deck strongRed
  let waiting ← runActions s (act (.activateAbility source 0) :: passBoth)
  let cheered ← runActions waiting [pickSource second]
  let done ← resolveSingleTrigger cheered
  return mustChooseReplacement waiting first second &&
    waiting.locate top == some (.player payer .deck) && done.locate second == none &&
    done.locate first == some (.player payer .permanent) && (done.poolOf payer).resources == 3 &&
    (done.zone (.player payer .pitch)).length == 1 && (done.obj? source).any (·.tapped) &&
    done.crowdResponsesThisTurn.contains (payer, .cheer) &&
    controlledPermanentCount done payer SUP.SUP_241.id == 1

private def pitchesBothTomeCards : Option Bool := do
  let tome := EVO.EVO_245_R
  let royal : CardDef := { id := ⟨"Talisman Tome fixture hero"⟩, front := {
    name := "Test Royal Hero", types := [.hero], supertypes := [.talent .royal], life := some 20 } }
  let board := { start with cards := ⟨[tome, royal, talisman, red, yellow]⟩ }
  let (s, _) ← placeCard board payer .hero royal
  let (s, first) ← placeCard s payer .permanent talisman
  let (s, second) ← placeCard s payer .permanent talisman
  let (s, action) ← placeInHand s payer tome
  let (s, held) ← placeInHand s payer red
  let (s, _) ← placeCard s payer .deck red
  let (s, _) ← placeCard s payer .deck yellow
  let offered ← runActions s (act (.playCard action) :: passBoth)
  let choosing ← runActions offered [act (.pickMode 0)]
  let .chooseModal _ _ _ _ options _ :: _ := choosing.pending | none
  let chosen ← options.findIdx? fun
    | .prim (.banishedCardEffect (.pitchOrBanishHand _ _ (.select [id]))) => id == held
    | _ => false
  let waiting ← runActions choosing [act (.pickMode chosen)]
  let done ← runActions waiting [pickSource first]
  return mustChooseReplacement waiting first second &&
    done.locate first == none && done.locate second == none &&
    (done.poolOf payer).resources == 6 && (done.zone (.player payer .pitch)).length == 2 &&
    (done.zone (.player payer .hand)).length == 1 &&
    (done.zone (.player payer .banished)).isEmpty

#guard drawsAndPitchesFromHand == some true
#guard tuffnutChoosesWhileLookingAtDeck == some true
#guard pitchesBothTomeCards == some true

#guard selectsOneTalisman false == some true
#guard selectsOneTalisman true == some true
#guard vestigeOrder false == some true
#guard vestigeOrder true == some true

#guard paysRealCost == some true
#guard otherYieldDoesNotDestroy == some true

end FabTest.EvrTalismanRecompense
