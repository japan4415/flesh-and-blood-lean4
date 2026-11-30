module

import FabCards.MPA
import FabCards.IAR
import FabCards.OMN
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.IAR
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrintedRevealSimulations

open Fab FabTest.CruSimulationFixtures

private def silver := FabCards.EVR.EVR_195
private def fixtureAttack := FabCards.WTR.WTR_203_R

private def topCard (name : String) (power : Int) : CardDef :=
  { id := ⟨"top-card-" ++ name⟩, front := { name, types := [.action], power := some power } }

private def board (cards : List CardDef) : GameState :=
  let state : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 9 }

private def attackWith (s : GameState) (card : CardDef) (hasTrigger : Bool) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (⟨.player payer, .playCard id⟩ :: (if hasTrigger then passBoth else passBoth ++ passBoth))

private def stackOnlyTrigger (s : GameState) (target : Option PlayerId := none) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id target⟩]

private def resolve (s : GameState) : Option (GameState × List Event) := do
  let passed ← runActions s [⟨.player payer, .pass⟩]
  (step 64 passed ⟨.player opponent, .pass⟩).toOption

private def naming (asAttack exact : Bool) : Option Bool := do
  let card := if asAttack then FabCards.MPA.MPA_039_R else FabCards.MPA.MPA_064_R
  let namer := if asAttack then payer else opponent
  let targeted := if asAttack then opponent else payer
  let victim := topCard "Actual top" 6
  let decoy := topCard "Another name" 5
  let (s, id) ← placeCard (board [fixtureAttack, card, silver, victim, decoy]) targeted .deck victim
  let prompt ← if asAttack then attackWith s card true else do
    let (s, held) ← placeInHand s opponent card
    let s ← attackWith s fixtureAttack false
    let window ← runActions s (⟨.player opponent, .defendDone⟩ ::
      passBoth ++ [⟨.player payer, .pass⟩])
    runActions window (⟨.player opponent, .playCard held⟩ :: passBoth.reverse)
  let stacked ← stackOnlyTrigger prompt
  let (choices, beforeChoice) ← resolve stacked
  let some (.chooseModal chooser _ _ _ options _) := choices.pending.head? | none
  let name := (if exact then victim else decoy).front.name
  let index ← options.findIdx? fun
    | .prim (.banishNamedDeckTop _ _ (some choice)) => choice == name
    | _ => false
  let (finished, events) ← (step 64 choices ⟨.player namer, .pickMode index⟩).toOption
  let revealed := Event.revealed targeted id victim.id
  let banished := finished.zone (.player targeted .banished)
  return chooser == namer && !beforeChoice.contains revealed &&
    events.take 2 == [.namedCard namer name, revealed] &&
    (finished.zone (.player targeted .deck)).contains id == !exact &&
    banished.any (fun object => (finished.cardDefOf? object).any (·.id == victim.id)) == exact &&
    controlledPermanentCount finished namer silver.id == (if exact then 1 else 0)

#guard [true, false].all fun defense =>
  naming defense true == some true && naming defense false == some true

private def keywordOnReveal (card : CardDef) (keyword : KeywordInst) (power : Int) : Option Bool := do
  let top := topCard "Power fixture" power
  let (s, id) ← placeCard (board [card, top]) payer .deck top
  let waiting ← attackWith s card true
  let stacked ← stackOnlyTrigger waiting
  let (finished, events) ← resolve stacked
  let link ← finished.combat.bind CombatChain.activeLink?
  return events.contains (.revealed payer id top.id) &&
    finished.zone (.player payer .deck) == [id] &&
    linkHasKeyword finished link keyword == decide (6 ≤ power)

#guard [FabCards.IAR.IAR_041_R, FabCards.IAR.IAR_042_Y, FabCards.IAR.IAR_043_B].all fun card =>
  keywordOnReveal card .overpower 6 == some true && keywordOnReveal card .overpower 5 == some true
#guard [FabCards.IAR.IAR_047_R, FabCards.IAR.IAR_048_Y, FabCards.IAR.IAR_049_B].all fun card =>
  keywordOnReveal card .goAgain 6 == some true && keywordOnReveal card .goAgain 5 == some true

private def reckless (roll : Nat) : Option Bool := do
  let card := FabCards.PEN.PEN_006_B
  let waiting ← attackWith (board [card]) card true
  let stacked ← stackOnlyTrigger waiting
  let (rolling, _) ← resolve stacked
  let finished ← runActions rolling [⟨.chance, .die6Roll roll⟩]
  let link ← finished.combat.bind CombatChain.activeLink?
  return linkAttackPower finished link == (card.front.power.getD 0).toNat + roll

#guard [1, 2, 3, 4, 5, 6].all fun roll => reckless roll == some true

private def weaponDiscard (weapon : Bool) : Option Bool := do
  let blunt := FabCards.PEN.PEN_049_Y
  let sword := FabCards.WTR.WTR_115
  let reserve := topCard "Future discard" 4
  let (s, discard) ← placeInHand (board [blunt, sword, reserve, fixtureAttack]) payer reserve
  let (s, block) ← placeInHand s opponent blunt
  let defend ← if weapon then do
    let (s, id) ← placeCard s payer .weapon sword
    runActions s (⟨.player payer, .attackWeapon id⟩ :: (passBoth ++ passBoth))
  else attackWith s fixtureAttack false
  let waiting ← runActions defend [⟨.player opponent, .defendCard block⟩, ⟨.player opponent, .defendDone⟩]
  if weapon then
    let stacked ← stackOnlyTrigger waiting
    let (finished, events) ← resolve stacked
    let [id] ← some (finished.zone (.player payer .graveyard)) | none
    return events.contains (.discarded payer id) && (finished.cardDefOf? id).any (·.id == reserve.id)
  else return waiting.pendingTriggers.isEmpty && (waiting.zone (.player payer .hand)).contains discard

#guard weaponDiscard true == some true
#guard weaponDiscard false == some true

private def frostbiteForOthers : Option Bool := do
  let card := FabCards.PEN.PEN_150_B
  let frostbite := FabCards.ELE.ELE_111
  let third : PlayerId := ⟨2⟩
  let fourth : PlayerId := ⟨3⟩
  let order := [payer, opponent, third, fourth]
  let state := { board [card, frostbite] with
    config := { format := .upf, mode := .upf 4 }, turnOrder := order }
  let (s, id) ← placeInHand ((state.setLife third 30).setLife fourth 30) payer card
  let done ← runActions s (⟨.player payer, .playCard id⟩ :: order.map fun p => ⟨.player p, .pass⟩)
  return order.all fun p =>
    controlledPermanentCount done p frostbite.id == (if p == payer then 0 else 1)

#guard frostbiteForOthers == some true

private def stinging (card : CardDef) (asAttack : Bool) : Option Bool := do
  let begin := board [card, fixtureAttack]
  let waiting ← if asAttack then attackWith begin card true else do
    let (s, id) ← placeInHand begin opponent card
    let defend ← attackWith s fixtureAttack false
    runActions defend [⟨.player opponent, .defendCard id⟩, ⟨.player opponent, .defendDone⟩]
  let target := if asAttack then opponent else payer
  let stacked ← stackOnlyTrigger waiting (some target)
  let (done, events) ← resolve stacked
  return events.any (fun event => match event with
    | .damageDealt p .arcane 1 => p == target
    | _ => false) && done.lifeOf target == 29

#guard [FabCards.OMN.OMN_056_R, FabCards.OMN.OMN_057_Y, FabCards.OMN.OMN_058_B].all fun card =>
  stinging card true == some true && stinging card false == some true

end FabTest.PrintedRevealSimulations
