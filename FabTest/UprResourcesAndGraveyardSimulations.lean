module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprResourcesAndGraveyardSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.UPR

private def action (name : String) (resources : Nat := 0) : CardDef :=
  { id := ⟨name⟩
    front :=
      { name, types := [.action], subtypes := [.attack], power := some 5, defense := some 2
        cost := some { actionPoints := 1, resources } } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 8 }
  funded.setPool opponent { actionPoints := 1, resources := 6 }

private def burnAway (pay : Bool) : Option Bool := do
  let other := action "Burn Away non-Phoenix graveyard card"
  let (s, attack) ← placeInHand (board [UPR_094_R, UPR_101_R, other]) payer UPR_094_R
  let (s, flame) ← placeCard s payer .graveyard UPR_101_R
  let (s, unrelated) ← placeCard s payer .graveyard other
  let casting ← runActions s [⟨.player payer, .playCard attack⟩]
  let select (id : Option ObjId) : Action := ⟨.player payer, .pickGraveyardCost id⟩
  let paid ← runActions casting [select (if pay then some flame else none)]
  let alone ← runActions paid (passBoth ++ passBoth)
  let link ← alone.combat.bind CombatChain.activeLink?
  return !(legalActions casting).contains (select (some unrelated)) &&
    linkAttackPower alone link == (if pay then 4 else 2) && linkHasKeyword alone link .goAgain == pay &&
    (alone.locate flame).isNone == pay && (alone.locate unrelated).isSome

#guard [false, true].all fun pay => burnAway pay == some true

private def coronet (accept : Bool) : Option Bool := do
  let hero : CardDef :=
    { id := ⟨"Coronet Peak test hero"⟩
      front := { name := "Coronet Peak test hero", types := [.hero], life := some 30 } }
  let sample := action "Coronet Peak test hand card"
  let (s, peak) ← placeCard (board [UPR_136, hero, sample]) payer .head UPR_136
  let (s, target) ← placeCard s opponent .hero hero
  let (s, discard) ← placeInHand s opponent sample
  let (s, spare) ← placeInHand s opponent sample
  let prompted ← runActions s (⟨.player payer, .activateAbility peak 0 (some target)⟩ :: passBoth)
  let response ← runActions prompted [⟨.player opponent, .pickMay accept⟩]
  let done ← if accept then some response else runActions response [⟨.player opponent, .pickDiscardCard discard⟩]
  return (done.poolOf payer).actionPoints == 0 && (done.poolOf payer).resources == 5 &&
    (done.poolOf opponent).resources == (if accept then 5 else 6) &&
    (done.locate discard).isNone == !accept && (done.locate spare).isSome

#guard [false, true].all fun accept => coronet accept == some true

private def resolveEndPhase (state : GameState) (active : PlayerId) : Option GameState := do
  let (prepared, _) ← (advance 64 { state with pending := [.endPhaseStart active] } []).toOption
  let [trigger] := prepared.pendingTriggers | none
  runActions prepared [⟨.player active, .pickTriggerStart trigger.controller⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩]

private def mitre : Option Bool := do
  let dealer := action "Helio's Mitre test source"
  let initial := board [UPR_183, dealer]
  let offTurn := { initial with active := some opponent }
  let (s, helm) ← placeCard offTurn payer .head UPR_183
  let (s, correct) ← placeCard s opponent .permanent dealer
  let (s, other) ← placeCard s opponent .permanent dealer
  let ready ← runActions s (⟨.player payer, .activateAbility helm 0⟩ :: passBoth)
  let select (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let shielded ← runActions ready [select (some correct), select none]
  let wrongDamage := (applyDamageWithPrevention shielded payer .arcane 1 (some (opponent, other))).1
  let prevented := (applyDamageWithPrevention wrongDamage payer .arcane 1 (some (opponent, correct))).1
  let ended ← resolveEndPhase prevented opponent
  return (shielded.poolOf payer).resources == 6 && wrongDamage.lifeOf payer == 29 &&
    prevented.lifeOf payer == 29 && prevented.activeReplacements.isEmpty &&
    (prevented.locate helm).isSome && (ended.locate helm).isNone

#guard mitre == some true

private def flexScenario (card : CardDef) (attacking pay : Bool) : Option Bool := do
  let sample := action "Flex test other attack"
  let player := if attacking then payer else opponent
  let (s, flex) ← placeInHand (board [card, sample]) player card
  let (s, attack) ← placeInHand s payer sample
  let opened ← if attacking then
    runActions s (⟨.player payer, .playCard flex⟩ :: passBoth)
  else do
    let attacking ← runActions s (⟨.player payer, .playCard attack⟩ :: passBoth ++ passBoth)
    runActions attacking [⟨.player opponent, .defendCard flex⟩, ⟨.player opponent, .defendDone⟩]
  let choice ← resolveSingleTrigger opened
  let done ← runActions choice [⟨.player player, .pickMay pay⟩]
  let modified ← (done.zone .combatChain).find? (fun id => (done.cardDefOf? id).any (·.id == card.id))
  let ordinary := (card.front.power.getD 0)
  return objEffectivePower done modified == some (ordinary + if pay then 2 else 0) &&
    (done.poolOf player).resources == (choice.poolOf player).resources - (if pay then 2 else 0)

#guard [UPR_191_R, UPR_192_Y, UPR_193_B].all fun card =>
  [false, true].all fun attack => [false, true].all fun pay => flexScenario card attack pay == some true

private def planning (card : CardDef) (maximum : Nat) (hasEligible : Bool) : Option Bool := do
  let usable := action "Strategic Planning test action at limit" maximum
  let invalid := action "Strategic Planning test expensive action" (maximum + 1)
  let (s, spell) ← placeInHand (board [card, usable, invalid]) payer card
  let (s, mine) ← placeCard s payer .graveyard (if hasEligible then usable else invalid)
  let (s, theirs) ← placeCard s opponent .graveyard (if hasEligible then usable else invalid)
  let (s, top) ← placeCard s opponent .deck invalid
  let (s, draw) ← placeCard s payer .deck usable
  let choice ← runActions s (⟨.player payer, .playCard spell⟩ :: passBoth)
  let settled ← if hasEligible then runActions choice [⟨.player payer, .pickMode 1⟩] else some choice
  let ended ← resolveEndPhase settled payer
  let deck := settled.zone (.player opponent .deck)
  return (settled.locate theirs).isNone == hasEligible && (settled.locate mine).isSome &&
    deck.head? == some top && deck.length == (if hasEligible then 2 else 1) &&
    settled.locate draw == some (.player payer .deck) &&
    (ended.zone (.player payer .hand)).length == 1 && (ended.locate draw).isNone

#guard [(UPR_200_R, 2), (UPR_201_Y, 1), (UPR_202_B, 0)].all fun (card, cost) =>
  [false, true].all fun eligible => planning card cost eligible == some true

end FabTest.UprResourcesAndGraveyardSimulations
