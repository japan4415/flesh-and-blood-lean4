module

import FabCards.MPG
import FabCards.TCC
import Fab.Rules.Setup
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabCards.TCC
meta import Fab.Rules.Setup
meta import FabTest.CruSimulationFixtures

namespace FabTest.SmashPalaceMoreEvents

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩
private def fourth : PlayerId := ⟨3⟩

private def attack : CardDef := {
  id := ⟨"Smash Palace Event Test Attack"⟩
  front := {
    name := "Event Test Attack", types := [.action], subtypes := [.attack],
    cost := some { actionPoints := 1 }, power := some 5, defense := some 3 } }

private def trick : CardDef := {
  id := ⟨"Smash Palace Event Test Trick"⟩
  front := { name := "Event Test Trick", types := [.instant], defense := some 3 } }

private def gold : CardId := DYN.DYN_243.id

private def act (kind : ActionKind) (player : PlayerId := payer) : Action := ⟨.player player, kind⟩

private def passes (players : List PlayerId) : List Action := players.map fun player => act .pass player

private def board (event : CardDef) (players : List PlayerId := [payer, opponent]) : GameState :=
  let initial : GameState := {
    config := { format := .upf, mode := .upf players.length, smashPalace := true }
    active := some payer, turnOrder := players, phase := .startPhase, turn := 3
    cards := ⟨[event, attack, trick, DYN.DYN_243]⟩ }
  players.foldl (fun s p => s.setLife p 20) initial

private def resolveEvent (s : GameState) (card : CardDef) : Option GameState := do
  let waiting ← addPalaceEvents s (s.nextId + 100) [card.id]
  let (opened, _) ← (advance 128 { waiting with pending := [.actionPhaseStart payer] } []).toOption
  runActions opened (passes s.turnOrder)

private def discardOrder : Option Bool := do
  let card := MPG.SMP_022
  let s := board card [payer, opponent, third, fourth]
  let s := ((s.setLife opponent 23).setLife third 20).setLife fourth 21
  let (s, first) ← placeInHand s opponent attack
  let (s, _) ← placeInHand s opponent trick
  let (s, untouched) ← placeInHand s third attack
  let (s, last) ← placeInHand s fourth attack
  let (s, _) ← placeInHand s fourth trick
  let offered ← resolveEvent s card
  let next ← runActions offered [act (.pickDiscardCard first) opponent]
  let settled ← runActions next [act (.pickDiscardCard last) fourth]
  return (legalActions offered).contains (act (.pickDiscardCard first) opponent) &&
    !(legalActions offered).contains (act (.pickDiscardCard last) fourth) &&
    (settled.zone (.player third .hand)).contains untouched &&
    (settled.zone (.player opponent .graveyard)).length == 1 &&
    (settled.zone (.player fourth .graveyard)).length == 1

private def dominate : Option Bool := do
  let card := MPG.SMP_023
  let (s, strike) ← placeInHand (board card) payer attack
  let ready ← resolveEvent s card
  let declared ← runActions ready (act (.playCard strike) :: passBoth)
  let link ← declared.combat.bind CombatChain.activeLink?
  return linkHasKeyword declared link .dominate

private def wager : Option Bool := do
  let card := MPG.SMP_024
  let (s, strike) ← placeInHand (board card) payer attack
  let ready ← resolveEvent s card
  let attacking ← runActions ready (act (.playCard strike) :: passBoth)
  let wagered ← resolveSingleTrigger attacking
  let link ← wagered.combat.bind CombatChain.activeLink?
  let defending ← runActions wagered passBoth
  let damaged ← runActions defending (act .defendDone opponent :: passBoth ++ passBoth)
  let paid ← resolveSingleTrigger damaged
  return link.pendingWagers.length == 1 && (link.pendingWagers.head?).any (·.opposing == opponent) &&
    controlledPermanentCount paid payer gold == 2 && controlledPermanentCount paid opponent gold == 0

private def withEvents (s : GameState) (actions : List Action) : Option (GameState × List Event) :=
  actions.foldlM (fun (current, history) action => do
    let (next, events) ← (step 64 current action).toOption
    pure (next, history ++ events)) (s, [])

private def settleTwoWagers (s : GameState) : Option (GameState × List Event) := do
  let [first, second] := s.pendingTriggers | none
  let circles := passes s.turnOrder
  withEvents s ([act (.pickTriggerStart payer), act (.pickTrigger first.id), act (.pickTrigger second.id)] ++
    circles ++ circles)

private def wagerPerTarget : Option Bool := do
  let card := MPG.SMP_024
  let strike := TCC.TCC_011_R
  let hero : CardDef := {
    id := ⟨"Bookie test hero"⟩
    front := { name := "Bookie test hero", types := [.hero], intellect := some 4, life := some 20 } }
  let equip (slot : Subtype) : CardDef := {
    id := ⟨s!"Bookie test Evo {repr slot}"⟩
    front := { name := "Bookie test Evo", types := [.equipment], subtypes := [.evo, slot] } }
  let (head, chest) := (equip .head, equip .chest)
  let seats := [payer, opponent, third]
  let circles := passes seats
  let s := board card seats
  let s := { s with cards := ⟨[card, attack, strike, hero, head, chest, DYN.DYN_243]⟩ }
  let s := s.setPool payer { resources := 3 }
  let (s, source) ← placeInHand s payer strike
  let (s, firstBlock) ← placeInHand s opponent attack
  let (s, secondBlock) ← placeInHand s opponent attack
  let (s, _) ← placeCard s payer .head head
  let (s, _) ← placeCard s payer .chest chest
  let (s, _) ← placeCard s payer .hero hero
  let (s, firstHero) ← placeCard s opponent .hero hero
  let (s, secondHero) ← placeCard s third .hero hero
  let ready ← resolveEvent s card
  let announced ← runActions ready ([act (.playCard source), act (.pickShuffleCard (some firstHero)),
    act (.pickShuffleCard (some secondHero)), act (.pickShuffleCard none)] ++ circles)
  let (wagered, _) ← settleTwoWagers announced
  let link ← wagered.combat.bind CombatChain.activeLink?
  let defending ← runActions wagered circles
  let damage ← runActions defending ([act (.defendCard firstBlock) opponent,
    act (.defendCard secondBlock) opponent, act .defendDone opponent, act .defendDone third] ++ circles ++ circles)
  let (settled, awards) ← settleTwoWagers damage
  return (link.pendingWagers.map (·.opposing)).all (seats.drop 1).contains &&
    link.pendingWagers.length == 2 && damage.lifeOf opponent == 20 && damage.lifeOf third == 14 &&
    controlledPermanentCount settled payer gold == 2 && controlledPermanentCount settled opponent gold == 2 &&
    controlledPermanentCount settled third gold == 0 &&
    awards.countP (· == .tokenCreated payer payer gold) == 2 &&
    awards.countP (· == .tokenCreated opponent opponent gold) == 2

private def purse : Option Bool := do
  let card := MPG.SMP_025
  let choosing ← resolveEvent (board card [payer, opponent, third]) card
  let (settled, awards) ← withEvents choosing [act (.pickMode 1)]
  return controlledPermanentCount settled payer gold == 1 &&
    controlledPermanentCount settled third gold == 1 && controlledPermanentCount settled opponent gold == 0 &&
    awards.contains (.tokenCreated payer payer gold) && awards.contains (.tokenCreated third third gold)

private def crowdIre (hit : Bool) : Option Bool := do
  let card := MPG.SMP_026
  let (s, strike) ← placeInHand (board card) payer attack
  let ready ← resolveEvent s card
  let after ← if !hit then some { ready with heroDamageThisTurn := [(some payer, opponent)] } else
      runActions ready (act (.playCard strike) :: passBoth ++ passBoth ++
        [act .defendDone opponent] ++ passBoth ++ passBoth)
  let (ending, _) ← (advance 64 { after with pending := [.endPhaseStart payer] } []).toOption
  let [trigger] := ending.pendingTriggers | none
  let settled ← runActions ending [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  return settled.lifeOf payer == (if hit then 20 else 18) &&
    after.heroesHitByPlayerThisTurn.contains payer == hit

private def drink (hasGold : Bool) : Option Bool := do
  let card := MPG.SMP_027
  let players := [payer, opponent, third]
  let s := board card players
  let (s, _) ← placeCard s third .deck trick
  let (s, strike) ← placeInHand s third attack
  let s := if hasGold then createTokens s payer gold 1 else s
  let choosing ← resolveEvent s card
  let settled ← runActions choosing [act (.pickMode 1)]
  let attackState := { settled with active := some third, pending := [.priority third 0] }
  let attackState := attackState.setPool third { actionPoints := 1 }
  let declare (target : PlayerId) :=
    runActions attackState ([act (.playCard strike) third, act (.pickHeroTarget target) third] ++
      passes [third, payer, opponent])
  let attackingUs ← declare payer
  let attackingOther ← declare opponent
  let ourLink ← attackingUs.combat.bind CombatChain.activeLink?
  let otherLink ← attackingOther.combat.bind CombatChain.activeLink?
  return controlledPermanentCount settled payer gold == 0 &&
    (settled.zone (.player third .hand)).length == 2 &&
    linkAttackPower attackingUs ourLink == 3 && linkAttackPower attackingOther otherLink == 5

private def recover (trails : Bool) : Option Bool := do
  let card := MPG.SMP_029
  let s := board card [payer, opponent, third]
  let s := (s.setLife opponent 15).setLife third (if trails then 21 else 20)
  let (s, strike) ← placeCard s payer .graveyard attack
  let (s, wrong) ← placeCard s payer .graveyard trick
  let choosing ← resolveEvent s card
  let picks := legalActions choosing
  let settled ← runActions choosing [act (.pickShuffleCard (some strike)), act (.pickShuffleCard none)]
  let destination := if trails then Zone.player payer .hand else .player payer .deck
  return picks.contains (act (.pickShuffleCard (some strike))) &&
    !(picks.contains (act (.pickShuffleCard (some wrong)))) &&
    (settled.zone destination).any (fun id => (settled.cardDefOf? id).any (·.id == attack.id))

private def rally (trails : Bool) : Option Bool := do
  let card := MPG.SMP_030
  let s := board card [payer, opponent, third]
  let s := (s.setLife opponent 15).setLife third (if trails then 21 else 20)
  let (s, _) ← placeCard s payer .deck attack
  let (s, _) ← placeCard s payer .deck trick
  let after ← resolveEvent s card
  return (after.zone (.player payer .hand)).length == (if trails then 2 else 1)

private def exchange : Option Bool := do
  let card := MPG.SMP_031
  let (s, hand) ← placeInHand (board card) payer attack
  let (s, arsenal) ← placeCard s payer .arsenal attack
  let (s, other) ← placeInHand s opponent attack
  let s := updateSingleObject s arsenal (fun card => { card with faceDown := true })
  let (s, _) ← placeCard s payer .deck trick
  let (s, _) ← placeCard s payer .deck trick
  let choosing ← resolveEvent s card
  let selected ← runActions choosing [
    act (.pickShuffleCard (some hand)), act (.pickShuffleCard (some arsenal)), act (.pickShuffleCard none)]
  let settled ← runActions selected [act (.pickShuffleCard none) opponent]
  return (selected.zone (.player payer .hand)).all (fun id => (selected.cardDefOf? id).any (·.id == trick.id)) &&
    (selected.zone (.player payer .hand)).length == 2 && (selected.zone (.player payer .arsenal)).isEmpty &&
    (selected.zone (.player payer .deck)).length == 2 &&
    (legalActions selected).contains (act (.pickShuffleCard (some other)) opponent) &&
    (settled.zone (.player opponent .hand)).contains other

#guard [MPG.SMP_022, MPG.SMP_023, MPG.SMP_024, MPG.SMP_025, MPG.SMP_026, MPG.SMP_027,
  MPG.SMP_029, MPG.SMP_030, MPG.SMP_031].all (·.wfBool)
#guard discardOrder == some true
#guard dominate == some true
#guard wager == some true
#guard wagerPerTarget == some true
#guard purse == some true
#guard crowdIre false == some true
#guard crowdIre true == some true
#guard drink false == some true
#guard drink true == some true
#guard recover false == some true
#guard recover true == some true
#guard rally false == some true
#guard rally true == some true
#guard exchange == some true

end FabTest.SmashPalaceMoreEvents
