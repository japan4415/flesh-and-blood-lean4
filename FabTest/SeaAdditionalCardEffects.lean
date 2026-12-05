module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.SeaAdditionalCardEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def setup (cards : List CardDef) (turnPlayer : PlayerId := payer) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some turnPlayer, turn := 5
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool turnPlayer { actionPoints := 2, resources := 6 }

private def act (kind : ActionKind) (player : PlayerId := payer) : Action := ⟨.player player, kind⟩

private def token (s : GameState) (card : CardDef) (player : PlayerId := payer) :
    Option (GameState × ObjId) :=
  addObject s (.player player .permanent)
    { kind := .token card.id, owner := player, controller := player, timestamp := ⟨s.nextTimestamp⟩ } .top

private def fixtureCard : CardDef := {
  id := ⟨"Sea Additional Fixture Card"⟩
  front := { name := "Sea Additional Fixture Card", types := [.action], cost := some {} } }

private def fixtureHero : CardDef := {
  id := ⟨"Sea Additional Fixture Hero"⟩
  front := { name := "Sea Additional Fixture Hero", types := [.hero], intellect := some 4, life := some 20 } }

private def spitfire : Option Bool := do
  let card := SEA.SEA_007
  let cog := SEA.SEA_042
  let (s, gun) ← placeCard (setup [card, cog]) payer .weapon card
  let (s, cost) ← token s cog
  let (s, spare) ← token s cog
  let announced ← runActions s [act (.activateAbility gun 0 (some cost))]
  let attacking ← runActions announced passBoth
  let offering ← resolveSingleTrigger attacking
  let boosted ← runActions offering [act (.pickMode 1)]
  let link ← boosted.combat.bind CombatChain.activeLink?
  return card.wfBool && (announced.obj? gun).any (·.tapped) &&
    (announced.obj? cost).any (·.tapped) && (announced.obj? spare).any (!·.tapped) &&
    (boosted.obj? spare).any (·.tapped) && linkAttackPower boosted link == 3 &&
    (boosted.poolOf payer).resources == 6

private def jollyBludger : Option Bool := do
  let card := SEA.SEA_005_Y
  let gold := DYN.DYN_243
  let (s, source) ← placeInHand (setup [card, gold]) payer card
  let (s, first) ← token s gold opponent
  let (s, second) ← token s gold opponent
  let triggered ← runActions s (act (.playCard source) :: passBoth)
  let buff ← resolveSingleTrigger triggered
  let defending ← runActions buff passBoth
  let damaged ← runActions defending (act .defendDone opponent :: passBoth ++ passBoth)
  let looted ← resolveSingleTrigger damaged
  return card.wfBool && damaged.lifeOf opponent == 15 && looted.locate first == some (.player payer .permanent) &&
    looted.locate second == some (.player payer .permanent) &&
    (looted.obj? first).any (fun object => object.owner == opponent && object.controller == payer)

private def jollyBludgerOwnLink : Option Bool := do
  let card := SEA.SEA_005_Y
  let cog := SEA.SEA_042
  let next := { fixtureCard with front := { fixtureCard.front with subtypes := [.attack], power := some 4 } }
  let (s, payment) ← token (setup [card, cog, next]) cog
  let (s, first) ← addObject s .combatChain
    { kind := .card ⟨s.nextId⟩ card.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (s, second) ← addObject s .combatChain
    { kind := .card ⟨s.nextId⟩ next.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let previous : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some first
    attackLki := captureLki s first payer }
  let current := { previous with linkId := ⟨2⟩, attack := some second, attackLki := captureLki s second payer }
  let s := { s with combat := some { step := .reaction, links := [current, previous] } }
  let resolved ← runActions s (act (.activateAbility first 2 (some payment)) :: passBoth)
  let chain ← resolved.combat
  let earlier ← chain.prevLink?
  let latest ← chain.activeLink?
  return linkAttackPower resolved earlier == 6 && linkAttackPower resolved latest == 4

#guard jollyBludgerOwnLink == some true

private def chum : Option Bool := do
  let card := SEA.SEA_050_Y
  let watery := SEA.SEA_051_Y
  let (s, ally) ← placeCard (setup [card, watery] opponent) payer .permanent card
  let (s, payment) ← placeInHand s payer watery
  let before := attackRecipientChoices s opponent
  let after ← runActions s ([act (.activateAbility ally 1), act (.pickShuffleCard (some payment)),
    act (.pickShuffleCard none)] ++ passBoth)
  return card.wfBool && before.contains (.hero payer) && attackRecipientChoices after opponent == [.ally ally] &&
    (after.obj? ally).any (·.tapped) && (attackRecipientChoices after.finishTurnEffects opponent).contains (.hero payer)

private def notSoFast : Option Bool := do
  let card := SEA.SEA_149_Y
  let gold := DYN.DYN_243
  let (s, source) ← placeInHand (setup [card, gold, fixtureCard] opponent) payer card
  let (s, _) ← placeCard s payer .deck fixtureCard
  let (s, _) ← placeCard s opponent .deck fixtureCard
  let (s, first) ← token s gold opponent
  let (s, second) ← token s gold opponent
  let waiting ← runActions s (act (.playCard source) :: passBoth)
  let redirected ← runActions waiting (act (.activateAbility first 0) opponent :: passBoth.reverse)
  let ordinary ← runActions redirected (act (.activateAbility second 0) opponent :: passBoth.reverse)
  return card.wfBool && (redirected.zone (.player payer .hand)).length == 1 &&
    (redirected.zone (.player opponent .hand)).isEmpty && (ordinary.zone (.player payer .hand)).length == 1 &&
    (ordinary.zone (.player opponent .hand)).length == 1

private def palantir : Option Bool := do
  let card := SEA.SEA_012_R
  let cog := SEA.SEA_042
  let equipment := WTR.WTR_116
  let (s, source) ← placeInHand (setup [card, cog, equipment]) payer card
  let (s, armor) ← placeCard s opponent .arms equipment
  let (s, first) ← token s cog
  let (s, second) ← token s cog
  let (s, third) ← token s cog
  let attacking ← runActions s (act (.playCard source) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let defended ← runActions attacking [act (.defendCard armor) opponent, act .defendDone opponent]
  let locked ← runActions defended (passBoth ++ [act (.activateAbility attack 1 (some first)),
    act (.activateAbility attack 1 (some second)), act (.activateAbility attack 1 (some third))])
  let resolved ← runActions locked passBoth
  return card.wfBool && !(legalActions attacking).contains (act .defendDone opponent) &&
    !(resolved.zone .combatChain).contains armor &&
    (resolved.zone (.player opponent .graveyard)).any (fun item => (resolved.cardDefOf? item).any (·.id == equipment.id))

private def burnBare : Option Bool := do
  let card := SEA.SEA_255
  let (s, source) ← placeInHand (setup [card, fixtureHero]) payer card
  let (s, target) ← placeCard s opponent .hero fixtureHero
  let burned ← runActions s (act (.playCard source) :: act (.pickObjectTarget target) :: passBoth)
  return card.wfBool && burned.lifeOf opponent == 14

private def burnBareDiscard (phantasm : Bool) : Option Bool := do
  let card := SEA.SEA_255
  let attacker := { fixtureCard with front := { fixtureCard.front with
      subtypes := [.attack], power := some 6, keywords := if phantasm then [.phantasm] else [] } }
  let next := { attacker with
    id := ⟨"Burn Bare Fixture Later Attack"⟩
    front := { attacker.front with keywords := [] } }
  let (s, source) ← placeInHand (setup [card, attacker, next] opponent) payer card
  let (s, attack) ← addObject s .combatChain
    { kind := .card ⟨s.nextId⟩ attacker.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let (s, later) ← addObject s .combatChain
    { kind := .card ⟨s.nextId⟩ next.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let previous : ChainLink := {
    linkId := ⟨1⟩, attacker := opponent, defender := payer, attack := some attack
    attackLki := captureLki s attack opponent }
  let current := { previous with linkId := ⟨2⟩, attack := some later, attackLki := captureLki s later opponent }
  let s := { s with combat := some { step := .reaction, links := [current, previous] } }
  let discard := act (.activateAbility source 0 (some attack))
  if phantasm then
    let resolved ← runActions s (discard :: passBoth)
    return (resolved.zone (.player payer .hand)).isEmpty &&
      !(resolved.zone .combatChain).contains attack &&
      (resolved.zone (.player opponent .graveyard)).any (fun id => (resolved.cardDefOf? id).any (·.id == attacker.id))
  else return !(legalActions s).contains discard

#guard burnBareDiscard true == some true
#guard burnBareDiscard false == some true

#guard spitfire == some true
#guard jollyBludger == some true
#guard chum == some true
#guard notSoFast == some true
#guard palantir == some true
#guard burnBare == some true

private def stickyFingers : Option Bool := do
  let card := SEA.SEA_124
  let gold := DYN.DYN_243
  let (s, sticky) ← placeCard (setup [card, gold]) payer .weapon card
  let (s, loot) ← token s gold opponent
  let attacking ← runActions s (act (.activateAbility sticky 0) :: passBoth)
  let choosing ← resolveSingleTrigger attacking
  let robbed ← runActions choosing [act (.pickMode 0)]
  let link ← robbed.combat.bind CombatChain.activeLink?
  let closed := (closeCombatChainStep robbed).1
  return card.wfBool && !validAttackRecipient s opponent (.ally sticky) &&
    (livingCardChoices s opponent true).contains sticky &&
    link.attackSourceOrigin == some (.player payer .permanent) &&
    !(robbed.equippedCardIds payer).contains sticky && robbed.locate loot == some (.player payer .permanent) &&
    closed.locate sticky == some (.player payer .permanent)

private def pollyCranka (crank : Bool) : Option Bool := do
  let card := SEA.SEA_003
  let (s, polly) ← placeCard (setup [card]) payer .weapon card
  let announced ← runActions s [act (.activateAbility polly 0)]
  let choice ← runActions announced passBoth
  let returned ← runActions choice [act (.pickMode (if crank then 1 else 0))]
  let current ← (returned.zone (.player payer .permanent)).head?
  return card.wfBool && announced.locate polly == none &&
    (announced.zone (.player payer .banished)).length == 1 &&
    (returned.zone (.player payer .weapon)).isEmpty &&
    (returned.obj? current).any (fun object => object.tapped && object.counterCount .steam == (if crank then 0 else 1)) &&
    (returned.poolOf payer).actionPoints == (if crank then 2 else 1)

private def stolenPollyReentersForOwner : Option Bool := do
  let card := SEA.SEA_003
  let s := { setup [card] opponent with pending := [.priority opponent 0] }
  let (s, polly) ← placeCard s opponent .weapon card
  let s := updateSingleObject s polly (fun object => { object with owner := payer })
  let announced ← runActions s [act (.activateAbility polly 0) opponent]
  let choice ← runActions announced passBoth.reverse
  let returned ← runActions choice [act (.pickMode 1)]
  let current ← (returned.zone (.player payer .permanent)).head?
  return (returned.obj? current).any (fun object =>
      object.owner == payer && object.controller == payer && object.tapped && object.counterCount .steam == 0) &&
    (returned.poolOf opponent).actionPoints == 1 && (returned.poolOf payer).actionPoints == 0

private def faceDownPollyStaysBanished : Option Bool := do
  let card := SEA.SEA_003
  let (s, polly) ← placeCard (setup [card]) payer .weapon card
  let announced ← runActions s [act (.activateAbility polly 0)]
  let banished ← (announced.zone (.player payer .banished)).head?
  let concealed := updateSingleObject announced banished (fun object => { object with faceDown := true })
  let settled ← runActions concealed passBoth
  return (settled.zone (.player payer .permanent)).isEmpty && (settled.obj? banished).any (·.faceDown)

#guard stolenPollyReentersForOwner == some true
#guard faceDownPollyStaysBanished == some true

private def sealaceSarong : Option Bool := do
  let card := SEA.SEA_095
  let arrow := SEA.SEA_109_R
  let blue := { arrow with id := ⟨"Sealace Fixture Blue Arrow"⟩, front := { arrow.front with color := some .blue } }
  let (s, sarong) ← placeCard (setup [card, blue, arrow]) payer .legs card
  let (blueState, selected) ← placeCard s payer .arsenal blue
  let (redState, rejected) ← placeCard s payer .arsenal arrow
  let facedown (object : Object) := { object with faceDown := true }
  let blueState := updateSingleObject blueState selected facedown
  let redState := updateSingleObject redState rejected facedown
  let cost (id : ObjId) := act (.activateAbility sarong 0 (some id))
  let announced ← runActions blueState [cost selected]
  let ready ← runActions announced passBoth
  return card.wfBool && !(legalActions redState).contains (cost rejected) &&
    (announced.obj? sarong).any (·.tapped) && (announced.obj? selected).any (!·.faceDown) &&
    (ready.characteristics selected).any (·.keywords.contains .goAgain)

#guard stickyFingers == some true
#guard pollyCranka true == some true
#guard pollyCranka false == some true
#guard sealaceSarong == some true

end FabTest.SeaAdditionalCardEffects
