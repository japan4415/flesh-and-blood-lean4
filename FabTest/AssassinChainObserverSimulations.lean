module

import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.AssassinChainObserverSimulations

open Fab FabTest.CruSimulationFixtures

private def red := FabCards.WTR.WTR_203_R
private def blue := FabCards.WTR.WTR_205_B
private def observer := FabCards.MPA.MPA_020_R
private def silver := FabCards.EVR.EVR_195
private def mortimer := FabCards.MPA.MPA_003
private def otherHero := FabCards.WTR.WTR_002
private def injectors := FabCards.MPA.MPA_015
private def bloodrot := FabCards.OUT.Meta.OUT_234_meta

private def fixtureAttack : CardDef :=
  { id := ⟨"assassin-chain-observer-fixture"⟩
    front :=
      { name := "Assassin attack fixture"
        types := [.action]
        subtypes := [.attack]
        supertypes := [.class_ .assassin]
        cost := some { actionPoints := 1 }
        power := some 3 } }

private def board : GameState :=
  let s : GameState :=
    { config := .ccDuel,
      cards := ⟨[red, blue, observer, silver, mortimer, otherHero, injectors, fixtureAttack, bloodrot]⟩,
      active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { resources := 8, actionPoints := 2 }

private def hit (s : GameState) (card : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand s payer card
  let defending ← runActions ready (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveTrigger (s : GameState) : Option GameState := do
  let [pending] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger pending.id⟩] ++ passBoth)

private def contracts : Option Bool := do
  let (s, remaining) ← placeCard board opponent .deck blue
  let (s, firstTop) ← placeCard s opponent .deck red
  let first ← hit s observer
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let active ← firstLink.attack
  let firstBanish ← resolveTrigger first
  let firstSilver ← resolveTrigger firstBanish
  let ready ← runActions firstSilver passBoth
  let second ← hit ready fixtureAttack
  let [later] ← some second.pendingTriggers | none
  let secondBanish ← resolveTrigger second
  return firstBanish.locate firstTop == none && firstBanish.locate remaining == some (.player opponent .deck) &&
    later.source == active && (secondBanish.zone (.player opponent .banished)).length == 2 &&
    secondBanish.pendingTriggers.isEmpty && controlledPermanentCount secondBanish payer silver.id == 1

#guard contracts == some true

private def rightHero (eligible : Bool) : Option Bool := do
  let (s, _) ← placeCard board payer .hero (if eligible then mortimer else otherHero)
  let (s, source) ← placeCard s payer .arms injectors
  let activate : Action := ⟨.player payer, .activateAbility source 0⟩
  if !eligible then return !(legalActions s).contains activate else do
    let paid ← runActions s (activate :: passBoth)
    let attacked ← hit paid fixtureAttack
    let selecting ← resolveTrigger attacked
    let resolved ← runActions selecting [⟨.player payer, .pickMode 2⟩]
    return (paid.locate source).isNone && (paid.poolOf payer).actionPoints == 2 &&
      controlledPermanentCount resolved opponent bloodrot.id == 1

#guard [true, false].all fun eligible => rightHero eligible == some true

end FabTest.AssassinChainObserverSimulations
