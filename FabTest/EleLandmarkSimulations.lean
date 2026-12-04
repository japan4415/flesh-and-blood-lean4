module

import FabTest.CruSimulationFixtures
import FabTest.EleFusionFixtures
import FabCards.ELE
meta import FabTest.CruSimulationFixtures
meta import FabTest.EleFusionFixtures
meta import FabCards.ELE

/-! # Tales of Aria Landmark rules -/

namespace FabTest.EleLandmarkSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 1 }

private def passFrom (player : PlayerId) : List Action :=
  if player == payer then passBoth else passBoth.reverse

private def finishEndPhase (state : GameState) (active : PlayerId) : Option GameState := do
  let (ending, _) ← (advance 96 { state with pending := [.endPhaseStart active] } []).toOption
  let [sunset] ← some ending.pendingTriggers | none
  runActions ending [⟨.player active, .pickTriggerStart active⟩, ⟨.player payer, .pickTrigger sunset.id⟩]

-- One reveal event produces one trigger. The landmark controller places the
-- trigger, and the revealing player declares and benefits from the mode.
private def landmarkScenario (mode : Nat) (reveal consume opposing : Bool) : Option Bool := do
  let site := FabCards.ELE.ELE_000
  let previous : CardDef := { site with id := ⟨"simulation-superseded-landmark"⟩ }
  let attack : CardDef :=
    { id := ⟨"simulation-landmark-attack-action"⟩
      front := { name := "Test qualifying attack action", types := [.action], subtypes := [.attack]
                 cost := some { actionPoints := 1 }, power := some 3, defense := some 2,
                 color := some .blue, pitch := some 3 } }
  let defenseFace := { attack.front with name := "Test non-attack defender", subtypes := [], power := none }
  let defender := { attack with id := ⟨"simulation-landmark-nonattack-defender"⟩, front := defenseFace }
  let report : CardDef :=
    { id := ⟨"simulation-card-instructing-one-compound-reveal"⟩
      front := { name := "Test card revealing two cards in one effect", types := [.instant], cost := some {}
                 playEffect := some { body := .bindRevealTopCount .controller 2 .any ⟨0⟩ .nop } } }
  let revealer := if opposing then opponent else payer
  let other := if opposing then payer else opponent
  let active := if mode == 3 then other else revealer
  let (held, card) ← placeInHand (table [site, previous, attack, defender, report]) payer site
  let (withPrevious, previousId) ← placeCard held opponent .permanent previous
  let (withReport, reportId) ← placeInHand withPrevious revealer report
  let (withAttack, strike) ← placeInHand withReport active attack
  let (withDefense, guardCard) ← placeInHand withAttack revealer defender
  let (withFirst, _) ← placeCard withDefense revealer .deck attack
  let (ready, _) ← placeCard withFirst revealer .deck attack
  let installed ← runActions ready (⟨.player payer, .playCard card⟩ :: passBoth)
  let [id] ← some (installed.zone (.player payer .permanent)) | none
  let afterSetup := ({ installed with active := some active, pending := [.priority revealer 0] }).setPool
    active { actionPoints := 1 }
  let (noted, revealEvents) ← if reveal then do
    let started ← runActions afterSetup [⟨.player revealer, .playCard reportId⟩, ⟨.player revealer, .pass⟩]
    (step 96 started ⟨.player other, .pass⟩).toOption
    else some ({ afterSetup with pending := [.priority active 0] }, [])
  let (rewarded, chooserWasRevealer) ← if reveal then do
    let [trigger] ← some noted.pendingTriggers | none
    let waiting ← runActions noted [⟨.player active, .pickTriggerStart active⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
    let choose : Action := ⟨.player revealer, .pickMode mode⟩
    let allowed := (legalActions waiting).contains choose && !(legalActions waiting).contains ⟨.player other, .pickMode mode⟩
    let placed ← runActions waiting [choose]
    let layer ← (placed.zone .stack).head?
    let gained ← runActions placed (passFrom active)
    some (gained, allowed && (placed.obj? layer).any (fun object => object.controller == payer))
    else some (noted, true)
  let (tested, applied) ← if reveal && consume && mode >= 2 then do
    let attacking ← runActions rewarded
      (⟨.player active, .playCard strike⟩ :: (passFrom active ++ passFrom active))
    if mode == 2 then
      let link ← attacking.combat.bind CombatChain.activeLink?
      some (attacking, linkAttackPower attacking link == 4)
    else
      let defended ← runActions attacking [⟨.player revealer, .defendCard guardCard⟩]
      let link ← defended.combat.bind CombatChain.activeLink?
      some (defended, linkTotalDefense defended link == 3)
    else some (rewarded, true)
  let expected := reveal && (mode < 2 || consume)
  let ended ← finishEndPhase tested active
  return chooserWasRevealer && applied && (installed.locate previousId).isNone &&
    (installed.zone (.player opponent .graveyard)).length == 1 &&
    (installed.poolOf payer).actionPoints == 1 && (installed.poolOf payer).resources == 0 &&
    revealEvents.countP (fun | .revealed player _ _ => player == revealer | _ => false) ==
      (if reveal then 2 else 0) &&
    noted.zone (.player revealer .deck) == installed.zone (.player revealer .deck) &&
    (rewarded.poolOf revealer).resources == (if reveal && mode == 0 then 1 else 0) &&
    rewarded.lifeOf revealer == (if reveal && mode == 1 then 21 else 20) &&
    tested.combatStatGainedThisTurn == (reveal && consume && mode >= 2) &&
    (ended.locate id).isSome == expected

#guard [0, 1, 2, 3].all fun mode => [true, false].all fun reveal =>
  [true, false].all fun consume => [true, false].all fun opposing => landmarkScenario mode reveal consume opposing == some true

-- The first increase counts before the landmark enters. Only modifications
-- to a card's combat stats qualify, and later reductions cannot erase a gain.
private def earlierGain (modify add : Bool) (clampedBase : Bool := false) : Option Bool := do
  let site := FabCards.ELE.ELE_000
  let sword : CardDef :=
    { id := ⟨"simulation-weapon-witnessing-an-earlier-power-increase"⟩
      front := { name := "Test earlier combat stat increase", types := [.weapon], subtypes := [.sword],
                 power := some 2, defense := some 2 } }
  let (armed, weapon) ← placeCard (table [site, sword]) payer .weapon sword
  let (holding, id) ← placeInHand armed payer site
  let effect : Effect := if modify then
      if add then .seqL [.prim (.addCounter (.declared weapon) .plusOnePower (.const 1)),
        .prim (.removeAllCounters (.declared weapon) (some .plusOnePower))]
      else if clampedBase then .seqL [
        .grant .self_ (.addDefense (.const (-3))) .thisTurn,
        .grant .self_ (.setBaseDefense 1) .thisTurn ]
      else .grant .self_ (.setBaseDefense 4) .thisTurn
    else .prim (.gainResource .controller (.const (if add then 1 else 0)))
  let (changed, _) ← (advance 96 { holding with pending := .run payer weapon false [] [effect] :: holding.pending } []).toOption
  let installed ← runActions changed (⟨.player payer, .playCard id⟩ :: passBoth)
  let [live] ← some (installed.zone (.player payer .permanent)) | none
  let ended ← finishEndPhase installed payer
  return (ended.locate live).isSome == add &&
    (changed.characteristics weapon).any
      (·.baseDefense == some (if modify && !add then (if clampedBase then 1 else 4) else 2)) &&
    changed.combatStatGainedThisTurn == (modify && add) && changed.effectResourceGainedThisTurn == (!modify && add)

#guard [false, true].all fun modify => [false, true].all fun add => earlierGain modify add == some true

#guard earlierGain true false true == some true

-- A reveal during payment queues the reward above the fused attack.
-- The power mode can only be used by a later attack.
private def fusionReveal : Option Bool := do
  let site := FabCards.ELE.ELE_000
  let attack := FabCards.ELE.ELE_100_R
  let later : CardDef :=
    { id := ⟨"simulation-attack-after-a-korshem-fusion-reveal"⟩
      front := { name := "Test attack after the spell is paid", types := [.action], subtypes := [.attack],
                 power := some 2, cost := some { actionPoints := 1 } } }
  let proof : CardDef :=
    { id := ⟨"simulation-material-for-korshem-fusion-reveal"⟩
      front := { name := "Test revealed Lightning card", types := [.instant], supertypes := [.talent .lightning] } }
  let (installed, landmark) ← placeCard (table [site, attack, later, proof]) payer .permanent site
  let (holding, source) ← placeInHand installed payer attack
  let (withNext, next) ← placeInHand holding payer later
  let (ready, material) ← placeInHand withNext payer proof
  let (paid, events) ← FabTest.EleFusionFixtures.playSingleFusion ready payer source material true
  let [reward] ← some paid.pendingTriggers | none
  let [attackLayer] ← some (paid.zone .stack) | none
  let staged ← runActions paid [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger reward.id⟩, ⟨.player payer, .pickMode 2⟩]
  let offered ← runActions staged passBoth
  let first ← runActions offered (passBoth ++ passBoth)
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let finished ← runActions first (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
  let second ← runActions finished (⟨.player payer, .playCard next⟩ :: (passBoth ++ passBoth))
  let laterLink ← second.combat.bind CombatChain.activeLink?
  return events.contains (.revealed payer material proof.id) && reward.source == landmark &&
    offered.zone .stack == [attackLayer] && linkAttackPower first firstLink == 4 &&
    !first.combatStatGainedThisTurn && linkAttackPower second laterLink == 3 && second.combatStatGainedThisTurn

#guard fusionReveal == some true

-- A pitch funds the landmark without counting as a resource gain from a card effect.
private def pitchedResource : Option Bool := do
  let site := FabCards.ELE.ELE_000
  let resource : CardDef :=
    { id := ⟨"simulation-pitch-card-for-korshem"⟩
      front := { name := "Test pitch rather than a resource effect", types := [.action], pitch := some 3 } }
  let initial := (table [site, resource]).setPool payer { actionPoints := 1 }
  let (holding, id) ← placeInHand initial payer site
  let (ready, pitch) ← placeInHand holding payer resource
  let settled ← runActions ready ([⟨.player payer, .playCard id⟩, ⟨.player payer, .pitchCard pitch⟩] ++ passBoth)
  let [installed] ← some (settled.zone (.player payer .permanent)) | none
  let ended ← finishEndPhase settled payer
  return (settled.poolOf payer).resources == 2 && !settled.effectResourceGainedThisTurn &&
    (ended.locate installed).isNone

#guard pitchedResource == some true

end FabTest.EleLandmarkSimulations
