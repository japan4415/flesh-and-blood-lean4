module

import FabTest.EleFusionFixtures
import FabCards.ThroughEle
meta import FabTest.EleFusionFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria damage-based graveyard play -/

namespace FabTest.EleRunebladeGraveyardSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def support (name : String) : CardDef :=
  let body : Effect := .prim (.gainLife .controller (.const 1))
  { id := ⟨name⟩
    front := { name, types := [.action], cost := some { resources := 1, actionPoints := 1 },
               playEffect := some { body } } }

private inductive Reveal where
  | decline | separate | dual
  deriving BEq

-- ELE064 rewards distinct damage events from the same attack card. The
-- selected graveyard cards are playable once during the turn at instant timing.
private def spellblade (reveal : Reveal) (arcaneSelf blocked take playFirst : Bool) : Option Bool := do
  let target := if arcaneSelf then payer else opponent
  let attack ← FabCards.throughEleDB.find? ⟨"ELE_064_R"⟩
  let payload := support "Test first playable action from graveyard"
  let later := support "Test second playable action from graveyard"
  let wallCard : CardDef :=
    { id := ⟨"simulation-graveyard-disallowed-attack"⟩
      front := { name := "Test ineligible attack action in graveyard", types := [.action], subtypes := [.attack],
                 defense := some 6 } }
  let material (name : String) (ts : List Talent) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [.action], supertypes := ts.map Supertype.talent } }
  let earth := material "Test Earth reveal" [.earth]
  let lightning := material "Test Lightning reveal" [.lightning]
  let double := material "Test single dual-type reveal" [.earth, .lightning]
  let (holding, source) ← placeInHand (board [attack, payload, later, wallCard, earth, lightning, double]) payer attack
  let (withEarth, e) ← placeInHand holding payer earth
  let (withLightning, l) ← placeInHand withEarth payer lightning
  let (withDouble, d) ← placeInHand withLightning payer double
  let (withPayload, first) ← placeCard withDouble payer .graveyard payload
  let (withLater, second) ← placeCard withPayload payer .graveyard later
  let (withInvalid, invalid) ← placeCard withLater payer .graveyard wallCard
  let (ready, wall) ← placeInHand withInvalid opponent wallCard
  let selected := match reveal with
    | .decline => []
    | .separate => [e, l]
    | .dual => [d]
  let fused := reveal != .decline
  let choosing ← runActions ready [⟨.player payer, .playCard source⟩, ⟨.player payer, .pickMay fused⟩]
  let (paid, es) ← if fused then do
      let selected ← runActions choosing (selected.map fun id => ⟨.player payer, .pickShuffleCard (some id)⟩)
      (step 64 selected ⟨.player payer, .pickShuffleCard none⟩).toOption
    else some (choosing, [])
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let [trigger] ← some attacking.pendingTriggers | none
  let arcaneResolved ← runActions attacking ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id (some target)⟩] ++ passBoth)
  let eligible (state : GameState) (qualifies : Bool) (choice : ObjId) :
      Option (GameState × Option ObjId × Bool) := do
    if !qualifies then
      if state.pendingTriggers.isEmpty then some (state, none, true) else none
    else
      let graveyard := Zone.player payer .graveyard
      let banished := Zone.player payer .banished
      let [trigger] ← some state.pendingTriggers | none
      let choosing ← runActions state
        ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
      let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
      let selected ← runActions choosing (if take then [pick (some choice)] else [])
      let (chosen, events) ← (step 64 selected (pick none)).toOption
      let moved := events.findSome? fun
        | .moved old id origin dest => if old == choice && origin == graveyard && dest == banished then some id else none
        | _ => none
      return (chosen, moved, !(legalActions choosing).contains (pick (some invalid)))
  let firstCondition := fused && !arcaneSelf && arcaneResolved.arcaneDamageDealtTo payer opponent > 0
  let (withArcane, chosenFirst, firstChoiceOK) ← eligible arcaneResolved firstCondition first
  let defending ← runActions withArcane passBoth
  let defense := if blocked then [Action.mk (.player opponent) (.defendCard wall)] else []
  let damaged ← runActions defending (defense ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let damageLink ← damaged.combat.bind CombatChain.activeLink?
  let secondCondition := fused && damageLink.damageDealt > 0
  let (withPhysical, chosenSecond, secondChoiceOK) ← eligible damaged secondCondition second
  let p := fun obj => Action.mk (.player payer) (.playCard obj)
  let selectedAbility := chosenFirst.or chosenSecond
  let used := playFirst && selectedAbility.isSome
  let resolved ← if used then do
    let id ← selectedAbility
    runActions withPhysical (p id :: passBoth)
    else some withPhysical
  let timedOut := resolved.finishTurnEffects
  let freshIds := resolved.zone (.player payer .banished)
  let disclosed := es.filterMap fun
    | .revealed player id _ => if player == payer then some id else none
    | _ => none
  return link.additionalCostPaid == fused && disclosed == selected &&
    chosenFirst.isSome == (take && firstCondition) && chosenSecond.isSome == (take && secondCondition) &&
    firstChoiceOK && secondChoiceOK && (paid.poolOf payer).resources == 2 &&
    freshIds.length == chosenFirst.toList.length + chosenSecond.toList.length &&
    freshIds.all (fun id => !(legalActions timedOut).contains (p id)) &&
    selectedAbility.all (fun id => (legalActions withPhysical).contains (p id)) &&
    (if used then selectedAbility.all (fun id => resolved.locate id == none &&
        freshIds.any (fun new => (resolved.cardDefOf? new).map (·.id) == (withPhysical.cardDefOf? id).map (·.id))) else true) &&
    (resolved.poolOf payer).resources == (if used then 1 else 2) &&
    (resolved.poolOf payer).actionPoints == 0 && damageLink.hit == !blocked &&
    resolved.lifeOf payer == 30 - (if arcaneSelf && fused then 1 else 0) + (if used then 1 else 0) &&
    resolved.lifeOf opponent == 30 - (if !arcaneSelf && fused then 1 else 0) - (if blocked then 0 else 6)

#guard [.decline, .separate, .dual].all fun reveal => [true, false].all fun self =>
  [true, false].all fun block => [true, false].all fun take => [true, false].all fun play =>
    spellblade reveal self block take play == some true

-- The replacement follows a recovered aura into the arena, then expires with the turn.
private def recoveredAura (expired : Bool) : Option Bool := do
  let base := support "Test recoverable Spellblade aura"
  let aura := { base with front := { base.front with subtypes := [.aura] } }
  let (ready, card) ← placeCard (board [aura]) payer .graveyard aura
  let filter : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let recover := Frame.run payer ⟨0⟩ false [] [.prim (.banishGraveyardToPlayAsInstant filter)]
  let (choosing, _) ← (advance 64 { ready with pending := recover :: ready.pending } []).toOption
  let allowed ← runActions choosing [⟨.player payer, .pickShuffleCard (some card)⟩,
    ⟨.player payer, .pickShuffleCard none⟩]
  let banished ← (allowed.zone (.player payer .banished)).head?
  let installed ← runActions allowed (⟨.player payer, .playCard banished⟩ :: passBoth)
  let permanent ← (installed.zone (.player payer .permanent)).head?
  let state := if expired then installed.finishTurnEffects else installed
  let effect := Frame.run opponent ⟨0⟩ false [] [.prim (.destroy (.declared permanent))]
  let (cleared, _) ← (advance 64 { state with pending := effect :: state.pending } []).toOption
  let destination := if expired then ZoneKind.graveyard else .banished
  let [returned] ← some (cleared.zone (.player payer destination)) | none
  return (cleared.cardDefOf? returned).any (·.id == aura.id) &&
    !(legalActions cleared).contains ⟨.player payer, .playCard returned⟩

#guard [true, false].all fun expired => recoveredAura expired == some true

end FabTest.EleRunebladeGraveyardSimulations
