module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

/-! # Tales of Aria damage-based graveyard play -/

namespace FabTest.EleRunebladeGraveyardSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def support (name : String) : CardDef :=
  let body : Effect := .seqL [.prim (.gainLife .controller (.const 1)), .prim (.banish .self_ false)]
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
  let needle : Effect := .prim (.dealDamage .arcane (.seated target) (.const 1))
  let attack : CardDef :=
    { id := ⟨"simulation-two-damage-graveyard-permissions"⟩
      front := { name := "Test attack opening graveyard choices", types := [.action], subtypes := [.attack],
                 cost := some { resources := 2, actionPoints := 1 }, power := some 6, defense := some 3,
                 abilities := [.triggered .onAttack false none (some .additionalCostPaid) { body := needle }] } }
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
  let requirements := [Supertype.talent .earth, .talent .lightning]
  let selected := match reveal with
    | .decline => []
    | .separate => [e, l]
    | .dual => [d]
  let fused := reveal != .decline
  let (paid, es) ← playWithFusion ready payer source requirements true selected
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let arcaneResolved ← if fused then do
    let [trigger] ← some attacking.pendingTriggers | none
    runActions attacking ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    else some attacking
  let eligible (state : GameState) (qualifies : Bool) (choice : ObjId) :
      Option (GameState × Option ObjId × Bool) := do
    if !qualifies then return (state, none, true) else
      let filter : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
      let graveyard := Zone.player payer .graveyard
      let banished := Zone.player payer .banished
      let candidates := (state.zone graveyard).filter fun obj =>
        (state.objectFace? obj).any (cardFaceMatches filter)
      let search : DeckSearchChoice :=
        { destination := banished, reveal := false, mayFail := true, shuffleAfter := false
          searchesDeck := false, playableDuration := some .thisTurn, playAsInstant := true }
      let frame := Frame.chooseShuffleCards payer 1 candidates [] false (some search)
      let choosing := { state with pending := frame :: state.pending }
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
    (if used then selectedAbility.all (fun id => resolved.locate id == none) else true) &&
    (resolved.poolOf payer).resources == (if used then 1 else 2) &&
    (resolved.poolOf payer).actionPoints == 0 && damageLink.hit == !blocked &&
    resolved.lifeOf payer == 30 - (if arcaneSelf && fused then 1 else 0) + (if used then 1 else 0) &&
    resolved.lifeOf opponent == 30 - (if !arcaneSelf && fused then 1 else 0) - (if blocked then 0 else 6)

#guard [.decline, .separate, .dual].all fun reveal => [true, false].all fun self =>
  [true, false].all fun block => [true, false].all fun take => [true, false].all fun play =>
    spellblade reveal self block take play == some true

end FabTest.EleRunebladeGraveyardSimulations
