module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

/-! # Tales of Aria damage thresholds and equipment ability restrictions -/

namespace FabTest.EleRangerEquipmentSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }

private def item (name : String) (slot : Subtype) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.equipment], subtypes := [slot], keywords := [.bladeBreak]
               defense := some 1, abilities := [
                 .activated .instant false {} [] none false { body := .nop },
                 .triggered .onStartOfActionPhase false none none { body := .prim (.gainLife .controller (.const 1)) }] } }

/-- Filter the affected equipment's activated abilities for this scenario,
preserving its triggered abilities and keyword characteristics. -/
private def equipmentView (state : GameState) (target : List CardId) (flag : Nat) : GameState :=
  if !(state.activeEffects.any (·.id == flag)) then state else
    let cards := state.cards.cards.map fun card =>
      if !target.contains card.id then card else
        let abilities := card.front.abilities.filter fun
          | .activated .. => false
          | _ => true
        { card with front := { card.front with abilities } }
    { state with cards := ⟨cards⟩ }

-- ELE036 observes the initial attack damage and the fused hit effect as
-- independent events, and leaves non-activated equipment abilities in place.
private def lightItUp (count damage : Nat) (fused : Bool) : Option Bool := do
  let gear := [(ZoneKind.head, item "Test opposing head equipment" .head),
    (.chest, item "Test opposing chest equipment" .chest), (.arms, item "Test opposing arms equipment" .arms)]
  let ownItem := item "Test attacking hero's equipment" .head
  let bow : CardDef :=
    { id := ⟨"simulation-arrow-for-equipment-threshold-bow"⟩
      front := { name := "Test bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }
  let lightning : CardDef :=
    { id := ⟨"simulation-equipment-threshold-lightning"⟩
      front := { name := "Test Lightning material", types := [.action], supertypes := [.talent .lightning] } }
  let printedAttack : CardDef :=
    { id := ⟨"simulation-equipment-threshold-arrow"⟩
      front := { name := "Test equipment threshold arrow", types := [.action], subtypes := [.arrow, .attack],
                 cost := some { resources := 1, actionPoints := 1 }, power := some 4, defense := some 3,
                 keywords := [.specialization "Test Ranger Hero"] } }
  let shield : CardDef :=
    { id := ⟨"simulation-equipment-threshold-defender"⟩
      front := { name := "Test adjustable block", types := [.action], defense := some (4 - (Int.ofNat damage)) } }
  let initial := board ([printedAttack, lightning, ownItem, bow, shield] ++ gear.map Prod.snd)
  let (withOwn, own) ← placeCard initial payer .head ownItem
  let (armed, _) ← placeCard withOwn payer .weapon bow
  let (equipped, equipment) ← (gear.take count).foldlM (fun (state, prior) (slot, card) => do
    let (next, id) ← placeCard state opponent slot card
    some (next, prior ++ [id])) (armed, [])
  let (loaded, source) ← placeCard equipped payer .arsenal printedAttack
  let (withProof, revealCard) ← placeInHand loaded payer lightning
  let (ready, wall) ← placeInHand withProof opponent shield
  let (paid, _) ← playWithFusion ready payer source [.talent .lightning] true (if fused then [revealCard] else [])
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let extra : Effect := .prim (.dealDamage .physical (.seated opponent) (.const (Int.ofNat equipment.length)))
  let buffed := if link.additionalCostPaid then
    applyChainLinkMod attacking payer live [] (.obj .currentAttack) (.grantTrigger .onHit none extra) .thisChainLink
    else attacking
  let defending ← runActions buffed passBoth
  let deckBlock := if damage < 4 then [Action.mk (.player opponent) (.defendCard wall)] else []
  let dealt ← runActions defending (deckBlock ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let damagedLink ← dealt.combat.bind CombatChain.activeLink?
  let (resolved, events) ← if fused && damage > 0 then do
    let [trigger] ← some dealt.pendingTriggers | none
    let responding ← runActions dealt [
      ⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩, ⟨.player payer, .pass⟩]
    (step 64 responding ⟨.player opponent, .pass⟩).toOption
    else some (dealt, [])
  let extraEvents := events.filterMap fun
    | .damageDealt target .physical amount => if target == opponent then some amount else none
    | _ => none
  let qualifies := damagedLink.damageDealt > 0 && damagedLink.damageDealt >= equipment.length ||
    extraEvents.any (· >= equipment.length)
  let flag := resolved.nextTimestamp
  let duration : ContinuousEffect :=
    { id := flag, source := live, controller := payer, target := .objects []
      op := .loseAllAbilities, duration := .untilEndOfNextTurn,
      endAfterTurnOf := some (opponent, resolved.turn), timestamp := ⟨flag⟩ }
  let withRestriction := if qualifies then { resolved with activeEffects := resolved.activeEffects ++ [duration] }
    else resolved
  let affected := (gear.take count).map fun (_, card) => card.id
  let defenderTurn := { withRestriction.finishTurnEffects with active := some opponent, turn := resolved.turn + 1 }
  let next := defenderTurn.startTurnEffects
  let cleared := { next with phase := .endPhase }.finishTurnEffects
  let probe (state : GameState) (player : PlayerId) (id : ObjId) :=
    (activationPlan? (equipmentView state affected flag) player id 0 none).isSome
  let listed := equipmentView next affected flag
  let eligible := damage > 0 && (damage >= count || fused)
  return link.additionalCostPaid == fused && damagedLink.damageDealt == damage && qualifies == eligible &&
    extraEvents == (if fused && damage > 0 && count > 0 then [count] else []) &&
    resolved.lifeOf opponent == 30 - Int.ofNat (damage + (if fused && damage > 0 then count else 0)) &&
    probe withRestriction payer own &&
    equipment.all (fun id => probe withRestriction opponent id == !eligible && probe next opponent id == !eligible &&
      probe cleared opponent id && (listed.characteristics id).any (·.keywords.contains .bladeBreak)) &&
    (installedCardTriggers listed opponent (· == .onStartOfActionPhase)).length == count

#guard [0, 1, 2, 3].all fun count => [0, 1, 2, 4].all fun damage =>
  [true, false].all fun fused => lightItUp count damage fused == some true

end FabTest.EleRangerEquipmentSimulations
