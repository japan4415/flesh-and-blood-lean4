module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrAmuletIntervention

open Fab FabCards FabTest.CruSimulationFixtures

private def amulet := EVR.EVR_180_B
private def setup : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[amulet]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 3).setLife opponent 20

private def addDamageLayer (s : GameState) (effect : Effect) (primary : Option PlayerId)
    (secondary : Option PlayerId := none) (auras : List ObjId := []) : Option GameState := do
  let (placed, id) ← addObject s .stack {
    kind := .layer ⟨s.nextId⟩ none 0 false, owner := opponent, controller := opponent
    timestamp := ⟨s.nextTimestamp⟩ } .top
  let info : LayerInfo := {
    controller := opponent, heroTarget := primary, secondHeroTarget := secondary,
    playControlledTargets := auras, triggerEffect := some effect }
  return { placed with layerMeta := placed.layerMeta.insert id.n info }

private def addSpell (s : GameState) (amount : Int) (declared : Bool) : Option GameState :=
  addDamageLayer s (.prim (.dealDamage .arcane (.seated payer) (.const amount)))
    (if declared then some payer else none)

private def action (source : ObjId) : Action := ⟨.player payer, .activateAbility source 0⟩

private def protectsAgainstLethalLayer : Option Bool := do
  let (s, item) ← placeCard setup payer .permanent amulet
  let threatened ← addSpell s 3 true
  let paid ← runActions threatened [action item]
  let resolved ← runActions paid (passBoth ++ passBoth)
  let afterGain ← runActions (paid.setLife payer 4) (passBoth ++ passBoth)
  return amulet.wfBool && (legalActions threatened).contains (action item) &&
    (legalActions (threatened.setLife payer 4)).all (· != action item) &&
    paid.locate item == none && resolved.lifeOf payer == 1 && afterGain.lifeOf payer == 2

private def whichDamageCounts : Option Bool := do
  let (s, item) ← placeCard setup payer .permanent amulet
  let unknown ← addSpell s 5 false
  let one ← addSpell s 2 true
  let two ← addSpell one 2 true
  let threatened ← addSpell two 3 true
  return [s, unknown, one, two].all (fun state => !(legalActions state).contains (action item)) &&
    (legalActions threatened).contains (action item)

private def attack : CardDef :=
  { id := ⟨"Amulet attack"⟩, front := {
    name := "Amulet attack", types := [.action], subtypes := [.attack], power := some 4
    cost := some { actionPoints := 1 } } }

private def block : CardDef :=
  { id := ⟨"Amulet block"⟩, front := { name := "Amulet block", types := [.block], defense := some 2 } }

private def addCombatCard (s : GameState) (owner : PlayerId) (card : CardDef) :
    Option (GameState × ObjId) :=
  addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ card.id, owner, controller := owner, timestamp := ⟨s.nextTimestamp⟩ } .top

private def combatDefenseCountsBeforePrevention : Option Bool := do
  let start := { setup with active := some opponent, cards := ⟨[amulet, attack, block]⟩ }
  let (s, item) ← placeCard start payer .permanent amulet
  let (s, attackId) ← addCombatCard s opponent attack
  let (s, blockId) ← addCombatCard s payer block
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := opponent, defender := payer, attack := some attackId,
    attackLki := captureLki s attackId opponent }
  let threatened := { s with combat := some { step := .reaction, links := [link] } }
  let defended := { s with combat := some { step := .reaction, links := [link.addDefender blockId true false] } }
  return (legalActions threatened).contains (action item) &&
    !(legalActions defended).contains (action item)

private def secondaryCombatRecipient : Option Bool := do
  let third : PlayerId := ⟨2⟩
  let start := { setup with
    config := { format := .upf, mode := .upf 3 }
    active := some opponent, turnOrder := [payer, opponent, third], cards := ⟨[amulet, attack, block]⟩ }
  let (s, item) ← placeCard (start.setLife third 20) payer .permanent amulet
  let (s, attackId) ← addCombatCard s opponent attack
  let (s, firstBlock) ← addCombatCard s third block
  let (s, secondBlock) ← addCombatCard s payer block
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := opponent, defender := third, attack := some attackId,
    attackRecipient := some (.hero third), additionalAttackRecipients := [.hero payer],
    attackLki := captureLki s attackId opponent }
  let otherDefends := link.addDefender firstBlock true false (recipient := some (.hero third))
  let bothDefend := otherDefends.addDefender secondBlock true false (recipient := some (.hero payer))
  let threatened := { s with combat := some { step := .reaction, links := [otherDefends] } }
  let defended := { s with combat := some { step := .reaction, links := [bothDefend] } }
  let noLongerThreatened := { s with
    combat := some { step := .damage, links := [otherDefends] }
    pending := [.priority payer 0, .combatStep .resolution attackId] }
  return (legalActions threatened).contains (action item) && !(legalActions defended).contains (action item) &&
    !(legalActions noLongerThreatened).contains (action item)

private def announcedAttackOnStack : Option Bool := do
  let start := { setup with
    active := some opponent, cards := ⟨[amulet, attack]⟩, pending := [.priority opponent 0] }
  let (s, item) ← placeCard (start.setPool opponent { actionPoints := 1 }) payer .permanent amulet
  let (s, card) ← placeInHand s opponent attack
  let ready ← runActions s [⟨.player opponent, .playCard card⟩, ⟨.player opponent, .pass⟩]
  return (legalActions ready).contains (action item) &&
    !(legalActions (ready.setLife payer 5)).contains (action item)

private def declaredArcanePackets : Option Bool := do
  let (s, item) ← placeCard setup payer .permanent amulet
  let pair (first second : PlayerId) (amount : Nat) :=
    Effect.prim (.arcaneDamageToMany (.pair (.seated first) (.seated second) amount))
  let paired ← addDamageLayer s (pair payer payer 2) (some payer) (some payer)
  let separate ← addDamageLayer s (pair payer opponent 2) (some payer) (some opponent)
  let second ← addDamageLayer s (pair opponent payer 3) (some opponent) (some payer)
  let untargeted ← addDamageLayer s (.prim (.arcaneDamageToMany (.opponents 5))) none
  let condition := Effect.bindNumber ⟨0⟩ (.const 2)
    (.seqL [.prim (.dealDamage .arcane (.seated payer) (.varVal ⟨0⟩)),
      .prim (.dealDamage .generic (.seated payer) (.const 1))])
  let compound ← addDamageLayer s condition (some payer)
  return (legalActions paired).contains (action item) && !(legalActions separate).contains (action item) &&
    (legalActions second).contains (action item) && !(legalActions untargeted).contains (action item) &&
    (legalActions compound).contains (action item)

private def scoursAnnouncedAuras : Option Bool := do
  let aura := WTR.WTR_075
  let start := { setup with cards := ⟨[amulet, aura]⟩ }
  let (s, item) ← placeCard (start.setLife payer 2) payer .permanent amulet
  let ready := createTokens s payer aura.id 2
  let targets := zeroCostAuraTargets ready payer
  let effect := Effect.prim (.arcaneDamageToMany .afterDestroyingDeclaredAuras)
  let threatened ← addDamageLayer ready effect (some payer) (auras := targets)
  let nonlethal ← addDamageLayer ready effect (some payer) (auras := targets.take 1)
  return targets.length == 2 && (legalActions threatened).contains (action item) &&
    !(legalActions nonlethal).contains (action item)

private def damageAmountBeforeReplacement : Option Bool := do
  let (s, item) ← placeCard setup payer .permanent amulet
  let damage ← addSpell s 2 true
  let source ← (damage.zone .stack).head?
  let bonus : ContinuousEffect := {
    id := damage.nextTimestamp, source, controller := opponent, target := .obj source
    op := .addArcaneDamageFromSource 1, duration := .thisTurn, timestamp := ⟨damage.nextTimestamp⟩ }
  let boosted := { damage with activeEffects := [bonus], nextTimestamp := damage.nextTimestamp + 1 }
  let (protectedState, _, _) := execPrim boosted payer item [] (.preventNextDamage .controller (.const 3) .thisTurn)
  return !(legalActions damage).contains (action item) &&
    (legalActions boosted).contains (action item) && (legalActions protectedState).contains (action item)

#guard damageAmountBeforeReplacement == some true
#guard secondaryCombatRecipient == some true
#guard announcedAttackOnStack == some true
#guard declaredArcanePackets == some true
#guard scoursAnnouncedAuras == some true

#guard combatDefenseCountsBeforePrevention == some true

#guard protectsAgainstLethalLayer == some true
#guard whichDamageCounts == some true

end FabTest.EvrAmuletIntervention
