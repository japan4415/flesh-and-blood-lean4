module

import FabTest.EleFusionFixtures
import FabCards.ThroughEle
meta import FabTest.EleFusionFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Runeblade Fusion and arcane damage -/

namespace FabTest.EleRunebladeArcaneSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def material (talent : Talent) : CardDef :=
  { id := ⟨"simulation-runeblade-arcane-reveal"⟩
    front := { name := "Test Fusion material", types := [.action], supertypes := [.talent talent] } }

private def arcane (target : PlayerId) (amount : Nat) : Effect :=
  .prim (.dealDamage .arcane (.seated target) (.const amount))

private def act (state : GameState) (source : ObjId) (body : Effect) : Option GameState :=
  ((advance 64 { state with pending := .run payer source false [] [body] :: state.pending } []).toOption).map Prod.fst

private def resolveTrigger (state : GameState) (target : Option PlayerId := none) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id target⟩] ++ passBoth)

private def finish (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

-- ELE070–ELE075 exercise the on-attack trigger and check that actual
-- arcane damage, including an earlier source, enables the first family's
-- Go Again. Preventing the damage preserves the physical attack.
private def arcaneAttack (power : Int) (rites fused prior selfTarget shield : Bool) :
    Option Bool := do
  let target := if selfTarget then payer else opponent
  let cost := if rites then 1 else 0
  let proof := material .lightning
  let card : CardDef :=
    { id := ⟨"simulation-on-attack-arcane"⟩
      front := { name := "Test Fusion attack and arcane trigger", types := [.action], subtypes := [.attack],
                 cost := some { resources := cost, actionPoints := 1 }, power := some power, defense := some 3,
                 abilities := [.triggered .onAttack false none (some .additionalCostPaid)
                   { body := arcane target 1 }] } }
  let (holding, id) ← placeInHand (board [card, proof]) payer card
  let (ready, e) ← placeInHand holding payer proof
  let withHistory ← if prior then act ready e (arcane opponent 1) else some ready
  let shielded := if shield then (execPrim withHistory target e []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1 else withHistory
  let (paid, _) ← playWithFusion shielded payer id [.talent .lightning] true (if fused then [e] else [])
  let advancing ← runActions paid passBoth
  let resolved ← if fused then resolveTrigger advancing else some advancing
  let link ← resolved.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let dealt := resolved.arcaneDamageFrom live
  let gained := rites && (resolved.arcaneDamageThisTurn.any fun d => d.controller == payer && d.amount > 0)
  let buffed := if gained then applyChainLinkMod resolved payer live [] .self_ (.grantKeyword .goAgain) .thisChainLink
    else resolved
  let defending ← runActions buffed passBoth
  let finalLink ← defending.combat.bind CombatChain.activeLink?
  let finished ← finish defending
  let amount := if fused && !shield then 1 else 0
  return advancing.pendingTriggers.length == (if fused then 1 else 0) && link.additionalCostPaid == fused &&
    dealt == amount && (paid.poolOf payer).resources == 4 - cost &&
    defending.lifeOf payer == 30 - (if selfTarget then amount else 0) &&
    defending.lifeOf opponent == 30 - (if prior then 1 else 0) - (if selfTarget then 0 else amount) &&
    gained == (rites && (prior || amount > 0)) && linkHasKeyword defending finalLink .goAgain == gained &&
    finished.lifeOf opponent == defending.lifeOf opponent - power &&
    (finished.poolOf payer).actionPoints == (if gained then 1 else 0)

#guard [4, 3, 2].all fun power => [true, false].all fun rites => [true, false].all fun fused =>
  [true, false].all fun prior => [true, false].all fun self => [true, false].all fun shield =>
    arcaneAttack power rites fused prior self shield == some true

-- ELE088–ELE090 require the reveal before producing the arcane event.
private def arcaneAction (damage : Nat) (fused selfTarget shield : Bool) : Option Bool := do
  let target := if selfTarget then payer else opponent
  let proof := material .lightning
  let body := Effect.ifThen .additionalCostPaid (arcane target damage) .nop
  let card : CardDef :=
    { id := ⟨"simulation-fusion-required-arcane-action"⟩
      front := { name := "Test optional arcane damage action", types := [.action], defense := some 2,
                 cost := some { resources := 1, actionPoints := 1 }, playEffect := some { body } } }
  let (withCard, id) ← placeInHand (board [card, proof]) payer card
  let (ready, e) ← placeInHand withCard payer proof
  let shielded := if shield then (execPrim ready target id []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1 else ready
  let (paid, events) ← playWithFusion shielded payer id [.talent .lightning] true (if fused then [e] else [])
  let layer ← (paid.zone .stack).head?
  let finished ← runActions paid passBoth
  let dealt := if fused then damage - (if shield then 1 else 0) else 0
  return events.contains (.revealed payer e proof.id) == fused &&
    (paid.poolOf payer).resources == 3 && (finished.poolOf payer).actionPoints == 0 &&
    (finished.zone (.player payer .graveyard)).length == 1 && paid.lifeOf target == 30 &&
    finished.arcaneDamageFrom layer == dealt && finished.lifeOf target == 30 - Int.ofNat dealt &&
    finished.lifeOf (if selfTarget then opponent else payer) == 30

#guard [3, 2, 1].all fun damage => [true, false].all fun fused =>
  [true, false].all fun self => [true, false].all fun shield =>
    arcaneAction damage fused self shield == some true

-- ELE076–ELE078 let a non-attack action bypass timing once, including
-- during the attack's response window. Other attack cards do not qualify.
private def instantTiming (power : Int) (fused : Bool) : Option Bool := do
  let filter : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let body := Effect.ifThen .additionalCostPaid
    (.grant (.player .controller) (.nextCardAsInstant filter) .thisTurn) .nop
  let card : CardDef :=
    { id := ⟨"simulation-fusion-instant-permission-attack"⟩
      front := { name := "Test temporary timing option", types := [.action], subtypes := [.attack],
                 cost := some { resources := 1, actionPoints := 1 }, defense := some 3,
                 power := some power, playEffect := some { body } } }
  let payload : CardDef :=
    { id := ⟨"simulation-non-attack-played-during-combat"⟩
      front := { name := "Test non-attack action for the timing option", types := [.action],
                 cost := some { resources := 1, actionPoints := 1 },
                 playEffect := some { body := .prim (.gainLife .controller (.const 1)) } } }
  let reveal := material .lightning
  let (prepared, id) ← placeInHand (board [card, payload, reveal]) payer card
  let (holding, proof) ← placeInHand prepared payer reveal
  let (withExtra, extra) ← placeInHand holding payer card
  let (withFirst, first) ← placeInHand withExtra payer payload
  let (ready, second) ← placeInHand withFirst payer payload
  let (paid, _) ← playWithFusion ready payer id [.talent .lightning] true (if fused then [proof] else [])
  let attacking ← runActions paid passBoth
  let active ← attacking.combat.bind CombatChain.activeLink?
  let action (object : ObjId) : Action := ⟨.player payer, .playCard object true⟩
  let resolved ← if fused then runActions attacking (action first :: passBoth) else some attacking
  let defending ← runActions resolved passBoth
  let finished ← finish defending
  return active.additionalCostPaid == fused &&
    !(legalActions paid).contains (action first) && !(legalActions attacking).contains (action extra) &&
    (legalActions attacking).contains (action first) == fused &&
    !(legalActions resolved).contains (action second) &&
    (resolved.poolOf payer).resources == (if fused then 2 else 3) &&
    (resolved.poolOf payer).actionPoints == 0 &&
    resolved.lifeOf payer == (if fused then 31 else 30) &&
    finished.lifeOf opponent == 30 - power

#guard [5, 4, 3].all fun power => [true, false].all fun fused =>
  instantTiming power fused == some true

-- ELE082–ELE084 combine independent bonuses. Only prior arcane damage
-- to an opposing hero satisfies the damage check.
private def wildwood (power : Int) (fused selfTarget blocked prior : Bool) : Option Bool := do
  let target := if selfTarget then payer else opponent
  let bonus := Effect.grant .self_ (.addPower (.const 2)) .thisChainLink
  let body := Effect.ifThen .additionalCostPaid bonus .nop
  let card : CardDef :=
    { id := ⟨"simulation-arcane-damage-and-fusion-attack"⟩
      front := { name := "Test independently earned combat bonuses", types := [.action], subtypes := [.attack],
                 cost := some { resources := 2, actionPoints := 1 }, power := some power, defense := some 3,
                 playEffect := some { body } } }
  let reveal := material .earth
  let (holding, id) ← placeInHand (board [card, reveal]) payer card
  let (ready, proof) ← placeInHand holding payer reveal
  let prepared := if blocked then (execPrim ready target proof []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1 else ready
  let earlier ← if prior then act prepared proof (arcane target 1) else some prepared
  let (paid, _) ← playWithFusion earlier payer id [.talent .earth] true (if fused then [proof] else [])
  let attacking ← runActions paid passBoth
  let live ← (attacking.combat.bind CombatChain.activeLink?).bind (·.attack)
  let increased ← if attacking.arcaneDamageDealtTo payer opponent > 0 then act attacking live bonus
    else some attacking
  let defending ← runActions increased passBoth
  let link ← defending.combat.bind CombatChain.activeLink?
  let finished ← finish defending
  let expected := power + (if prior && !blocked && !selfTarget then 2 else 0) + (if fused then 2 else 0)
  return link.additionalCostPaid == fused && (paid.poolOf payer).resources == 2 &&
    linkAttackPower defending link == expected.toNat && finished.lifeOf opponent == earlier.lifeOf opponent - expected

#guard [5, 4, 3].all fun power => [true, false].all fun fused => [true, false].all fun self =>
  [true, false].all fun blocked => [true, false].all fun prior =>
    wildwood power fused self blocked prior == some true

-- ELE067–ELE069 award a separate chain-long increment for positive
-- arcane and combat damage from the first attack, including its own power.
private def growth (cardId : String) (power : Int) (fused shield blocked : Bool) : Option Bool := do
  let revealed := material .earth
  let strike ← FabCards.throughEleDB.find? ⟨cardId⟩
  let follow : CardDef :=
    { id := ⟨"simulation-next-chain-attack"⟩
      front := { name := "Test later chain link", types := [.action], subtypes := [.attack],
                 cost := some { actionPoints := 1 }, power := some 2, defense := some 8 } }
  let bench := (board [strike, follow, revealed]).setPool payer { resources := 4, actionPoints := 3 }
  let (holding, id) ← placeInHand bench payer strike
  let (withFused, proof) ← placeInHand holding payer revealed
  let (withFollow, same) ← placeInHand withFused payer follow
  let (withLater, other) ← placeInHand withFollow payer follow
  let (ready, wall) ← placeInHand withLater opponent follow
  let shielded := if shield then (execPrim ready opponent id []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1 else ready
  let (paid, _) ← playSingleFusion shielded payer id proof fused
  let attacking ← runActions paid passBoth
  let arcaneHit ← resolveTrigger attacking (some opponent)
  let first ← arcaneHit.combat.bind CombatChain.activeLink?
  let live ← first.attack
  let arcanePoint := arcaneHit.arcaneDamageFrom live
  let afterArcane ← if fused && !shield then resolveTrigger arcaneHit else some arcaneHit
  let defending ← runActions afterArcane passBoth
  let active ← defending.combat.bind CombatChain.activeLink?
  let defended ← if blocked then runActions defending [⟨.player opponent, .defendCard wall⟩] else some defending
  let damaged ← runActions defended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let actual ← damaged.combat.bind CombatChain.activeLink?
  let lasting ← if fused && !blocked then resolveTrigger damaged else some damaged
  let continuing ← runActions lasting passBoth
  let next ← runActions continuing (⟨.player payer, .playCard same⟩ :: (passBoth ++ passBoth))
  let chain ← next.combat
  let current ← chain.activeLink?
  let complete ← runActions next (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
  let later ← runActions complete (⟨.player payer, .playCard other⟩ :: (passBoth ++ passBoth))
  let laterLink ← later.combat.bind CombatChain.activeLink?
  let total := (if fused && !shield then 1 else 0) + (if fused && !blocked then 1 else 0)
  return arcanePoint == (if shield then 0 else 1) && first.additionalCostPaid == fused &&
    arcaneHit.pendingTriggers.length == (if fused && !shield then 1 else 0) &&
    damaged.pendingTriggers.length == (if fused && !blocked then 1 else 0) &&
    linkAttackPower defending active == power.toNat + (if fused && !shield then 1 else 0) &&
    actual.hit == !blocked && chain.links.length == 2 && linkAttackPower next current == 2 + total &&
    complete.activeEffects.isEmpty && linkAttackPower later laterLink == 2

#guard [("ELE_067_R", 3), ("ELE_068_Y", 2), ("ELE_069_B", 1)].all fun (id, power) => [true, false].all fun fused =>
  [true, false].all fun shield => [true, false].all fun blocked =>
    growth id power fused shield blocked == some true

-- Damage to an ally is a combat hit and follows the same suppression rules as a hero hit.
private def growthAgainstAlly (suppressed : Bool) : Option Bool := do
  let strike ← FabCards.throughEleDB.find? ⟨"ELE_067_R"⟩
  let ally ← FabCards.throughEleDB.find? ⟨"MON_220"⟩
  let earth := material .earth
  let (holding, source) ← placeInHand (board [strike, ally, earth]) payer strike
  let (withFusion, proof) ← placeInHand holding payer earth
  let (ready, target) ← placeCard withFusion opponent .permanent ally
  let shielded := (execPrim ready payer source [] (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1
  let paid ← runActions shielded [⟨.player payer, .playCard source⟩, ⟨.player payer, .pickObjectTarget target⟩,
    ⟨.player payer, .pickMay true⟩, ⟨.player payer, .pickHandCostCard proof⟩]
  let attacking ← runActions paid passBoth
  let afterArcane ← resolveTrigger attacking (some payer)
  let link ← afterArcane.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let prepared := if suppressed then
    applyChainLinkMod afterArcane payer live [] .self_ .suppressHitTriggers .thisChainLink else afterArcane
  let defending ← runActions prepared passBoth
  let damaged ← runActions defending passBoth
  let current ← damaged.combat.bind CombatChain.activeLink?
  let resolved ← if suppressed then some damaged else resolveTrigger damaged
  return current.hit && current.hitTriggersSuppressed == suppressed && current.attackRecipient == some (.ally target) &&
    damaged.lifeOf payer == 30 && damaged.lifeOf opponent == 30 && current.damageDealt == 3 &&
    damaged.pendingTriggers.length == (if suppressed then 0 else 1) &&
    linkAttackPower resolved current == (if suppressed then 3 else 4)

#guard [true, false].all fun suppressed => growthAgainstAlly suppressed == some true

end FabTest.EleRunebladeArcaneSimulations
