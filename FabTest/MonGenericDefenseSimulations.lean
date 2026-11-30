module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Monarch generic defense and live attack modifiers -/

namespace FabTest.MonGenericDefenseSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) (resources : Nat := 5) (points : Nat := 1) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := points }

private def strike (name : String) (power : Int) (cost : Nat) (defense : Int := 2) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some defense
               cost := some { actionPoints := 1, resources := cost } } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def finishDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

-- MON281–MON283 use the native once-per-turn activation and stack. Supply
-- the discard as part of the cost while the card is an active defender.
private def rallyScenario (power : Int) (pay : Bool) : Option Bool := do
  let prototype := strike "Test defending discard ability" power 2
  let armor := { prototype with front := { prototype.front with abilities :=
    [.activated .instant true {} [] none false
      { body := .grant .self_ (.addDefense (.const 3)) .thisChainLink }] } }
  let enemy := strike "Test attack defended by Rally" 7 0
  let initial := (table [armor, enemy]).setPool opponent { actionPoints := 1 }
  let (holding, source) ← placeInHand initial payer armor
  let (withDiscard, candidate) ← placeInHand holding payer enemy
  let (ready, threat) ← placeInHand { withDiscard with active := some opponent, pending := [.priority opponent 0] }
    opponent enemy
  let passes := passBoth.reverse
  let defending ← runActions ready (⟨.player opponent, .playCard threat⟩ :: (passes ++ passes))
  let blocked ← runActions defending [⟨.player payer, .defendCard source⟩]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let [declared] ← some link.defending | none
  let prepare ← runActions blocked (⟨.player payer, .defendDone⟩ :: passes ++ [⟨.player opponent, .pass⟩])
  let activate : Action := ⟨.player payer, .activateAbility declared 0 none⟩
  let stageActivation (state : GameState) (payment : ObjId) : Option (GameState × List Event) := do
    let link ← state.combat.bind CombatChain.activeLink?
    if !(link.defending.contains declared) || !(state.zone (.player payer .hand)).contains payment then none else
      let (onStack, _) ← applyFrame state activate
      let cost := Frame.run payer declared false [] [.prim (.discardChoice .controller .any (.const 1))]
      (advance 64 { onStack with pending := cost :: onStack.pending } []).toOption
  let (paid, events) ← if pay then stageActivation prepare candidate else some (prepare, [])
  let resolved ← if pay then runActions paid passBoth else some paid
  let damaged ← runActions resolved (if pay then passes else [⟨.player payer, .pass⟩])
  let finalLink ← damaged.combat.bind CombatChain.activeLink?
  return (stageActivation prepare declared).isNone &&
    (stageActivation { prepare with combat := none } candidate).isNone &&
    events.any (fun | .discarded player _ => player == payer | _ => false) == pay &&
    (paid.zone (.player payer .hand)).isEmpty == pay &&
    paid.activatedThisTurn.contains (declared, 0) == pay &&
    (!pay || (!(legalActions paid).contains activate && (stageActivation paid candidate).isNone)) &&
    linkTotalDefense damaged finalLink == (if pay then 5 else 2) &&
    damaged.lifeOf payer == (if pay then 28 else 25)

#guard [6, 5, 4].all fun power => [true, false].all fun accept => rallyScenario power accept == some true

-- MON284–MON289 recalculate power from the number of non-equipment
-- defenders. The same equipment block is present for each boundary.
private def defenderCountScenario (power : Int) (militia : Bool) (count : Nat) : Option Bool := do
  let card := strike "Test defender-count attack" power 2
  let wall := strike "Test non-equipment count" 0 0 1
  let armor : CardDef :=
    { id := ⟨"simulation-excluded-equipment-count"⟩
      front := { name := "Test excluded defense equipment", types := [.equipment], subtypes := [.chest],
                 defense := some 1 } }
  let (holding, source) ← placeInHand (table [card, wall, armor]) payer card
  let (wearing, gear) ← placeCard holding opponent .chest armor
  let (ready, walls) ← (List.range count).foldlM (fun (board, ids) _ => do
    let (next, id) ← placeInHand board opponent wall
    return (next, id :: ids)) (wearing, [])
  let defending ← runActions ready (play source :: (passBoth ++ passBoth))
  let defend (id : ObjId) : Action := ⟨.player opponent, .defendCard id⟩
  let blocked ← runActions defending ((gear :: walls).map defend)
  let link ← blocked.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let number := link.defending.countP fun id =>
    (blocked.characteristics id).any fun c => !c.types.contains .equipment
  let amount := if militia then number else if number < 2 then 1 else 0
  let adjusted := applyChainLinkMod blocked payer live [] (.obj .currentAttack) (.addPower (.const amount)) .thisChainLink
  let current ← adjusted.combat.bind CombatChain.activeLink?
  let hit ← finishDamage adjusted
  return number == count && linkTotalDefense blocked link == count + 1 &&
    linkAttackPower adjusted current == power.toNat + amount &&
    hit.lifeOf opponent == 30 - ((power.toNat + amount - (count + 1) : Nat) : Int)

#guard [6, 5, 4].all fun power => [0, 1, 2, 3].all fun count => defenderCountScenario power false count == some true
#guard [5, 4, 3].all fun power => [0, 1, 2, 3].all fun count => defenderCountScenario power true count == some true

-- MON290–MON292 use the controller's aura on offense and defense.
private def yantiScenario (power : Int) (hasAura defending : Bool) : Option Bool := do
  let card := strike "Test aura-dependent attack or defense" power 0
  let enemy := strike "Test aura scenario attacker" 5 0
  let aura : CardDef :=
    { id := ⟨"simulation-controlling-aura"⟩
      front := { name := "Test relevant aura token", types := [.token], subtypes := [.aura] } }
  let (holding, id) ← placeInHand (table [card, enemy, aura]) payer card
  let (withAura, _) ← placeCard holding (if hasAura then payer else opponent) .permanent aura
  let condition := Condition.zoneCountGe .controller .arena { subtypes := [.aura] } 1
  if defending then
    let funded := withAura.setPool opponent { actionPoints := 1 }
    let prep := { funded with active := some opponent, pending := [.priority opponent 0] }
    let (ready, attacker) ← placeInHand prep opponent enemy
    let steps := passBoth.reverse
    let entering ← runActions ready (⟨.player opponent, .playCard attacker⟩ :: (steps ++ steps))
    let guarded ← runActions entering [⟨.player payer, .defendCard id⟩]
    let original ← guarded.combat.bind CombatChain.activeLink?
    let [source] ← some original.defending | none
    let bonus := evalCondition guarded payer source false condition
    let effect : ContinuousEffect :=
      { id := guarded.nextTimestamp, source, controller := payer, target := .obj source, op := .addDefense 1
        duration := .thisChainLink, timestamp := ⟨guarded.nextTimestamp⟩ }
    let buffed := if bonus then { guarded with activeEffects := effect :: guarded.activeEffects } else guarded
    let hit ← runActions buffed (⟨.player payer, .defendDone⟩ :: (steps ++ steps))
    return bonus == hasAura && hit.lifeOf payer == (if hasAura then 28 else 27)
  else
    let attacking ← runActions withAura (play id :: passBoth)
    let link ← attacking.combat.bind CombatChain.activeLink?
    let source ← link.attack
    let bonus := evalCondition attacking payer source false condition
    let buffed := if bonus then
      applyChainLinkMod attacking payer source [] (.obj .currentAttack) (.addPower (.const 1)) .thisChainLink
      else attacking
    let guardPhase ← runActions buffed passBoth
    let hit ← finishDamage guardPhase
    return bonus == hasAura && hit.lifeOf opponent == 30 - power - (if hasAura then 1 else 0)

#guard [3, 2, 1].all fun power => [true, false].all fun aura => [true, false].all fun defending =>
  yantiScenario power aura defending == some true

-- MON293–MON295 check a strict power comparison against a card in the
-- controller's pitch zone, after the ordinary pitch payment.
private def beltingScenario (base comparison : Int) : Option Bool := do
  let card := strike "Test pitch power attack" base 2
  let resource := strike "Test candidate pitched for the attack" comparison 0
  let fuel := { resource with front := { resource.front with pitch := some 2, color := some .yellow } }
  let decoy := strike "Test opposing high-power pitch" 8 0
  let (holding, source) ← placeInHand (table [card, fuel, decoy] 0) payer card
  let (withPitch, pitch) ← placeInHand holding payer fuel
  let (ready, _) ← placeCard withPitch opponent .pitch decoy
  let owing ← runActions ready [play source]
  let paid ← runActions owing [⟨.player payer, .pitchCard pitch⟩]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let original ← (attacking.characteristics live).bind (·.basePower)
  let qualifies := (attacking.zone (.player payer .pitch)).any fun id =>
    (objEffectivePower attacking id).any fun p => original < p
  let buffed := if qualifies then
    applyChainLinkMod attacking payer live [] (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
    else attacking
  let defending ← runActions buffed passBoth
  let hit ← finishDamage defending
  let resolved ← runActions hit passBoth
  return original == base && qualifies == decide (base < comparison) &&
    (paid.zone (.player payer .pitch)).length == 1 && (paid.poolOf payer).resources == 0 &&
    hit.lifeOf opponent == 30 - base &&
    (resolved.poolOf payer).actionPoints == (if comparison > base then 1 else 0)

#guard [5, 4, 3].all fun base =>
  [base - 1, base, base + 1].all fun comparison => beltingScenario base comparison == some true

end FabTest.MonGenericDefenseSimulations
