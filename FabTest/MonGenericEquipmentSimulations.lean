module

import FabTest.CruSimulationFixtures
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import FabCards.MON

/-! # Monarch generic equipment timing and costs -/

namespace FabTest.MonGenericEquipmentSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  (start.setLife payer 30).setLife opponent 30

private def gear (name : String) (tag : Subtype) (abilities : List Ability := []) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.equipment], subtypes := [tag], defense := some 0, abilities } }

private def strike (name : String) (power : Int) (again : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some 2
               cost := some { actionPoints := 1 }, keywords := if again then [.goAgain] else [] } }

private def runEffect (s : GameState) (player : PlayerId) (source : ObjId) (effects : List Effect) :
    Option (GameState × List Event) :=
  (advance 64 { s with pending := .run player source false [] effects :: s.pending } []).toOption

-- MON238 credits a positive physical damage event either dealt or received.
-- The instant can be activated even when another player is taking the turn.
private def brocadeScenario (fromPayer physical prevented : Bool) : Option Bool := do
  let chest := FabCards.MON.MON_238
  let base := (table [chest]).setPool payer { actionPoints := 1 }
  let (ready, source) ← placeCard base payer .chest chest
  let sourcePlayer := if fromPayer then payer else opponent
  let targetPlayer := if fromPayer then opponent else payer
  let staged := { ready with active := some sourcePlayer }
  let kind := if physical then DamageKind.physical else .arcane
  let shielded := if prevented then
    (execPrim staged targetPlayer source [] (.preventDamageOnce .controller (.const 1))).1 else staged
  let (damaged, es) ← runEffect shielded sourcePlayer source
    [.prim (.dealDamage kind (.seated targetPlayer) (.const 1))]
  let qualifies := es.any fun
    | .damageDealt target .physical amount => amount > 0 && (target == payer || sourcePlayer == payer)
    | _ => false
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let (afterCleanup, _) ← microStep { damaged with pending := [.endTurnCleanup sourcePlayer] }
  let paid ← if qualifies then runActions damaged [activate] else some damaged
  let resolved ← if qualifies then runActions paid passBoth else some paid
  return qualifies == (physical && !prevented) && (legalActions damaged).contains activate == qualifies &&
    !(legalActions { afterCleanup with pending := [.priority payer 0] }).contains activate &&
    (paid.poolOf payer).resources == 0 &&
    (resolved.poolOf payer).actionPoints == 1 &&
    (resolved.poolOf payer).resources == (if qualifies then 1 else 0) &&
    (resolved.zone (.player payer .chest)).isEmpty == qualifies &&
    (resolved.zone (.player payer .graveyard)).length == (if qualifies then 1 else 0)

#guard [true, false].all fun source => [true, false].all fun physical => [true, false].all fun prevented =>
  brocadeScenario source physical prevented == some true

-- MON239 uses the base-power threshold for each attacking card this turn.
-- Weapon attacks and higher-base-power attacks receive nothing.
private def hammerersScenario : Option Bool := do
  let gloves := FabCards.MON.MON_239
  let small := strike "Test threshold attack" 3 true
  let big := strike "Test above-threshold attack" 4 true
  let weapon : CardDef :=
    { id := ⟨"simulation-low-power-weapon"⟩
      front := { name := "Test excluded low-power weapon", types := [.weapon], subtypes := [.sword, .oneHanded],
                 power := some 2, abilities := [.activated .action true {} [] none true { body := .prim .weaponAttack }] } }
  let (equipped, source) ← placeCard ((table [gloves, small, big, weapon]).setPool payer
    { actionPoints := 4 }) payer .arms gloves
  let (withWeapon, weaponId) ← placeCard equipped payer .weapon weapon
  let (holding, first) ← placeInHand withWeapon payer small
  let (withSecond, second) ← placeInHand holding payer big
  let (ready, third) ← placeInHand withSecond payer small
  let used ← runActions ready [⟨.player payer, .activateAbility source 0 none⟩]
  let resolved ← runActions used passBoth
  let idlePower := (resolved.characteristics first).bind (·.power)
  let readAttack (state : GameState) (start : Action) : Option (GameState × Nat) := do
    let defending ← runActions state (start :: (passBoth ++ passBoth))
    let link ← defending.combat.bind CombatChain.activeLink?
    let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
    let next ← runActions hit passBoth
    return (next, linkAttackPower defending link)
  let (one, firstPower) ← readAttack resolved ⟨.player payer, .playCard first⟩
  let (two, secondPower) ← readAttack one ⟨.player payer, .playCard second⟩
  let defendingBig ← runActions one (⟨.player payer, .playCard second⟩ :: (passBoth ++ passBoth))
  let bigLink ← defendingBig.combat.bind CombatChain.activeLink?
  let bigId ← bigLink.attack
  let reduce : ContinuousEffect := {
    id := defendingBig.nextTimestamp
    source := bigId
    controller := payer
    target := .obj bigId
    op := .setBasePower 2
    timestamp := ⟨defendingBig.nextTimestamp⟩ }
  let reduced := { defendingBig with activeEffects := reduce :: defendingBig.activeEffects }
  let (three, swordPower) ← readAttack two ⟨.player payer, .attackWeapon weaponId⟩
  let (four, thirdPower) ← readAttack three ⟨.player payer, .playCard third⟩
  let later ← readAttack (three.expireEffects .thisTurn) ⟨.player payer, .playCard third⟩
  return idlePower == some 3 && (used.zone (.player payer .arms)).isEmpty &&
    (used.poolOf payer).actionPoints == 3 &&
    (resolved.poolOf payer).actionPoints == 4 &&
    linkAttackPower reduced bigLink == 3 &&
    [firstPower, secondPower, swordPower, thirdPower, later.2] == [4, 4, 2, 4, 3] &&
    four.lifeOf opponent == 16

#guard hammerersScenario == some true

-- MON240 pays three resources and one action point before the layer grants two.
private def skippersScenario : Option Bool := do
  let legs := gear "Test action-point equipment" .legs
    [.activated .action false { resources := 3 } [{ cost := .destroySelf }] none false
      { body := .prim (.gainAP .controller (.const 2)) }]
  let (ready, source) ← placeCard ((table [legs]).setPool payer { resources := 3, actionPoints := 1 }) payer .legs legs
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let noResources := ready.setPool payer { resources := 2, actionPoints := 1 }
  let noPoint := ready.setPool payer { resources := 3 }
  let paid ← runActions ready [activate]
  let resolved ← runActions paid passBoth
  return !(legalActions noResources).contains activate && !(legalActions noPoint).contains activate &&
    (paid.zone (.player payer .legs)).isEmpty && (paid.zone (.player payer .graveyard)).length == 1 &&
    (paid.poolOf payer).actionPoints == 0 && (paid.poolOf payer).resources == 0 &&
    (resolved.poolOf payer).actionPoints == 2 && (resolved.poolOf payer).resources == 0 &&
    !(legalActions resolved).contains activate

#guard skippersScenario == some true

-- MON241–MON244 use the identical choice in four slots. The paid defense
-- remains through resolution, and destruction occurs at combat close.
private def ironhideScenario (tag : Subtype) (slot : ZoneKind) (accept funded : Bool) : Option Bool := do
  let armor := gear "Test optional armor payment" tag
  let attack := strike "Test ironhide attacker" 4
  let initial := ((table [armor, attack]).setPool payer { resources := if funded then 1 else 0 }).setPool
    opponent { actionPoints := 1 }
  let (equipped, source) ← placeCard { initial with active := some opponent, pending := [.priority opponent 0] }
    payer slot armor
  let (ready, threat) ← placeInHand equipped opponent attack
  let turns := passBoth.reverse
  let defending ← runActions ready (⟨.player opponent, .playCard threat⟩ :: (turns ++ turns))
  let defended ← runActions defending [⟨.player payer, .defendCard source⟩]
  let link ← defended.combat.bind CombatChain.activeLink?
  let paid ← if accept && funded then spendAssetCost defended payer { resources := 1 } else some defended
  let paidArmor := accept && funded
  let boost : ContinuousEffect :=
    { id := paid.nextTimestamp, source, controller := payer, target := .obj source,
      op := .addDefense 2, duration := .thisCombatChain, timestamp := ⟨paid.nextTimestamp⟩ }
  let enhanced := if paidArmor then { paid with activeEffects := boost :: paid.activeEffects } else paid
  let afterDamage ← runActions enhanced (⟨.player payer, .defendDone⟩ :: (turns ++ turns))
  let resolved ← runActions afterDamage turns
  let destruction := if paidArmor then [Effect.prim (.destroy .self_)] else []
  let (closed, _) ← runEffect resolved payer source (destruction ++ [.prim .closeCombatChain])
  return link.defending.contains source && (paid.poolOf payer).resources == (if funded && !accept then 1 else 0) &&
    (enhanced.characteristics source).any (·.defense == some (if paidArmor then 2 else 0)) &&
    afterDamage.lifeOf payer == (if paidArmor then 28 else 26) &&
    (resolved.locate source) == some .combatChain && closed.combat.isNone &&
    (closed.zone (.player payer slot)).isEmpty == paidArmor &&
    (closed.zone (.player payer .graveyard)).length == (if paidArmor then 1 else 0)

#guard
  ([(.head, .head), (.chest, .chest), (.arms, .arms), (.legs, .legs)] : List (Subtype × ZoneKind)).all
    fun (tag, slot) => [true, false].all fun accept => [true, false].all fun funded =>
      ironhideScenario tag slot accept funded == some true

end FabTest.MonGenericEquipmentSimulations
