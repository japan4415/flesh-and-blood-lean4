module

public import FabDriver.DuelLog

/-! Public combat values and current effects for interactive sessions. -/

namespace FabDriver
open Fab

private def durationCode : Duration → String
  | .thisChainLink => "link"
  | .thisCombatChain => "chain"
  | .thisTurn => "turn"
  | .thisActionPhase => "action"
  | .nextActionPhase => "nextAction"
  | .nextEndPhase => "nextEnd"
  | .untilStartOfNextTurn => "nextStart"
  | .untilEndOfNextTurn => "nextTurnEnd"
  | .whileSourceInArena => "arena"
  | .permanent => "permanent"

private def operation : EffectOp → String
  | .addPower n => s!"power:{n}"
  | .subPower n => s!"power:-{n}"
  | .addDefense n => s!"defense:{n}"
  | .subDefense n => s!"defense:-{n}"
  | .addCostRes n => s!"cost:{n}"
  | .subCostRes n => s!"cost:-{n}"
  | .setBasePower n => s!"basePower:{n}"
  | .setBaseDefense n => s!"baseDefense:{n}"
  | .mulPower n => s!"multiply:{n}"
  | .divPower n => s!"divide:{n}"
  | .grantKeyword .goAgain => "goAgain"
  | .grantKeyword .dominate => "dominate"
  | .grantKeyword .overpower => "overpower"
  | .loseAllAbilities => "noAbilities"
  | .cantGainAttackActionPower => "noPower"
  | .cantGainDefense => "noDefense"
  | .cantGainGoAgain => "noGoAgain"
  | .cantGainLife => "noLife"
  | .freeze => "freeze"
  | _ => "other"

private def publicCard (s : GameState) (id : ObjId) : String :=
  ((publicLogCard s id).map (·.val)).getD "-"

private def targetCode (s : GameState) : EffectTarget → String
  | .obj id | .playTrackedCard id => "card:" ++ publicCard s id
  | .player p => s!"player:{p.n}"
  | .weaponAttacks id => "weapon:" ++ publicCard s id
  | .nextAttackBy p => s!"nextBy:{p.n}"
  | .nextAttackCard _ true => "arsenal"
  | .nextAttackCard .. => "nextCard"
  | .nextAttack .. | .nextAttackWithCost .. | .nextAttackTargetingHeroClass .. => "nextAttack"
  | .nextWeaponAttack .. => "nextWeapon"
  | .nextPermanentAttack .. => "nextPermanent"
  | .nextDefend .. | .nextMatchingDefender .. | .nextDefendGroup .. | .nextDefendObject .. => "nextDefend"
  | .allAttacks .. | .liveAttacks .. | .attackingCards .. => "attacks"
  | .attackDefenders .. | .matchingDefenders .. | .controlledDefenders .. => "defenders"
  | .playerAttacks p => s!"attacksBy:{p.n}"
  | .allHeroes => "heroes"
  | _ => "other"

private def detail (fields : List String) : String := String.intercalate "\t" ("b" :: fields)

private def counters (s : GameState) (id : ObjId) : List String := Id.run do
  let some obj := s.obj? id | return []
  let some card := publicLogCard s id | return []
  let values := [("plus-one-power", obj.plusPowerCounters), ("minus-one-defense", obj.minusDefenseCounters)] ++
    obj.extraCounters
  return values.filterMap fun (key, n) =>
    if n == 0 || key.contains '\t' || key.contains '\n' then none else
      some (detail ["counter", toString obj.controller.n, toString id.n, card.val, key, toString n])

private def combatRows (s : GameState) (link : ChainLink) : List String := Id.run do
  let some id := link.attack | return []
  let power := linkAttackPower s link
  let base := linkBasePower s link
  let effective := ((objEffectivePower s id).map toString).getD "-"
  let attack := detail ["attack", publicCard s id, toString base, effective, toString power]
  let defenders := link.defending.map fun card =>
    let base := (s.characteristics card).bind (·.baseDefense)
    let effective := objEffectiveDefense s card
    detail ["defend", publicCard s card, (base.map toString).getD "-",
      (effective.map toString).getD "-", toString (clampNonNeg (cardDefenseOnLink s link card))]
  let total := detail ["total", toString link.defenseBonus, toString (linkTotalDefense s link)]
  let fixed := ((link.attackSource.or link.attack).bind s.characteristics).map (·.fixedCombatValues)
  if fixed.getD link.fixedCombatValuesAtEntry then return [attack, total] ++ defenders
  let before := linkAttackPowerWithGoAgain s link false
  let again := linkPowerConditionalGoAgain s link (fun _ => before) &&
    !linkHasKeywordBeforePowerComparison s link .goAgain
  let changes := linkContinuousPowerChanges s link ++ linkConditionalPowerChanges s link again ++
    (linkAttackPowerDetails s link again).2
  let sources := changes.filterMap fun (key, raw) =>
    let delta := linkPowerAfterReplacements s link key raw
    if delta == 0 then none else some (detail ["source", publicCard s key.1, toString delta])
  return [attack, total] ++ defenders ++ sources

/-- Shared current-state projection. Unavailable sources and targets carry no object IDs.
Only public arena objects expose counter identities for matching the displayed cards. -/
public def duelDetails (s : GameState) : List String :=
  if s.phase == .setup then [] else
  let effects := s.activeEffects.map fun e =>
    detail ["effect", toString e.controller.n, publicCard s e.source, targetCode s e.target,
      operation e.op, durationCode e.duration, toString e.waitsForNextTurn, toString e.usesRemaining]
  let objects := ((activationArenaZones s).flatMap s.zone).eraseDups
  let combat := (s.combat.bind CombatChain.activeLink?).toList.flatMap (combatRows s)
  combat ++ effects ++ objects.flatMap (counters s)

end FabDriver
