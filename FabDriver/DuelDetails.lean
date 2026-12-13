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
  | .setBaseCostRes n => s!"baseCost:{n}"
  | .setBaseIntellect n => s!"baseIntellect:{n}"
  | .addIntellect n => s!"intellect:{n}"
  | .halveBasePowerRoundedUp => "halfPower"
  | .halveBaseDefenseRoundedUp => "halfDefense"
  | .limitActions n => s!"actionsLeft:{n}"
  | .cantDrawCards => "noDraw"
  | .cantPlayFromBanished => "noBanished"
  | .preventDefending => "noDefend"
  | .forbidDefenseReactionCardPlays => "noReaction"
  | .cantUntap => "noUntap"
  | .disableEquipmentActivations => "noEquipment"
  | .nextActionGoAgain => "actionAgain"
  | .nextNonAttackActionGoAgain => "nonAttackAgain"
  | .allowSecondWeaponAttack => "secondAttack"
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
  | .lockPower => "lockPower"
  | .scaleBasePower a b => s!"scalePower:{a}:{b}"
  | .addCostPerRunechant n => s!"runeCost:{n}"
  | .addPowerIfFewerDefenders n d => s!"fewDefenders:{n}:{d}"
  | .combatParticipantPower _ d _ => s!"participantPower:{d}"
  | .denyPhysicalPreventionThisCombatChain => "noPhysicalPrevention"
  | .denyPreventionAtLeast n => s!"noPreventionFrom:{n}"
  | .nextRunechantDamageUnpreventable => "runeUnpreventable"
  | .cantGainOwnOrReactionPower => "noOwnReactionPower"
  | .forbidOpponentWeaponAttacks => "noOpponentWeapons"
  | .onlyPlayFromArsenal => "arsenalOnly"
  | .allowAttackActionDefendFromArsenal => "arsenalDefense"
  | .allowWeaponAttack => "weaponAttack"
  | .allowGraveyardPlay => "graveyardPlay"
  | .allowOneBanishedPlay => "oneBanished"
  | .suppressPhantasm => "noPhantasm"
  | .scheduledExtraTurn => "extraTurn"
  | .skipHeroEndPhaseUntap => "skipUntap"
  | _ => "other"

private def publicCard (s : GameState) (id : ObjId) : String :=
  ((publicLogCard s id).map (·.val)).getD "-"

private def targetCode (s : GameState) : EffectTarget → String
  | .obj id | .playTrackedCard id => "card:" ++ publicCard s id
  | .player p => s!"player:{p.n}"
  | .weaponAttacks id => "weapon:" ++ publicCard s id
  | .nextActionBy p => s!"actionBy:{p.n}"
  | .chainAttacks => "chainAttacks"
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
  | .objects _ => "group"
  | .matching .. | .matchingCard .. | .matchingControlledCard .. | .matchingAllCards ..
  | .matchingOwnedCard .. | .matchingOpposingCards .. => "matching"
  | .cardPlaysBy p .. => s!"playsBy:{p.n}"
  | .nextDefendingHeroPlay .. => "defenderPlay"
  | .nextHeroEndPhase .. => "heroEnd"
  | .attacksTargetingHero .. | .attacksByPlayerTargetingHero .. | .opposingAttacks ..
  | .attackSubtypeOrdinal .. => "attacks"
  | .allFaceUpArsenalAttacks .. => "faceUpArsenal"

private def detail (fields : List String) : String := String.intercalate "\t" ("b" :: fields)

private def arenaRows (s : GameState) (id : ObjId) : List String := Id.run do
  let some obj := s.obj? id | return []
  let some card := publicLogCard s id | return []
  let values := [("plus-one-power", obj.plusPowerCounters), ("minus-one-defense", obj.minusDefenseCounters)] ++
    obj.extraCounters
  let counters := values.filterMap fun (key, n) =>
    if n == 0 || key.contains '\t' || key.contains '\n' then none else
      some (detail ["counter", toString obj.controller.n, toString id.n, card.val, key, toString n])

  let some face := s.objectFace? id | return counters
  unless face.hasType .hero || face.hasType .weapon || face.hasType .equipment do return counters
  let used := s.activatedThisTurn.any (fun entry => entry.1 == id)
  let defense := if face.hasType .equipment then (objEffectiveDefense s id).map clampNonNeg else none
  unless obj.tapped || used || defense.isSome do return counters
  return detail ["gear", toString obj.controller.n, toString id.n, card.val,
    toString obj.tapped, toString used, (defense.map toString).getD "-"] :: counters

/-- Attach nominal effects to the exact public combat object. Replacements and
restrictions can change their contribution, so these are not additional deltas. -/
private def combatContext (s : GameState) (id : ObjId) (attack : Bool) (raw : Int) : List String := Id.run do
  let some card := publicLogCard s id | return []
  let some obj := s.obj? id | return []
  let counts := if attack then
      [("plus-one-power", obj.plusPowerCounters), ("minus-one-power", obj.counterCount .minusOnePower)]
    else [("plus-one-defense", obj.counterCount .plusOneDefense), ("minus-one-defense", obj.minusDefenseCounters)]
  let counters := counts.filterMap fun (key, count) =>
    if count == 0 then none else some (detail ["context", card.val, "counter", key, toString count])
  let effects := s.activeEffects.filterMap fun e => do
    -- Match only explicit object references. Never emit the other members of a group.
    guard (!e.waitsForNextTurn)
    match e.target with
    | .obj target | .playTrackedCard target => guard (target == id)
    | .objects targets => guard (targets.contains id)
    | _ => none
    match e.op with
    | .addPower _ | .subPower _ | .setBasePower _ | .mulPower _ | .divPower _
    | .halveBasePowerRoundedUp | .scaleBasePower .. | .lockPower => guard attack
    | .addDefense _ | .subDefense _ | .setBaseDefense _ | .halveBaseDefenseRoundedUp => guard (!attack)
    | _ => none
    return detail ["context", card.val, "effect", operation e.op, publicCard s e.source]
  let floor := if !attack && raw < 0 then [detail ["context", card.val, "floor", toString raw]] else []
  return counters ++ effects ++ floor

private def combatRows (s : GameState) (link : ChainLink) : List String := Id.run do
  let some id := link.attack | return []
  let power := linkAttackPower s link
  let base := linkBasePower s link
  let effective := ((objEffectivePower s id).map toString).getD "-"
  let attack := detail ["attack", publicCard s id, toString base, effective, toString power] ::
    combatContext s id true power
  let defenders := link.defending.flatMap fun card =>
    let base := (s.characteristics card).bind (·.baseDefense)
    let effective := objEffectiveDefense s card
    let raw := cardDefenseOnLink s link card
    detail ["defend", publicCard s card, (base.map toString).getD "-",
      (effective.map toString).getD "-", toString (clampNonNeg raw)] ::
      combatContext s card false raw
  let total := detail ["total", toString link.defenseBonus, toString (linkTotalDefense s link)]
  let fixed := ((link.attackSource.or link.attack).bind s.characteristics).map (·.fixedCombatValues)
  if fixed.getD link.fixedCombatValuesAtEntry then return attack ++ [total] ++ defenders
  let before := linkAttackPowerWithGoAgain s link false
  let again := linkPowerConditionalGoAgain s link (fun _ => before) &&
    !linkHasKeywordBeforePowerComparison s link .goAgain
  let changes := linkContinuousPowerChanges s link ++ linkConditionalPowerChanges s link again ++
    (linkAttackPowerDetails s link again).2
  let sources := changes.filterMap fun (key, raw) =>
    let delta := linkPowerAfterReplacements s link key raw
    if delta == 0 then none else some (detail ["source", publicCard s key.1, toString delta])
  return attack ++ [total] ++ defenders ++ sources

/-- Shared current-state projection. Unavailable sources and targets carry no object IDs.
Only public arena objects expose identities for matching the displayed cards. -/
public def duelDetails (s : GameState) : List String :=
  if s.phase == .setup then [] else
  let effects := s.activeEffects.map fun e =>
    detail ["effect", toString e.controller.n, publicCard s e.source, targetCode s e.target,
      operation e.op, durationCode e.duration, toString e.waitsForNextTurn, toString e.usesRemaining]
  let objects := ((activationArenaZones s).flatMap s.zone).eraseDups
  let combat := (s.combat.bind CombatChain.activeLink?).toList.flatMap (combatRows s)
  combat ++ effects ++ objects.flatMap (arenaRows s)

/-- One blocking condition for an ordinary play, only after all legal play modes
have been ruled out. Never expose an effect source or a hidden target. -/
private def playBlock (s : GameState) (p : PlayerId) (id : ObjId) : String := Id.run do
  if s.isFrozen id then return "frozen"
  if opposingAnnouncementsProhibited s p || ownedCardAnnouncementDenied s p id then return "announcement"
  let some card := s.baseCardDefOf? id | return "restricted"
  if card.splitRight.isSome then return "restricted"
  let face := card.front
  if face.hasSubtype .arrow then return "arrow"
  if face.playRequirement.any (· == .arsenalOnly) then return "arsenal"
  if face.playRequirement.any (· == .outsideHand) then return "outsideHand"
  if face.cost.any (s.prohibitsPitchOrPlayCost p) then return "cost"
  if face.hasType .instant then return "restricted"
  if face.hasType .action then
    if !s.canTakeAction p then return "limit"
    if s.active != some p then return "turn"
    if s.phase != .actionPhase then return "phase"
    if !(s.zone .stack).isEmpty then return "stack"
    if s.combat.any (·.step != .resolution) then return "chain"
    if (s.poolOf p).actionPoints == 0 then return "points"
  if (face.hasType .attackReaction || face.hasType .defenseReaction) &&
      !s.combat.any (·.step == .reaction) then return "reaction"
  return "restricted"

private def defenseBlock (s : GameState) (id : ObjId) : String := Id.run do
  let some link := s.combat.bind CombatChain.activeLink? | return "restricted"
  let some face := s.objectFace? id | return "restricted"
  if face.hasType .defenseReaction then return "reaction"
  if face.defense.isNone then return "noDefense"
  if link.handDefenseForbiddenAtDeclaration then return "hand"
  if linkHasKeyword s link .dominate && !link.defendingFromHand.isEmpty then return "dominate"
  if face.hasType .action && linkHasKeyword s link .overpower && link.defendedActionCount > 0 then
    return "overpower"
  return "restricted"

/-- Private decision rows belong only to the acting seat. Keep them separate from
the public log and combat details. The supplied legal actions decide availability. -/
public def handDecisions (s : GameState) (p : PlayerId) (actions : List Action) : List String := Id.run do
  if s.result.isSome || s.phase == .setup then return []
  let (actor, kind) ← match s.pending with
    | .priority who _ :: _ => pure (who, "play")
    | .defendPick who :: _ => pure (who, "defend")
    | .choosePitch who .. :: _ | .choosePreventionPitch who :: _ => pure (who, "pitch")
    | _ => return []
  if actor != p then return []
  return (s.zone (.player p .hand)).map fun id =>
    let allowed := actions.any fun a => a.actor == .player p && match a.kind with
      | .playCard obj .. => kind == "play" && obj == id
      | .defendCard obj => kind == "defend" && obj == id
      | .pitchCard obj => kind == "pitch" && obj == id
      | _ => false
    let reason := if allowed then "allowed" else match kind with
      | "play" => playBlock s p id
      | "defend" => defenseBlock s id
      | _ => if !canPitchCard s p id then "pitchRule" else "payment"
    String.intercalate "\t" ["h", toString id.n, kind, reason]

end FabDriver
