module

public import Fab.Spec.Legal

/-!
# The engine (`step`, `advance`, `legalActions`)

`step` checks `Legal`, applies the action, and runs `advance` through automatic work frames up
to `fuel` steps (design.md §6.1). `legalActions` constructively enumerates every legal player
action from the board state (design.md §6.3).
-/

@[expose] public section

namespace Fab

/-- Why `step` failed (design.md §6.1). -/
inductive RuleError where
  /-- The submitted `Action` does not satisfy `Legal`. -/
  | illegal
  /-- Automatic work did not reach a decision frame or game end within `fuel` steps. -/
  | fuelExhausted
  /-- Internal invariant violation (proved impossible under `WF ∧ OwnerOk` by I4). -/
  | internal (msg : String)
deriving DecidableEq, Repr

/-- The effective and base values of a card's power and defense (CR 2.0.3b). -/
def combatStatValues (s : GameState) (id : ObjId) : Option (Int × Int) × Option (Int × Int) :=
  match s.characteristics id with
  | none => (none, none)
  | some chars =>
    let active := s.combat.bind CombatChain.activeLink?
    let attacking := active.filter (fun link => link.attack == some id || link.attackSource == some id)
    let defending := s.combat.bind fun chain => chain.links.find? (·.defending.contains id)
    let power := attacking.map (fun link => Int.ofNat (linkAttackPower s link))
    let stackBonus := ((s.layerMeta.get? id.n).map (·.attackPowerBonus)).getD 0
    let powerValues := do
      let base ← chars.basePower
      let effective ← power.or (chars.power.map (· + stackBonus))
      some (max 0 effective, base)
    let defenseValues := do
      let base ← chars.baseDefense
      let effective ← (defending.map (fun link => cardDefenseOnLink s link id)).or chars.defense
      some (max 0 effective, base)
    (powerValues, defenseValues)

/-- Whether an installed weapon or one of its attacks currently has Go Again. -/
def liveWeaponGoAgain (s : GameState) (weapon : ObjId) : Bool :=
  (s.characteristics weapon).any (fun chars =>
    chars.keywords.contains .goAgain || (weaponStaticModifiers s weapon chars).contains (.grantKeyword .goAgain)) ||
  s.combat.any (fun chain => chain.links.any fun link =>
    link.attackSource == some weapon && linkAttackExists s link && linkHasKeyword s link .goAgain) ||
  (s.zone .stack).any fun layer =>
    isAttackLayer s layer && (s.obj? layer).any (fun obj =>
      match obj.kind with
      | .attackProxy source _ => source == weapon
      | _ => false) &&
      (s.layerMeta.get? layer.n).any (·.attackKeywords.contains .goAgain)

/-- Distinguish an effect granting Go Again from a weapon entering with it already printed. -/
def weaponHasBaseGoAgain (s : GameState) (weapon : ObjId) : Bool :=
  (s.objectFace? weapon).any fun face =>
    face.keywords.contains .goAgain || face.abilities.any fun
      | .static_ none scope (.grantKeyword .goAgain) => scope.isSelf
      | _ => false

/-- Record chained Go Again gains, including weapons whose conditional Go Again just became true. -/
def recordWeaponGoAgainGains (candidates : List ObjId) : Nat → GameState → List ObjId
  | 0, after => after.weaponsGainedGoAgainThisTurn
  | fuel + 1, after =>
    let gains := candidates.filter fun id =>
      !after.weaponsGainedGoAgainThisTurn.contains id && liveWeaponGoAgain after id
    match gains with
    | [] => after.weaponsGainedGoAgainThisTurn
    | _ => recordWeaponGoAgainGains candidates fuel
        { after with weaponsGainedGoAgainThisTurn := gains ++ after.weaponsGainedGoAgainThisTurn }

/-- Bind an exact one-power gain in the Reaction Step to the attack that received it. -/
def reactionPowerGainTriggers (before after : GameState) : List (PendingTrigger × Bool) :=
  let result : Option (List (PendingTrigger × Bool)) := do
    let earlier ← before.combat.filter (fun (chain : CombatChain) => chain.step == .reaction)
    let current ← after.combat.filter (fun (chain : CombatChain) => chain.step == .reaction)
    let previous ← earlier.activeLink?
    let link ← current.activeLink?
    let attack ← link.attack
    if previous.linkId != link.linkId || previous.attack != some attack || !(after.zone .combatChain).contains attack then
      none
    else
      let controller := ((after.characteristics attack).map DerivedChars.controller).getD link.attacker
      let triggers := installedCardTriggers after controller (· == Trigger.onControlledAttackGainsOnePowerInReaction)
      if triggers.isEmpty || linkAttackPower after link != linkAttackPower before previous + 1 then none
      else some (triggers.map fun (trigger, once) =>
        (({ trigger with effect := trigger.effect.bindPlayedAttack attack } : PendingTrigger), once))
  result.getD []

/-- Insert a trigger flush at the next priority or automatic layer window in this continuation. -/
def flushAtNextPriority : List Frame → List Frame
  | [] => []
  | pending@(.flushTriggers :: _) => pending
  | pending@(.priority _ _ :: _) | pending@(.resolveStack :: _) => .flushTriggers :: pending
  | frame :: rest => frame :: flushAtNextPriority rest

/-- Stack newly queued triggers before opening priority or continuing automatic layer resolution. -/
def flushQueuedBeforePriority (before after : GameState) : List Frame :=
  if before.pendingTriggers.length < after.pendingTriggers.length then flushAtNextPriority after.pending
  else after.pending

/-- Observe the first positive damage received by an opponent after each watcher was registered. -/
def consumeFirstOpposingHeroDamage (s : GameState) (events : List Event) :
    List DelayedTrigger × List (PendingTrigger × Bool) :=
  let affected := events.filterMap fun
    | .damageDealt hero _ amount => if amount > 0 then some hero else none
    | _ => none
  let watched := fun (trigger : DelayedTrigger) =>
    if trigger.watch != .heroDamageThisTurn .firstOpposing s.turn then none
    else affected.find? (· != trigger.controller)
  let ready := s.delayedTriggers.filterMap fun trigger => do
    let hero ← watched trigger
    let pending : PendingTrigger := {
      id := trigger.id
      source := trigger.source
      controller := trigger.controller
      sourceLki := trigger.sourceLki.getD (captureLki s trigger.source trigger.controller)
      effect := trigger.effect.bindDefendingHero hero }
    some (pending, false)
  (s.delayedTriggers.filter (fun trigger => (watched trigger).isNone), ready)

/-- Collect lethal-damage triggers before a defeated owner loses their cards (CR 1.10.2). -/
def lethalDamageTriggers (before after : GameState) (events : List Event) : List (PendingTrigger × Bool) :=
  if after.result.isSome then [] else
  let survivors := livingPlayers after
  events.flatMap fun
    | .heroDealtLethalDamage dealer _ =>
      if !survivors.contains dealer then [] else
      survivors.flatMap fun player =>
        (installedCardTriggers before player (· == .onHeroDealsLethalDamage)).map fun (trigger, once) =>
          ({ trigger with effect := trigger.effect.bindAttackingHero dealer }, once)
    | _ => []

/-- Determine who destroyed an object via an instruction or its committed cost. -/
def destructionActor (s : GameState) : Option PlayerId :=
  match s.pending with
  | .run _ _ _ _ (.finishDestroyPermanentChoice _ _ _ _ _ destroyer :: _) :: _ => some destroyer
  | .run _ _ _ _ (.payDestroyedPermanents player _ _ _ _ :: _) :: _ => some player
  | .run ctrl _ _ _ (.prim (.dealDamage _ target _) :: _) :: _
  | .run ctrl _ _ _ (.prim (.arcaneDamageToMany (.runechant target)) :: _) :: _ =>
    some (evalPlayerRef s ctrl target)
  | .arcaneDamage affected _ damage _ _ :: _ =>
    let shatter := s.activeEffects.findSome? fun effect =>
      if damage.usedIds.contains effect.id then weaponShatterController? s effect else none
    shatter.or (some affected)
  | .combatStep .damage _ :: _ => (s.combat.bind CombatChain.activeLink?).map (·.defender)
  | .run ctrl .. :: _ => some ctrl
  | .playPayCost player .. :: _ | .choosePermanentCost player .. :: _
  | .chooseShuffleCards player .. :: _ | .chooseDieReroll player .. :: _ => some player
  | _ => none

/-- Track the first destruction performed by this player, even before an observer enters the arena. -/
def recordAttributedDestructions (before after : GameState) (events : List Event) :
    List (PlayerId × CardFace) × List (PendingTrigger × Bool) :=
  let history := before.destroyedCardsByPlayerThisTurn
  let current := after.destroyedCardsByPlayerThisTurn
  let credited := current.take (current.length - history.length)
  let possible := match destructionActor before with
    | none => []
    | some player =>
      (events.filterMap (destroyedArenaCard? before)).map fun (_, face) => (player, face)
  let uncredited := credited.foldl List.erase possible
  let added := credited.reverse ++ uncredited
  let (_, triggers) := added.foldl (fun (seen, pending) (player, destroyed) =>
    let triggers := installedCardTriggers before player fun
      | .onFirstDestroyedByController filter =>
        cardFaceMatches filter destroyed &&
          !seen.any (fun (actor, card) => actor == player && cardFaceMatches filter card)
      | _ => false
    ((player, destroyed) :: seen, pending ++ triggers)) (history, [])
  let observers := match destructionActor before with
    | none => []
    | some player =>
      (events.filterMap (destroyedArenaCard? before)).flatMap fun (controller, _) =>
        if controller == player then [] else
          (livingPlayers before).filter (· != player) |>.flatMap fun observer =>
            installedCardTriggers before observer (· == .onOtherHeroDestroysNotOwned)
  (uncredited.reverse ++ current, triggers ++ observers)

/-- Evaluate conditional Go Again exactly as for attack power. -/
def conditionalGoAgainForPower (s : GameState) (link : ChainLink) : Bool :=
  linkPowerConditionalGoAgain s link (fun _ => linkAttackPowerWithGoAgain s link false) &&
    !linkHasKeywordBeforePowerComparison s link .goAgain

/-- Power-dependent gains become applicable only after the underlying effects settle. -/
def dependentPowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  (linkAttackPowerDetails s link (conditionalGoAgainForPower s link)).2

/-- Collect conditional link modifiers using the same Go Again decision as the power evaluator. -/
def livePowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  let conditionalGoAgain := conditionalGoAgainForPower s link
  let selfWeapon := link.attack.toList.flatMap fun attack =>
    match (s.obj? attack).map Object.kind with
    | some (.attackProxy source (some _)) =>
      let chars := attackProxySourceCharacteristics s attack source (attackPowerRestriction s attack).toList
      chars.toList.flatMap (weaponSelfPowerChanges s source)
    | _ => []
  linkContinuousPowerChanges s link ++ linkConditionalPowerChanges s link conditionalGoAgain ++ selfWeapon ++
    linkCardCombatPowerChanges s link ++ (linkAttackPowerDetails s link conditionalGoAgain).2

/-- Observe a weapon attack through its source while keeping history on the attack object. -/
def continuousAttackCharacters (s : GameState) (attack : ObjId) : Option DerivedChars :=
  match (s.obj? attack).map Object.kind with
  | some (.attackProxy source (some _)) =>
    attackProxyPowerCharacteristics s attack source (attackPowerRestriction s attack).toList
  | _ => s.characteristics attack

/-- Observe stage-eight effects and the independent live modifiers evaluated by combat. -/
def continuousPowerGainsOnLink (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  let chars := link.attack.bind (continuousAttackCharacters s)
  let stages := (chars.map (·.continuousPowerGains)).getD []
  stages ++ (livePowerChanges s link).filterMap fun (key, raw) =>
    let gain := linkContinuousPowerWithBonus s link key raw
    if gain ≤ 0 then none else some (key, gain)

/-- A weapon's own changes are reflected by its attack without applying a gain to the attack. -/
def reflectedWeaponPowerGains (s : GameState) (weapon : Option ObjId) : List ContinuousPowerGainKey :=
  let keys : Option (List ContinuousPowerGainKey) := do
    let source ← weapon
    let chars ← s.characteristics source
    if !chars.types.contains .weapon then none else
    let printed := (weaponStaticModifierEntries s source chars).filterMap fun (key, modifier) =>
      match modifier with
      | ContinuousMod.addPower _ | ContinuousMod.addPowerAboveBase _ => some key
      | _ => none
    some (chars.continuousPowerGains.map Prod.fst ++ printed)
  keys.getD []

/-- Read the raw amount of each live positive gain before its replacement bonus. -/
def rawContinuousPowerChanges (s : GameState) (id : ObjId) : List (ContinuousPowerGainKey × Int) :=
  let stages := ((continuousAttackCharacters s id).map fun chars =>
    chars.continuousPowerGains.map fun (key, gain) =>
      (key, gain - (chars.observedContinuousPowerBonuses.lookup key).getD 0)).getD []
  let link := s.combat.bind fun chain => chain.links.find? (fun link => link.attack == some id)
  stages ++ link.toList.flatMap (livePowerChanges s) |>.filter (fun (_, amount) => amount > 0)

/-- Whether a live attack can require a choice before its next increase takes effect. -/
def hasContinuousAttackPowerReplacements (s : GameState) (link : ChainLink) : Bool :=
  !link.pendingPowerGainReductions.isEmpty ||
    !(activeAttackPowerReplacements s.activeEffects).isEmpty

/-- Read an attack's earlier gain history under its current combat-chain identity. -/
def priorStackPowerGains (before after : GameState) (origins : List (ObjId × ObjId)) (attack : ObjId)
    (gains : ObjId → List (ContinuousPowerGainKey × Int)) : List (ContinuousPowerGainKey × Int) :=
  let origin := (origins.lookup attack).getD attack
  let previous := gains origin
  if origin == attack then previous else
    match after.obj? attack with
    | none => previous
    | some obj => previous.map fun (key, amount) =>
      (chainAttackPowerGainKey before.activeEffects origin attack obj.timestamp key, amount)

/-- Spend turn-wide attack replacements when the increase applies to an unresolved attack layer. -/
def recordStackAttackPowerReplacements (before after : GameState) : GameState :=
  if after.result.isSome || (activeAttackPowerReplacements after.activeEffects).isEmpty then after else
  let incoming := (after.zone .stack).flatMap fun attack =>
    if !isAttackLayer after attack || (after.obj? attack).any (·.faceDown) then [] else
      let weapon := (after.obj? attack).bind fun object => match object.kind with
        | .attackProxy source _ => some source
        | _ => none
      let reflected := reflectedWeaponPowerGains after weapon
      let previous := rawContinuousPowerChanges before attack
      let history := (before.continuousPowerGainBonuses.lookup attack).getD []
      (rawContinuousPowerChanges after attack).filterMap fun (key, amount) =>
        let prior := previous.lookup key
        if reflected.contains key || amount ≤ prior.getD 0 || (prior.isNone && (history.lookup key).isSome) then none
        else some (attack, key, prior.getD 0, (history.lookup key).getD 0)
  let ordered := incoming.mergeSort fun (_, left, _, _) (_, right, _, _) =>
    left.2.1.n < right.2.1.n || (left.2.1 == right.2.1 && left.2.2 ≤ right.2.2)
  ordered.foldl (fun board (attack, key, priorRaw, priorBonus) =>
    let raw := ((rawContinuousPowerChanges board attack).lookup key).getD priorRaw - priorRaw
    let current := (board.continuousPowerGainBonuses.lookup attack).getD []
    let bonus := (current.lookup key).getD 0 - priorBonus
    if raw ≤ 0 then board else
      let (effects, amount) := improveAttackPowerEvent board.activeEffects (raw + bonus)
      storeContinuousAttackPowerBonus { board with activeEffects := effects } attack key (amount - raw - bonus)) after

/-- Preserve each bonus while its gain applies and observe any new increase of the same effect. -/
def recordContinuousPowerGainBonuses (before after : GameState) (origins : List (ObjId × ObjId) := []) :
    List (ObjId × List (ContinuousPowerGainKey × Int)) :=
  after.zoneIds.filterMap fun id =>
    let stored := (after.continuousPowerGainBonuses.lookup id).getD []
    let link := after.combat.bind fun chain => chain.links.find? (fun link => link.attack == some id)
    let relevant := !stored.isEmpty || link.isSome || ((after.zone .stack).contains id && isAttackLayer after id) ||
      ((after.copiableObjectFace? id).any (·.hasPrintedPowerGainReplacement) && after.hasPublicFace id)
    if !relevant then none else
      let current := rawContinuousPowerChanges after id
      if stored.isEmpty && current.isEmpty then none else
      let prior := if stored.isEmpty then [] else
        priorStackPowerGains before after origins id (rawContinuousPowerChanges before)
      let bonusFor (amount : Int) := after.printedPowerGainAdjustment id amount - amount
      let previous := stored.map fun (key, bonus) =>
        let next := current.lookup key
        let delta := (next.bind fun value => (prior.lookup key).map (value - ·)).getD 0
        (key, if next.isSome then bonus + bonusFor delta else 0)
      let dependent := (link.filter (hasContinuousAttackPowerReplacements after)).toList.flatMap
        (dependentPowerChanges after)
      let fresh := current.filterMap fun (key, amount) =>
        if (stored.lookup key).isSome || (dependent.lookup key).isSome then none
        else some (key, bonusFor amount)
      let saved := previous ++ fresh
      if saved.isEmpty then none else some (id, saved)

/-- Settle turn-wide boosts and link reductions together for each live increase. -/
def recordContinuousAttackPowerReplacements (before after : GameState) (origins : List (ObjId × ObjId) := []) :
    GameState × List Frame :=
  let update : Option (GameState × List Frame) := do
    let chain ← after.combat
    let link ← chain.activeLink?
    let attack ← link.attack
    if !hasContinuousAttackPowerReplacements after link ||
        !link.deferredContinuousPowerGains.isEmpty || after.result.isSome then none else
    let priorLink := (before.combat.bind CombatChain.activeLink?).filter fun prior =>
      prior.linkId == link.linkId && prior.attack == link.attack
    let previous := (priorLink.map (continuousPowerGainsOnLink before)).getD
      (priorStackPowerGains before after origins attack fun id =>
        if (origins.lookup attack).isNone then [] else
          ((continuousAttackCharacters before id).map (·.continuousPowerGains)).getD [])
    let current := continuousPowerGainsOnLink after link
    let dependent := dependentPowerChanges after link
    let priorBonuses := priorStackPowerGains before after origins attack fun id =>
      (before.continuousPowerGainBonuses.lookup id).getD []
    let decide (board : GameState) (link : ChainLink) (candidates : List (ContinuousPowerGainKey × Int)) :=
      let reflected := reflectedWeaponPowerGains board link.attackSource
      let stored := (board.continuousPowerGainBonuses.lookup attack).getD []
      let incoming := candidates.filterMap fun (key, amount) =>
        let prior := previous.lookup key
        let delta := amount - prior.getD 0
        let originalBonus := (priorBonuses.lookup key).getD 0
        let bonus := (stored.lookup key).getD 0 - (if prior.isSome then originalBonus else 0)
        let raw := delta - bonus
        if reflected.contains key || raw ≤ 0 || (prior.isNone && (priorBonuses.lookup key).isSome) then
          none
        else some (key, raw, bonus)
      let ordered := incoming.mergeSort (fun left right => left.1.2.1.n ≤ right.1.2.1.n)
      continueContinuousAttackPowerReplacement board attack link ordered
    let independent := current.filter fun (key, _) => (dependent.lookup key).isNone
    let (resolved, updated, choices) := decide after link independent
    let ready := chain.updateActiveLink (fun _ => updated)
    let resolved := { resolved with combat := some ready }
    if !choices.isEmpty then some (resolved, choices) else
      let dependent := (dependentPowerChanges resolved updated).filter (fun (_, raw) => raw > 0)
      let observed := (resolved.continuousPowerGainBonuses.lookup attack).getD []
      let fresh := dependent.filterMap fun (key, raw) =>
        if (observed.lookup key).isSome then none
        else some (key, resolved.printedPowerGainAdjustment attack raw - raw)
      let resolved := if fresh.isEmpty then resolved else
        let other := resolved.continuousPowerGainBonuses.filter (·.1 != attack)
        { resolved with continuousPowerGainBonuses := (attack, observed ++ fresh) :: other }
      let dependent := dependent.map fun (key, raw) =>
        (key, linkContinuousPowerWithBonus resolved updated key raw)
      let (settled, updated, choices) := decide resolved updated dependent
      some ({ settled with combat := some (ready.updateActiveLink (fun _ => updated)) }, choices)
  let (ready, choices) := update.getD (after, [])
  let combat := ready.combat.map fun chain => { chain with links := chain.links.map fun link =>
    if link.appliedContinuousPowerReductions.isEmpty then link else
    let current := continuousPowerGainsOnLink ready link
    let live := link.appliedContinuousPowerReductions.filter fun (key, _) => (current.lookup key).isSome
    { link with appliedContinuousPowerReductions := live } }
  ({ after with
    activeEffects := ready.activeEffects
    continuousPowerGainBonuses := ready.continuousPowerGainBonuses
    combat := combat }, choices)

/-- Observe public combat-stat and Go Again gains across one completed rules event. -/
def recordCombatStatGain (before after : GameState) (events : List Event) : GameState :=
  let rolledBack := before.playRollback.any fun snapshot => after.nextId == snapshot.nextId
  let skipPowerAdjustment := after.result.isSome || rolledBack
  let origins := events.filterMap fun
    | .moved layer attack .stack .combatChain => some (attack, layer)
    | _ => none
  let after := { after with continuousPowerGainBonuses :=
    if skipPowerAdjustment then after.continuousPowerGainBonuses else recordContinuousPowerGainBonuses before after origins }
  let stackAdjusted := if skipPowerAdjustment then after else recordStackAttackPowerReplacements before after
  let (resolved, choices) := if skipPowerAdjustment then (stackAdjusted, [])
    else recordContinuousAttackPowerReplacements before stackAdjusted origins
  let after := { after with
    activeEffects := resolved.activeEffects, continuousPowerGainBonuses := resolved.continuousPowerGainBonuses
    combat := resolved.combat, pending := choices ++ after.pending }
  let resets := after.result.isSome || before.turn != after.turn || rolledBack ||
    (before.pending.head?).any (fun | .endTurnCleanup _ | .endTurnFinish => true | _ => false)
  let arena := (activationArenaZones after).flatMap after.zone
  let gains := if after.combatStatGainedThisTurn || resets ||
      (events.isEmpty && before.activeEffects == after.activeEffects &&
       before.combat == after.combat && before.layerMeta == after.layerMeta &&
       before.objects == after.objects && before.zones == after.zones) then
    after.combatStatGainedThisTurn
  else
    let controlled := after.zone .stack ++ arena
    let originals := events.filterMap fun
      | .moved original current _ _ => some (current, original)
      | _ => none
    let increased (old new : Option (Int × Int)) : Bool :=
      old.any fun (previous, previousBase) => new.any fun (current, currentBase) =>
        previous < current && previous - previousBase < current - currentBase
    controlled.any fun id =>
      if !(after.obj? id).any (fun obj => !obj.faceDown && obj.kind.cardId?.isSome) then false else
      let original := (originals.lookup id).getD id
      let prior := combatStatValues before original
      let current := combatStatValues after id
      increased prior.1 current.1 || increased prior.2 current.2
  let weaponGains := if resets then after.weaponsGainedGoAgainThisTurn else
    let candidates := arena.eraseDups.filter fun id =>
      (after.obj? id).any (!·.faceDown) && (after.characteristics id).any (·.types.contains .weapon) &&
        !weaponHasBaseGoAgain after id && !after.weaponsGainedGoAgainThisTurn.contains id &&
        !liveWeaponGoAgain before id
    recordWeaponGoAgainGains candidates candidates.length after
  let defenders := if resets then after.defendedThisTurn else
    ((after.combat.bind CombatChain.activeLink?).map (·.defending)).getD [] |>.foldl
      (fun seen id => insertUnique id seen) after.defendedThisTurn
  let defendedColors := if resets then after.defendedCardColorsThisTurn else
    let newDefenders := ((after.combat.bind CombatChain.activeLink?).map fun link =>
      let previous := ((before.combat.bind CombatChain.activeLink?).filter (·.linkId == link.linkId))
        |>.map (·.defending) |>.getD []
      link.defending.filter (!previous.contains ·)).getD []
    newDefenders.foldl (fun colors id =>
      match after.characteristics id with
      | some card =>
        if (after.obj? id).any (fun object => !object.faceDown && object.kind.isCard) then
          card.color.elim colors (fun color => insertUnique (card.controller, color) colors)
        else colors
      | none => colors) after.defendedCardColorsThisTurn
  let banishedSupertypes := if resets then after.banishedCardSupertypesThisTurn else
    events.foldl (fun history event => match event with
      | .banished owner card false banisher =>
        let player := banisher.getD owner
        let types := ((after.characteristics card).map (·.supertypes)).getD []
        if (after.obj? card).any (·.kind.isCard) then types.foldl
          (fun seen supertype => insertUnique (player, supertype) seen) history
        else history
      | _ => history) after.banishedCardSupertypesThisTurn
  let bloodDebt := if resets then after.bloodDebtBanishersThisTurn else
    events.foldl (fun history event => match event with
      | .banished owner card false banisher =>
        if (after.obj? card).any (·.kind.isCard) && (after.characteristics card).any (·.keywords.contains .bloodDebt) then
          insertUnique (banisher.getD owner) history else history
      | _ => history) after.bloodDebtBanishersThisTurn
  let (delayed, damageTriggers) := if resets then (after.delayedTriggers, [])
    else consumeFirstOpposingHeroDamage after events
  let attributed := if resets then (after.destroyedCardsByPlayerThisTurn, [])
    else recordAttributedDestructions before after events
  let powerTriggers := if resets then [] else reactionPowerGainTriggers before after
  let lethal := if resets then [] else lethalDamageTriggers before after events
  let optTriggers := if resets then [] else
    events.flatMap fun event =>
      match event with
      | .opted player top bottom =>
        (installedCardTriggers before player (· == .onOpt)).map fun (trigger, once) =>
          let effect := match trigger.effect with
            | .bindNumber binder _ body =>
              .bindNumber binder (.const (Int.ofNat (top + bottom))) body
            | other => other
          ({ trigger with effect }, once)
      | _ => []
  let queued := queueCardTriggers { after with delayedTriggers := delayed }
    (powerTriggers ++ damageTriggers ++ lethal ++ attributed.2 ++ optTriggers)
  { after with
    combatStatGainedThisTurn := gains, weaponsGainedGoAgainThisTurn := weaponGains
    defendedThisTurn := defenders
    defendedCardColorsThisTurn := defendedColors
    banishedCardSupertypesThisTurn := banishedSupertypes
    bloodDebtBanishersThisTurn := bloodDebt
    destroyedCardsByPlayerThisTurn := attributed.1
    pending := flushQueuedBeforePriority after queued
    pendingTriggers := queued.pendingTriggers
    delayedTriggers := delayed
    triggeredThisTurn := queued.triggeredThisTurn
    nextTimestamp := queued.nextTimestamp }

/-- Return one linked physical card if it is still the same object in banishment. -/
def returnLinkedBanished (s : GameState) (effect : ContinuousEffect) : GameState × List Event :=
  match effect.target with
  | .obj id =>
    match s.locate id with
    | some (.player owner .banished) =>
      let destination := Zone.player owner .permanent
      match moveRuleObj s id destination with
      | some (moved, newId) =>
        let events := ruleMoveEvents s id newId (.player owner .banished) destination
        (queueRuleEventTriggers moved events (before := some s), events)
      | none => (s, [])
    | _ => (s, [])
  | _ => (s, [])

/-- Return each ready card in the same rules event, without an intervening priority window. -/
def returnLinkedBanishments (s : GameState) : List ContinuousEffect → GameState × List Event
  | [] => (s, [])
  | effect :: rest =>
    let (moved, events) := returnLinkedBanished s effect
    let (settled, laterEvents) := returnLinkedBanishments moved rest
    (settled, events ++ laterEvents)

/-- A temporary banishment ends as soon as its original source is outside the arena. -/
def settleTemporaryBanishments (s : GameState) : GameState × List Event :=
  if s.result.isSome then (s, []) else
  let (ready, activeEffects) := s.activeEffects.partition fun effect =>
    effect.op == .returnBanishedWhenSourceLeaves && !(s.locate effect.source).any Zone.isArena
  let (returned, events) := returnLinkedBanishments { s with activeEffects } ready
  ({ returned with pending := flushQueuedBeforePriority s returned }, events)

/-- Find the next player required to clear an occupied arsenal zone (CR 3.0.10c). -/
def arsenalOverflowChoice? (s : GameState) : Option (PlayerId × List ObjId) := do
  if s.result.isSome || (match s.pending.head? with
    | some (.chooseShuffleCards _ _ _ _ _ search) => search.any (·.clearArsenalOverflow)
    | _ => false) then none else
  let order := rotateTurnOrderFrom s.turnOrder (s.active.getD ⟨0⟩)
  let player ← order.find? fun player =>
    let count := (s.zone (.player player .arsenal)).length
    s.lifeOf player > 0 && count > 1 && count > s.arsenalCapacity player
  some (player, s.zone (.player player .arsenal))

/-- Let the owner clear one card without destroying it. -/
def arsenalOverflowFrame (choice : PlayerId × List ObjId) : Frame :=
  let (player, cards) := choice
  let search : DeckSearchChoice :=
    { destination := .player player .graveyard, reveal := false, mayFail := false, shuffleAfter := false
      searchesDeck := false, topSelection := some 1, clearArsenalOverflow := true }
  .chooseShuffleCards player 1 cards [] false (some search)

/-- Advance automatic work frames one `microStep` at a time up to `fuel` steps (structural
recursion on `fuel`: design.md §6.1). -/
def advance : Nat → GameState → List Event → Except RuleError (GameState × List Event)
  | 0, s, es =>
    match arsenalOverflowChoice? s with
    | some choice => .ok ({ s with pending := arsenalOverflowFrame choice :: s.pending }, es)
    | none =>
      match s.pending with
      | f :: _ => if f.isWork then .error .fuelExhausted else .ok (s, es)
      | [] => .ok (s, es)
  | n + 1, s, es =>
    match arsenalOverflowChoice? s with
    | some choice => .ok ({ s with pending := arsenalOverflowFrame choice :: s.pending }, es)
    | none =>
      match s.pending with
      | f :: _ =>
        if f.isWork then
          match microStep s with
          | some (s', es') =>
            let (settled, returned) := settleTemporaryBanishments s'
            let events := es' ++ returned
            advance n (recordCombatStatGain s settled events) (es ++ events)
          | none => .error (.internal "microStep")
        else .ok (s, es)
      | [] => .ok (s, es)

/-- Submit one `Action` and advance to the next decision point or end of game (design.md §6.1). -/
def step (fuel : Nat) (s : GameState) (a : Action) :
    Except RuleError (GameState × List Event) :=
  if Legal s a then
    match applyAction s a with
    | some (s1, es) =>
      let (settled, returned) := settleTemporaryBanishments s1
      let events := es ++ returned
      advance fuel (recordCombatStatGain s settled events) events
    | none => .error (.internal "applyAction")
  else
    .error .illegal

/-- Constructively enumerate all legal player actions answering the top frame (chance actions
are intentionally omitted: design.md §6.3). -/
def legalFrameActions (s : GameState) : List Action :=
  match s.pending with
  | .chooseFirstPlayer chooser :: _ =>
    (allPlayers s.playerCount).map fun first => ⟨.player chooser, .pickFirstPlayer first⟩
  | .chooseLoadout p :: _ =>
    let inv := s.zone (.player p .inventory)
    let equips := (inv.filter fun id => (loadoutEquipDest? s p id).isSome).map
      fun id => ⟨.player p, .loadoutEquip id⟩
    let toDeck := (inv.filter fun id => loadoutCanAddDeck s p id).map
      fun id => ⟨.player p, .loadoutToDeck id⟩
    let done := if loadoutCanFinish s p then [⟨.player p, .loadoutDone⟩] else []
    equips ++ toDeck ++ done
  | .priority p _ :: _ =>
    let candidates := playCardCandidateIds s p
    let choices := candidates.flatMap fun id =>
      [MeldMode.left, .right, .both].flatMap fun mode => [(id, false, mode), (id, true, mode)]
    let plays := (choices.filter fun (id, instant, mode) => canPlayCard s p id instant mode).map
      fun (id, instant, mode) => ⟨.player p, .playCard id instant mode⟩
    let weapons := ((weaponAttackCandidateIds s p).filter (canDeclareWeaponAttack s p)).map
      fun wid => ⟨.player p, .attackWeapon wid⟩
    let abilities := (availableActivations s p).map fun (source, index, target, secondTarget) =>
      (⟨.player p, .activateAbility source index target secondTarget⟩ : Action)
    ⟨.player p, .pass⟩ :: (plays ++ weapons ++ abilities)
  | .defendPick defender :: _ =>
    let options := defendingOptions s defender
    (options.1.map fun id => ⟨.player defender, .defendCard id⟩) ++
      ([⟨.player defender, .defendDone⟩].filter fun _ => options.2)
  | .chooseMode p layerId _ modeCount _ :: _ =>
    (((List.range modeCount).filter (canPickCardMode s p layerId)).map fun idx => ⟨.player p, .pickMode idx⟩) ++
      [⟨.player p, .cancelPlay⟩]
  | .chooseAttackRecipient p _ candidates canFinish :: _ =>
    candidates.map (fun recipient => ⟨.player p, recipient.selection⟩) ++
      [⟨.player p, .cancelPlay⟩] ++ (if canFinish then [⟨.player p, .pass⟩] else [])
  | .chooseCombatDamageOrder p candidates :: _ | .chooseDefendingRecipient p candidates _ :: _ =>
    candidates.map (fun recipient => ⟨.player p, recipient.selection⟩)
  | .choosePlayHero p layerId _ modeIdx _ :: _ =>
    ((cardPlayHeroChoices s p layerId modeIdx).map fun hero => ⟨.player p, .pickHeroTarget hero⟩) ++
      [⟨.player p, .cancelPlay⟩]
  | .chooseAfflictionController p _ candidates :: _ =>
    candidates.map fun hero => ⟨.player p, .pickHeroTarget hero⟩
  | .chooseDamageOrder p _ _ damages _ :: _ =>
    (damages.map Prod.fst).map fun hero => ⟨.player p, .pickHeroTarget hero⟩
  | .choosePlayWeapon p _ _ _ _ candidates :: _ =>
    candidates.map (fun id => ⟨.player p, .pickWeaponTarget id⟩) ++ [⟨.player p, .cancelPlay⟩]
  | .choosePlayObject p _ _ _ _ candidates :: _ =>
    candidates.map (fun id => ⟨.player p, .pickObjectTarget id⟩) ++ [⟨.player p, .cancelPlay⟩]
  | .choosePitch p layerId _ _ _ :: _ =>
    ((paymentPitchableCards s p layerId).map fun id => ⟨.player p, .pitchCard id⟩) ++
      [⟨.player p, .cancelPlay⟩]
  | .choosePreventionPitch p :: rest =>
    (effectPitchableCards s p rest).map fun id => ⟨.player p, .pitchCard id⟩
  | .chooseOptionalPlayCost p _ _ _ _ _ :: _ =>
    [⟨.player p, .pickMay true⟩, ⟨.player p, .pickMay false⟩, ⟨.player p, .cancelPlay⟩]
  | .chooseVariableResources p _ _ _ _ limit optional allowed :: _ =>
    (if optional then [⟨.player p, .pickVariableResources none⟩] else []) ++
      (⟨.player p, .cancelPlay⟩ ::
        ((List.range (limit + 1)).filter (fun x => allowed.all (·.contains x))).map fun x =>
          ⟨.player p, .pickVariableResources (some x)⟩)
  | .choosePermanentCost p _ _ _ _ _ candidates _ :: _ =>
    (candidates.map fun id => ⟨.player p, .pickObjectTarget id⟩) ++ [⟨.player p, .cancelPlay⟩]
  | .chooseGraveyardCost p _ _ _ _ candidates :: _ =>
    [⟨.player p, .pickGraveyardCost none⟩, ⟨.player p, .cancelPlay⟩] ++
      candidates.map fun id => ⟨.player p, .pickGraveyardCost (some id)⟩
  | .chooseHandCardCost p _ _ _ cost :: _ =>
    (((s.zone (.player p cost.zoneKind)).filter (canPickHandCostCard s p cost)).map fun id =>
      ⟨.player p, .pickHandCostCard id⟩) ++ [⟨.player p, .cancelPlay⟩]
  | .chooseMay ctrl _ _ _ _ _ :: _ =>
    [⟨.player ctrl, .pickMay true⟩, ⟨.player ctrl, .pickMay false⟩]
  | .chooseEffectPayment payment :: _ =>
    [⟨.player payment.payer, .pickMay false⟩] ++
      if canAnswerEffectPayment s payment true then [⟨.player payment.payer, .pickMay true⟩] else []
  | .chooseModal ctrl _ _ _ modes chooser :: _ =>
    (List.range modes.length).map fun idx => ⟨.player (chooser.getD ctrl), .pickMode idx⟩
  | .chooseHandToDeck p _ :: _ =>
    (s.zone (.player p .hand)).map fun id => ⟨.player p, .handToDeckPick id⟩
  | .chooseDiscard p remaining candidates _ _ :: _ =>
    if 0 < remaining then candidates.map (fun id => ⟨.player p, .pickDiscardCard id⟩) else []
  | .chooseShuffleCards p remaining candidates selected _ search :: _ =>
    (if shuffleSelectionCanConfirm selected search then [⟨.player p, .pickShuffleCard none⟩] else []) ++
      (if 0 < remaining then candidates.map (fun id => ⟨.player p, .pickShuffleCard (some id)⟩) else [])
  | .chooseOpt p _ others _ _ :: _ =>
    (none :: others.map some).flatMap fun choice =>
      [⟨.player p, .optPick true choice⟩, ⟨.player p, .optPick false choice⟩]
  | .chooseArsenal tp :: _ =>
    let puts :=
      if s.hasArsenalSpace tp then
        (s.zone (.player tp .hand)).map fun id => ⟨.player tp, .arsenalPut id⟩
      else
        []
    puts ++ [⟨.player tp, .arsenalSkip⟩]
  | .choosePitchOrder p :: _ =>
    (s.zone (.player p .pitch)).map fun id => ⟨.player p, .pitchReturnPick id⟩
  | .chooseTriggerStart tp :: _ =>
    s.turnOrder.map fun start => ⟨.player tp, .pickTriggerStart start⟩
  | .chooseDieRerollStart tp _ _ _ :: _ =>
    s.turnOrder.map fun start => ⟨.player tp, .pickTriggerStart start⟩
  | .chooseDieReroll p _ _ sources _ :: _ =>
    (sources.map fun id => ⟨.player p, .pickReplacement (some id.n)⟩) ++
      [⟨.player p, .pickReplacement none⟩]
  | .chooseTriggerOrder p _ :: _ =>
    (s.pendingTriggers.filter fun t => t.controller == p).flatMap fun t =>
      (t.targetDeclarations s).map fun (hero, first, second) => ⟨.player p, .pickTrigger t.id hero first second⟩
  | .chooseTriggerMode p _ trig :: _ =>
    let actor := Actor.player (trig.modalBeneficiary.getD p)
    if trig.selectedModeTarget.isSome then
      (trig.chosenModeTargets s).map fun id => ⟨actor, .pickObjectTarget id⟩
    else ((List.range trig.modes.length).filter (trig.canChooseMode s)).map fun idx => ⟨actor, .pickMode idx⟩
  | .chooseTriggerGraveyard p _ _ _ candidates _ :: _ =>
    candidates.map fun id => ⟨.player p, .pickTriggerGraveyardCard id⟩
  | .chooseReplacement aff _ cands canDecl :: _ =>
    (cands.map fun cid => ⟨.player aff, .pickReplacement (some cid)⟩) ++
      (if canDecl then [⟨.player aff, .pickReplacement none⟩] else [])
  | .choosePitchResourceReplacement p _ sources resume :: _ =>
    let choices := sources.map fun source => ⟨.player p, .pickReplacement (some source.n)⟩
    choices ++ (if resume.canCancel then [⟨.player p, .cancelPlay⟩] else [])
  | _ => []

/-- Constructively enumerate legal concessions in a 1v1 game (CR 4.5). -/
def concedeActions (s : GameState) : List Action :=
  if s.playerCount = 2 then (allPlayers 2).map fun p => ⟨.player p, .concede⟩ else []

/-- Constructively enumerate legal player tournament actions (Swiss Bo1 Intentional Draw offer,
accept, or decline) (TRP 4). Clock and judge actions are non-player actors and omitted here. -/
def tournamentPlayerActions (s : GameState) : List Action :=
  if s.playerCount = 2 ∧ s.config.ruleSet.allowsIntentionalDraw = true then
    match s.tournament.idOffer with
    | none =>
      (allPlayers 2).map fun p => ⟨.player p, .offerDraw⟩
    | some q =>
      ((allPlayers 2).filter fun p => decide (q ≠ p)).flatMap fun p =>
        [⟨.player p, .acceptDraw⟩, ⟨.player p, .declineDraw⟩]
  else
    []

/-- All legal player actions in state `s` (empty once the game has ended). -/
def legalActions (s : GameState) : List Action :=
  if s.result = none then
    legalFrameActions s ++ concedeActions s ++ tournamentPlayerActions s
  else
    []

end Fab

end
