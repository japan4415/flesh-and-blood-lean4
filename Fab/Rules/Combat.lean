module

public import Fab.Rules.Move
public import Fab.Rules.Add
public import Fab.Rules.Interp
public import Fab.Rules.Gsp

/-!
# Combat Chain rules, Attack-Proxy, LKI, Equipment Wear, and L5 Damage Spec

Implements the Combat Chain mechanics (CR 1.2.3, 1.4.3, 3.5, 7.0-7.7):
- Capturing immutable `LkiSnapshot` for every `ChainLink` (CR 1.2.3, 3.5.4b)
- Attack-Proxy creation for weapon attacks and stale proxy cleanup on Link 2+ (CR 1.4.3)
- Defend Step legality with Dominate (CR 8.3.4) and Overpower (CR 8.3.26) hooks (CR 7.3)
- Combat damage calculation `{p} - {d}` and Hit determination (CR 7.5) with independent relational
  specification `CombatDamageSpec` (**L5**)
- Close Step (CR 7.7) equipment wear — Battleworn (CR 8.3.2), Blade Break (CR 8.3.3),
  Temper (CR 8.3.10), Guardwell (CR 8.3.36) — arena return preserving identical `ObjId`, and
  graveyard cleanup (**I11**)
-/

@[expose] public section

namespace Fab

/-- Identify the same power effect as its attack moves from the stack onto the chain. -/
def chainAttackPowerGainKey (effects : List ContinuousEffect) (layer attack : ObjId)
    (attackTime : Timestamp) (key : ContinuousPowerGainKey) : ContinuousPowerGainKey :=
  let (source, time, identity) := key
  if source != layer then key
  else if identity % 2 == 1 then (attack, attackTime, identity)
  else if effects.any (fun effect => effect.powerGainKey == key && effect.target == .playTrackedCard layer) then
    (attack, time, identity)
  else key

/-- Keep each already applied power change with the attack when its layer resolves. -/
def carryAttackPowerGainsToChain (s : GameState) (effects : List ContinuousEffect)
    (layer attack : ObjId) : List (ObjId × List (ContinuousPowerGainKey × Int)) :=
  let history := s.continuousPowerGainBonuses
  if layer == attack then history else
    match history.lookup layer, s.obj? attack with
    | some bonuses, some obj =>
      let remapped := bonuses.map fun (key, bonus) =>
        (chainAttackPowerGainKey effects layer attack obj.timestamp key, bonus)
      (attack, remapped) :: history.filter (·.1 != layer)
    | _, _ => history

/-- The bonus chosen for this gain remains attached to the effect while it applies. -/
def linkContinuousPowerWithBonus (s : GameState) (link : ChainLink)
    (key : ContinuousPowerGainKey) (raw : Int) : Int :=
  if raw ≤ 0 then raw else
  match link.attack with
  | none => raw
  | some id =>
    let stored := (s.continuousPowerGainBonuses.lookup id).getD []
    raw + ((stored.lookup key).getD (s.printedPowerGainAdjustment id raw - raw))

/-- Read the signed adjustment after replacing a live continuous gain. -/
def linkPowerAfterReplacements (s : GameState) (link : ChainLink)
    (key : ContinuousPowerGainKey) (raw : Int) : Int :=
  let gain := linkContinuousPowerWithBonus s link key raw
  let reduction := (link.continuousPowerReductions.lookup key).getD 0
  if gain ≤ 0 then gain else max 0 (gain - Int.ofNat reduction)

/-- Find self-scoped static modifiers that are active on the weapon (CR 1.4.3a, 6.3.1). -/
def weaponStaticModifierEntries (s : GameState) (source : ObjId) (chars : DerivedChars) :
    List (ContinuousPowerGainKey × ContinuousMod) :=
  if (s.obj? source).any (·.faceDown) || chars.abilitiesLost then [] else
    let abilities := ((s.objectFace? source).map (·.abilities)).getD []
    let stamp := ((s.obj? source).map (·.timestamp)).getD ⟨0⟩
    abilities.zipIdx.filterMap fun
      | (.static_ cond scope mod, index) =>
        if scope.isSelf && (cond.map (evalCondition s chars.controller source false)).getD true
        then some ((source, stamp, 2 * index + 1), mod) else none
      | _ => none

/-- The modifiers of a weapon, in the order of its printed abilities. -/
def weaponStaticModifiers (s : GameState) (source : ObjId) (chars : DerivedChars) : List ContinuousMod :=
  (weaponStaticModifierEntries s source chars).map Prod.snd

/-- Sum bonuses which apply only after other power modifiers put the source above base. -/
def aboveBasePowerBonus (modifiers : List ContinuousMod) (adjust : Int → Int := id) : Int :=
  modifiers.foldl (fun total modifier =>
    match modifier with
    | .addPowerAboveBase amount => total + adjust amount
    | _ => total) 0

/-- Signed self-scoped power changes that are not already in the continuous-stage result. -/
def weaponSelfPowerChanges (s : GameState) (source : ObjId) (chars : DerivedChars) :
    List (ContinuousPowerGainKey × Int) :=
  if chars.powerLocked then [] else
    (weaponStaticModifierEntries s source chars).filterMap fun
      | (key, .addPower amount) =>
        if (chars.continuousPowerGains.lookup key).isSome then none else
          some (key, permittedPowerDelta chars.powerGainForbidden (evalNumExpr s chars.controller [] amount))
      | _ => none

/-- Apply the active weapon's self-scoped static power to its live characteristics (CR 1.4.3a). -/
def weaponStaticPower (s : GameState) (source : ObjId) (chars : DerivedChars) (power : Int)
    (includeAboveBase : Bool := true) (link : Option ChainLink := none) : Int :=
  if chars.powerLocked then power else
    let ordinary := (weaponSelfPowerChanges s source chars).foldl (fun total (key, raw) =>
      let change := (link.map (fun exact => linkPowerAfterReplacements s exact key raw)).getD raw
      total + change) power
    if includeAboveBase && ordinary > chars.basePower.getD 0 then
      let modifiers := weaponStaticModifiers s source chars
      ordinary + permittedPowerDelta chars.powerGainForbidden (aboveBasePowerBonus modifiers)
    else ordinary

/-- Power added by thresholds the object already satisfies before this bonus. -/
def thresholdPowerBonus (abilities : List Ability) (power : Int) (adjust : Int → Int := id) : Int :=
  abilities.foldl (fun total ability =>
    match ability with
    | .static_ none .self_ (.addPowerAtThreshold minimum amount) =>
      if Int.ofNat minimum ≤ power then total + adjust amount else total
    | _ => total) 0

/-- Evaluate the weapon's printed modifiers against the announced or active attack's public context. -/
def sourceWeaponAttackModifierEntriesFor (s : GameState) (id : ObjId) (pitched : List CardFace)
    (earlierAttacks : Nat) (played : List (PlayerId × Supertype)) :
    List (ContinuousPowerGainKey × ContinuousMod) :=
  let modifiers : Option (List (ContinuousPowerGainKey × ContinuousMod)) := do
    let weapon ← s.obj? id
    let chars ← s.characteristics id
    let face ← s.objectFace? id
    if weapon.faceDown || chars.abilitiesLost || !chars.types.contains .weapon then return []
    let rec applies : Condition → Bool
      | .pitchedForCurrentPlay filter => pitched.any (cardFaceMatches filter)
      | .playedSupertypeOnLink supertype => played.contains (chars.controller, supertype)
      | .sourceWeaponAttackCount count => earlierAttacks + 1 == count
      | .attackSourceSharpened => s.sharpenedThisTurn.any (·.target == id)
      | .and_ first second => applies first && applies second
      | .or_ first second => applies first || applies second
      | .not_ condition => !applies condition
      | other => evalCondition s chars.controller id false other
    return face.abilities.zipIdx.filterMap fun (ability, index) =>
      match ability with
      | .static_ condition .sourceWeaponAttacks modifier =>
        if condition.all applies then some ((id, weapon.timestamp, 2 * index + 1), modifier) else none
      | _ => none
  modifiers.getD []

/-- Materialize printed weapon attack gains on the stack once the attack's costs are paid. -/
def announcedWeaponAttackPowerEffects (s : GameState) (attack source : ObjId) : List ContinuousEffect :=
  let effects : Option (List ContinuousEffect) := do
    if !(s.zone .stack).contains attack || attackAbilitiesLost s attack then none else
    let info ← s.layerMeta.get? attack.n
    if !info.nextAttackEffectsConsumed then none else
    let earlier := s.weaponSourcesAttackedThisTurn.count source
    let played := info.attackLayerCardSupertypes
    let modifiers := sourceWeaponAttackModifierEntriesFor s source info.pitchedForPlay earlier played
    some (modifiers.filterMap fun (key, modifier) =>
      match modifier with
      | ContinuousMod.addPower amount =>
        some ({
          id := key.2.2, printedAbilityIndex := some (key.2.2 / 2), source, controller := info.controller
          target := .obj source, op := .addPower (evalNumExpr s info.controller [] amount)
          timestamp := key.2.1 } : ContinuousEffect)
      | _ => none)
  effects.getD []

/-- Derive a proxy's physical source properties with base changes to the proxy alone. -/
def attackProxySourceCharacteristics (s : GameState) (attack source : ObjId)
    (extra : List ContinuousEffect := []) : Option DerivedChars :=
  let effects := (s.otherAttackBasePowerEffects attack ++ extra).map fun effect =>
    { effect with target := .obj source }
  s.characteristicsBeforeAttackKeywordDenial source effects (some attack)

/-- Read a weapon attack's power stages, including attack modifiers while it is still on the stack. -/
def attackProxyPowerCharacteristics (s : GameState) (attack source : ObjId)
    (extra : List ContinuousEffect := []) : Option DerivedChars :=
  attackProxySourceCharacteristics s attack source (announcedWeaponAttackPowerEffects s attack source ++ extra)

/-- Printed power gains which depend on this card’s live combat link. -/
def cardCombatPowerChanges (s : GameState) (link : ChainLink) (source : ObjId)
    (chars : DerivedChars) : List (ContinuousPowerGainKey × Int) :=
  if (s.obj? source).any (·.faceDown) || chars.abilitiesLost || chars.powerLocked ||
      s.locate source != some .combatChain then [] else
  let stamp := ((s.obj? source).map (·.timestamp)).getD ⟨0⟩
  let defenders := nonEquipmentDefenderCount s link
  let abilities := ((s.objectFace? source).map (·.abilities)).getD []
  let adjust := permittedPowerDelta (chars.powerGainForbidden || chars.ownOrReactionPowerForbidden)
  abilities.zipIdx.filterMap fun (ability, index) =>
    let amount : Option Int := match ability with
      | .static_ none scope (.addPowerPerNonEquipmentDefender delta) =>
        if scope.isSelf then some (delta * Int.ofNat defenders) else none
      | .static_ none scope (.addPowerPerEquipmentDefender delta) =>
        let armor := link.defending.countP fun id =>
          (s.zone .combatChain).contains id && (s.characteristics id).any (·.types.contains .equipment)
        if scope.isSelf then some (delta * Int.ofNat armor) else none
      | .static_ condition .self_ (.addPowerPerControlledPermanent filter delta) =>
        if condition.all (evalCondition s chars.controller source link.playedFromArsenal) then
          some (delta * Int.ofNat (permanentDestructionChoices s chars.controller filter).length)
        else none
      | .static_ none scope (.addPowerPerDefenderWithPower minimum delta) =>
        let qualifying := link.defending.countP fun defender =>
          (s.zone .combatChain).contains defender &&
            (s.characteristics defender).any fun characters =>
              characters.power.any (fun power => decide (Int.ofNat minimum ≤ power))
        if scope.isSelf then some (delta * Int.ofNat qualifying) else none
      | .static_ none scope (.addPower .chainHits) =>
        if scope.isSelf then some (evalNumExpr s chars.controller [] .chainHits) else none
      | .static_ none scope (.addPower (.handCount .controller)) =>
        if scope.isSelf then some (evalNumExpr s chars.controller [] (.handCount .controller)) else none
      | .static_ none .self_ (.addPower (.equippedCount .controller filter)) =>
        some (Int.ofNat (s.countMatchingEquippedCards chars.controller filter))
      | .static_ none scope (.addPower .chainBoostCount) =>
        if scope.isSelf then some (evalNumExpr s chars.controller [] .chainBoostCount) else none
      | .static_ (some (.defendedByFewerNonEquip limit)) scope (.addPower (.const delta)) =>
        if scope.isSelf && defenders < limit then some delta else none
      | .static_ (some condition) .self_ (.addPower (.const delta)) =>
        match condition with
        | .boostBanishedMatches _ | .boostBanishedMatchingThisTurn _
        | .defendedByAnyCard | .defendedByActionCard | .publicBanishedSupertypeCountGe _ _
        | .playedSupertypeThisTurn _ =>
          if evalCondition s chars.controller source link.playedFromArsenal condition then some delta else none
        | _ => none
      | _ => none
    amount.map fun raw => ((source, stamp, 2 * index + 1), adjust raw)

/-- Expose a card attack’s live printed power effects to the replacement observer. -/
def linkCardCombatPowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  link.attack.toList.flatMap fun attack =>
    match (s.obj? attack).map Object.kind with
    | some (.attackProxy _ (some _)) => []
    | _ => (s.characteristics attack).toList.flatMap (cardCombatPowerChanges s link attack)

/-- Effective power `{p}` of an object on the board via the 8-stage continuous-effect evaluator
(including `+1{p}` counters) (CR 2.7, 6.3.2). -/
def objEffectivePower (s : GameState) (id : ObjId) : Option Int :=
  match s.obj? id with
  | none => none
  | some o =>
    match o.kind with
    | .attackProxy source (some lki) =>
      let restriction := attackPowerRestriction s id
      match attackProxyPowerCharacteristics s id source restriction.toList with
      | some chars =>
        let link := s.combat.bind fun chain => chain.links.find? (·.attack == some id)
        some (chars.power.map (fun power => weaponStaticPower s source chars power false link) |>.getD 0)
      | none => lki.power.map (· + permittedPowerDelta restriction.isSome lki.powerCounterDelta)
    | _ => do
      let chars ← s.characteristics id
      let power ← chars.power
      if (s.locate id).any (fun
          | .player _ .weapon => true
          | .combatChain => chars.types.contains .weapon
          | _ => false) then
        return weaponStaticPower s id chars power
      if o.faceDown || chars.abilitiesLost || chars.powerLocked || s.locate id != some .combatChain then
        return power
      let link := s.combat.bind fun chain => chain.links.find? (·.attack == some id)
      if link.isNone then
        let adjust := chars.adjustPositivePowerGain ∘ permittedPowerDelta (chars.powerGainForbidden || chars.ownOrReactionPowerForbidden)
        let bonus := thresholdPowerBonus (((s.objectFace? id).map (·.abilities)).getD []) power adjust
        return power + bonus
      else
        match link with
        | some attack =>
          return (cardCombatPowerChanges s attack id chars).foldl
            (fun total (key, raw) => total + linkPowerAfterReplacements s attack key raw) power
        | none => return power

/-- Effective defense `{d}` of an object on the board via the 8-stage continuous-effect evaluator
(including `-1{d}` counters) (CR 2.3, 6.3.2). -/
def objEffectiveDefense (s : GameState) (id : ObjId) : Option Int :=
  do
    let chars ← s.characteristics id
    let defense ← chars.defense
    let defending := s.locate id == some .combatChain &&
      s.combat.any (fun chain => chain.links.any (·.defending.contains id))
    if !defending || chars.abilitiesLost || chars.fixedCombatValues ||
        !(s.obj? id).any (!·.faceDown) then return defense
    let abilities := ((s.objectFace? id).map (·.abilities)).getD []
    let adjust := permittedPowerDelta chars.defenseGainForbidden
    return abilities.foldl (fun total ability => match ability with
      | .static_ (some .sourceDefending) .self_ (.addDefense (.equippedCount .controller filter)) =>
        total + adjust (Int.ofNat (s.countMatchingEquippedCards chars.controller filter))
      | .static_ (some .sourceDefending) .self_ (.addDefense count@(.defendingCardsOnChain _ _)) =>
        total + adjust (evalNumExpr s chars.controller [] count (some id))
      | .static_ (some (.chainLinkAtLeast minimum)) .self_ (.addDefense (.const delta)) =>
        if s.combat.any (fun chain => chain.links.any (fun link =>
            link.defending.contains id && decide (minimum ≤ link.linkId.n))) then total + adjust delta else total
      | _ => total) defense

/-- Granted abilities remaining on this exact attack after ability-removal effects. -/
def linkActiveGrantedAbilities (s : GameState) (link : ChainLink) : List Ability :=
  if link.attack.any (attackAbilitiesLost s) then [] else link.grantedAbilities

/-- Conditional power abilities remaining on this attack along with their provenance. -/
def linkActiveGrantedPowerAbilities (s : GameState) (link : ChainLink) : List (Ability × Bool) :=
  if link.attack.any (attackAbilitiesLost s) then [] else link.grantedPowerAbilities

/-- Modifiers bound to the particular weapon that sourced this link (CR 1.4.3d). -/
def linkWeaponAttackModifiers (s : GameState) (link : ChainLink) : List EffectOp :=
  s.activeEffects.filterMap fun effect =>
    match effect.target with
    | .weaponAttacks source =>
      if link.attackSource != some source then none else
      match effect.op with
      | .grantAttackAbility _ | .grantKeyword _ =>
        if link.attack.any (attackAbilitiesLost s) then none else some effect.op
      | _ => some effect.op
    | _ => none

/-- Independent live power changes supplied by heroes and their installed permanents. -/
def heroAttackPowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  let adjust := permittedPowerDelta (attackPowerGainForbidden s link)
  let attacker := ((link.attackSource.or link.attack).bind s.characteristics).map (·.controller) |>.getD link.attacker
  let sources := (allPlayers s.playerCount).flatMap fun player =>
    s.zone (.player player .hero) ++ s.zone (.player player .permanent)
  sources.flatMap fun id =>
    let source := s.characteristics id
    match s.obj? id with
    | some object =>
      if object.faceDown || !source.any (!·.abilitiesLost) then [] else
      let abilities := ((s.objectFace? id).map (·.abilities)).getD []
      abilities.zipIdx.filterMap fun (ability, index) =>
        let key : ContinuousPowerGainKey := (id, object.timestamp, 2 * index + 1)
        match ability with
        | .static_ condition (.attackOrdinal ordinal) (.addPower amount) =>
          if source.any (·.controller == link.attacker) && ordinal == link.turnAttackOrdinal &&
              condition.all (evalCondition s link.attacker id false) then
            some (key, adjust (evalNumExpr s link.attacker [] amount))
          else none
        | .static_ (some (.and_ .chargedThisTurn (.defendedByMatching defenders)))
            (.allAttacks attacks) (.addPower (.const amount)) =>
          if source.any (fun chars => chars.types.contains .hero && chars.controller == attacker) &&
              attacks == .any && s.chargedThisTurn.contains attacker && link.attack.any (s.zone .combatChain).contains &&
              !((link.attackSource.or link.attack).bind s.characteristics).any (·.powerLocked) &&
              linkDefendedByMatching s link defenders then
            some (key, adjust amount)
          else none
        | _ => none
    | none => []

/-- Independent arena modifiers for weapon attacks and attack action cards played from arsenal. -/
def attackOriginPowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  let source := link.attackSource.or link.attack
  if !(link.attackLki.types.contains .weapon || link.playedFromArsenal) ||
      (source.bind s.characteristics).any (·.powerLocked) then []
  else
    let sources := (activationArenaZones s).flatMap s.zone
    let allForbidden := attackPowerGainForbidden s link
    let ownOrReactionForbidden := attackOwnOrReactionPowerForbidden s link
    sources.flatMap fun id =>
      let abilities := ((s.objectFace? id).map (·.abilities)).getD []
      match s.obj? id with
      | some object =>
        if object.faceDown || !(s.characteristics id).any
            (fun chars => chars.controller == link.attacker && !chars.abilitiesLost) then [] else
        let adjust := permittedPowerDelta (allForbidden ||
          (ownOrReactionForbidden && (link.attack == some id || attackReactionEffectSource s id)))
        abilities.zipIdx.filterMap fun (ability, index) => match ability with
          | .static_ condition .weaponAndArsenalAttacks (.addPower amount) =>
            if condition.all (evalCondition s link.attacker id false) then
              let key : ContinuousPowerGainKey := (id, object.timestamp, 2 * index + 1)
              some (key, adjust (evalNumExpr s link.attacker [] amount (some id)))
            else none
          | _ => none
      | none => []

/-- Test a filter against the attack and its represented source on an open link. -/
def liveAttackMatchesFilter (s : GameState) (link : ChainLink) (filter : CardFilter) : Bool :=
  let attack := link.attack.bind s.characteristics
  let source := link.attackSource.bind s.characteristics
  let live := source.or attack
  let original := link.attackLki
  let types := (live.map (·.types)).getD original.types ++ (attack.map (·.types)).getD []
  let mergeProperties {α : Type} (read : DerivedChars → List α) (fallback : List α) :=
    (live.map read).getD fallback ++ (attack.map read).getD []
  let face : CardFace := {
    name := (live.map (·.name)).getD original.name, types
    supertypes := mergeProperties (·.supertypes) original.supertypes
    subtypes := mergeProperties (·.subtypes) original.subtypes
    color := (live.map (·.color)).getD original.color
    extraColors := (live.map (·.extraColors)).getD original.extraColors, cost := live.bind (·.baseCost)
    power := (live.map (·.basePower)).getD original.power
    defense := (live.map (·.baseDefense)).getD original.defense
    keywords := mergeProperties (·.keywords) original.keywords }
  link.attack.any (s.zone .combatChain).contains &&
    (!filter.isWeaponAttack || types.contains .weapon) && cardFaceMatches filter face

/-- Controller of the current attack or represented source. -/
def liveAttackController (s : GameState) (link : ChainLink) : PlayerId :=
  let live := (link.attackSource.bind s.characteristics).or (link.attack.bind s.characteristics)
  (live.map (·.controller)).getD link.attacker

/-- Test a continuous filter against a live attacking object's characteristics. -/
def liveAttackEffectApplies (s : GameState) (link : ChainLink) (effect : ContinuousEffect)
    (filter : CardFilter) (controllerOnly : Bool) : Bool :=
  (!controllerOnly || effect.controller == liveAttackController s link) && !effect.waitsForNextTurn &&
    liveAttackMatchesFilter s link filter

/-- Installed static modifiers matching this exact live attack, keyed by printed ability. -/
def installedFilteredAttackModifierEntries (s : GameState) (link : ChainLink) :
    List (ContinuousPowerGainKey × ContinuousMod) :=
  let attackController := liveAttackController s link
  ((activationArenaZones s).flatMap s.zone).flatMap fun source =>
    let ongoing := (s.installedStaticModifierEntries source).filterMap fun
      | (controller, key, .allAttacks filter, modifier@(.addPower _))
      | (controller, key, .allAttacks filter, modifier@(.goAgainAboveBaseMultiple _)) =>
        if attackController == controller && liveAttackMatchesFilter s link filter then some (key, modifier) else none
      | _ => none
    let conditional := match s.obj? source with
      | some object => (s.characteristics source).toList.flatMap fun chars =>
        if !object.faceDown && !chars.abilitiesLost then
          (((s.objectFace? source).map (·.abilities)).getD []).zipIdx.filterMap fun (ability, index) =>
            match ability with
            | .static_ (some .attackingMarkedHero) (.allAttacks filter) modifier@(.addPower _) =>
              if chars.controller == attackController && link.attackedHeroes.any (isPlayerMarked s) &&
                  liveAttackMatchesFilter s link filter then
                some ((source, object.timestamp, 2 * index + 1), modifier)
              else none
            | .static_ (some (.defendingHeroControlsPermanent permanent)) (.allAttacks filter) modifier@(.addPower _) =>
              if chars.controller == attackController &&
                  link.attackedHeroes.any (fun hero => !(permanentDestructionChoices s hero permanent).isEmpty) &&
                  liveAttackMatchesFilter s link filter then
                some ((source, object.timestamp, 2 * index + 1), modifier)
              else none
            | .static_ (some .playedFromBanished) (.allAttacks filter) modifier@(.addPower _) =>
              -- A banished card is in its owner's zone, even when another player plays it.
              if link.playedFromBanished && link.attackLki.owner == chars.controller &&
                  liveAttackMatchesFilter s link filter then
                some ((source, object.timestamp, 2 * index + 1), modifier)
              else none
            | _ => none
        else []
      | none => []
    ongoing ++ conditional


/-- Printed modifiers from installed cards can change attacks matching a live filter. -/
def installedFilteredAttackModifiers (s : GameState) (link : ChainLink) : List (ObjId × ContinuousMod) :=
  (installedFilteredAttackModifierEntries s link).map fun (key, modifier) => (key.1, modifier)

/-- Match a live attack to an ordinal in its controller's recorded subtype history. -/
def attackSubtypeOrdinalApplies (s : GameState) (link : ChainLink) (effect : ContinuousEffect)
    (ordinal : Nat) (subtypes : List Subtype) : Bool :=
  let sharesSubtype (actual : List Subtype) := subtypes.any actual.contains
  let matchesOrdinal := if subtypes.isEmpty then link.turnAttackOrdinal == ordinal
    else sharesSubtype link.attackLki.subtypes &&
      link.priorAttackSubtypes.any (fun earlier => earlier.countP sharesSubtype + 1 == ordinal)
  effect.controller == link.attacker && !effect.waitsForNextTurn &&
    link.attack.any (s.zone .combatChain).contains && matchesOrdinal

/-- Each effect granting an attack keyword while the attack remains eligible. -/
def liveAttackKeywordEntries (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × KeywordInst) :=
  s.activeEffects.filterMap fun effect => match effect.target, effect.op with
    | .liveAttacks filter only, .grantKeyword keyword =>
      if liveAttackEffectApplies s link effect filter only then some (effect.powerGainKey, keyword) else none
    | .attackSubtypeOrdinal ordinal subtypes, .grantKeyword keyword =>
      if attackSubtypeOrdinalApplies s link effect ordinal subtypes then some (effect.powerGainKey, keyword) else none
    | _, _ => none

/-- Keywords conferred on this link for as long as it matches a live attack effect. -/
def liveAttackGrantedKeywords (s : GameState) (link : ChainLink) : List KeywordInst :=
  (liveAttackKeywordEntries s link).map Prod.snd

/-- Give each instance of Piercing its own power increase when equipment defends this attack. -/
def linkPiercingPowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  if link.attack.any (attackAbilitiesLost s) || attackPowerGainForbidden s link ||
      attackOwnOrReactionPowerForbidden s link ||
      !(link.defending.any (fun id => (s.characteristics id).any (·.types.contains .equipment))) then []
  else
    let source := link.attackSource.or link.attack
    let keywords := (source.bind s.characteristics).map (·.keywords) |>.getD link.attackLki.keywords
    let sourceEntries (id : ObjId) (linkGranted : Bool) (abilities : List KeywordInst) :=
      let stamp := ((s.obj? id).map (·.timestamp)).getD ⟨0⟩
      let printed := ((s.objectFace? id).map (·.abilities.length)).getD 0
      abilities.filterMap fun
        | .piercing amount =>
          let index := printed + 2 * amount + (if linkGranted then 1 else 0)
          some ((id, stamp, 2 * index + 1), Int.ofNat amount)
        | _ => none
    let native := sourceEntries (source.getD ⟨0⟩) false keywords
    let captured := link.attack.toList.flatMap fun id => sourceEntries id true link.grantedKeywords
    let weapon := s.activeEffects.filterMap fun effect =>
      match effect.target, effect.op with
      | .weaponAttacks id, .grantKeyword keyword =>
        if link.attackSource == some id then some (effect.powerGainKey, keyword) else none
      | _, _ => none
    let live := (weapon ++ liveAttackKeywordEntries s link).filterMap fun
      | (key, .piercing amount) => some (key, Int.ofNat amount)
      | _ => none
    native ++ captured ++ live

/-- Whether the attack's damage can be reduced by prevention (CR 6.4.10h). -/
def linkDamagePreventable (s : GameState) (link : ChainLink) : Bool :=
  if link.preventionForbidden ||
      deniesSourceDamagePrevention s (link.attack.map (link.attacker, ·)) then false else
    let source := link.attackSource.or link.attack
    let live := source.bind s.obj?
    let face := source.bind s.objectFace?
    let available := match live with
      | some obj => !obj.faceDown && !(source.bind s.characteristics).any (·.abilitiesLost)
      | none => true
    let available := available && !link.attack.any (attackAbilitiesLost s)
    let lastKnown := (link.attackLki.cardId.bind s.cards.find?).map (·.front)
    let forbids : Ability → Bool
      | .static_ condition .self_ .forbidDamagePrevention =>
        condition.all (evalCondition s link.attacker (source.getD ⟨0⟩) link.playedFromArsenal)
      | _ => false
    let granted := (linkWeaponAttackModifiers s link).any fun
      | .grantAttackAbility ability => forbids ability
      | _ => false
    !(available && (granted || (face.or lastKnown).any fun card => card.abilities.any forbids))

/-- Find the weapon's live abilities for this exact attack, with its own pitched cards (CR 1.4.3a). -/
def sourceWeaponAttackModifierEntries (s : GameState) (link : ChainLink) :
    List (ContinuousPowerGainKey × ContinuousMod) :=
  if link.attack.any (attackAbilitiesLost s) ||
      !(link.attack.any (s.zone .combatChain).contains) then [] else
    link.attackSource.toList.flatMap fun source =>
      sourceWeaponAttackModifierEntriesFor s source link.pitchedForPlay link.priorSourceWeaponAttacks
        link.playedCardSupertypes

/-- Applicable static modifiers printed on the weapon for its current attack. -/
def sourceWeaponAttackModifiers (s : GameState) (link : ChainLink) : List ContinuousMod :=
  (sourceWeaponAttackModifierEntries s link).map Prod.snd

/-- A weapon proxy inherits Go Again from the source's current static abilities (CR 1.4.3a). -/
def weaponAttackHasGoAgain (s : GameState) (link : ChainLink) : Bool :=
  let hasGoAgain : Option Bool := do
    let attack ← link.attack.bind s.obj?
    let .attackProxy source _ := attack.kind | none
    let chars ← s.characteristics source
    let auraGoAgain := chars.subtypes.contains .aura &&
      (s.obj? source).any (fun aura => !aura.faceDown && aura.plusPowerCounters > 0) &&
      (s.zone (.player link.attacker .weapon)).any fun weapon =>
        (s.characteristics weapon).any fun provider =>
          provider.controller == link.attacker &&
          (weaponStaticModifiers s weapon provider).contains .auraAttacksWithPowerCountersGoAgain
    return (weaponStaticModifiers s source chars).contains (.grantKeyword .goAgain) || auraGoAgain
  hasGoAgain.getD false || (sourceWeaponAttackModifiers s link).contains (.grantKeyword .goAgain)

/-- Check Go Again granted by an attack card's live conditions other than power comparisons. -/
def linkStateConditionalGoAgain (s : GameState) (link : ChainLink) : Bool :=
  link.attack.any fun attack =>
    (s.obj? attack).any (fun obj => !obj.faceDown) &&
      (s.characteristics attack).any (fun chars => !chars.abilitiesLost) &&
      let abilities := (((s.objectFace? attack).map (·.abilities)).getD []) ++ linkActiveGrantedAbilities s link
      abilities.any fun
        | .static_ (some (.defendedByFewerNonEquip maximum)) .self_ (.grantKeyword .goAgain) =>
          nonEquipmentDefenderCount s link < maximum
        | .static_ (some (.defendedByMatching filter)) .self_ (.grantKeyword .goAgain) =>
          linkDefendedByMatching s link filter
        | .static_ (some (.prevChainLinkNamed name)) .self_ (.grantKeyword .goAgain) =>
          (s.combat.bind (·.prevLinkOf? attack)).any (fun previous => (s.linkAttackNames previous).contains name)
        | .static_ (some (.prevChainLinkNameContains word)) .self_ (.grantKeyword .goAgain) =>
          (s.combat.bind (·.prevLinkOf? attack)).any fun prior =>
            ({ name := "", splitNames := s.linkAttackNames prior } : CardFace).containsNameWords word
        | .static_ (some .attackingHeroWithSoul) .self_ (.grantKeyword .goAgain) =>
          link.targetsHero && !(s.zone (.player link.defender .soul)).isEmpty
        | .static_ (some .auraActivityThisTurn) .self_ (.grantKeyword .goAgain) =>
          s.auraActivityThisTurn.contains link.attacker
        | .static_ (some (.auraActivityAtLeast minimum)) .self_ (.grantKeyword .goAgain) =>
          decide (minimum ≤ s.auraActivityCount link.attacker)
        | _ => false

/-- The printed abilities of a face-up attack card currently on the combat chain. -/
def activeAttackPrintedAbilities (s : GameState) (id : ObjId) : List Ability :=
  if (s.zone .combatChain).contains id && !(s.obj? id).any (·.faceDown) &&
      !(s.characteristics id).any (·.abilitiesLost) && !attackAbilitiesLost s id then
    ((s.objectFace? id).map (·.abilities)).getD []
  else []

/-- Self-scoped keywords available while the attacker has boosted on this chain (CR 8.3.9). -/
def linkBoostConditionalKeyword (s : GameState) (link : ChainLink) (kw : KeywordInst) : Bool :=
  s.boostsOnChain.contains link.attacker && link.attack.any fun id =>
    (activeAttackPrintedAbilities s id).any fun
      | .static_ (some .boostedOnChain) .self_ (.grantKeyword keyword) => keyword == kw
      | _ => false

/-- Check live Go Again granted by a face-up source in the attacker's arena. -/
def attackSourceGrantsGoAgain (s : GameState) (link : ChainLink) : Bool :=
  let source := link.attackSource.or link.attack
  let face := source.bind s.objectFace?
  let live := source.bind s.characteristics
  let matching (filter : CardFilter) := face.any fun card =>
    let effective := match live with
      | none => card
      | some chars => { card with
          name := chars.name, splitNames := chars.names, supertypes := chars.supertypes, subtypes := chars.subtypes,
          types := chars.types, power := chars.power, keywords := chars.keywords }
    cardFaceMatches filter effective
  let allies := link.attackSource.toList.filter fun id =>
    (s.locate id).any Zone.isArena && (s.characteristics id).any (·.subtypes.contains .ally)
  (((installedArenaZones s).flatMap s.zone) ++ installedAurasOnChain s ++ allies ++
    s.equippedCardIds link.attacker).eraseDups.any fun provider =>
    (s.characteristics provider).any (fun chars => chars.controller == link.attacker && !chars.abilitiesLost) &&
    (s.obj? provider).any (fun object => !object.faceDown) &&
    ((s.objectFace? provider).map (·.abilities)).any fun abilities =>
      abilities.any fun
        | .static_ none (.allAttacks filter) (.grantKeyword .goAgain) => matching filter
        | .static_ (some (.playedColorThisTurn color)) (.allAttacks filter) (.grantKeyword .goAgain) =>
          matching filter && s.cardColorsPlayedThisTurn.any (fun (player, played, _) =>
            player == link.attacker && played == color)
        | .static_ (some condition@(.zoneCountGe .controller .pitch _ _)) (.allAttacks filter) (.grantKeyword .goAgain) =>
          matching filter && evalCondition s link.attacker provider false condition
        | _ => false

/-- Keywords on this attack enabled by cards actually pitched to pay for it (CR 5.1.7). -/
def linkPitchConditionalKeyword (s : GameState) (link : ChainLink) (keyword : KeywordInst) : Bool :=
  link.attack.any fun attack =>
    let abilities := activeAttackPrintedAbilities s attack ++ linkActiveGrantedAbilities s link
    abilities.any fun
      | .static_ (some (.pitchedForCurrentPlay filter)) .self_ (.grantKeyword granted) =>
        granted == keyword && link.pitchedForPlay.any (cardFaceMatches filter)
      | .static_ (some .pitchPowerExceedsSourceBase) .self_ (.grantKeyword granted) =>
        granted == keyword && s.pitchPowerExceedsBase link.attacker attack
      | _ => false

/-- Check whether a live continuous effect suppresses Phantasm for a first attack this turn. -/
def firstAttackPhantasmSuppressed (s : GameState) (link : ChainLink) : Bool :=
  ((activationArenaZones s).flatMap s.zone).any fun source =>
    (s.obj? source).any (fun obj => !obj.faceDown) &&
      (s.characteristics source).any (fun chars => chars.controller == link.attacker && !chars.abilitiesLost) &&
      (((s.objectFace? source).map (·.abilities)).getD []).any fun
        | .static_ none .self_ (.suppressPhantasmOnFirstAttack subtype) =>
          link.attackLki.subtypes.contains subtype && link.priorAttackSubtypes.any
            (fun prior => !(prior.any (·.contains subtype)))
        | .static_ none .self_ (.suppressPhantasmOnFirstAttackSupertype supertype) =>
          link.attackLki.supertypes.contains supertype && !link.priorAttackSupertypes.contains supertype
        | _ => false

/-- Find applicable first-keyword attack abilities from heroes and face-up arsenal mentors. -/
def firstKeywordAttackRewards (s : GameState) (link : ChainLink) :
    List (ContinuousPowerGainKey × Option (Supertype × Int)) :=
  if !link.attack.any (s.zone .combatChain).contains then [] else
  s.turnOrder.flatMap fun player =>
    let sources := (s.heroTargetObject? player).toList ++ (s.zone (.player player .arsenal)).filter fun id =>
      (s.obj? id).any (!·.faceDown) && (s.objectFace? id).any (·.hasType .mentor)
    sources.flatMap fun source =>
      if !(s.characteristics source).any (fun current => !current.abilitiesLost) then [] else
      let stamp := ((s.obj? source).map (·.timestamp)).getD ⟨0⟩
      ((s.objectFace? source).map (·.abilities)).getD [] |>.zipIdx |>.filterMap fun
        | ( .static_ none .self_ (.firstAttackWithKeywordGoAgain keyword controllerOnly powerAgainst), index) =>
          let qualifies :=
            (!controllerOnly || player == link.attacker) &&
              !link.priorAttackKeywords.any (fun (earlier, recorded) =>
                recorded == keyword && (!controllerOnly || earlier == link.attacker)) &&
              !linkAttackKeywordDenied s link keyword &&
              (link.grantedKeywords.contains keyword ||
                (link.attack.bind s.characteristics).any (fun current =>
                  !current.abilitiesLost && current.keywords.contains keyword) ||
                (link.attackSource.bind s.characteristics).any (fun current =>
                  !current.abilitiesLost && current.keywords.contains keyword))
          if qualifies then some ((source, stamp, 2 * index + 1), powerAgainst) else none
        | _ => none

/-- The first matching attack receives Go Again while an applicable ability is active. -/
def firstKeywordAttackHasGoAgain (s : GameState) (link : ChainLink) : Bool :=
  !(firstKeywordAttackRewards s link).isEmpty ||
    (link.attack.any (s.zone .combatChain).contains &&
      s.turnOrder.any fun player =>
        (s.heroTargetObject? player).any fun hero =>
          (s.characteristics hero).any (fun current => !current.abilitiesLost) &&
            (s.objectFace? hero).any fun face =>
              face.abilities.any fun
                | .static_ none .self_ (.firstPlayedAttackActionWithKeywordGoAgain keyword) =>
                  player == link.attacker && (s.cardPlaysThisTurn.reverse.find? fun play =>
                    play.player == player && play.types.contains .action &&
                      play.subtypes.contains .attack && play.keywords.contains keyword).any
                    (fun play => link.attack == some play.object)
                | _ => false)

/-- Record each first-attack power gain against its qualifying hero. -/
def firstKeywordAttackPowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  if ((link.attackSource.or link.attack).bind s.characteristics).any (·.powerLocked) then [] else
  let defenders := link.attackedHeroes.filterMap fun hero =>
    (s.heroTargetObject? hero).bind s.characteristics
  (firstKeywordAttackRewards s link).filterMap fun (key, reward) => do
    let (tag, amount) ← reward
    if defenders.any (·.supertypes.contains tag) then
      some (key, permittedPowerDelta (attackPowerGainForbidden s link) amount)
    else none

/-- Unconditional printed Go Again remains under a restriction on gaining it. -/
def linkHasPrintedGoAgain (s : GameState) (link : ChainLink) : Bool :=
  match link.attack.bind s.characteristics with
  | some chars =>
    !chars.abilitiesLost && chars.keywords.contains .goAgain &&
      link.attack.any fun id => (s.objectFace? id).any (·.keywords.contains .goAgain)
  | none => link.printedGoAgainAtEntry

/-- Keywords determined before effects that compare the current attack's power (CR 6.3.2a). -/
def linkHasKeywordBeforePowerComparison (s : GameState) (link : ChainLink) (kw : KeywordInst) : Bool :=
  if link.attack.any (attackAbilitiesLost s) || (kw != .goAgain && linkAttackKeywordDenied s link kw) then false
  else if kw == .phantasm && (firstAttackPhantasmSuppressed s link ||
      link.attack.any (fun id => s.activeEffects.any (fun effect =>
        effect.target == .playTrackedCard id && effect.op == .suppressPhantasm && !effect.waitsForNextTurn)))
      then false
  else if kw = .goAgain ∧ attackCannotGainGoAgain s link then
    !attackCannotHaveGoAgain s link && linkHasPrintedGoAgain s link
  else
    let live := link.attack.bind s.characteristics
    let objectKeyword := (live.map (fun chars => chars.keywords.contains kw)).getD
      (link.attackLki.keywords.contains kw)
    let inheritedKeyword := kw != .goAgain &&
      (link.attackSource.bind s.characteristics).any (fun chars => chars.keywords.contains kw)
    link.grantedKeywords.contains kw ||
    (liveAttackGrantedKeywords s link).contains kw ||
    objectKeyword || inheritedKeyword || linkBoostConditionalKeyword s link kw || linkPitchConditionalKeyword s link kw ||
    (if kw = .goAgain then
      weaponAttackHasGoAgain s link || linkStateConditionalGoAgain s link ||
        (link.attackSource.isSome && link.attack.any fun id =>
          (s.zone .combatChain).contains id && !(s.firstAttackGoAgainEffects id).isEmpty) ||
        attackSourceGrantsGoAgain s link || firstKeywordAttackHasGoAgain s link ||
        (link.firstWateryGravePlay && grantFirstWateryGraveGoAgain s link.attacker) ||
        (link.conditionalGoAgainAtEntry && live.isNone)
     else false) ||
    (linkWeaponAttackModifiers s link).contains (.grantKeyword kw)

/-- Independent power gains based on this attack's keywords, grants, and defenders. -/
def linkConditionalPowerChanges (s : GameState) (link : ChainLink) (powerGrantsGoAgain : Bool) :
    List (ContinuousPowerGainKey × Int) :=
  match link.attack with
  | none => []
  | some source =>
    if (s.characteristics source).any (·.powerLocked) then [] else
      let stamp := ((s.obj? source).map (·.timestamp)).getD ⟨0⟩
      let printed := (activeAttackPrintedAbilities s source).zipIdx.filterMap fun (ability, index) =>
        match ability with
        | .static_ (some .activeDefenderInfected) .self_ (.addPower _) => none
        | _ => some ((source, stamp, 2 * index + 1), ability, true)
      let granted := (linkActiveGrantedAbilities s link).zipIdx.map fun (ability, index) =>
        ((source, stamp, 2 * index), ability, true)
      let captured := (linkActiveGrantedPowerAbilities s link).zipIdx.map fun ((ability, own), index) =>
        let key := link.grantedPowerAbilityOrigins[index]?.getD (source, stamp, 2 * (granted.length + index))
        (key, ability, own)
      let allForbidden := attackPowerGainForbidden s link
      let ownForbidden := attackOwnOrReactionPowerForbidden s link
      let qualifies (keyword : KeywordInst) :=
        (keyword == .goAgain && powerGrantsGoAgain) || linkHasKeywordBeforePowerComparison s link keyword
      let live := s.activeEffects.filterMap fun effect =>
        match effect.target, effect.op with
        | .liveAttacks filter only, .addPowerWithKeyword keyword amount =>
          if liveAttackEffectApplies s link effect filter only && qualifies keyword then
            some (effect.powerGainKey, permittedPowerDelta (allForbidden ||
              (ownForbidden && effect.isOwnOrReaction source)) amount)
          else none
        | _, _ => none
      live ++ (printed ++ granted ++ captured).filterMap fun (key, ability, ownOrReaction) =>
        let adjust := permittedPowerDelta (allForbidden || (ownForbidden && ownOrReaction))
        match ability with
        | .static_ none .self_ (.addPowerWithKeyword keyword amount) =>
          if qualifies keyword then some (key, adjust amount) else none
        | .static_ none .self_ (.addPowerIfWagered amount) =>
          if link.wageredAttacks.contains source then some (key, adjust amount) else none
        | .static_ none .self_ (.addPowerPerControlledToken name) =>
          let count := (s.controlledArenaFaces (liveAttackController s link) .token).countP fun (_, token) =>
            token.allNames.contains name
          some (key, adjust (Int.ofNat count))
        | .static_ (some (.zoneEmpty .defendingHero .hand)) .self_ (.addPower (.const amount)) =>
          if link.targetsHero && (s.zone (.player link.defender .hand)).isEmpty then some (key, adjust amount) else none
        | .static_ (some (.defendingHeroControlsPermanent filter)) .self_ (.addPower (.const amount)) =>
          if !(permanentDestructionChoices s link.defender filter).isEmpty then some (key, adjust amount) else none
        | .static_ none .self_ (.addPowerIfOnlyAttackerEquippedMatching filter amount) =>
          if link.targetsHero && 0 < s.countMatchingEquippedCards link.attacker filter &&
              s.countMatchingEquippedCards link.defender filter == 0 then some (key, adjust amount) else none
        | .static_ (some (.sourceHasKeyword keyword)) .self_ (.addPower (.const amount)) =>
          if linkHasKeywordBeforePowerComparison s link keyword then some (key, adjust amount) else none
        | .static_ (some (.pitchedForCurrentPlay filter)) .self_ (.addPower (.const amount)) =>
          if link.pitchedForPlay.any (cardFaceMatches filter) then some (key, adjust amount) else none
        | .static_ (some (.defendedByMatching filter)) .self_ (.addPower (.const amount)) =>
          if linkDefendedByMatching s link filter then some (key, adjust amount) else none
        | .static_ (some (.not_ (.sourceDefendedByAtLeast minimum))) .self_ (.addPower (.const amount)) =>
          let defenders := link.defending.countP (s.zone .combatChain).contains
          if defenders < minimum then some (key, adjust amount) else none
        | .static_ (some .attackingHeroWithSoul) .self_ (.addPower (.const amount)) =>
          if link.targetsHero && !(s.zone (.player link.defender .soul)).isEmpty then
            some (key, adjust amount) else none
        | .static_ (some (.chainLinkAtLeast minimum)) .self_ (.addPower (.controlledCardsNamed name factor)) =>
          if minimum ≤ link.linkId.n then
            some (key, adjust (Int.ofNat (factor * s.controlledNamedCardCount link.attacker name)))
          else none
        | .static_ (some (.prevChainLinkNamed name)) .self_ (.addPower amount) =>
          if (s.combat.bind (·.prevLinkOf? source)).any (fun link => (s.linkAttackNames link).contains name) then
            some (key, adjust (evalNumExpr s link.attacker [] amount (some source))) else none
        | .static_ (some (.or_ (.prevChainLinkNamed first) (.prevChainLinkNamed second))) .self_ (.addPower amount) =>
          let qualifies := (s.combat.bind (·.prevLinkOf? source)).any fun prev =>
            (s.linkAttackNames prev).any ([first, second].contains ·)
          if qualifies then some (key, adjust (evalNumExpr s link.attacker [] amount (some source))) else none
        | .static_ (some .activeDefenderInfected) .self_ (.addPower (.const amount)) =>
          if link.targetsHero && (s.zone .combatChain).contains source && s.isInfected link.defender then
            some (key, adjust amount)
          else none
        | _ => none

/-- Each printed modifier applying to attacks below the current matching chain-link count. -/
def belowChainCountPowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  if !(link.attack.any (s.zone .combatChain).contains) ||
      ((link.attackSource.or link.attack).bind s.characteristics).any (·.powerLocked) then [] else
  match link.attack.bind s.characteristics with
  | none => []
  | some attack =>
    let base := (link.attackSource.bind s.characteristics).bind (·.basePower) |>.or attack.basePower
    let allForbidden := attackPowerGainForbidden s link
    let ownOrReactionForbidden := attackOwnOrReactionPowerForbidden s link
    ((activationArenaZones s).flatMap s.zone).flatMap fun source =>
      match s.obj? source, s.objectFace? source with
      | some obj, some face =>
        if obj.faceDown || !(s.characteristics source).any
            (fun chars => chars.controller == attack.controller && !chars.abilitiesLost) then [] else
        face.abilities.zipIdx.filterMap fun (ability, index) =>
          match ability with
          | .static_ none .self_ (.addPowerBelowChainCount supertype amount) =>
            if s.linkHasSupertype link supertype &&
                base.any (fun power => power < Int.ofNat (s.controlledChainLinkCount attack.controller supertype)) then
              let key : ContinuousPowerGainKey := (source, obj.timestamp, 2 * index + 1)
              some (key, permittedPowerDelta (allForbidden ||
                (link.attack == some source && ownOrReactionForbidden)) amount)
            else none
          | _ => none
      | _, _ => []

/-- Independent registered modifiers to this live attack, including their event identities. -/
def registeredLinkPowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  if ((link.attackSource.or link.attack).bind s.characteristics).any (·.powerLocked) then [] else
    let allForbidden := attackPowerGainForbidden s link
    let ownOrReactionForbidden := attackOwnOrReactionPowerForbidden s link
    s.activeEffects.filterMap fun effect =>
      let change : Option Int := match effect.target, effect.op with
        | .attacksTargetingHero player, .addPower amount =>
          if !effect.waitsForNextTurn && link.attackedHeroes.contains player &&
              link.attack.any (s.zone .combatChain).contains then
            some (permittedPowerDelta allForbidden amount)
          else none
        | .attacksByPlayerTargetingHero attacker target, .addPower amount =>
          if !effect.waitsForNextTurn && !link.isPalaceEventAttack && link.attackedHeroes.contains target &&
              liveAttackController s link == attacker && link.attack.any (s.zone .combatChain).contains then
            some (permittedPowerDelta allForbidden amount)
          else none
        | .opposingAttacks player, .addPower amount =>
          if !effect.waitsForNextTurn && liveAttackController s link != player &&
              link.attack.any (s.zone .combatChain).contains then
            some (permittedPowerDelta allForbidden amount)
          else none
        | .chainAttacks, .addPower amount =>
          if effect.duration == .thisCombatChain && link.attack.any (s.zone .combatChain).contains then
            let ownOrReaction := link.attack.any effect.isOwnOrReaction
            some (permittedPowerDelta (allForbidden || (ownOrReactionForbidden && ownOrReaction)) amount)
          else none
        | .attackSubtypeOrdinal ordinal subtypes, .addPower amount =>
          if attackSubtypeOrdinalApplies s link effect ordinal subtypes then
            some (permittedPowerDelta allForbidden amount)
          else none
        | .liveAttacks filter only, .addPower amount =>
          if liveAttackEffectApplies s link effect filter only then
            some (permittedPowerDelta allForbidden amount)
          else none
        | .playTrackedCard id, .addPowerAgainstHeroTalent talent amount =>
          if link.targetsHero && link.attack == some id && s.heroHasTalent link.defender talent then
            some (permittedPowerDelta (allForbidden || (ownOrReactionForbidden && effect.isOwnOrReaction id)) amount)
          else none
        | .player player, .addPowerAgainstHeroTalent talent amount =>
          if link.targetsHero && player == link.attacker && !effect.waitsForNextTurn && s.heroHasTalent link.defender talent then
            let ownOrReaction := link.attack.any effect.isOwnOrReaction
            some (permittedPowerDelta (allForbidden || (ownOrReactionForbidden && ownOrReaction)) amount)
          else none
        | .player player, .addPowerAgainstMarkedHero amount =>
          if link.targetsHero && player == link.attacker && !effect.waitsForNextTurn && isPlayerMarked s link.defender then
            let ownOrReaction := link.attack.any effect.isOwnOrReaction
            some (permittedPowerDelta (allForbidden || (ownOrReactionForbidden && ownOrReaction)) amount)
          else none
        | _, _ => none
      change.map (effect.powerGainKey, ·)

/-- The signed power changes each active weapon ability applies to its attack. -/
def sourceWeaponAttackPowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  if (link.attackSource.bind s.characteristics).any (·.powerLocked) then [] else
    let forbidden := attackPowerGainForbidden s link || attackOwnOrReactionPowerForbidden s link
    (sourceWeaponAttackModifierEntries s link).filterMap fun (key, modifier) =>
      match modifier with
      | .addPower amount => some (key,
          permittedPowerDelta forbidden (evalNumExpr s link.attacker [] amount))
      | _ => none

/-- Include attack-origin, hero, and registered continuous bonuses in the same event history. -/
def linkContinuousPowerChanges (s : GameState) (link : ChainLink) : List (ContinuousPowerGainKey × Int) :=
  let weapon := s.activeEffects.filterMap fun effect => match effect.target, effect.op with
    | .weaponAttacks source, .addPower amount =>
      if link.attackSource != some source then none else
        some (effect.powerGainKey, permittedPowerDelta (attackPowerGainForbidden s link) amount)
    | _, _ => none
  let defenders := nonEquipmentDefenderCount s link
  let fewerDefenders := link.powerForFewerDefenders.filterMap fun (key, limit, bonus, ownOrReaction) =>
    let forbidden := attackPowerGainForbidden s link ||
      (ownOrReaction && attackOwnOrReactionPowerForbidden s link)
    if defenders < limit then some (key, permittedPowerDelta forbidden bonus) else none
  let installed := if ((link.attackSource.or link.attack).bind s.characteristics).any (·.powerLocked) then []
    else (installedFilteredAttackModifierEntries s link).filterMap fun (key, modifier) =>
      match modifier with
      | .addPower amount =>
        let source := key.1
        let own := link.attack == some source || attackReactionEffectSource s source
        let adjust := permittedPowerDelta (attackPowerGainForbidden s link ||
          (attackOwnOrReactionPowerForbidden s link && own))
        some (key, adjust (evalNumExpr s link.attacker [] amount (some source)))
      | _ => none
  heroAttackPowerChanges s link ++ attackOriginPowerChanges s link ++ belowChainCountPowerChanges s link ++ weapon ++
    fewerDefenders ++ installed ++ sourceWeaponAttackPowerChanges s link ++
    linkPiercingPowerChanges s link ++ firstKeywordAttackPowerChanges s link ++ registeredLinkPowerChanges s link

/-- Apply incoming gain replacements to each live continuous modifier before summing power. -/
def linkContinuousPower (s : GameState) (link : ChainLink) : Int :=
  (linkContinuousPowerChanges s link).foldl (fun total (key, raw) =>
    total + linkPowerAfterReplacements s link key raw) 0

/-- Live base power of this attack, falling back to its captured base power. -/
def linkBasePower (s : GameState) (link : ChainLink) : Int :=
  let live := match link.attack, link.attackSource with
    | some attack, some source => attackProxySourceCharacteristics s attack source
    | _, _ => (link.attackSource.or link.attack).bind s.characteristics
  (live.map (·.basePower.getD 0)).getD (link.attackLki.power.getD 0)

/-- Compute attack power and expose the final bonuses that depend on its earlier power. -/
def linkAttackPowerDetails (s : GameState) (link : ChainLink) (powerGrantsGoAgain : Bool) :
    Nat × List (ContinuousPowerGainKey × Int) :=
  let allForbidden := attackPowerGainForbidden s link
  let basePow : Int :=
    match link.attack.bind (objEffectivePower s) with
    | some p => p
    | none =>
      (link.attackLki.power.getD 0) +
        (if link.fixedCombatValuesAtEntry then 0 else permittedPowerDelta allForbidden link.attackLki.powerCounterDelta)
  let fixed := ((link.attackSource.or link.attack).bind s.characteristics).map (·.fixedCombatValues)
  if fixed.getD link.fixedCombatValuesAtEntry then (clampNonNeg basePow, []) else
  let ownOrReactionForbidden := attackOwnOrReactionPowerForbidden s link
  let suppressed := if allForbidden then Int.ofNat (max link.powerGains link.powerBonus.toNat)
    else if ownOrReactionForbidden then Int.ofNat link.ownOrReactionPowerGains else 0
  let conditional := (linkConditionalPowerChanges s link powerGrantsGoAgain).foldl
    (fun total (key, raw) => total + linkPowerAfterReplacements s link key raw) 0
  let ordinary := basePow + link.powerBonus - suppressed +
    conditional + linkContinuousPower s link
  let resolved := link.attack.map fun id =>
    if (s.characteristics id).any (·.powerLocked) then (ordinary, []) else
      let adjust := permittedPowerDelta (allForbidden || ownOrReactionForbidden)
      let stamp := ((s.obj? id).map (·.timestamp)).getD ⟨0⟩
      let printed := (activeAttackPrintedAbilities s id).zipIdx.map fun (ability, index) =>
        ((id, stamp, 2 * index + 1), ability)
      let granted := (linkActiveGrantedAbilities s link).zipIdx.map fun (ability, index) =>
        ((id, stamp, 2 * index), ability)
      let abilities := printed ++ granted
      let attackModifiers := abilities.filterMap fun
        | (key, .static_ none .self_ modifier) => some (key, modifier)
        | _ => none
      let sourceModifiers := (link.attackSource.bind fun source =>
        (s.characteristics source).map (weaponStaticModifierEntries s source)).getD []
      let aboveBase := if ordinary ≤ linkBasePower s link then [] else (attackModifiers ++ sourceModifiers).filterMap fun
        | (key, .addPowerAboveBase amount) => some (key, adjust amount)
        | _ => none
      let applyChanges (total : Int) (changes : List (ContinuousPowerGainKey × Int)) :=
        changes.foldl (fun value (key, raw) => value + linkPowerAfterReplacements s link key raw) total
      let current := applyChanges ordinary aboveBase
      let threshold := abilities.filterMap fun
        | (key, .static_ none .self_ (.addPowerAtThreshold minimum amount)) =>
          if Int.ofNat minimum ≤ current then some (key, adjust amount) else none
        | _ => none
      (applyChanges current threshold, aboveBase ++ threshold)
  let (power, changes) := resolved.getD (ordinary, [])
  (clampNonNeg power, changes)

/-- Compute a link's power with the specified power-dependent Go Again result (CR 6.3.2a). -/
def linkAttackPowerWithGoAgain (s : GameState) (link : ChainLink) (powerGrantsGoAgain : Bool) : Nat :=
  (linkAttackPowerDetails s link powerGrantsGoAgain).1

/-- Whether a card still defending this attack has at least the specified power. -/
def linkHasDefenderWithPowerAtLeast (s : GameState) (link : ChainLink) (power : Nat) : Bool :=
  link.defending.any fun id => (s.zone .combatChain).contains id &&
    (objEffectivePower s id).any (fun defender => decide (power ≤ clampNonNeg defender))

/-- Compare an attack power calculation with the live base power or the last known base power. -/
def linkPowerAboveBase (s : GameState) (link : ChainLink) (power : Nat) : Bool :=
  Int.ofNat power > linkBasePower s link

/-- Check whether this attack has a keyword grant that depends on its power exceeding its base. -/
def linkGrantsKeywordAboveBase (s : GameState) (link : ChainLink) (keyword : KeywordInst) : Bool :=
  !linkAttackKeywordDenied s link keyword && !(keyword == .phantasm && firstAttackPhantasmSuppressed s link) &&
    link.attack.any fun id =>
      (activeAttackPrintedAbilities s id ++ linkActiveGrantedAbilities s link).any fun
        | .static_ none .self_ (.grantKeywordAboveBasePower granted) => granted == keyword
        | _ => false

/-- Test Go Again that depends on the attack's power or its live defenders' power (CR 6.3.3). -/
def linkPowerConditionalGoAgain (s : GameState) (link : ChainLink) (power : Unit → Nat) : Bool :=
  let usesDefenderPower := link.attack.any fun id =>
    (activeAttackPrintedAbilities s id ++ linkActiveGrantedAbilities s link).any fun
      | .static_ none .self_ .goAgainUnlessDefendedByEqualPower => true
      | _ => false
  let usesBasePower := linkGrantsKeywordAboveBase s link .goAgain
  let minimum := link.attack.bind fun id =>
    (activeAttackPrintedAbilities s id ++ linkActiveGrantedAbilities s link).foldl (fun lowest ability =>
      match ability with
      | .static_ none .self_ (.goAgainAtPower limit)
      | .static_ none .self_ (.grantKeywordAtPower .goAgain limit) => some (min limit (lowest.getD limit))
      | _ => lowest) none
  let multipliers := (installedFilteredAttackModifiers s link).filterMap fun (_, modifier) =>
    match modifier with
    | .goAgainAboveBaseMultiple factor => some factor
    | _ => none
  (usesDefenderPower || usesBasePower || minimum.isSome || !multipliers.isEmpty) && !attackCannotGainGoAgain s link &&
    ((usesDefenderPower && !linkHasDefenderWithPowerAtLeast s link (power ())) ||
      (usesBasePower && linkPowerAboveBase s link (power ())) ||
      (minimum.any (fun limit => limit ≤ power ())) ||
      multipliers.any (fun factor => Int.ofNat (power ()) > Int.ofNat factor * linkBasePower s link))

/-- Effective attack power of a chain link, clamped to zero (CR 2.0.3, 6.3.2a, 7.5.2). -/
def linkAttackPower (s : GameState) (link : ChainLink) : Nat :=
  let before := linkAttackPowerWithGoAgain s link false
  if linkPowerConditionalGoAgain s link (fun _ => before) && !linkHasKeywordBeforePowerComparison s link .goAgain then
    linkAttackPowerWithGoAgain s link true
  else before

/-- Compare combat power, including modifiers, with the attack card or source's base power. -/
def linkPowerExceedsBase (s : GameState) (link : ChainLink) : Bool :=
  linkPowerAboveBase s link (linkAttackPower s link)

/-- Whether a stack object represents an attack that can enter the combat chain (CR 7.1, 7.2). -/
def isAttackLayer (s : GameState) (id : ObjId) : Bool :=
  match s.obj? id with
  | none => false
  | some o =>
    match o.kind with
    | .attackProxy _ _ => true
    | .card _ _ | .createdCard _ =>
      match s.cardDefOf? id with
      | some c => (c.front.hasType .action && c.front.hasSubtype .attack) || isPalaceAttackEvent s id
      | none => false
    | _ => false

/-- Attacks currently above base power on open links or awaiting resolution on the stack. -/
def attacksAboveBasePower (s : GameState) : List ObjId :=
  let links := (s.combat.map (·.links)).getD []
  let linked := links.filterMap fun link => do
    let id ← link.attack
    if (s.zone .combatChain).contains id && linkPowerExceedsBase s link then some id else none
  let pending := (s.zone .stack).filter fun id =>
    isAttackLayer s id && (objEffectivePower s id).any fun power =>
      let (source, lkiPower) := match (s.obj? id).map Object.kind with
        | some (.attackProxy source lki) => (source, lki.bind (·.power))
        | _ => (id, none)
      let chars := if source == id then s.characteristics source else
        attackProxySourceCharacteristics s id source (attackPowerRestriction s id).toList
      let base := (chars.bind (·.basePower)).or lkiPower |>.getD 0
      let info := s.layerMeta.getD id.n { controller := (s.obj? id).map (·.controller) |>.getD ⟨0⟩ }
      let suppressed := if chars.any (·.ownOrReactionPowerForbidden) then
          Int.ofNat info.attackOwnOrReactionPowerGains else 0
      let bonus := if chars.any (·.fixedCombatValues) then 0
        else if chars.any (·.powerGainForbidden) then
          info.attackPowerBonus - Int.ofNat (max info.attackPowerGains info.attackPowerBonus.toNat)
        else info.attackPowerBonus - suppressed
      power + bonus > base
  linked ++ pending

/-- Grant a keyword when the live attack meets its printed minimum power (CR 6.3.3). -/
def linkGrantsKeywordAtPower (s : GameState) (link : ChainLink) (keyword : KeywordInst) : Bool :=
  !linkAttackKeywordDenied s link keyword && !(keyword == .phantasm && firstAttackPhantasmSuppressed s link) &&
    link.attack.any fun id =>
      (activeAttackPrintedAbilities s id ++ linkActiveGrantedAbilities s link).any fun
        | .static_ none .self_ (.grantKeywordAtPower granted minimum) =>
          granted == keyword && decide (minimum ≤ linkAttackPower s link)
        | _ => false

/-- Check a keyword of the live attack or of its last known information (CR 3.5.4b, 6.3.2). -/
def linkHasKeyword (s : GameState) (link : ChainLink) (kw : KeywordInst) : Bool :=
  linkHasKeywordBeforePowerComparison s link kw ||
    (if kw == .goAgain then
      linkPowerConditionalGoAgain s link (fun _ => linkAttackPowerWithGoAgain s link false)
    else
      linkGrantsKeywordAtPower s link kw ||
        (linkGrantsKeywordAboveBase s link kw && link.attack.any (attacksAboveBasePower s).contains))

/-- An attack on an open link can restrict responses by that link's original defending hero. -/
def combatResponseRestricted (s : GameState) (player : PlayerId) : Bool :=
  s.combat.any fun chain => chain.links.any fun link =>
    link.defender == player && link.attack.any (fun source =>
      (s.zone .combatChain).contains source &&
      (activeAttackPrintedAbilities s source ++ linkActiveGrantedAbilities s link).any (fun
        | .static_ none .self_ .forbidResponsesUnlessDefendedByEqualPower => true
        | _ => false)) &&
      !linkHasDefenderWithPowerAtLeast s link (linkAttackPower s link)

/-- Preserve live names and available Go Again when an effect moves the attack off its link (CR 3.5.4b). -/
def combatWithDepartingAttackLki (before after : GameState) (events : List Event) : Option CombatChain :=
  let departed := events.filterMap fun
    | .moved id _ .combatChain dst => if dst == .combatChain then none else some id
    | .allyDiedInBanishment source => some source
    | _ => none
  if departed.isEmpty then after.combat else
    after.combat.map fun chain =>
      let links := chain.links.map fun link =>
        let leaves := link.attack.any departed.contains || link.attackSource.any departed.contains
        let namedSourceLeaves := (link.attackSource.or link.attack).any departed.contains
        let keywords := if leaves && linkHasKeyword before link .goAgain then
          insertUnique .goAgain link.grantedKeywords
          else link.grantedKeywords
        let snapshot := if namedSourceLeaves then
          let names := before.linkAttackNames link
          { link.attackLki with name := names.head?.getD "", names }
          else link.attackLki
        { link with grantedKeywords := keywords, attackLki := snapshot }
      { chain with links }

/-- The public effective power of the current attack, when there is an active link. -/
def activeAttackPower? (s : GameState) : Option Nat :=
  (s.combat.bind CombatChain.activeLink?).map (linkAttackPower s)

/-- Power thresholds imposed by the attacking card's current controller's hero. -/
def handDefensePowerLimit? (s : GameState) (link : ChainLink) : Option Nat := do
  let attack ← link.attack
  if link.attackSource.isSome || !(s.zone .combatChain).contains attack then none
  else
    let chars ← s.characteristics attack
    if !(chars.types.contains .action && chars.subtypes.contains .attack) then none else
    let limits := (s.zone (.player chars.controller .hero)).flatMap fun hero =>
      if (s.obj? hero).any (fun obj => !obj.faceDown) &&
          (s.characteristics hero).any (fun live => live.controller == chars.controller && !live.abilitiesLost) then
        ((s.objectFace? hero).map (·.abilities)).getD [] |>.filterMap fun
          | .static_ none .self_ (.forbidHandDefenseAtPowerAtMost maximum) => some maximum
          | _ => none
      else []
    limits.max?

/-- Check the live restriction on defending the active attack from hand. -/
def activeAttackForbidsHandDefense (s : GameState) : Bool :=
  (s.combat.bind CombatChain.activeLink?).any fun link =>
    (handDefensePowerLimit? s link).any fun maximum =>
      (activeAttackPower? s).any (· ≤ maximum)

/-- Each face-up defender with this static ability increases qualifying cards' defense. -/
def powerBasedDefenderBonus (s : GameState) (link : ChainLink) (id : ObjId)
    (defenderPower : Option Int) : Int :=
  if !link.defending.contains id || !(s.printedObjectFace? id).any (·.defense.isSome) then 0 else
  let sources := (s.zone .combatChain).filter fun source =>
    s.isSourceDefending source && (s.obj? source).any (!·.faceDown) &&
      (s.characteristics source).any (!·.abilitiesLost) &&
      (s.objectFace? source).any fun face =>
        face.abilities.contains (.static_ none .self_ .improveDefendersWithPowerAboveAttack)
  if sources.isEmpty || !defenderPower.any (fun power => decide (Int.ofNat (linkAttackPower s link) < power)) then 0
  else Int.ofNat sources.length

/-- Effective defense of the indicated card while it defends this particular attack. -/
def cardDefenseOnLink (s : GameState) (link : ChainLink) (id : ObjId) : Int :=
  let base := (objEffectiveDefense s id).getD 0
  match link.attack, s.objectFace? id, s.characteristics id with
  | some attack, some face, some live =>
    if live.fixedCombatValues then base else
    let adjust := permittedPowerDelta live.defenseGainForbidden
    let granted := if (s.zone .combatChain).contains attack && !(s.obj? attack).any (·.faceDown) &&
        !(s.characteristics attack).any (·.abilitiesLost) then linkActiveGrantedAbilities s link else []
    let abilities := activeAttackPrintedAbilities s attack ++ granted
    let card := { face with
      name := live.name, splitNames := live.names, types := live.types, subtypes := live.subtypes
      supertypes := live.supertypes, keywords := live.keywords, color := live.color, extraColors := live.extraColors }
    let weaponModifier := (sourceWeaponAttackModifiers s link).foldl (fun delta modifier =>
      match modifier with
      | .modifyMatchingDefendersDefense filter amount =>
        if cardFaceMatches filter card then delta + adjust amount else delta
      | _ => delta) 0
    let modifier := abilities.foldl (fun delta ability =>
      match ability with
      | .static_ condition .self_ (.modifyMatchingDefendersDefense filter amount) =>
        if cardFaceMatches filter card && condition.all (evalCondition s link.attacker attack link.playedFromArsenal) then
          delta + adjust amount else delta
      | .static_ condition .self_ (.modifyMatchingDefendersDefenseAtPower minimum filter amount) =>
        if cardFaceMatches filter card && minimum ≤ linkAttackPower s link &&
            condition.all (evalCondition s link.attacker attack link.playedFromArsenal) then
          delta + adjust amount else delta
      | _ => delta) weaponModifier
    base + modifier + powerBasedDefenderBonus s link id live.power
  | _, _, _ => base

/-- Sum of effective defense values `{d}` of all defending cards on a `ChainLink` (CR 7.5.2). -/
def linkTotalDefense (s : GameState) (link : ChainLink) : Nat :=
  let cardSum : Nat := (link.defending.map fun id => clampNonNeg (cardDefenseOnLink s link id)).sum
  clampNonNeg (Int.ofNat cardSum + link.defenseBonus)

/-- Physical combat damage dealt given attack power and total defense: `max(0, atk - def)`
(CR 7.5.2). -/
def calcCombatDamage (atkPower totalDef : Nat) : Nat :=
  atkPower - totalDef

/-- Combat damage proposed to the defending hero after defense and before prevention (CR 7.5.2). -/
def linkDamageBeforePrevention (s : GameState) (link : ChainLink) : Nat :=
  calcCombatDamage (linkAttackPower s link) (linkTotalDefense s link) * link.damageMultiplier

/-- Whether a combat attack hits: strictly positive damage dealt (CR 7.5.3). -/
def didCombatHit (dmg : Nat) : Bool :=
  decide (0 < dmg)

/-- **L5** (independent relational specification of Combat Damage Step) (CR 7.5.2, 7.5.3):
relates `(atkPower, totalDef)` to `(damageDealt, hit)` independently of `calcCombatDamage`. -/
inductive CombatDamageSpec (atkPower totalDef : Nat) : Nat → Bool → Prop where
  /-- Defense meets or exceeds attack power: 0 damage, does not hit. -/
  | blocked (h : atkPower ≤ totalDef) : CombatDamageSpec atkPower totalDef 0 false
  /-- Attack power strictly exceeds defense: deals difference and hits. -/
  | hit (h : totalDef < atkPower) : CombatDamageSpec atkPower totalDef (atkPower - totalDef) true

/-- **L5** (soundness/agreement): `calcCombatDamage` and `didCombatHit` satisfy `CombatDamageSpec`. -/
theorem combatDamage_matches_spec (atkPower totalDef : Nat) :
    CombatDamageSpec atkPower totalDef
      (calcCombatDamage atkPower totalDef)
      (didCombatHit (calcCombatDamage atkPower totalDef)) := by
  unfold calcCombatDamage didCombatHit
  by_cases h : totalDef < atkPower
  · have hpos : 0 < atkPower - totalDef := by omega
    simp only [hpos, decide_true]
    exact CombatDamageSpec.hit h
  · have hle : atkPower ≤ totalDef := by omega
    have hzero : atkPower - totalDef = 0 := by omega
    rw [hzero]
    exact CombatDamageSpec.blocked hle

/-- **L5** (uniqueness): `CombatDamageSpec` determines `(damage, hit)` uniquely. -/
theorem CombatDamageSpec.unique {p d dmg1 dmg2 : Nat} {hit1 hit2 : Bool}
    (h1 : CombatDamageSpec p d dmg1 hit1) (h2 : CombatDamageSpec p d dmg2 hit2) :
    dmg1 = dmg2 ∧ hit1 = hit2 := by
  cases h1 <;> cases h2 <;> first | exact ⟨rfl, rfl⟩ | omega

/-- All currently un-defended armor equipment `ObjId`s in player `p`'s Arena equipment slots. -/
def equipZoneIds (s : GameState) (p : PlayerId) : List ObjId :=
  s.zone (.player p .head) ++ s.zone (.player p .chest) ++
  s.zone (.player p .arms) ++ s.zone (.player p .legs)

/-- Public equipment in a weapon slot can defend, including weapon equipment and off-hands (CR 7.3.2a). -/
def weaponSlotDefenders (s : GameState) (p : PlayerId) : List ObjId :=
  (s.zone (.player p .weapon)).filter fun id =>
    (s.obj? id).any (!·.faceDown) &&
      (s.characteristics id).any (fun chars => chars.types.contains .equipment && chars.controller == p)

/-- A demi-hero with the Equipment type can defend without being equipped (CR 7.3.2a). -/
def heroEquipmentDefenders (s : GameState) (p : PlayerId) : List ObjId :=
  (s.zone (.player p .hero)).filter fun id =>
    (s.obj? id).any (fun object => !object.faceDown && object.demiHeroBaseLife.isSome) &&
      (s.characteristics id).any (fun chars => chars.types.contains .equipment && chars.controller == p)

/-- Whether an active permission allows this player to defend from their arsenal (CR 7.3.2). -/
def canDefendFromArsenal (s : GameState) (p : PlayerId) : Bool :=
  s.activeEffects.any fun effect =>
    effect.target == .player p && !effect.waitsForNextTurn && effect.op == .allowAttackActionDefendFromArsenal

/-- An arsenal card with Ambush can be declared as a defender (CR 8.3.28). -/
def hasAmbush (s : GameState) (id : ObjId) : Bool :=
  (s.characteristics id).any (fun chars => !chars.abilitiesLost && chars.keywords.contains .ambush)

/-- Evaluate Ambush that is functional only in the player's own arsenal (CR 8.3.28). -/
def hasAmbushFromArsenal (s : GameState) (p : PlayerId) (id : ObjId) : Bool :=
  (s.zone (.player p .arsenal)).contains id &&
    (hasAmbush s id || ((s.characteristics id).any (fun chars => chars.controller == p && !chars.abilitiesLost) &&
      (s.objectFace? id).any fun face => face.abilities.any fun
        | .static_ (some (.and_ .sourceInArsenal (.controlledTokenThisTurn token))) .self_ (.grantKeyword .ambush) =>
          s.tokensControlledThisTurn.contains (p, token)
        | _ => false))

/-- Check whether this card permits its own declaration as a defender from arsenal. -/
def hasSelfArsenalDefense (s : GameState) (id : ObjId) : Bool :=
  !(s.characteristics id).any (·.abilitiesLost) &&
    (s.objectFace? id).any (fun face => face.abilities.contains (.static_ none .self_ .mayDefendSelfFromArsenal))

/-- Candidate defenders from the hand, equipment slots, and permitted arsenal cards (CR 7.3.2). -/
def defendCandidateIds (s : GameState) (p : PlayerId) : List ObjId :=
  (s.zone (.player p .hand) ++ equipZoneIds s p ++ weaponSlotDefenders s p ++ heroEquipmentDefenders s p) ++
    ((s.zone (.player p .arsenal)).filter fun id =>
      canDefendFromArsenal s p || hasAmbushFromArsenal s p id || hasSelfArsenalDefense s id)

/-- Check printed equipment restrictions on the defending step of this live attack. -/
def linkForbidsEquipment (s : GameState) (link : ChainLink) : Bool :=
  link.attack.any fun id =>
    (activeAttackPrintedAbilities s id).any fun
      | .static_ none .self_ .forbidEquipmentDefenseOnAttack => true
      | .static_ (some (.boostedThisTurn n)) .self_ .forbidEquipmentDefenseOnAttack =>
        decide (n ≤ s.boostsThisTurn.count link.attacker)
      | _ => false

/-- Check that the attack can receive one more defending card whose type is not Block. -/
def linkCanAddNonBlockDefense (s : GameState) (link : ChainLink) : Bool :=
  let printed := (link.attack.map (activeAttackPrintedAbilities s)).getD []
  let count := link.defending.countP fun id => !(s.characteristics id).any (·.types.contains .block)
  (printed ++ linkActiveGrantedAbilities s link).all fun
    | .static_ none .self_ (.nonBlockDefenseLimit maximum) => decide (count < maximum)
    | _ => true

/-- Check the defending card against live restrictions declared by this attack. -/
def linkAllowsDefender (s : GameState) (link : ChainLink) (id : ObjId) : Bool :=
  let abilities := (link.attack.map (activeAttackPrintedAbilities s)).getD [] ++ linkActiveGrantedAbilities s link
  let sourceRestrictions := if link.attack.any (attackAbilitiesLost s) then [] else
    (link.attackSource.map (activeAttackPrintedAbilities s)).getD []
  let sourceTypes := sourceRestrictions.filterMap fun
    | .static_ none .self_ (.forbidDefendingTypes types) => some types
    | _ => none
  let preceding := (link.attack.bind fun attack => s.combat.bind (·.prevLinkOf? attack)).map (s.linkAttackNames)
  let defender := s.characteristics id
  let countLinks (_ : Unit) := ((s.combat.map (·.links)).getD []).countP fun current =>
    let source := current.attackSource.or current.attack
    ((source.bind s.characteristics).map (·.controller)).getD current.attackLki.controller == link.attacker
  let attacker := (((link.attackSource.or link.attack).bind s.characteristics).map (·.controller)).getD link.attacker
  let defenderAllows :=
    if defender.any (·.abilitiesLost) then true else
    (s.objectFace? id).all fun face => face.abilities.all fun
      | .static_ none .self_ (.onlyDefendAttackBasePowerAtMost maximum) => decide (linkBasePower s link ≤ maximum)
      | .static_ none .self_ (.onlyDefendIfAttackerDestroyed filter) =>
        s.destroyedCardsByPlayerThisTurn.any fun (player, face) =>
          player == attacker && cardFaceMatches filter face
      | _ => true
  defenderAllows && !sourceTypes.any (fun types => defender.any (fun chars => chars.types.any types.contains)) &&
  abilities.all fun
    | .static_ none .self_ (.forbidDefendingSubtype subtype) =>
      !defender.any (fun chars => chars.subtypes.contains subtype)
    | .static_ none .self_ (.forbidDefendingTypes types) =>
      !defender.any (fun chars => chars.types.any types.contains)
    | .static_ none .self_ (.forbidMatchingDefender filter) =>
      !matchesPublicCombatCard s filter id (includeTokens := true)
    | .static_ none .self_ .forbidDefendersNamedInBanishment =>
      !defender.any (fun chars =>
        s.publicObjectsShareCardName (s.faceUpBanishedContents link.defender) chars.allNames)
    | .static_ none .self_ (.onlyActionDefenders attackCards) =>
      defender.any (fun chars =>
        chars.types.contains .action && chars.subtypes.contains .attack == attackCards)
    | .static_ (some (.prevChainLinkNamed name)) .self_ .capDefenderBasePowerByChainLinks =>
      !(preceding.any (·.contains name)) || !defender.any fun chars =>
        chars.types.contains .action && chars.subtypes.contains .attack && chars.basePower.any fun power =>
          decide (Int.ofNat (countLinks ()) < power)
    | .static_ (some (.prevChainLinkNamed name)) .self_ .minimumDefenderCostByChainLinks =>
      !(preceding.any (·.contains name)) ||
        !((defender.bind (·.baseCost)).any fun cost => decide (cost.resources < countLinks ()))
    | .static_ none .self_ (.minimumAttackDefenderCostByEquipped filter) =>
      !defender.any fun chars =>
        chars.types.contains .action && chars.subtypes.contains .attack &&
          chars.baseCost.any fun cost => decide (cost.resources < s.countMatchingEquippedCards link.attacker filter)
    | _ => true

/-- Protect permits a hand card or public equipment to defend a different hero (CR 8.3.31). -/
def canProtectWith (s : GameState) (link : ChainLink) (p : PlayerId) (id : ObjId) : Bool :=
  (link.isPalaceEventAttack || p != link.attacker) && (s.characteristics id).any (fun chars =>
    chars.controller == p && chars.keywords.contains .protect &&
      ((s.zone (.player p .hand)).contains id || chars.types.contains .equipment))

/-- Whether player `p` may legally declare `id` as a defending card on `link` during Defend Step
(CR 7.3.2), enforcing Dominate (CR 8.3.4) and Overpower (CR 8.3.26) hooks. -/
def canDefendWith (s : GameState) (link : ChainLink) (p : PlayerId) (id : ObjId) : Bool :=
  if (p != link.defender && !canProtectWith s link p id) || !link.targetsHero ||
      s.hasObjectRestriction id .preventDefending then
    false
  else if id ∈ defendCandidateIds s p then
    let fromHand := id ∈ s.zone (.player p .hand)
    let fromArsenal := (s.zone (.player p .arsenal)).contains id
    match s.objectFace? id with
    | none => false
    | some face =>
      let needsDraw := !(s.characteristics id).any (·.abilitiesLost) && face.abilities.any fun
        | .static_ none .self_ .onlyDefendIfAttackerDrew => true
        | _ => false
      if s.isCardNameRestricted id || face.defense.isNone || face.hasType .defenseReaction ||
          !linkAllowsDefender s link id ||
          (fromHand && link.handDefenseForbiddenAtDeclaration) ||
          (needsDraw && !s.drewCardThisTurn.contains link.attacker) ||
          ((s.characteristics id).any (·.types.contains .equipment) && linkForbidsEquipment s link) then
        false
      else if !(s.characteristics id).any (·.types.contains .block) && !linkCanAddNonBlockDefense s link then
        false
      else if fromArsenal && !hasAmbushFromArsenal s p id && !cardFaceMatches .attackAction face then
        false
      else if fromHand && linkHasKeyword s link .dominate && 1 ≤ link.defendingFromHand.length then
        false
      else if face.hasType .action && linkHasKeyword s link .overpower &&
          1 ≤ link.defendedActionCount then
        false
      else
        true
  else
    false

/-- A public equipment controlled by the defending hero. -/
def isControlledEquipment (s : GameState) (p : PlayerId) (id : ObjId) : Bool :=
  (s.obj? id).any (fun obj => !obj.faceDown) &&
    (s.characteristics id).any (fun chars => chars.types.contains .equipment && chars.controller == p)

/-- Equipment still required by the live attack before accounting for defense restrictions. -/
def outstandingEquipmentDefense (s : GameState) (link : ChainLink) (p : PlayerId) : Nat :=
  let abilities := (link.attack.map (activeAttackPrintedAbilities s)).getD [] ++ linkActiveGrantedAbilities s link
  let perBoost := if abilities.any (· == .static_ none .self_ .requireEquipmentDefenseForBoosts) then
      s.boostsOnChain.count link.attacker else 0
  let oneIfBoosted := abilities.any (· == .static_ none .self_ .requireEquipmentDefenseAfterBoost) &&
    s.combat.any (fun chain => chain.links.any fun prior =>
      !prior.boostBanishedForPlay.isEmpty && prior.attack.any (fun id =>
        (s.zone .combatChain).contains id && (s.characteristics id).any (·.controller == link.attacker)))
  let oneAlways := link.targetsHero && abilities.contains (.static_ none .self_ .requireEquipmentDefense)
  let required := max perBoost (if oneAlways || oneIfBoosted then 1 else 0)
  required - (link.defendersAgainst link.primaryAttackRecipient).countP (fun id =>
    (s.zone .combatChain).contains id && !link.defendingFromHand.contains id && isControlledEquipment s p id)

/-- Whether this object has a -1 Defense counter. -/
def hasDefenseCounter (s : GameState) (id : ObjId) : Bool :=
  (s.obj? id).any (fun obj => 0 < obj.counterCount .minusOneDefense)

/-- Equipment with -1 Defense counters still required by the live attack. -/
def outstandingCounterEquipmentDefense (s : GameState) (link : ChainLink) (p : PlayerId) : Nat :=
  let abilities := (link.attack.map (activeAttackPrintedAbilities s)).getD [] ++ linkActiveGrantedAbilities s link
  let required := abilities.foldl (fun required ability => match ability with
    | .static_ none .self_ (.requireCounterEquipmentDefenseByEquipped filter) =>
      max required (s.countMatchingEquippedCards link.attacker filter)
    | _ => required) 0
  required - (link.defendersAgainst link.primaryAttackRecipient).countP (fun id =>
    (s.zone .combatChain).contains id && !link.defendingFromHand.contains id &&
      isControlledEquipment s p id && hasDefenseCounter s id)

/-- Equipment named by requirements on this hero's defense against this attacker. -/
def outstandingExactEquipmentDefense (s : GameState) (link : ChainLink) (p : PlayerId) : List ObjId :=
  s.activeEffects.filterMap fun effect => do
    let .obj id := effect.target | none
    let .requireDefenseAgainstController defender := effect.op | none
    let satisfied := (link.defendersAgainst link.primaryAttackRecipient).contains id && (s.zone .combatChain).contains id
    if defender == p && effect.controller == link.attacker && !effect.waitsForNextTurn && !satisfied then some id
    else none

/-- Equipment requirements that may be satisfied by one declaration at the same time. -/
structure EquipmentDefenseNeed where
  /-- Any eligible equipment can satisfy this many requirements. -/
  ordinary : Nat
  /-- This many defenders need at least one -1 Defense counter. -/
  withCounter : Nat
  /-- Each entry requires that exact equipment, with repetitions for separate effects. -/
  exactEquipment : List ObjId

/-- Total individual requirements left to satisfy. -/
def EquipmentDefenseNeed.total (need : EquipmentDefenseNeed) : Nat :=
  need.ordinary + need.withCounter + need.exactEquipment.length

/-- A qualifying card can satisfy several requirements with one defense declaration. -/
def EquipmentDefenseNeed.consume (need : EquipmentDefenseNeed) (id : ObjId) (hasCounter : Bool) :
    EquipmentDefenseNeed :=
  ⟨need.ordinary - 1, need.withCounter - (if hasCounter then 1 else 0), need.exactEquipment.filter (· != id)⟩

/-- Track the hypothetical declaration for the restrictions that inspect the link's defenders. -/
def previewDefender (s : GameState) (link : ChainLink) (p : PlayerId) (id : ObjId) : ChainLink :=
  link.addDefender id (id ∈ s.zone (.player p .hand)) ((s.objectFace? id).any (·.hasType .action))

/-- Find the greatest number of individual requirements the remaining equipment can satisfy
together without violating defense restrictions. -/
def equipmentDefenseCapacity (s : GameState) (p : PlayerId) :
    List ObjId → ChainLink → EquipmentDefenseNeed → Nat
  | [], _, _ => 0
  | id :: rest, link, need =>
    if need.total = 0 then 0
    else
      let reduced := need.consume id (hasDefenseCounter s id)
      if reduced.total < need.total && canDefendWith s link p id then
        let picked := need.total - reduced.total +
          equipmentDefenseCapacity s p rest (previewDefender s link p id) reduced
        if picked = need.total then picked
        else max picked (equipmentDefenseCapacity s p rest link need)
      else
        equipmentDefenseCapacity s p rest link need

/-- Keep declarations tied for the most equipment defenders still attainable. -/
def bestDefenderChoices (scored : List (ObjId × Nat)) : List ObjId × Bool :=
  let best := (scored.map Prod.snd).max?.getD 0
  ((scored.filter (fun choice => choice.2 == best)).map Prod.fst, best == 0)

private theorem bestDefenderChoices_has_choice {scored : List (ObjId × Nat)}
    (h : (bestDefenderChoices scored).2 = false) : ∃ id, id ∈ (bestDefenderChoices scored).1 := by
  unfold bestDefenderChoices at *
  cases hbest : (scored.map Prod.snd).max? with
  | none => simp [hbest] at h
  | some best =>
    obtain ⟨choice, hchoice, hscore⟩ := List.mem_map.mp (List.max?_mem hbest)
    exact ⟨choice.1, List.mem_map.mpr ⟨choice, List.mem_filter.mpr
      ⟨hchoice, by simp [hscore]⟩, rfl⟩⟩

/-- Return the choices that preserve the best attainable equipment count, and whether the
defender may finish declaring defenders. An ordinary block is legal if it preserves that count. -/
def defendingOptionsForLink (s : GameState) (link : ChainLink) (p : PlayerId) :
    List ObjId × Bool :=
  let legal := (defendCandidateIds s p).filter (canDefendWith s link p)
  let need : EquipmentDefenseNeed :=
    ⟨outstandingEquipmentDefense s link p, outstandingCounterEquipmentDefense s link p,
      outstandingExactEquipmentDefense s link p⟩
  if p = link.defender ∧ need.total ≠ 0 then
    let equipment := (equipZoneIds s p ++ weaponSlotDefenders s p ++ heroEquipmentDefenders s p)
    let equipment := (equipment.filter (isControlledEquipment s p)).eraseDups
    let scored := legal.map fun id =>
      let remaining := if equipment.contains id then need.consume id (hasDefenseCounter s id) else need
      (id, need.total - remaining.total +
        equipmentDefenseCapacity s p (equipment.erase id) (previewDefender s link p id) remaining)
    bestDefenderChoices scored
  else (legal, true)

/-- Legal defender choices and permission to finish the active Defend Step. -/
def defendingOptions (s : GameState) (p : PlayerId) : List ObjId × Bool :=
  match s.combat.bind CombatChain.activeLink? with
  | none => ([], true)
  | some link => defendingOptionsForLink s link p

theorem canDefendWith_of_mem_defendingOptions {s : GameState} {p : PlayerId} {id : ObjId}
    (h : id ∈ (defendingOptions s p).1) :
    ∃ link, s.combat.bind CombatChain.activeLink? = some link ∧ canDefendWith s link p id = true := by
  unfold defendingOptions at h
  split at h
  · simp at h
  · rename_i link hlink
    refine ⟨link, hlink, ?_⟩
    by_cases needed : p = link.defender ∧ (EquipmentDefenseNeed.mk (outstandingEquipmentDefense s link p)
        (outstandingCounterEquipmentDefense s link p) (outstandingExactEquipmentDefense s link p)).total ≠ 0
    · simp only [defendingOptionsForLink, ite_eq_left needed] at h
      unfold bestDefenderChoices at h
      obtain ⟨choice, hchoice, rfl⟩ := List.mem_map.mp h
      obtain ⟨candidate, hcandidate, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hchoice).1
      exact (List.mem_filter.mp hcandidate).2
    · simp only [defendingOptionsForLink, ite_eq_right needed] at h
      exact (List.mem_filter.mp h).2

theorem defendingOptions_has_choice {s : GameState} {p : PlayerId}
    (h : (defendingOptions s p).2 = false) : ∃ id, id ∈ (defendingOptions s p).1 := by
  unfold defendingOptions at *
  split at h
  · simp at h
  · rename_i link _
    by_cases needed : p = link.defender ∧ (EquipmentDefenseNeed.mk (outstandingEquipmentDefense s link p)
        (outstandingCounterEquipmentDefense s link p) (outstandingExactEquipmentDefense s link p)).total ≠ 0
    · simp only [defendingOptionsForLink, ite_eq_left needed] at h ⊢
      exact bestDefenderChoices_has_choice h
    · simp [defendingOptionsForLink, needed] at h

/-- Read the index, use limit and cost of the weapon's attack ability (CR 5.2.2, 8.3.1). -/
def weaponAttackSpec? (c : CardDef) : Option (Nat × Bool × AssetCost) :=
  c.front.abilities.zipIdx.findSome? fun (ability, index) =>
    match ability with
    | .activated .action once cost _ _ _ ed =>
      if ed.body == .prim .weaponAttack then
        some (index, once, { cost with actionPoints := max cost.actionPoints 1 })
      else none
    | _ => none

/-- Read the effect definition of the weapon's native attack activation. -/
def weaponAttackEffectDef? (card : CardDef) : Option EffectDef := do
  let (index, _, _) ← weaponAttackSpec? card
  let .activated _ _ _ _ _ _ effect ← card.front.abilities[index]? | none
  return effect

/-- Read the weapon's attack cost, falling back to the standard action point. -/
def weaponAttackCost (c : CardDef) : AssetCost :=
  ((weaponAttackSpec? c).map fun (_, _, cost) => cost).getD { actionPoints := 1 }

/-- Additional counters removed from a weapon to pay its attack activation (CR 5.2.2b). -/
def weaponAttackCounterCost? (c : CardDef) : Option (Nat × CounterKind × Nat) := do
  let (index, _, _) ← weaponAttackSpec? c
  let .activated _ _ _ [{ cost := .removeCounters kind n, optional := false, cond := none }] _ _ _ ←
    c.front.abilities[index]? | none
  return (index, kind, n)

/-- Counters placed on the source as a mandatory weapon attack cost (CR 5.2.2b). -/
def weaponAttackAddCounterCost? (c : CardDef) : Option (Nat × CounterKind × Nat) := do
  let (index, _, _) ← weaponAttackSpec? c
  let .activated _ _ _ [{ cost := .addCounters kind n, optional := false, cond := none }] _ _ _ ←
    c.front.abilities[index]? | none
  return (index, kind, n)

/-- Identify a printed attack ability with a mandatory tap of its source (CR 8.5.55). -/
def weaponAttackTapCost? (c : CardDef) : Option Nat :=
  c.front.abilities.zipIdx.findSome? fun (ability, index) =>
    match ability with
    | .activated .action _ _ costs _ _ effect =>
      if effect.body == .prim .weaponAttack && costs.contains { cost := .tapSource } then some index else none
    | _ => none

/-- Read the cost that schedules the source's destruction when the chain closes. -/
def weaponAttackCombatCloseCost? (c : CardDef) : Option Nat := do
  let (index, _, _) ← weaponAttackSpec? c
  let .activated _ _ _ costs _ _ _ ← c.front.abilities[index]? | none
  if costs.contains { cost := .destroySelfOnCombatClose } then some index else none

/-- The ability index that a successful activation uses up for this turn. -/
def limitedWeaponAttackIndex? (c : CardDef) : Option Nat := do
  let (index, once, _) ← weaponAttackSpec? c
  if once then some index else none

/-- Whether an effect grants this player one extra attack with this weapon (CR 5.2.3c). -/
def ContinuousEffect.allowsWeaponAttack (effect : ContinuousEffect) (p : PlayerId) (weapon : ObjId) : Bool :=
  effect.controller == p && effect.target == .obj weapon && effect.op == .allowWeaponAttack

/-- Whether this weapon's printed limit of one is raised to two. -/
def allowsSecondWeaponAttack (effects : List ContinuousEffect) (p : PlayerId) (weapon : ObjId) : Bool :=
  effects.any fun effect => effect.controller == p && effect.target == .obj weapon &&
    effect.op == .allowSecondWeaponAttack && !effect.waitsForNextTurn

/-- The normal attack limit plus each active effect granting all matching weapons another use. -/
def weaponAttackLimit (s : GameState) (effects : List ContinuousEffect) (p : PlayerId) (weapon : ObjId) : Nat :=
  let limit := if allowsSecondWeaponAttack effects p weapon then 2 else 1
  limit + effects.countP fun effect =>
    match effect.target with
    | .matchingCard owner _ =>
      owner == p && effect.op == .allowSecondWeaponAttack && !effect.waitsForNextTurn &&
        (s.characteristics weapon).any (fun chars => effect.appliesTo chars weapon)
    | _ => false

/-- Read the weapon attack ability, including an action-phase ability granted to an aura. -/
def weaponAttackCardDef? (s : GameState) (id : ObjId) : Option CardDef := do
  let card ← s.cardDefOf? id
  return match s.auraWeaponGrant? id with
  | none => card
  | some (_, power, resources, _) =>
    let attack := Ability.activated .action true { resources } [] none false { body := .prim .weaponAttack }
    let front := { card.front with
      types := insertUnique .weapon card.front.types
      power := some power
      abilities := card.front.abilities ++ [attack] }
    { card with front }

/-- Capture an aura attack's granted characteristics in case its provider ceases to exist. -/
def weaponProxyLki (s : GameState) (id : ObjId) (p : PlayerId) : LkiSnapshot :=
  let lki := captureLki s id p
  let hasGoAgain := (weaponAttackCardDef? s id).any fun card =>
    (weaponAttackSpec? card).any fun (index, _, _) =>
      match card.front.abilities[index]? with
      | some (.activated _ _ _ _ _ goAgain _) => goAgain
      | _ => false
  let lki := if hasGoAgain then { lki with keywords := insertUnique .goAgain lki.keywords } else lki
  match s.auraWeaponGrant? id, s.characteristics id with
  | some (_, _, _, goAgain), some chars =>
    let inherited := chars.keywords.filter (· != .goAgain)
    { lki with
      types := chars.types, subtypes := chars.subtypes, supertypes := chars.supertypes
      power := chars.power.map (· - lki.powerCounterDelta)
      keywords := if goAgain then insertUnique .goAgain inherited else inherited }
  | _, _ => lki

/-- Weapon attack sources can stay on an open combat chain between links (CR 1.4.3, 7.6). -/
def weaponAttackCandidateIds (s : GameState) (p : PlayerId) : List ObjId :=
  let linked := ((s.combat.map (·.links)).getD []).filterMap fun link =>
    if link.attacker == p then link.attackSource else none
  let auras := if s.active == some p then
    ((activationArenaZones s).flatMap s.zone).filter fun id =>
      (s.auraWeaponGrant? id).isSome && (s.characteristics id).any (·.controller == p)
    else []
  (s.zone (.player p .weapon) ++ (linked.filter (s.zone .combatChain).contains) ++ auras).eraseDups

/-- Whether a printed weapon attack requires a paid play from banishment first. -/
def weaponNeedsBanishedPlay (card : CardDef) : Bool :=
  (weaponAttackSpec? card).any fun (index, _, _) =>
    match card.front.abilities[index]? with
    | some (.activated _ _ _ _ (some .playedFromBanishmentThisTurn) _ _) => true
    | _ => false

/-- Whether player `p` may activate a weapon attack with `weaponId` while holding priority
(CR 1.4.3, 7.1, 7.6): must be `p`'s Action Phase, empty stack, combat chain either closed or in
Resolution Step, with an available weapon activation and `1 ≤ AP`. -/
def canAttackWithWeapon (s : GameState) (p : PlayerId) (weaponId : ObjId) : Bool :=
  let chainReady :=
    match s.combat with
    | none => true
    | some cc => cc.step == .resolution
  s.phase == .actionPhase &&
  s.active == some p &&
  (s.zone .stack).isEmpty &&
  chainReady &&
  1 ≤ (s.poolOf p).actionPoints &&
  s.canTakeAction p &&
  !s.prohibitsActionCategory p true &&
  !(s.activeEffects.any fun effect => effect.op == .forbidOpponentWeaponAttacks &&
    (match effect.target with | .player protector => protector != p | _ => false)) &&
  (weaponId ∈ weaponAttackCandidateIds s p) &&
  !s.prohibitsAttacksAtPower p ((s.characteristics weaponId).bind (·.basePower)) &&
  !s.isFrozen weaponId &&
  !(s.characteristics weaponId).any (s.equipmentActivationsDisabled weaponId) &&
  match weaponAttackCardDef? s weaponId with
  | some c =>
    let uses := ((limitedWeaponAttackIndex? c).map fun index => s.activatedThisTurn.count (weaponId, index)).getD 0
    let permitted := weaponAttackLimit s s.activeEffects p weaponId
    let canPayCounters := (weaponAttackCounterCost? c).all fun (_, kind, n) =>
      (s.obj? weaponId).any (fun weapon => decide (n ≤ weapon.counterCount kind))
    let canTap := (weaponAttackTapCost? c).all fun _ =>
      (s.obj? weaponId).any (fun weapon => !weapon.tapped)
    let meetsAttackCondition := (weaponAttackSpec? c).all fun (index, _, _) =>
      match c.front.abilities[index]? with
      | some (.activated _ _ _ _ (some (.rolledDieResult minimum maximum)) _ _) =>
        s.rolledDieResult p minimum maximum
      | some (.activated _ _ _ _ (some (.equippedCountGe filter minimum)) _ _) =>
        decide (minimum ≤ s.countMatchingEquippedCards p filter)
      | some (.activated _ _ _ _ (some .crankedThisTurn) _ _) =>
        s.crankedThisTurn.contains p
      | some (.activated _ _ _ _ (some (.controlsAttackWithSupertype supertype)) _ _) =>
        s.controlsAttackWithSupertype p supertype
      | some (.activated _ _ _ _ (some (.handCountEq count)) _ _) =>
        (s.zone (.player p .hand)).length == count
      | _ => true
    let life := (weaponAttackCost c).life
    let canPayLife := life == 0 || decide (Int.ofNat life ≤ s.lifeOf p)
    c.isWeapon && (c.front.power.isSome || (weaponAttackSpec? c).isSome) && canPayCounters && canTap && canPayLife &&
      meetsAttackCondition &&
      (!weaponNeedsBanishedPlay c || s.playedFromBanishmentThisTurn.contains p) &&
      (uses < permitted || s.activeEffects.any (fun effect => effect.allowsWeaponAttack p weaponId))
  | none => false

/-- Whether an active aura suppresses equipment wear for a low-power attack it defended. -/
def equipmentWearSuppressed (s : GameState) (id : ObjId) (controller : PlayerId) : Bool :=
  let links := (s.combat.map (·.links)).getD []
  let installed := ((installedArenaZones s).flatMap s.zone) ++ installedAurasOnChain s
  installed.any fun source =>
    (s.obj? source).any (!·.faceDown) &&
      (s.characteristics source).any (fun chars => chars.controller == controller && !chars.abilitiesLost) &&
      (s.objectFace? source).any (fun face => face.abilities.any fun
        | .static_ none .self_ (.suppressEquipmentWearAtAttackPower maximum) =>
          links.any fun link => link.defending.contains id &&
            link.closingPower.any (fun power => decide (power ≤ maximum))
        | _ => false)

/-- The effective keywords that apply to an equipment card when the chain closes. -/
@[irreducible] def equipmentWearKeywords (s : GameState) (id : ObjId) (fallback : List KeywordInst) :
    List KeywordInst :=
  match s.characteristics id with
  | none => fallback
  | some chars =>
    if (chars.keywords.contains .battleworn || chars.keywords.contains .temper) &&
        equipmentWearSuppressed s id chars.controller then
      chars.keywords.filter (fun keyword => keyword != .battleworn && keyword != .temper)
    else chars.keywords

/-- Return an Arena equipment card `id` from `Zone.combatChain` during Close Step (CR 7.7),
applying Battleworn (CR 8.3.2), Blade Break (CR 8.3.3), Temper (CR 8.3.10), or Guardwell
(CR 8.3.36). Surviving equipment returns via Arena → Arena `moveObj`, preserving exact `ObjId`
and counters (CR 3.0.9). -/
def applyEquipmentWear (s : GameState) (id : ObjId) : GameState × List Event :=
  match s.obj? id, s.cardDefOf? id with
  | some o, some c =>
    let kws := equipmentWearKeywords s id c.front.keywords
    let holder := if isPalaceEvent s id then o.controller else o.owner
    let slotZone : Zone :=
      match c.equipSlot? with
      | some .head => .player holder .head
      | some .chest => .player holder .chest
      | some .arms => .player holder .arms
      | some .legs => .player holder .legs
      | none => if o.demiHeroBaseLife.isSome then .player o.controller .hero else .player holder .weapon
    let placement := destroyedCardPlacement s id o.owner
    let destination := placement.1
    let position := placement.2.1
    let faceDown := placement.2.2
    if kws.contains .bladeBreak then
      match moveRuleObj s id destination position faceDown with
      | some (s1, id') =>
        let destroyed := if s1.locate id' == some destination then [Event.destroyed id] else []
        (s1, ruleMoveEvents s id id' .combatChain destination ++ destroyed)
      | none => (s, [])
    else if kws.contains .temper then
      let s1 := updateSingleObject s id fun obj => obj.addCounterVal .minusOneDefense 1
      let effDef := (objEffectiveDefense s1 id).getD 0
      if effDef ≤ 0 then
        match moveRuleObj s1 id destination position faceDown with
        | some (s2, id') =>
          let destroyed := if s2.locate id' == some destination then [Event.destroyed id] else []
          (s2, ruleMoveEvents s1 id id' .combatChain destination ++ destroyed)
        | none => (s1, [])
      else
        match moveRuleObj s1 id slotZone .top false with
        | some (s2, id') => (s2, [.moved id id' .combatChain slotZone])
        | none => (s1, [])
    else if kws.contains .battleworn then
      let s1 := updateSingleObject s id fun obj => obj.addCounterVal .minusOneDefense 1
      match moveRuleObj s1 id slotZone .top false with
      | some (s2, id') => (s2, [.moved id id' .combatChain slotZone])
      | none => (s1, [])
    else if kws.contains .guardwell then
      let curDef := clampNonNeg ((objEffectiveDefense s id).getD 0)
      let s1 := updateSingleObject s id fun obj => obj.addCounterVal .minusOneDefense curDef
      match moveRuleObj s1 id slotZone .top false with
      | some (s2, id') => (s2, [.moved id id' .combatChain slotZone])
      | none => (s1, [])
    else
      match moveRuleObj s id slotZone .top false with
      | some (s1, id') => (s1, [.moved id id' .combatChain slotZone])
      | none => (s, [])
  | _, _ => (s, [])

/-- `applyEquipmentWear` preserves `WF`. -/
theorem applyEquipmentWear_wf {s : GameState} (hwf : s.WF) (id : ObjId) :
    (applyEquipmentWear s id).1.WF := by
  unfold applyEquipmentWear
  cases s.obj? id with
  | none => exact hwf
  | some o =>
    cases s.cardDefOf? id with
    | none => exact hwf
    | some c =>
      dsimp only
      let placement := destroyedCardPlacement s id o.owner
      split
      · cases hm : moveRuleObj s id placement.1 placement.2.1 placement.2.2 with
        | none => exact hwf
        | some res => exact moveObj_wf hwf hm
      · split
        · have hwf1 := updateSingleObject_wf hwf id (fun obj => obj.addCounterVal .minusOneDefense 1)
          split
          · cases hm : moveRuleObj _ id placement.1 placement.2.1 placement.2.2 with
            | none => exact hwf1
            | some res => exact moveObj_wf hwf1 hm
          · cases hm : moveRuleObj _ id _ .top false with
            | none => exact hwf1
            | some res => exact moveObj_wf hwf1 hm
        · split
          · have hwf1 := updateSingleObject_wf hwf id (fun obj => obj.addCounterVal .minusOneDefense 1)
            cases hm : moveRuleObj _ id _ .top false with
            | none => exact hwf1
            | some res => exact moveObj_wf hwf1 hm
          · split
            · have hwf1 := updateSingleObject_wf hwf id
                (fun obj => obj.addCounterVal .minusOneDefense (clampNonNeg ((objEffectiveDefense s id).getD 0)))
              cases hm : moveRuleObj _ id _ .top false with
              | none => exact hwf1
              | some res => exact moveObj_wf hwf1 hm
            · cases hm : moveRuleObj s id _ .top false with
              | none => exact hwf
              | some res => exact moveObj_wf hwf hm

/-- `applyEquipmentWear` preserves `OwnerOk`. -/
theorem applyEquipmentWear_ownerOk {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (id : ObjId) :
    (applyEquipmentWear s id).1.OwnerOk := by
  unfold applyEquipmentWear
  cases s.obj? id with
  | none => exact hok
  | some o =>
    cases s.cardDefOf? id with
    | none => exact hok
    | some c =>
      dsimp only
      let placement := destroyedCardPlacement s id o.owner
      split
      · cases hm : moveRuleObj s id placement.1 placement.2.1 placement.2.2 with
        | none => exact hok
        | some res => exact moveObj_ownerOk hwf hok hm
      · split
        · have hwf1 := updateSingleObject_wf hwf id (fun obj => obj.addCounterVal .minusOneDefense 1)
          have hok1 := updateSingleObject_ownerOk hok id (fun obj => Object.addCounterVal_owner obj .minusOneDefense 1)
          split
          · cases hm : moveRuleObj _ id placement.1 placement.2.1 placement.2.2 with
            | none => exact hok1
            | some res => exact moveObj_ownerOk hwf1 hok1 hm
          · cases hm : moveRuleObj _ id _ .top false with
            | none => exact hok1
            | some res => exact moveObj_ownerOk hwf1 hok1 hm
        · split
          · have hwf1 := updateSingleObject_wf hwf id (fun obj => obj.addCounterVal .minusOneDefense 1)
            have hok1 := updateSingleObject_ownerOk hok id (fun obj => Object.addCounterVal_owner obj .minusOneDefense 1)
            cases hm : moveRuleObj _ id _ .top false with
            | none => exact hok1
            | some res => exact moveObj_ownerOk hwf1 hok1 hm
          · split
            · have hwf1 := updateSingleObject_wf hwf id
                (fun obj => obj.addCounterVal .minusOneDefense (clampNonNeg ((objEffectiveDefense s id).getD 0)))
              have hok1 := updateSingleObject_ownerOk hok id
                (fun obj => Object.addCounterVal_owner obj .minusOneDefense (clampNonNeg ((objEffectiveDefense s id).getD 0)))
              cases hm : moveRuleObj _ id _ .top false with
              | none => exact hok1
              | some res => exact moveObj_ownerOk hwf1 hok1 hm
            · cases hm : moveRuleObj s id _ .top false with
              | none => exact hok
              | some res => exact moveObj_ownerOk hwf hok hm

/-- `applyEquipmentWear` preserves `physIds` (I1). -/
theorem applyEquipmentWear_physIds {s : GameState} (hwf : s.WF) (id : ObjId) :
    (applyEquipmentWear s id).1.physIds.Perm s.physIds := by
  unfold applyEquipmentWear
  cases s.obj? id with
  | none => exact List.Perm.refl _
  | some o =>
    cases s.cardDefOf? id with
    | none => exact List.Perm.refl _
    | some c =>
      dsimp only
      let placement := destroyedCardPlacement s id o.owner
      split
      · cases hm : moveRuleObj s id placement.1 placement.2.1 placement.2.2 with
        | none => exact List.Perm.refl _
        | some res => exact moveObj_physIds hwf hm
      · split
        · have hwf1 := updateSingleObject_wf hwf id (fun obj => obj.addCounterVal .minusOneDefense 1)
          have hp1 := updateSingleObject_physIds s id (fun obj => Object.addCounterVal_kind obj .minusOneDefense 1)
          split
          · cases hm : moveRuleObj _ id placement.1 placement.2.1 placement.2.2 with
            | none => rw [hp1]
            | some res => exact (moveObj_physIds hwf1 hm).trans (by rw [hp1])
          · cases hm : moveRuleObj _ id _ .top false with
            | none => rw [hp1]
            | some res => exact (moveObj_physIds hwf1 hm).trans (by rw [hp1])
        · split
          · have hwf1 := updateSingleObject_wf hwf id (fun obj => obj.addCounterVal .minusOneDefense 1)
            have hp1 := updateSingleObject_physIds s id (fun obj => Object.addCounterVal_kind obj .minusOneDefense 1)
            cases hm : moveRuleObj _ id _ .top false with
            | none => rw [hp1]
            | some res => exact (moveObj_physIds hwf1 hm).trans (by rw [hp1])
          · split
            · have hwf1 := updateSingleObject_wf hwf id
                (fun obj => obj.addCounterVal .minusOneDefense (clampNonNeg ((objEffectiveDefense s id).getD 0)))
              have hp1 := updateSingleObject_physIds s id
                (fun obj => Object.addCounterVal_kind obj .minusOneDefense (clampNonNeg ((objEffectiveDefense s id).getD 0)))
              cases hm : moveRuleObj _ id _ .top false with
              | none => rw [hp1]
              | some res => exact (moveObj_physIds hwf1 hm).trans (by rw [hp1])
            · cases hm : moveRuleObj s id _ .top false with
              | none => exact List.Perm.refl _
              | some res => exact moveObj_physIds hwf hm

/-- `applyEquipmentWear` preserves `config` and `playRollback`. -/
theorem applyEquipmentWear_meta (s : GameState) (id : ObjId) :
    (applyEquipmentWear s id).1.config = s.config ∧
    (applyEquipmentWear s id).1.playRollback = s.playRollback := by
  unfold applyEquipmentWear
  cases s.obj? id with
  | none => exact ⟨rfl, rfl⟩
  | some o =>
    cases s.cardDefOf? id with
    | none => exact ⟨rfl, rfl⟩
    | some c =>
      dsimp only
      let placement := destroyedCardPlacement s id o.owner
      split
      · cases hm : moveRuleObj s id placement.1 placement.2.1 placement.2.2 with
        | none => exact ⟨rfl, rfl⟩
        | some res => exact moveObj_config_rollback hm
      · split
        · have hm1 := updateSingleObject_meta s id (fun obj => obj.addCounterVal .minusOneDefense 1)
          split
          · cases hm : moveRuleObj _ id placement.1 placement.2.1 placement.2.2 with
            | none => exact hm1
            | some res =>
              have h2 := moveObj_config_rollback hm
              exact ⟨h2.1.trans hm1.1, h2.2.trans hm1.2⟩
          · cases hm : moveRuleObj _ id _ .top false with
            | none => exact hm1
            | some res =>
              have h2 := moveObj_config_rollback hm
              exact ⟨h2.1.trans hm1.1, h2.2.trans hm1.2⟩
        · split
          · have hm1 := updateSingleObject_meta s id (fun obj => obj.addCounterVal .minusOneDefense 1)
            cases hm : moveRuleObj _ id _ .top false with
            | none => exact hm1
            | some res =>
              have h2 := moveObj_config_rollback hm
              exact ⟨h2.1.trans hm1.1, h2.2.trans hm1.2⟩
          · split
            · have hm1 := updateSingleObject_meta s id
                (fun obj => obj.addCounterVal .minusOneDefense (clampNonNeg ((objEffectiveDefense s id).getD 0)))
              cases hm : moveRuleObj _ id _ .top false with
              | none => exact hm1
              | some res =>
                have h2 := moveObj_config_rollback hm
                exact ⟨h2.1.trans hm1.1, h2.2.trans hm1.2⟩
            · cases hm : moveRuleObj s id _ .top false with
              | none => exact ⟨rfl, rfl⟩
              | some res => exact moveObj_config_rollback hm

/-- The Arena zone to which a non-equipped attack source returns (CR 7.7.5). -/
def returningAttackPermanent (s : GameState) (source : ObjId) : Option Zone :=
  s.combat.bind fun chain => chain.links.findSome? fun link =>
    if link.attackSource == some source then
      match link.attackSourceOrigin with
      | some (.player player kind) =>
        if ([.permanent, .hero, .head, .chest, .arms, .legs] : List ZoneKind).contains kind then
          some (.player player kind) else none
      | _ => none
    else none

/-- Clean up a single object `id` from `Zone.combatChain` during Close Step (CR 7.7). -/
def closeChainObj (s : GameState) (id : ObjId) : GameState × List Event :=
  if isPalaceAttackEvent s id then
    match moveObj s id .eventDeck .bottom true with
    | some (moved, current) => (moved, [.moved id current .combatChain .eventDeck])
    | none => (s, [])
  else
  match returningAttackPermanent s id with
  | some origin =>
    match moveObj s id origin .top false with
    | some (returned, same) => (returned, [.moved id same .combatChain origin])
    | none => (s, [])
  | none =>
    match s.obj? id with
    | none => (s, [])
    | some o =>
      match o.kind with
      | .attackProxy _ _ | .token _ | .layer _ _ _ _ =>
        (removeNonPhysObj s id, [])
      | .card _ _ | .createdCard _ =>
        match s.cardDefOf? id with
        | some c =>
          if c.isWeapon && !(c.isEquipment && s.isSourceDefending id) then
            match moveRuleObj s id (.player o.owner .weapon) .top false with
            | some (s1, id') => (s1, [.moved id id' .combatChain (.player o.owner .weapon)])
            | none => (s, [])
          else if c.isEquipment || o.demiHeroBaseLife.isSome then
            applyEquipmentWear s id
          else
            match moveRuleObj s id (.player o.owner .graveyard) .top false with
            | some (s1, id') => (s1, ruleMoveEvents s id id' .combatChain (.player o.owner .graveyard))
            | none => (s, [])
        | none =>
          match moveRuleObj s id (.player o.owner .graveyard) .top false with
          | some (s1, id') => (s1, ruleMoveEvents s id id' .combatChain (.player o.owner .graveyard))
          | none => (s, [])

/-- Clean up a list of objects from `Zone.combatChain`. -/
def closeChainList (s : GameState) : List ObjId → GameState × List Event
  | [] => (s, [])
  | id :: rest =>
    let (s1, es1) := closeChainObj s id
    let (s2, es2) := closeChainList s1 rest
    (s2, es1 ++ es2)

/-- Settle defending equipment before clearing the attacks that can modify its defense (CR 7.7). -/
def combatCloseOrder (s : GameState) : List ObjId :=
  let (equipment, others) := (s.zone .combatChain).partition fun id =>
    (s.cardDefOf? id).any CardDef.isEquipment || (s.obj? id).any (·.demiHeroBaseLife.isSome)
  equipment ++ others

/-- Snapshot link power before equipment starts leaving the combat chain. -/
def snapshotClosingAttackPower (s : GameState) : GameState :=
  { s with combat := s.combat.map fun chain => { chain with links := chain.links.map fun link =>
      { link with closingPower := some (linkAttackPower s link) } } }

/-- Complete Close Step (CR 7.7): wear/return equipment and weapons, send non-equipment cards to
owner's graveyard, remove attack-proxies, expire chain-scoped continuous effects, and clear
`s.combat := none`. -/
def closeCombatChainStep (s : GameState) : GameState × List Event :=
  let (s1, es) := closeChainList (snapshotClosingAttackPower s) (combatCloseOrder s)
  let s2 := (s1.expireEffects .thisChainLink).expireEffects .thisCombatChain
  ({ s2 with
    combat := none
    boostsOnChain := []
    layerMeta := (combatCloseOrder s).foldl (fun layers id =>
      if (layers.get? id.n).any (!·.replicatedChainFaces.isEmpty) then layers.erase id.n else layers) s2.layerMeta
    delayedTriggers := s2.delayedTriggers.filter fun trigger => match trigger.watch with
      | .attackActionHitsThisChain | .combatLinkResolves _ => false
      | _ => true }, es)

/-- `closeChainObj` preserves `WF`. -/
theorem closeChainObj_wf {s : GameState} (hwf : s.WF) (id : ObjId) :
    (closeChainObj s id).1.WF := by
  unfold closeChainObj
  split
  · cases hm : moveObj s id .eventDeck .bottom true with
    | none => exact hwf
    | some _ => exact moveObj_wf hwf hm
  · cases returningAttackPermanent s id with
    | some origin =>
      dsimp only
      cases hm : moveObj s id origin .top false with
      | none => exact hwf
      | some _ => exact moveObj_wf hwf hm
    | none =>
      cases s.obj? id with
      | none => exact hwf
      | some o =>
        dsimp only
        cases o.kind with
        | attackProxy _ _ | token _ | layer _ _ _ _ => exact removeNonPhysObj_wf hwf id
        | card _ _ | createdCard _ =>
          dsimp only
          cases s.cardDefOf? id with
          | none =>
            dsimp only
            cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => exact hwf
            | some res => exact moveObj_wf hwf hm
          | some c =>
            dsimp only
            split
            · cases hm : moveRuleObj s id _ .top false with
              | none => exact hwf
              | some res => exact moveObj_wf hwf hm
            · split
              · exact applyEquipmentWear_wf hwf id
              · cases hm : moveRuleObj s id _ .top false with
                | none => exact hwf
                | some res => exact moveObj_wf hwf hm

/-- `closeChainObj` preserves `OwnerOk`. -/
theorem closeChainObj_ownerOk {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (id : ObjId) :
    (closeChainObj s id).1.OwnerOk := by
  unfold closeChainObj
  split
  · cases hm : moveObj s id .eventDeck .bottom true with
    | none => exact hok
    | some _ => exact moveObj_ownerOk hwf hok hm
  · cases returningAttackPermanent s id with
    | some origin =>
      dsimp only
      cases hm : moveObj s id origin .top false with
      | none => exact hok
      | some _ => exact moveObj_ownerOk hwf hok hm
    | none =>
      cases s.obj? id with
      | none => exact hok
      | some o =>
        dsimp only
        cases o.kind with
        | attackProxy _ _ | token _ | layer _ _ _ _ => exact removeNonPhysObj_ownerOk hok id
        | card _ _ | createdCard _ =>
          dsimp only
          cases s.cardDefOf? id with
          | none =>
            dsimp only
            cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => exact hok
            | some res => exact moveObj_ownerOk hwf hok hm
          | some c =>
            dsimp only
            split
            · cases hm : moveRuleObj s id _ .top false with
              | none => exact hok
              | some res => exact moveObj_ownerOk hwf hok hm
            · split
              · exact applyEquipmentWear_ownerOk hwf hok id
              · cases hm : moveRuleObj s id _ .top false with
                | none => exact hok
                | some res => exact moveObj_ownerOk hwf hok hm

/-- `closeChainObj` preserves `physIds` (I1). -/
theorem closeChainObj_physIds {s : GameState} (hwf : s.WF) (id : ObjId) :
    (closeChainObj s id).1.physIds.Perm s.physIds := by
  unfold closeChainObj
  split
  · cases hm : moveObj s id .eventDeck .bottom true with
    | none => exact List.Perm.refl _
    | some _ => exact moveObj_physIds hwf hm
  · cases returningAttackPermanent s id with
    | some origin =>
      dsimp only
      cases hm : moveObj s id origin .top false with
      | none => exact List.Perm.refl _
      | some _ => exact moveObj_physIds hwf hm
    | none =>
      cases s.obj? id with
      | none => exact List.Perm.refl _
      | some o =>
        dsimp only
        cases o.kind with
        | attackProxy _ _ | token _ | layer _ _ _ _ => exact removeNonPhysObj_physIds hwf id
        | card _ _ | createdCard _ =>
          dsimp only
          cases s.cardDefOf? id with
          | none =>
            dsimp only
            cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => exact List.Perm.refl _
            | some res => exact moveObj_physIds hwf hm
          | some c =>
            dsimp only
            split
            · cases hm : moveRuleObj s id _ .top false with
              | none => exact List.Perm.refl _
              | some res => exact moveObj_physIds hwf hm
            · split
              · exact applyEquipmentWear_physIds hwf id
              · cases hm : moveRuleObj s id _ .top false with
                | none => exact List.Perm.refl _
                | some res => exact moveObj_physIds hwf hm

/-- `closeChainObj` preserves `config` and `playRollback`. -/
theorem closeChainObj_meta (s : GameState) (id : ObjId) :
    (closeChainObj s id).1.config = s.config ∧
    (closeChainObj s id).1.playRollback = s.playRollback := by
  unfold closeChainObj
  split
  · cases hm : moveObj s id .eventDeck .bottom true with
    | none => exact ⟨rfl, rfl⟩
    | some _ => exact moveObj_config_rollback hm
  · cases returningAttackPermanent s id with
    | some origin =>
      dsimp only
      cases hm : moveObj s id origin .top false with
      | none => exact ⟨rfl, rfl⟩
      | some _ => exact moveObj_config_rollback hm
    | none =>
      cases s.obj? id with
      | none => exact ⟨rfl, rfl⟩
      | some o =>
        dsimp only
        cases o.kind with
        | attackProxy _ _ | token _ | layer _ _ _ _ => exact removeNonPhysObj_meta s id
        | card _ _ | createdCard _ =>
          dsimp only
          cases s.cardDefOf? id with
          | none =>
            dsimp only
            cases hm : moveRuleObj s id (.player o.owner .graveyard) .top false with
            | none => exact ⟨rfl, rfl⟩
            | some res => exact moveObj_config_rollback hm
          | some c =>
            dsimp only
            split
            · cases hm : moveRuleObj s id _ .top false with
              | none => exact ⟨rfl, rfl⟩
              | some res => exact moveObj_config_rollback hm
            · split
              · exact applyEquipmentWear_meta s id
              · cases hm : moveRuleObj s id _ .top false with
                | none => exact ⟨rfl, rfl⟩
                | some res => exact moveObj_config_rollback hm

/-- `closeChainList` preserves `WF`, `OwnerOk`, `physIds`, `config`, and `playRollback`. -/
theorem closeChainList_inv :
    ∀ (ids : List ObjId) {s : GameState}, s.WF → s.OwnerOk →
      (closeChainList s ids).1.WF ∧
      (closeChainList s ids).1.OwnerOk ∧
      (closeChainList s ids).1.physIds.Perm s.physIds ∧
      (closeChainList s ids).1.config = s.config ∧
      (closeChainList s ids).1.playRollback = s.playRollback
  | [], _, hwf, hok => ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | id :: rest, s, hwf, hok => by
    unfold closeChainList
    have hwf1 := closeChainObj_wf hwf id
    have hok1 := closeChainObj_ownerOk hwf hok id
    have hp1 := closeChainObj_physIds hwf id
    have hm1 := closeChainObj_meta s id
    obtain ⟨hwf2, hok2, hp2, hc2, hr2⟩ := closeChainList_inv rest hwf1 hok1
    exact ⟨hwf2, hok2, hp2.trans hp1, hc2.trans hm1.1, hr2.trans hm1.2⟩

/-- `closeCombatChainStep` preserves `WF`, `OwnerOk`, `physIds`, `config`, and `playRollback`. -/
theorem closeCombatChainStep_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    (closeCombatChainStep s).1.WF ∧
    (closeCombatChainStep s).1.OwnerOk ∧
    (closeCombatChainStep s).1.physIds.Perm s.physIds ∧
    (closeCombatChainStep s).1.config = s.config ∧
    (closeCombatChainStep s).1.playRollback = s.playRollback := by
  unfold closeCombatChainStep
  have hclosing : (snapshotClosingAttackPower s).WF := GameState.WF.congr hwf rfl rfl rfl rfl
  have howner : (snapshotClosingAttackPower s).OwnerOk := GameState.OwnerOk.congr hok rfl rfl
  have hinv := closeChainList_inv (combatCloseOrder s) hclosing howner
  cases hcl : closeChainList (snapshotClosingAttackPower s) (combatCloseOrder s) with
  | mk s1 es =>
    rw [hcl] at hinv
    obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := hinv
    dsimp only [GameState.expireEffects]
    exact ⟨GameState.WF.congr hwf1 rfl rfl rfl rfl,
           GameState.OwnerOk.congr hok1 rfl rfl,
           hp1, hc1, hr1⟩

/-- Remove any stale `attackProxy` on `Zone.combatChain` whose `sourceObj` equals `weaponId`
when the same weapon attacks again on a subsequent Chain Link (CR 1.4.3).
The previous link's `attackLki` remains intact in `CombatChain.links`. -/
def removeStaleProxies (s : GameState) (weaponId : ObjId) : List ObjId → GameState
  | [] => s
  | id :: rest =>
    let s1 :=
      match s.obj? id with
      | some o =>
        match o.kind with
        | .attackProxy src _ => if src == weaponId then removeNonPhysObj s id else s
        | _ => s
      | none => s
    removeStaleProxies s1 weaponId rest

/-- `removeStaleProxies` preserves `WF`, `OwnerOk`, `physIds`, `config`, and `playRollback`. -/
theorem removeStaleProxies_inv (weaponId : ObjId) :
    ∀ (ids : List ObjId) {s : GameState}, s.WF → s.OwnerOk →
      (removeStaleProxies s weaponId ids).WF ∧
      (removeStaleProxies s weaponId ids).OwnerOk ∧
      (removeStaleProxies s weaponId ids).physIds.Perm s.physIds ∧
      (removeStaleProxies s weaponId ids).config = s.config ∧
      (removeStaleProxies s weaponId ids).playRollback = s.playRollback
  | [], _, hwf, hok => ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | id :: rest, s, hwf, hok => by
    unfold removeStaleProxies
    have h1 : let s1 :=
      match s.obj? id with
      | some o =>
        match o.kind with
        | .attackProxy src _ => if src == weaponId then removeNonPhysObj s id else s
        | _ => s
      | none => s
      s1.WF ∧ s1.OwnerOk ∧ s1.physIds.Perm s.physIds ∧
      s1.config = s.config ∧ s1.playRollback = s.playRollback := by
      cases s.obj? id with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some o =>
        dsimp only
        cases o.kind with
        | attackProxy src _ =>
          dsimp only
          by_cases heq : (src == weaponId) = true
          · simp only [heq, ↓reduceIte]
            have hm := removeNonPhysObj_meta s id
            exact ⟨removeNonPhysObj_wf hwf id, removeNonPhysObj_ownerOk hok id,
                   removeNonPhysObj_physIds hwf id, hm.1, hm.2⟩
          · simp only [heq]
            exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | card _ _ | createdCard _ | token _ | layer _ _ _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := h1
    obtain ⟨hwf2, hok2, hp2, hc2, hr2⟩ := removeStaleProxies_inv weaponId rest hwf1 hok1
    exact ⟨hwf2, hok2, hp2.trans hp1, hc2.trans hc1, hr2.trans hr1⟩

/-- The controller of a declared combat target is the defending hero (CR 7.2.3b). -/
def AttackTarget.defendingHero (s : GameState) : AttackTarget → Option PlayerId
  | .hero p => some p
  | .ally id | .spectra id => (s.characteristics id).map (·.controller)

/-- Detect the arena zone from which an attack source can move onto the chain. -/
def attackSourceEntryZone (s : GameState) (attacker : PlayerId) (source : ObjId) : Option Zone :=
  (s.locate source).filter fun zone =>
    match zone with
    | .player _ .weapon | .player _ .permanent =>
      (s.characteristics source).any (fun chars => chars.controller == attacker)
    | .player _ .hero =>
      (s.obj? source).any (fun obj => obj.demiHeroBaseLife.isSome && obj.controller == attacker)
    | .player _ kind =>
      ZoneKind.equipmentSlots.contains kind &&
        (s.characteristics source).any (fun chars => chars.subtypes.contains .ally && chars.controller == attacker)
    | _ => false

/-- Move an attack source from its arena zone to the combat chain (CR 7.2.2b). -/
def enterAttackSource (s : GameState) (attacker : PlayerId) (source : Option ObjId) :
    GameState × List Event :=
  match source with
  | none => (s, [])
  | some source =>
    match attackSourceEntryZone s attacker source with
    | none => (s, [])
    | some origin =>
      match moveObj s source .combatChain .top false with
      | some (entered, same) => (entered, [.moved source same origin .combatChain])
      | none => (s, [])

/-- Source movement preserves the physical-card pool and arena invariants. -/
theorem enterAttackSource_inv (s : GameState) (attacker : PlayerId) (source : Option ObjId)
    (hwf : s.WF) (hok : s.OwnerOk) :
    let entered := (enterAttackSource s attacker source).1
    entered.WF ∧ entered.OwnerOk ∧ entered.physIds.Perm s.physIds ∧
      entered.config = s.config ∧ entered.playRollback = s.playRollback := by
  cases source with
  | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | some id =>
    unfold enterAttackSource
    dsimp only
    cases attackSourceEntryZone s attacker id with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some origin =>
      cases hm : moveObj s id .combatChain .top false with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some _ =>
        have same := moveObj_config_rollback hm
        exact ⟨moveObj_wf hwf hm, moveObj_ownerOk hwf hok hm, moveObj_physIds hwf hm, same.1, same.2⟩

/-- Settle effects that wait for an attack against a hero of the specified class. -/
def consumeHeroTargetedAttackPower (s : GameState) (attacker : PlayerId) (defenders : List PlayerId)
    (attack : ObjId) (info : LayerInfo) : LayerInfo × List ContinuousEffect :=
  let heroes := defenders.flatMap fun defender => s.zone (.player defender .hero)
  let supertypes := heroes.flatMap fun hero => ((s.characteristics hero).map (·.supertypes)).getD []
  let powerDelta (amount : Int) :=
    s.printedPowerGainAdjustment attack (permittedPowerDelta (cardPowerGainForbidden s attack) amount)
  s.activeEffects.foldr (fun effect (layer, remaining) =>
    match effect.target, effect.op with
    | .nextAttackTargetingHeroClass class_, .addPower amount =>
      if effect.controller == attacker && !effect.waitsForNextTurn && supertypes.contains (.class_ class_) then
        (layer.addAttackPower (powerDelta amount) (effect.isOwnOrReaction attack), effect.afterUse?.toList ++ remaining)
      else (layer, effect :: remaining)
    | _, _ => (layer, effect :: remaining)) (info, [])

/-- Transition an attack card or weapon attack-proxy `layerId` from `Zone.stack` onto a new
`ChainLink` on `Zone.combatChain` at the start of Attack Step (CR 1.4.3, 7.2). -/
def enterAttackStep (s : GameState) (layerId : ObjId) (attacker : PlayerId) :
    GameState × ObjId × List Event :=
  let recipient := (s.layerMeta.get? layerId.n).bind (·.attackRecipient)
  let defender := (recipient.bind (AttackTarget.defendingHero s)).getD (evalPlayerRef s attacker .opposingHero)
  let srcWeapon? : Option ObjId :=
    match s.obj? layerId with
    | some o =>
      match o.kind with
      | .attackProxy wid _ => some wid
      | _ => none
    | none => none
  -- If same weapon attacks again on Link 2+, clean up old attack-proxy (CR 1.4.3)
  let s0 :=
    match srcWeapon? with
    | some wid => removeStaleProxies s wid (s.zone .combatChain)
    | none => s
  let (s1, esWep) := enterAttackSource s0 attacker srcWeapon?
  -- Move the attack card / attack-proxy from stack to combatChain
  let (s2, atkId, esAtk) :=
    match moveObj s1 layerId .combatChain .top false with
    | some (sa, aid) => (sa, aid, [Event.moved layerId aid .stack .combatChain])
    | none => (s1, layerId, [])
  let info := s.layerMeta.getD layerId.n { controller := attacker }
  let (announcedInfo, attackEffects) := if srcWeapon?.isSome && !info.nextAttackEffectsConsumed && !esAtk.isEmpty then
    consumeNextAttackEffects s layerId info (paidPlay := false)
    else (info, s2.activeEffects)
  let heroes := (recipient.getD (.hero defender) :: info.additionalAttackRecipients).filterMap
    fun | .hero hero => some hero | _ => none
  let eventAttack := isPalaceAttackEvent s layerId
  let (attackInfo, currentEffects) :=
    if !eventAttack && !esAtk.isEmpty && !heroes.isEmpty then
      consumeHeroTargetedAttackPower { s2 with activeEffects := attackEffects } attacker heroes atkId announcedInfo
    else (announcedInfo, attackEffects)
  let firstAttacks := if eventAttack then s2.firstAttacksTargetingThisTurn else heroes.foldl (fun history hero =>
    { s2 with firstAttacksTargetingThisTurn := history }.firstAttackTargetsIncluding hero layerId)
    s2.firstAttacksTargetingThisTurn
  let attackState : GameState := { s2 with
    continuousPowerGainBonuses := carryAttackPowerGainsToChain s2 currentEffects layerId atkId
    firstAttacksTargetingThisTurn := firstAttacks.map fun (hero, attack) =>
      (hero, if attack == layerId then atkId else attack)
    activeEffects := currentEffects.map fun effect =>
      let followed := effect.followPlayedCard layerId atkId
      match effect.target, effect.op with
      | .nextAttack filter, .addSupertype _ =>
        if !eventAttack && effect.controller == attacker && !effect.waitsForNextTurn && !esAtk.isEmpty &&
            (attackLayerFace? s layerId (beforePayment := true)).any (fun (face, proxy) =>
              (!filter.isWeaponAttack || (proxy && face.hasType .weapon)) && cardFaceMatches filter face) then
          { followed with target := .playTrackedCard atkId }
        else followed
      | _, _ => followed
    delayedTriggers := s2.delayedTriggers.map fun trigger =>
      if trigger.watch == .combatClose && trigger.source == layerId then
        { trigger with source := atkId }
      else trigger
    cardColorsPlayedThisTurn := s2.cardColorsPlayedThisTurn.map fun (player, color, played) =>
      (player, color, if played == layerId then atkId else played)
    cardPlaysThisTurn := s2.cardPlaysThisTurn.map fun play =>
      if play.object == layerId then { play with object := atkId } else play }
  let entry := { attackState with layerMeta := attackState.layerMeta.insert atkId.n attackInfo }
  let original := captureLki entry atkId attacker
  let lki := { original with
    supertypes := (attackState.attackScopedSupertypes atkId).foldl
      (fun tags supertype => insertUnique supertype tags) original.supertypes }
  let prevLinks := match s2.combat with | some cc => cc.links | none => []
  let newLink : ChainLink :=
    { linkId := ⟨prevLinks.length + 1⟩
      turnAttackOrdinal := s.attacksThisTurn.count attacker + 1
      priorAttackSubtypes := some (s.attackSubtypesThisTurn.filterMap fun (player, subtypes) =>
        if player == attacker then some subtypes else none)
      priorAttackSupertypes := s.attackSupertypesThisTurn.filterMap fun (player, supertype) =>
        if player == attacker then some supertype else none
      priorAttackKeywords := s.attackKeywordsThisTurn
      priorSourceWeaponAttacks := (srcWeapon?.map s.weaponSourcesAttackedThisTurn.count).getD 0
      declaredX := attackInfo.variableResources.getD 0
      attacker := attacker
      defender := defender
      attackRecipient := recipient
      additionalAttackRecipients := attackInfo.additionalAttackRecipients
      attack := some atkId
      playedCardSupertypes := attackInfo.attackLayerCardSupertypes
      attackSource := srcWeapon?
      attackSourceOrigin := srcWeapon?.bind fun source =>
        let origin := (attackSourceEntryZone s0 attacker source).or
          (prevLinks.findSome? fun link =>
            if link.attackSource == some source then link.attackSourceOrigin else none)
        let unequips := (s0.characteristics source).any (fun chars => !chars.abilitiesLost) &&
          (s0.objectFace? source).any (·.abilities.contains (.static_ none .self_ .unequipOnAttack))
        match origin with
        | some (.player player .weapon) =>
          if unequips then some (.player player .permanent) else origin
        | _ => origin
      playedFromHand := !eventAttack && !attackInfo.generatedAttack && (s.obj? layerId).any (·.kind.isCard) &&
        !attackInfo.fromArsenal && !attackInfo.fromBanished && !attackInfo.fromGraveyard
      playedFromArsenal := attackInfo.fromArsenal
      playedFromBanished := attackInfo.fromBanished
      playedAttackNames := if !eventAttack && (s.obj? layerId).any (·.kind.isCard) then
        ((s.objectFace? layerId).map CardFace.names).getD [] else []
      attackLki := lki
      fixedCombatValuesAtEntry := (entry.characteristics (srcWeapon?.getD atkId)).any (·.fixedCombatValues)
      discardedForPlay := attackInfo.discardedForPlay
      boostBanishedForPlay := attackInfo.boostBanishedForPlay
      pitchedForPlay := attackInfo.pitchedForPlay
      effectCostBanished := attackInfo.effectCostBanished
      chargedCards := attackInfo.chargedCards
      runeGated := attackInfo.runeGated
      additionalCostPaid := attackInfo.additionalCostPaid
      cardsScrapped := attackInfo.cardsScrapped
      fusedTalents := attackInfo.fusedTalents
      chargedColor := attackInfo.chargedColor
      powerBonus := attackInfo.attackPowerBonus
      powerGains := attackInfo.attackPowerGains
      ownOrReactionPowerGains := attackInfo.attackOwnOrReactionPowerGains
      powerForFewerDefenders := attackInfo.attackPowerForFewerDefenders
      grantedKeywords := attackInfo.attackKeywords
      goAgainForbidden := attackInfo.attackGoAgainForbidden
      printedGoAgainAtEntry := (entry.objectFace? atkId).any (·.keywords.contains .goAgain) &&
        (entry.characteristics atkId).any (·.keywords.contains .goAgain)
      firstWateryGravePlay := attackInfo.firstWateryGravePlay
      grantedAbilities := attackInfo.attackAbilities
      grantedPowerAbilities := attackInfo.attackPowerAbilities
      grantedPowerAbilityOrigins := attackInfo.attackPowerAbilityOrigins }
  let combat := { (s2.combat.getD { step := .attack }) with
    step := .attack, links := newLink :: prevLinks, remainingDefenseGroups := [], damageTargetOrder := [] }
  let weaponAttack := (srcWeapon?.bind attackState.characteristics).filter (·.types.contains .weapon)
  let weaponHistory := weaponAttack.map (fun weapon => (attacker, weapon.subtypes))
  let s3 := { attackState with
    combat := some combat
    attacksThisTurn := if eventAttack then s2.attacksThisTurn else attacker :: s2.attacksThisTurn
    attackNamesThisTurn := if eventAttack then s2.attackNamesThisTurn else ((attackState.characteristics (srcWeapon?.getD atkId)).map DerivedChars.name).getD lki.name ::
      s2.attackNamesThisTurn
    attackSubtypesThisTurn := if eventAttack then s2.attackSubtypesThisTurn
      else (attacker, lki.subtypes) :: s2.attackSubtypesThisTurn
    attackSupertypesThisTurn := lki.supertypes.foldl (fun history supertype =>
      insertUnique (attacker, supertype) history) s2.attackSupertypesThisTurn
    attackKeywordsThisTurn := (lki.keywords ++ attackInfo.attackKeywords).foldl (fun history keyword =>
      if linkAttackKeywordDenied attackState newLink keyword then history
      else insertUnique (attacker, keyword) history) s2.attackKeywordsThisTurn
    attackRecipientsThisTurn := if eventAttack then s2.attackRecipientsThisTurn
      else newLink.attackedHeroes ++ s2.attackRecipientsThisTurn
    heroAttacksThisTurn := if eventAttack then s2.heroAttacksThisTurn
      else (newLink.attackedHeroes.map (attacker, ·)) ++ s2.heroAttacksThisTurn
    weaponAttackersThisTurn := if lki.types.contains .weapon then
      insertUnique attacker s2.weaponAttackersThisTurn else s2.weaponAttackersThisTurn
    weaponAttacksThisTurn := weaponHistory.toList ++ s2.weaponAttacksThisTurn
    weaponSourcesAttackedThisTurn := if weaponAttack.isSome then srcWeapon?.toList ++ s2.weaponSourcesAttackedThisTurn
      else s2.weaponSourcesAttackedThisTurn
    attackCardAttackersThisTurn := if srcWeapon?.isNone && lki.types.contains .action &&
        lki.subtypes.contains .attack then
      insertUnique attacker s2.attackCardAttackersThisTurn else s2.attackCardAttackersThisTurn
    layerMeta :=
      let layers := s2.layerMeta.erase layerId.n
      if esAtk.isEmpty || attackInfo.replicatedChainFaces.isEmpty then layers
      else layers.insert atkId.n { controller := attacker, replicatedChainFaces := attackInfo.replicatedChainFaces } }
  let conditionalGoAgain := (s3.objectFace? atkId).any (fun face => face.abilities.any fun
      | .static_ (some .playedFromArsenal) .self_ (.grantKeyword .goAgain) =>
        newLink.playedFromArsenal
      | .static_ (some .playedFromBanished) .self_ (.grantKeyword .goAgain) =>
        newLink.playedFromBanished
      | .static_ (some .playedFromOwnBanished) .self_ (.grantKeyword .goAgain) =>
        newLink.playedFromBanished && newLink.attackLki.owner == attacker
      | .static_ (some .dealtDamageToDefendingHeroThisTurn) .self_ (.grantKeyword .goAgain) =>
        s3.attackControllerDamagedDefendingHero atkId
      | .static_ (some .cardEnteredBanishedThisTurn) .self_ (.grantKeyword .goAgain) =>
        s3.cardsEnteredBanishedThisTurn.contains attacker
      | .static_ (some .nonAttackActionPlayedThisTurn) .self_ (.grantKeyword .goAgain) =>
        s3.nonAttackActionsThisTurn.contains attacker
      | .static_ (some (.banishedForPlayMatches filter minimum)) .self_ (.grantKeyword .goAgain) =>
        decide (minimum ≤ newLink.effectCostBanished.countP (cardFaceMatches filter))
      | _ => false) &&
    (s3.characteristics atkId).any (fun chars => chars.keywords.contains .goAgain)
  let captured :=
    if (s3.objectFace? atkId).any (fun face => face.abilities.any fun
      | .static_ (some (.chainLinkAtLeast minimum)) .self_ (.addPower (.const _)) =>
        decide (minimum ≤ newLink.linkId.n)
      | .static_ (some .discardedSixPowerThisTurn) .self_ _ =>
        s3.discardedSixPowerThisTurn.contains attacker
      | .static_ (some (.lastDiscardedMatches filter)) .self_ (.addPower (.const _)) =>
        newLink.discardedForPlay.any (cardFaceMatches filter)
      | .static_ (some (.banishedForPlayMatches filter minimum)) .self_ _ =>
        decide (minimum ≤ newLink.effectCostBanished.countP (cardFaceMatches filter))
      | .static_ (some .precedingAttackHit) .self_ (.addPower (.const _)) => prevLinks.head?.any (·.hit)
      | .static_ (some .playedFromBanished) .self_ _ => newLink.playedFromBanished
      | .static_ (some .playedFromOwnBanished) .self_ _ =>
        newLink.playedFromBanished && newLink.attackLki.owner == attacker
      | .static_ (some .attackEnteredOutsideHandOrArsenal) .self_ (.addPower (.const _)) =>
        s3.attackEnteredOutsideHandOrArsenal atkId
      | .static_ (some (.chargedColorForPlay color)) .self_ _ => newLink.chargedColor == some color
      | .static_ (some (.precedingAttackHasSupertype supertype)) .self_ _ =>
        s3.precedingAttackHasSupertype atkId supertype
      | .static_ (some .cardEnteredBanishedThisTurn) .self_ _ => s3.cardsEnteredBanishedThisTurn.contains attacker
      | _ => false) then
      match s3.characteristics atkId with
      | some chars => { lki with power := chars.power.map (· - lki.powerCounterDelta), keywords := chars.keywords }
      | none => lki
    else lki
  let entered := { newLink with
    attackLki := captured
    conditionalGoAgainAtEntry := conditionalGoAgain }
  ({ s3 with combat := some { combat with links := entered :: prevLinks } }, atkId, esWep ++ esAtk)

/-- `enterAttackStep` preserves `WF`, `OwnerOk`, `physIds`, `config`, and `playRollback`. -/
theorem enterAttackStep_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (layerId : ObjId) (attacker : PlayerId) :
    (enterAttackStep s layerId attacker).1.WF ∧
    (enterAttackStep s layerId attacker).1.OwnerOk ∧
    (enterAttackStep s layerId attacker).1.physIds.Perm s.physIds ∧
    (enterAttackStep s layerId attacker).1.config = s.config ∧
    (enterAttackStep s layerId attacker).1.playRollback = s.playRollback := by
  unfold enterAttackStep
  dsimp only
  let srcWeapon? : Option ObjId :=
    match s.obj? layerId with
    | some o =>
      match o.kind with
      | .attackProxy wid _ => some wid
      | _ => none
    | none => none
  let s0 :=
    match srcWeapon? with
    | some wid => removeStaleProxies s wid (s.zone .combatChain)
    | none => s
  have h0 : s0.WF ∧ s0.OwnerOk ∧ s0.physIds.Perm s.physIds ∧
      s0.config = s.config ∧ s0.playRollback = s.playRollback := by
    dsimp only [s0]
    cases srcWeapon? with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some wid => exact removeStaleProxies_inv wid (s.zone .combatChain) hwf hok
  obtain ⟨hwf0, hok0, hp0, hc0, hr0⟩ := h0
  let p1 := enterAttackSource s0 attacker srcWeapon?
  have h1 := enterAttackSource_inv s0 attacker srcWeapon? hwf0 hok0
  obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := h1
  let p2 :=
    match moveObj p1.1 layerId .combatChain .top false with
    | some (sa, aid) => (sa, aid, [Event.moved layerId aid .stack .combatChain])
    | none => (p1.1, layerId, [])
  have h2 : p2.1.WF ∧ p2.1.OwnerOk ∧ p2.1.physIds.Perm p1.1.physIds ∧
      p2.1.config = p1.1.config ∧ p2.1.playRollback = p1.1.playRollback := by
    dsimp only [p2]
    cases hm : moveObj p1.1 layerId .combatChain .top false with
    | none => exact ⟨hwf1, hok1, List.Perm.refl _, rfl, rfl⟩
    | some res =>
      have hmeta := moveObj_config_rollback hm
      exact ⟨moveObj_wf hwf1 hm, moveObj_ownerOk hwf1 hok1 hm,
             moveObj_physIds hwf1 hm, hmeta.1, hmeta.2⟩
  obtain ⟨hwf2, hok2, hp2, hc2, hr2⟩ := h2
  exact ⟨GameState.WF.congr hwf2 rfl rfl rfl rfl,
         GameState.OwnerOk.congr hok2 rfl rfl,
         (hp2.trans hp1).trans hp0,
         (hc2.trans hc1).trans hc0,
         (hr2.trans hr1).trans hr0⟩

end Fab

end
