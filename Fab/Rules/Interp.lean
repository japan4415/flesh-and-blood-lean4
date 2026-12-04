module

public import Fab.Rules.Move
public import Fab.Rules.Reorder
public import Fab.Rules.Add
public import Fab.Rules.Objects
public import Fab.Rules.Gsp
public import Fab.Rules.Actions.Banish
public import Fab.Rules.Actions.Discard
public import Fab.Rules.Actions.Draw
public import Fab.Rules.Actions.Pitch

/-!
# Effect IR 1-step interpreter and L4 invariants

Executes one step of a `Frame.run` continuation over any deeply embedded `Effect` (CR 1.7, 6.0).
Every `Effect` and `Prim` is total: impossible instructions are skipped (CR 1.0.1b) rather than
producing `RuleError.internal`), and every step is proved to preserve `WF`, `OwnerOk`, and
`physIds` (L4), as well as forcing an explicit `chooseMay` decision on `Effect.may` (I18).
-/

@[expose] public section

namespace Fab

/-- Convert a monomorphic `EffectList` to a standard `List Effect`. -/
def EffectList.toList : EffectList → List Effect
  | .nil => []
  | .cons h t => h :: t.toList

/-- Select the matching branch for a 6-sided die result `roll` (defaulting to `.nop`). -/
def DieBranchList.select (roll : Nat) : DieBranchList → Effect
  | .nil => .nop
  | .cons lo hi body tail =>
    if lo ≤ roll && roll ≤ hi then body else tail.select roll

/-- Resolve a `PlayerRef` to a concrete `PlayerId` (defaults to `ctrl` when unavailable). -/
def evalPlayerRef (s : GameState) (ctrl : PlayerId) : PlayerRef → PlayerId
  | .controller => ctrl
  | .opposingHero =>
    match (allPlayers s.playerCount).find? (· != ctrl) with
    | some opp => opp
    | none => ctrl
  | .attackingHero => s.active.getD ctrl
  | .defendingHero =>
    let atk := s.active.getD ctrl
    match (allPlayers s.playerCount).find? (· != atk) with
    | some defP => defP
    | none => ctrl
  | .turnPlayer => s.active.getD ctrl
  | .ownerOfSlot _ => ctrl
  | .seated p => p

/-- Look up a bound integer variable in `env` (defaulting to 0 if unbound). -/
def lookupVar (env : List (VarId × Int)) (v : VarId) : Int :=
  match env.find? (fun p => p.1 == v) with
  | some (_, val) => val
  | none => 0

/-- Read source counters from the live object or a matching resolving layer's snapshot. -/
def effectSourceCounterCount (s : GameState) (source : ObjId) (kind : CounterKind) : Nat :=
  match s.obj? source with
  | some obj => obj.counterCount kind
  | none =>
    ((s.zone .stack).head?.bind s.obj?).map (fun layer =>
      match layer.kind with
      | .layer original (some lki) _ _ => if original == source then lki.counterCount kind else 0
      | _ => 0) |>.getD 0

/-- Map an IR `ZoneRef` for player `p` to a concrete `Zone`. -/
def zoneOfRef (p : PlayerId) : ZoneRef → Option Zone
  | .hand => some (.player p .hand)
  | .deck => some (.player p .deck)
  | .arsenal => some (.player p .arsenal)
  | .pitch => some (.player p .pitch)
  | .graveyard => some (.player p .graveyard)
  | .banished => some (.player p .banished)
  | .arena => some (.player p .permanent)
  | .weapon => some (.player p .weapon)
  | .combatChain => some .combatChain
  | .soul => some (.player p .soul)
  | .inventory => some (.player p .inventory)
  | .equipment => none
  | .any => none

/-- Count objects matching `f` in player `p`'s zone `zr`. -/
def countMatchingInZone (s : GameState) (p : PlayerId) (zr : ZoneRef) (f : CardFilter) : Nat :=
  match zoneOfRef p zr with
  | none => 0
  | some z =>
    ((if zr == .graveyard then s.faceUpGraveyardContents p else s.zone z).filter fun id =>
      match s.objectFace? id with
      | some face => cardFaceMatches f face
      | none => false).length

/-- Check for a live keyword on a face-up object. -/
def faceUpObjectHasKeyword (s : GameState) (keyword : KeywordInst) (id : ObjId) : Bool :=
  (s.obj? id).any (!·.faceDown) && (s.characteristics id).any (·.keywords.contains keyword)

/-- Public permanents eligible for destruction, including permanents attacking on the combat chain
(CR 1.3.3, 8.5.4). -/
def destructionCandidates (s : GameState) (filter : CardFilter) : List ObjId :=
  let attacking := (s.zone .combatChain).filter fun id =>
    s.combat.any fun chain => chain.links.any fun link =>
      link.attackSource == some id && link.attackSourceOrigin.any Zone.isArena
  (((installedArenaZones s).flatMap s.zone) ++ attacking).filter fun id =>
    match s.obj? id, s.objectFace? id, s.characteristics id with
    | some object, some face, some chars =>
      !object.faceDown && !filter.isWeaponAttack &&
        filter.exactBasePower.all (fun power => chars.basePower == some power) &&
        filter.maxBasePower.all (fun maximum => chars.basePower.any (· ≤ maximum)) &&
        cardFaceMatches { filter with exactBasePower := none, maxBasePower := none } { face with
        name := chars.name, splitNames := chars.names, color := chars.color, extraColors := chars.extraColors, types := chars.types, subtypes := chars.subtypes
        supertypes := chars.supertypes, keywords := chars.keywords, cost := chars.cost
        power := chars.power, defense := chars.baseDefense }
    | _, _, _ => false

/-- A public Aura whose controller opposes the effect controller and whose cost is within the limit. -/
def temporaryBanishAuraChoices (s : GameState) (controller : PlayerId) (maximumCost : Nat) : List ObjId :=
  (destructionCandidates s { subtypes := [.aura], maxCost := some maximumCost, tokensIgnoreMaxCost := true }).filter
    fun id => (s.characteristics id).any (fun chars => chars.controller != controller)

/-- Public permanents matching the filter that the given player currently controls. -/
def controlledPermanentsMatching (s : GameState) (ctrl : PlayerId) (filter : CardFilter) :
    List ObjId :=
  (destructionCandidates s filter).filter fun id =>
    (s.characteristics id).any (·.controller == ctrl)

/-- Public, live Aura tokens in the arena, independent of ownership and controller. -/
def auraTokenTargets (s : GameState) : List ObjId :=
  (destructionCandidates s { subtypes := [.aura] }).eraseDups.filter fun id =>
    (s.obj? id).any (fun obj => match obj.kind with | .token _ => true | _ => false)

/-- Revalidate the specific Aura token targets selected for this play. -/
def declaredAuraTokenTargets (s : GameState) (source : ObjId) : List ObjId :=
  let declared := ((s.layerMeta.get? source.n).map (·.playControlledTargets)).getD []
  declared.filter (auraTokenTargets s).contains

/-- Targetable Aura tokens and Auras with printed cost zero under the given hero's control. -/
def zeroCostAuraTargets (s : GameState) (hero : PlayerId) : List ObjId :=
  (controlledPermanentsMatching s hero { subtypes := [.aura] }).eraseDups.filter fun id =>
    (s.obj? id).any (fun object => match object.kind with | .token _ => true | _ => false) ||
      (s.objectFace? id).any (fun face => face.cost.any (·.resources == 0))

/-- Mechanologist item permanents controlled by the effect's controller with printed cost 0 or 1. -/
def resetItemCandidates (s : GameState) (controller : PlayerId) : List ObjId :=
  (controlledPermanentsMatching s controller { supertypes := [.class_ .mechanologist], subtypes := [.item] })
    |>.eraseDups |>.filter fun id =>
      (s.characteristics id).any (fun chars => chars.baseCost.any (fun cost => cost.resources ≤ 1))

/-- Hand cards matching the resolution effect's pitch restriction. -/
def handPitchEffectChoices (s : GameState) (ctrl : PlayerId) (filter : CardFilter) : List ObjId :=
  (s.zone (.player ctrl .hand)).filter fun id =>
    canPitchCard s ctrl id && (s.revealedObjectFace? id).any (cardFaceMatches filter)

/-- The link of the attack declared when this reaction was played. -/
def declaredAttackLink? (s : GameState) (source : Option ObjId) : Option ChainLink := do
  let id ← source
  let target ← (s.layerMeta.get? id.n).bind (·.attackTarget)
  let chain ← s.combat
  chain.links.find? (·.attack == some target)

/-- Evaluate a `NumExpr` in the current state and lexical environment. -/
def evalNumExpr (s : GameState) (ctrl : PlayerId) (env : List (VarId × Int))
    (value : NumExpr) (source : Option ObjId := none) : Int :=
  match value with
  | .ownSoulBanishmentsThisChain =>
    Int.ofNat (((s.combat.map (·.soulBanishments)).getD []).countP (·.1 == ctrl))
  | .const n => n
  | .startingHeroCount => Int.ofNat s.playerCount
  | .xValue | .xValuePlus _ | .xValueTimes _ =>
    let declared := (source.bind fun id =>
      ((s.layerMeta.get? id.n).bind (·.variableResources)).orElse fun _ =>
        ((s.combat.bind fun chain => chain.links.find? (·.attack == some id)).map (·.declaredX))).getD 0
    Int.ofNat (match value with
      | .xValuePlus offset => declared + offset
      | .xValueTimes factor => declared * factor
      | _ => declared)
  | .sourceCounterCount kind =>
    Int.ofNat ((source.map (fun id => effectSourceCounterCount s id kind)).getD 0)
  | .varVal v => lookupVar env v
  | .handCount p =>
    let target := evalPlayerRef s ctrl p
    Int.ofNat (s.zone (.player target .hand)).length
  | .equippedCount p filter => s.countMatchingEquippedCards (evalPlayerRef s ctrl p) filter
  | .chainBoostCount => Int.ofNat (s.boostsOnChain.count ctrl)
  | .turnBoostCount => Int.ofNat (s.boostsThisTurn.count ctrl)
  | .clashWinsThisTurn factor => Int.ofNat (factor * s.clashesWonThisTurn.count ctrl)
  | .departedTokenCountThisTurn name =>
    Int.ofNat (s.tokensLeftArenaThisTurn.countP (fun (_, token) => token == name))
  | .pitchedMatchingCountThisTurn filter =>
    Int.ofNat (s.pitchedMatchingCountThisTurn ctrl filter)
  | .chainHits =>
    match s.combat with
    | some cc => Int.ofNat (cc.links.foldl (fun count link =>
        count + link.flickedDaggerHits.length + (if link.hit then 1 else 0)) 0)
    | none => 0
  | .attackHitsOnChain =>
    ((s.combat.map (·.links)).getD []).countP (·.hit)
  | .activeAttackWagers =>
    Int.ofNat (((s.combat.bind CombatChain.activeLink?).map (·.pendingWagers.length)).getD 0)
  | .weaponHitsOnChain subtype =>
    let links := (s.combat.map (·.links)).getD []
    Int.ofNat (links.foldl (fun total link =>
      total + (if link.hitWeaponSubtypes.contains subtype then 1 else 0) +
        (if subtype == .dagger then link.flickedDaggerHits.length else 0)) 0)
  | .weaponAttackHitsThisTurn => s.weaponAttackHitsThisTurn.count ctrl
  | .defendingCardsOnChain opposingOnly filter =>
    let defenders := ((s.combat.map (·.links)).getD []).flatMap (·.defending)
    defenders.eraseDups.countP fun id =>
      (s.zone .combatChain).contains id &&
        (!opposingOnly || (s.characteristics id).any (·.controller != ctrl)) &&
        (filter == .any || match s.objectFace? id, s.characteristics id with
          | some card, some live =>
            cardFaceMatches filter { card with
              name := live.name, splitNames := live.names, types := live.types, subtypes := live.subtypes
              supertypes := live.supertypes, color := live.color, extraColors := live.extraColors, keywords := live.keywords
              cost := live.cost, power := live.power, defense := live.defense }
          | _, _ => false)
  | .defendingCardsOnTargetAttack factor base =>
    ((declaredAttackLink? s source).map fun link =>
      Int.ofNat (factor * s.liveDefenderCount link) + base).getD 0
  | .attacksWithTargetWeapon factor =>
    let weapon := (declaredAttackLink? s source).bind (·.attackSource)
    Int.ofNat ((weapon.map (s.attacksWithWeaponThisTurn ctrl)).getD 0 * factor)
  | .allPitchCardsTimes factor =>
    let pitch := (allPlayers s.playerCount).foldl
      (fun total player => total + (s.zone (.player player .pitch)).length) 0
    pitch * factor
  | .controlledGold => Int.ofNat (s.controlledGoldCount ctrl)
  | .drawsSince historySize => Int.ofNat (s.drewCardThisTurn.length - historySize)
  | .opposingHeroCount =>
    s.turnOrder.countP (fun player => player != ctrl && s.lifeOf player > 0)
  | .chainLinksWithSupertype supertype => Int.ofNat (s.controlledChainLinkCount ctrl supertype)
  | .otherMatchingChainCards filter =>
    Int.ofNat ((s.zone .combatChain).countP fun id =>
      some id != source && (s.obj? id).any (fun obj => obj.kind.isCard && !obj.faceDown) &&
        match s.objectFace? id, s.characteristics id with
        | some face, some chars => chars.controller == ctrl && cardFaceMatches filter
          { face with name := chars.name, splitNames := chars.names, types := chars.types, subtypes := chars.subtypes,
                      supertypes := chars.supertypes, power := chars.basePower, cost := chars.baseCost,
                      keywords := chars.keywords, color := chars.color, extraColors := chars.extraColors, defense := chars.baseDefense }
        | _, _ => false)
  | .controlledCardsNamed name factor =>
    Int.ofNat (factor * s.controlledNamedCardCount ctrl name)
  | .controlledEquipment player => Int.ofNat (s.controlledEquipmentCount (evalPlayerRef s ctrl player))
  | .halfRoundDown v =>
    let raw := lookupVar env v
    if raw ≤ 0 then 0 else Int.ofNat (raw.toNat / 2)
  | .subtractBound base v => base - lookupVar env v
  | .distinctArenaTokenNames subtype =>
    let names := ((activationArenaZones s).flatMap s.zone).flatMap fun id =>
      if (s.obj? id).any (!·.faceDown) then
        ((s.characteristics id).filter (fun chars => chars.types.contains .token && chars.subtypes.contains subtype))
          |>.toList.flatMap DerivedChars.allNames
      else []
    Int.ofNat ((names.filter (!·.isEmpty)).eraseDups.length)
  | .soulCount p =>
    let target := evalPlayerRef s ctrl p
    Int.ofNat (s.zone (.player target .soul)).length
  | .nonAttackCardsPlayedThisTurn p =>
    Int.ofNat (s.nonAttackActionsThisTurn.count (evalPlayerRef s ctrl p))
  | .cardsPlayedWithSupertypeThisTurn tag =>
    Int.ofNat (s.cardPlaysThisTurn.countP fun record =>
      record.player == ctrl && record.supertypes.contains tag)
  | .banishedCount p =>
    let target := evalPlayerRef s ctrl p
    Int.ofNat (s.zone (.player target .banished)).length
  | .permanentsDestroyedForPlay | .destroyedPermanentGroupsForPlay _ _ =>
    let paid := (source.bind fun id => (s.layerMeta.get? id.n).map (·.permanentsDestroyedForPlay)).getD []
    match value with
    | .destroyedPermanentGroupsForPlay groups base =>
      groups.foldl (fun total (filter, size) => total + paid.countP (cardFaceMatches filter) / size) base
    | _ => paid.length
  | .scrapCountTimes factor =>
    Int.ofNat (((source.map (s.cardsScrappedForPlay ·)).getD 0) * factor)
  | .banishedForPlayCount filter base =>
    base + Int.ofNat ((source.toList.flatMap s.effectCostBanishedForCard).countP (cardFaceMatches filter))
  | .chargedForPlayCount filter =>
    Int.ofNat ((source.toList.flatMap s.chargedCardsForCard).countP (cardFaceMatches filter))
  | .arcaneDamageDealtTo p => Int.ofNat (s.arcaneDamageDealtTo ctrl (evalPlayerRef s ctrl p))
  | .arcaneDamageToOpposingHeroes =>
    Int.ofNat (s.arcaneDamageThisTurn.foldl (fun total hit =>
      if hit.controller == ctrl && hit.target != ctrl && hit.permanentTarget.isNone then total + hit.amount
      else total) 0)
  | .arcaneDamageTotalThisTurn =>
    Int.ofNat (s.arcaneDamageThisTurn.foldl (fun total hit =>
      if hit.controller == ctrl then total + hit.amount else total) 0)
  | .sourceArcaneDamage => Int.ofNat ((source.map s.arcaneDamageFrom).getD 0)
  | .sourceArcaneDamageSince previous maximum =>
    let amount := Int.ofNat ((source.map s.arcaneDamageFrom).getD 0) - lookupVar env previous
    (maximum.map (fun cap => min amount (Int.ofNat cap))).getD amount
  | .sourceArcaneHeroHits previous =>
    let hits := s.arcaneDamageThisTurn.countP fun hit =>
      source == some hit.source && hit.controller == ctrl && hit.permanentTarget.isNone && 0 < hit.amount
    Int.ofNat hits - (previous.map (lookupVar env)).getD 0
  | .controlledCardCountPlus pref filters includeFrozen base =>
    let player := evalPlayerRef s ctrl pref
    let cards := ((.stack :: activationArenaZones s).flatMap s.zone).eraseDups
    base + Int.ofNat (cards.countP fun id =>
      (s.obj? id).any (fun object => object.kind.cardId?.isSome && !object.faceDown) &&
      match s.objectFace? id, s.characteristics id with
      | some face, some current =>
        current.controller == player &&
          ((includeFrozen && s.isFrozen id) || filters.any fun criterion =>
            cardFaceMatches criterion { face with
              name := current.name, splitNames := current.names, color := current.color, extraColors := current.extraColors
              types := current.types, subtypes := current.subtypes
              supertypes := current.supertypes, power := current.power, defense := current.defense
              cost := current.cost, keywords := current.keywords })
      | _, _ => false)
  | .controlledPermanentCountPlus filter base =>
    Int.ofNat (base + (controlledPermanentsMatching s ctrl filter).length)
  | .zoneCountPlus pref zone filter base =>
    base + Int.ofNat (countMatchingInZone s (evalPlayerRef s ctrl pref) zone filter)
  | .subtractBanishedWithKeyword base keyword =>
    base - Int.ofNat ((s.zone (.player ctrl .banished)).countP (faceUpObjectHasKeyword s keyword))
  | .allGraveyardsCountPlus filter base =>
    base + Int.ofNat ((allPlayers s.playerCount).foldl (fun total player =>
      total + countMatchingInZone s player .graveyard filter) 0)
  | .heroesWithLifeLossThisTurn => s.heroesWithLifeLossThisTurn.length
  | .lifeGainedThisTurn pref =>
    let player := evalPlayerRef s ctrl pref
    Int.ofNat (s.lifeGainsThisTurn.foldl (fun total (target, amount) =>
      if target == player then total + amount else total) 0)

/-- The required single-attack target of a card or its chosen mode (CR 5.1.4a). -/
def singleAttackTargetSpec (card : CardDef) (modeIdx : Option Nat) : Option TargetSpec := do
  let effect ← card.front.playEffect
  let targets := (modeIdx.bind (fun idx => effect.modes[idx]?)).map (·.targets) |>.getD effect.targets
  match targets with
  | [spec@{ kind := .attackAction, minCount := 1, maxCount := some 1, .. }]
  | [spec@{ kind := .weaponAttack, minCount := 1, maxCount := some 1, .. }]
  | [spec@{ kind := .anyAttack, minCount := 1, maxCount := some 1, .. }] => some spec
  | _ => none

/-- A restriction on the exact attack can remove its abilities and prevent further gains. -/
def attackAbilitiesLost (s : GameState) (id : ObjId) : Bool :=
  s.activeEffects.any fun effect =>
    effect.target == .obj id && effect.op == .loseAllAbilities && !effect.waitsForNextTurn

/-- The only attack a reaction can target on the active link, if it matches the slot (CR 7.4). -/
def matchingActiveAttack (s : GameState) (link : ChainLink) (spec : TargetSpec) : Option ObjId := do
  let attack ← link.attack
  if !(s.zone .combatChain).contains attack then none else
    let abilitiesLost := attackAbilitiesLost s attack
    match spec.kind, link.attackSource with
    | .attackAction, none =>
      let face ← s.objectFace? attack
      let face := if abilitiesLost then { face with keywords := [] } else face
      if face.hasType .action && face.hasSubtype .attack && cardFaceMatches spec.filter face then
        some attack else none
    | .weaponAttack, some source =>
      let face ← s.objectFace? source
      let face := if abilitiesLost then { face with keywords := [] } else face
      if face.hasType .weapon && cardFaceMatches spec.filter face then some attack else none
    | .anyAttack, source =>
      let id := source.getD attack
      let face ← s.objectFace? id
      let chars ← s.characteristics id
      let keywords := if chars.abilitiesLost || abilitiesLost then [] else
        (chars.keywords ++ link.grantedKeywords).filter
          (fun keyword => !(s.attackObjectKeywordDenials attack).contains keyword)
      if cardFaceMatches spec.filter { face with
          types := chars.types, subtypes := chars.subtypes, supertypes := chars.supertypes,
          keywords, power := chars.basePower }
        then some attack else none
    | _, _ => none


/-- Recheck the identity and eligibility of the declared attack before applying a targeted effect. -/
def declaredAttackStillMatches (s : GameState) (src : ObjId) (link : ChainLink) : Bool :=
  (do
    let info ← s.layerMeta.get? src.n
    let target ← info.attackTarget
    let card ← s.cardDefOf? src
    let spec ← singleAttackTargetSpec card info.modeIdx
    pure (matchingActiveAttack s link spec == some target) : Option Bool).getD false

/-- Match the attacking card itself rather than an attack-proxy which represents it (CR 7.2.2b). -/
def matchingActiveAttackingCard? (s : GameState) (filter : CardFilter) : Option ObjId := do
  let link ← s.combat.bind CombatChain.activeLink?
  let id ← link.attackingCard?
  if !(s.zone .combatChain).contains id ||
      !(s.obj? id).any (fun object => !object.faceDown && object.kind.cardId?.isSome) then none else
  let face ← s.objectFace? id
  let chars ← s.characteristics id
  let granted := if link.attack == some id then link.grantedKeywords else []
  let keywords := if chars.abilitiesLost then [] else chars.keywords ++ granted
  if cardFaceMatches filter { face with
      name := chars.name, splitNames := chars.names, keywords, types := chars.types,
      subtypes := chars.subtypes, supertypes := chars.supertypes } then some id else none

/-- Return the unresolved link to which the current attacking and defending cards belong. -/
def unresolvedActiveLink? (s : GameState) : Option ChainLink :=
  s.combat.bind fun chain =>
    match chain.step with
    | .attack | .defend | .reaction | .damage => chain.activeLink?
    | _ => none

/-- Report the transition to zero counters on a public arena object (CR 6.6.5c). -/
def counterRemovalEvents (s : GameState) (source : ObjId) (kind : CounterKind) (amount : Nat) :
    List Event :=
  if (s.locate source).any Zone.isArena && (s.obj? source).any (fun obj =>
    let current := obj.counterCount kind
    !obj.faceDown && current > 0 && current ≤ amount) then
    [.countersEmptied source kind]
  else []

/-- Count live defenders whose current type does not include Equipment (CR 7.0.5). -/
def nonEquipmentDefenderCount (s : GameState) (link : ChainLink) : Nat :=
  link.defending.countP fun id =>
    s.locate id == some .combatChain && !(s.characteristics id).any (·.types.contains .equipment)

/-- Whether a weapon the player currently controls has hit this turn. -/
def hasWeaponHitThisTurn (s : GameState) (p : PlayerId) : Bool :=
  s.weaponHitsThisTurn.any fun weapon =>
    (s.characteristics weapon).any fun c => c.controller == p && c.types.contains .weapon

/-- Read the public weapon declared for the resolving layer. -/
def declaredWeapon (s : GameState) (source : ObjId) : Option ObjId :=
  (s.layerMeta.get? source.n).bind (·.weaponTarget)

/-- Whether a successful Sharpen effect was applied to a sword by this player. -/
def GameState.hasSharpenedSword (s : GameState) (player : PlayerId) : Bool :=
  s.sharpenedThisTurn.any fun event => event.player == player && event.wasSword

/-- Check the current public name of the hero controlled by the player. -/
def heroNamed (s : GameState) (p : PlayerId) (moniker : String) : Bool :=
  (s.zone (.player p .hero)).any fun hero =>
    (s.characteristics hero).any fun chars =>
      ({ name := chars.name } : CardFace).matchesHeroName moniker

/-- Find face-up permanents controlled by the choosing player that match the destruction effect. -/
def permanentDestructionChoices (s : GameState) (player : PlayerId) (filter : CardFilter) : List ObjId :=
  ((activationArenaZones s).flatMap s.zone).filter fun id =>
    match s.obj? id, s.objectFace? id, s.characteristics id with
    | some object, some face, some chars =>
      let onLink := (s.combat.bind CombatChain.activeLink?).any fun link =>
        link.attack == some id || link.attackSource == some id || link.defending.contains id
      !object.faceDown && chars.controller == player && !chars.types.contains .hero &&
        (!filter.notOnActiveCombatLink || !onLink) &&
        filter.exactDefense.all (fun value => chars.defense == some value) &&
        filter.maxDefense.all (fun maximum => chars.defense.any (· ≤ maximum)) &&
        filter.exactBasePower.all (fun value => chars.basePower == some value) &&
        filter.maxBasePower.all (fun maximum => chars.basePower.any (· ≤ maximum)) &&
        cardFaceMatches { filter with exactDefense := none, maxDefense := none, exactBasePower := none, maxBasePower := none } { face with
          name := chars.name, splitNames := chars.names, types := chars.types, subtypes := chars.subtypes,
          supertypes := chars.supertypes, keywords := chars.keywords, power := chars.power
          abilities := if (filter.goldObject || filter.runechantObject) && chars.abilitiesLost then []
            else face.abilities }
    | _, _, _ => false

/-- The face-up permanents with a movable control zone that this hero may transfer. -/
def transferablePermanents (s : GameState) (previous : PlayerId) (filter : CardFilter) : List ObjId :=
  (permanentDestructionChoices s previous filter).filter fun id =>
    (s.locate id).any fun zone =>
      match zone with
      | .player _ .permanent => true
      | _ => false

/-- List permanents eligible for transfer between two different heroes. -/
def transferCandidates (s : GameState) (giving receiving : PlayerId) (filter : CardFilter) : List ObjId :=
  if giving != receiving && (livingPlayers s).contains receiving then
    transferablePermanents s giving filter else []

/-- Recheck a declared choice and retrieve the permanent if still eligible. -/
def chosenDestruction (s : GameState) (player : PlayerId) (filter : CardFilter) (id : ObjId) : List ObjId :=
  (permanentDestructionChoices s player filter).filter (· == id)

/-- Count only cards that remain on the link of a live attacking card (CR 7.0.5). -/
def sourceDefendedByAtLeast (s : GameState) (source : ObjId) (minimum : Nat) : Bool :=
  let cards := s.zone .combatChain
  cards.contains source && s.combat.any fun chain =>
    chain.links.any fun link =>
      link.attack == some source && decide (minimum ≤ link.defending.countP cards.contains)

/-- Check the public characteristics of a defender still on the specified chain link (CR 7.0.5). -/
def linkDefendedByMatching (s : GameState) (link : ChainLink) (filter : CardFilter) : Bool :=
  link.defending.any fun id =>
    if !(s.zone .combatChain).contains id || (s.obj? id).any (·.faceDown) then false else
    match s.objectFace? id, s.characteristics id with
    | some face, some live => cardFaceMatches filter { face with
        name := live.name, splitNames := live.names, types := live.types, subtypes := live.subtypes,
        supertypes := live.supertypes, keywords := live.keywords, power := live.power }
    | _, _ => false

/-- Check public play history for a different paid non-attack action card of this supertype. -/
def hasPlayedOtherNonAttackAction (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (supertype : Supertype) : Bool :=
  s.nonAttackActionSupertypesThisTurn.any fun (player, tag, layer) =>
    player == ctrl && tag == supertype && layer != src

/-- Match the live characteristics of a publicly face-up card in arsenal. -/
def matchesPublicArsenalFilter (s : GameState) (filter : CardFilter) (id : ObjId) : Bool :=
  (s.obj? id).any (!·.faceDown) &&
    match s.objectFace? id, s.characteristics id with
    | some face, some chars => cardFaceMatches filter
        { face with
          name := chars.name, splitNames := chars.names, types := chars.types, subtypes := chars.subtypes,
          supertypes := chars.supertypes, power := chars.basePower, cost := chars.baseCost,
          keywords := chars.keywords, color := chars.color, extraColors := chars.extraColors, defense := chars.baseDefense }
    | _, _ => false

/-- Evaluate an IR condition in the current game state. -/
def evalCondition (s : GameState) (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool) :
    Condition → Bool
  | .always => true
  | .controllerLifeEq life => s.lifeOf ctrl == life
  | .attackMatchesAtStart filter => (s.objectFace? src).any (cardFaceMatches filter)
  | .declaredDefenseAtMost target limit =>
    (s.locate target).any Zone.isArena &&
      ((s.characteristics target).bind (·.defense)).any (fun defense => defense ≤ limit)
  | .playedFromArsenal => fromArsenal
  | .hasDestructionChoice filter => !(permanentDestructionChoices s ctrl filter).isEmpty
  | .controlledNamedCardsGe name minimum => decide (minimum ≤ s.controlledNamedCardCount ctrl name)
  | .controlledPermanentCountGe filter minimum =>
    decide (minimum ≤ s.visibleControlledPermanentCount ctrl filter)
  | .controlledArenaObjectCountGe filter minimum =>
    decide (minimum ≤ (controlledPermanentsMatching s ctrl filter).length)
  | .defendingHeroControlsPermanent filter =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      !(permanentDestructionChoices s link.defender filter).isEmpty
  | .controlledCardsGe filter minimum =>
    Int.ofNat minimum ≤ evalNumExpr s ctrl [] (.controlledCardCountPlus .controller [filter] false 0)
  | .controlledGoldGe minimum => decide (minimum ≤ s.controlledGoldCount ctrl)
  | .equippedCountGe filter minimum =>
    decide (minimum ≤ s.countMatchingEquippedCards ctrl filter)
  | .controlsOtherPermanent filter => s.visibleControlledPermanentCount ctrl filter (some src) > 0
  | .publicBanishedSupertypeCountGe supertype minimum =>
    minimum ≤ s.publicBanishedSupertypeCount ctrl supertype
  | .zoneCountGe p zr f n =>
    let target := evalPlayerRef s ctrl p
    n ≤ countMatchingInZone s target zr f
  | .zoneEmpty p zr =>
    let target := evalPlayerRef s ctrl p
    match zoneOfRef target zr with
    | some z => (s.zone z).isEmpty
    | none => false
  | .nonAttackActionPlayedThisTurn => s.nonAttackActionsThisTurn.contains ctrl
  | .heroLostLifeThisTurn => !s.lifeLostThisTurn.isEmpty
  | .pitchedForCurrentPlay filter => (s.pitchedForCard src).any (cardFaceMatches filter)
  | .intimidatedOpponentThisTurn => s.intimidatedOpponentsThisTurn.contains ctrl
  | .handCountLess first second =>
    decide ((s.zone (.player (evalPlayerRef s ctrl first) .hand)).length <
      (s.zone (.player (evalPlayerRef s ctrl second) .hand)).length)
  | .handCountEq count => (s.zone (.player ctrl .hand)).length == count
  | .handCountAtLeast count => count ≤ (s.zone (.player ctrl .hand)).length
  | .attackAndNonAttackActionPlayedThisTurn =>
    s.attackActionCardsPlayedThisTurn.contains ctrl && s.nonAttackActionsThisTurn.contains ctrl
  | .attackAndOtherNonAttackActionPlayedThisTurn =>
    s.attackActionCardsPlayedThisTurn.contains ctrl && s.nonAttackActionsThisTurn.count ctrl > 1
  | .fewerCardsInArsenalThanAnOpponent =>
    let own := (s.zone (.player ctrl .arsenal)).length
    s.turnOrder.any fun p => p != ctrl && s.lifeOf p > 0 && own < (s.zone (.player p .arsenal)).length
  | .cardEnteredGraveyardThisTurn => s.cardEnteredGraveyardThisTurn
  | .cardNamedPlayedThisTurn name => s.cardNamesPlayedThisTurn.contains (ctrl, name)
  | .playedOtherColorThisTurn color =>
    s.playedOtherColorThisTurn ctrl color src
  | .playedColorThisTurn color =>
    s.cardColorsPlayedThisTurn.any fun (player, playedColor, _) => player == ctrl && playedColor == color
  | .noCardPlayOrActivationThisTurn =>
    !(s.cardPlaysThisTurn.any (·.player == ctrl)) && !s.paidAbilityActivationsThisTurn.contains ctrl
  | .playedCardTypeThisTurn kind =>
    s.cardPlaysThisTurn.any (fun play => play.player == ctrl && play.types.contains kind)
  | .previousActionCardSupertype supertype =>
    (s.cardPlaysThisTurn.find? (fun play =>
      play.player == ctrl && play.object != src && play.types.contains .action)).any (·.supertypes.contains supertype)
  | .sourceHasSupertype supertype => (s.characteristics src).any (·.supertypes.contains supertype)
  | .transcendedThisTurn => s.transcendedThisTurn.contains ctrl
  | .attackingMarkedHero =>
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      (link.attack == some src || link.attackSource == some src) && link.targetsHero && isPlayerMarked s link.defender)
  | .attackingHeroWithSoul =>
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      (link.attack == some src || link.attackSource == some src) && link.targetsHero &&
        !(s.zone (.player link.defender .soul)).isEmpty)
  | .attackingInfectedHero =>
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      (link.attack == some src || link.attackSource == some src) && link.targetsHero && s.isInfected link.defender)
  | .controllerInfected => s.isInfected ctrl
  | .activeDefenderInfected =>
    (s.combat.bind CombatChain.activeLink?).any (fun link => link.targetsHero && s.isInfected link.defender)
  | .defendingAttackSubtype subtype =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.defending.contains src &&
        let live := (link.attackSource.or link.attack).bind s.characteristics
        (live.map DerivedChars.subtypes |>.getD link.attackLki.subtypes).contains subtype
  | .activeAttackerSupertype supertype =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      (s.zone (.player link.attacker .hero)).any fun hero =>
        (s.characteristics hero).any (·.supertypes.contains supertype)
  | .boostBanishedMatches filters =>
    let recorded := (s.layerMeta.get? src.n).map (·.boostBanishedForPlay)
    let onChain := (s.combat.bind fun chain => chain.links.find? (·.attack == some src)).map
      (·.boostBanishedForPlay)
    ((recorded.or onChain).getD []).any fun face => filters.any fun filter => cardFaceMatches filter face
  | .boostBanishedMatchingThisTurn filter =>
    s.boostBanishedThisTurn.any (fun (_, face) => cardFaceMatches filter face)
  | .banishedForPlayMatches filter minimum =>
    decide (minimum ≤ (s.effectCostBanishedForCard src).countP (cardFaceMatches filter))
  | .sourceDealtArcaneDamage => decide (0 < s.arcaneDamageFrom src)
  | .sourceDealtArcaneAtLeast amount => decide (amount ≤ s.arcaneDamageFrom src)
  | .xValueAtLeast minimum => (s.layerMeta.get? src.n).any fun info =>
    minimum ≤ info.variableResources.getD 0
  | .dealtArcaneDamageThisTurn opposingHeroOnly => s.hasDealtArcaneDamage ctrl opposingHeroOnly
  | .receivedArcaneDamageThisTurn => s.arcaneDamageThisTurn.any fun damage =>
    damage.target == ctrl && damage.permanentTarget.isNone && 0 < damage.amount
  | .attackReactionUsedOnLink =>
    (s.combat.bind CombatChain.activeLink?).any (fun link => link.attacker == ctrl && link.attackReactionUsed)
  | .defenseReactionPlayedOnLink => s.defenseReactionPlayedOnLink
  | .attackReactionsAtLeast minimum =>
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      link.attacker == ctrl && decide (minimum ≤ link.attackReactionCount))
  | .opposingTurn => s.active.any (· != ctrl)
  | .controllerActionPhase => s.phase == .actionPhase && s.active == some ctrl
  | .lessLifeThanOpponent => s.lessLifeThanOpponent ctrl
  | .controllerHitHeroThisTurn => s.heroesHitByPlayerThisTurn.contains ctrl
  | .lessLifeThanEachOpponent => s.lessLifeThanEachOpponent ctrl
  | .lessGoldThanOpponent => s.lessGoldThanOpponent ctrl
  | .moreLifeThanOpponentWithTalent talent =>
    s.turnOrder.any fun player => player != ctrl && s.heroHasTalent player talent &&
      0 < s.lifeOf player && s.lifeLessThan player ctrl
  | .lessLifeThanOpponentWithTalent talent =>
    s.turnOrder.any fun player => player != ctrl && s.heroHasTalent player talent &&
      0 < s.lifeOf player && s.lifeLessThan ctrl player
  | .sourceBoostBanishedThisTurn =>
    s.boostBanishedThisTurn.any (fun (banished, _) => banished == src)
  | .sourceBanishedFromHandThisTurn =>
    (s.obj? src).any (·.banishedFromHandOnTurn == some s.turn)
  | .sourceAttackedOnThisChain =>
    s.combat.any fun chain => chain.links.any (fun link => link.attackSource.or link.attack == some src)
  | .faceUpArsenalCardMatches filter =>
    (s.zone (.player ctrl .arsenal)).any (matchesPublicArsenalFilter s filter)
  | .sourceInBanished => (s.zone (.player ctrl .banished)).contains src
  | .sourceInGraveyard => (s.zone (.player ctrl .graveyard)).contains src
  | .sourceDefenseAtLeast minimum =>
    (s.characteristics src).any fun chars =>
      chars.defense.any (fun defense => decide (Int.ofNat minimum ≤ defense))
  | .controllerLifeAtMost maximum => decide (s.lifeOf ctrl ≤ Int.ofNat maximum)
  | .compareLifeToDefendingHero ordering =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      s.matchesLifeOrdering ctrl link.defender ordering
  | .compareLifeToHero hero ordering =>
    let other := evalPlayerRef s ctrl hero
    s.turnOrder.contains other && s.matchesLifeOrdering ctrl other ordering
  | .compareEquipmentToDefendingHero ordering =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      compare (s.controlledEquipmentCount ctrl) (s.controlledEquipmentCount link.defender) == ordering
  | .compareTokensToDefendingHero ordering =>
    let tokens := s.currentTokenControllers
    let count (hero : PlayerId) := tokens.countP fun (player, _) => player == hero
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      compare (count ctrl) (count link.defender) == ordering
  | .compareLifeToAttackingHero ordering =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.attack.any (s.zone .combatChain).contains && s.matchesLifeOrdering ctrl link.attacker ordering
  | .compareLifeToOtherHeroes ordering =>
    let others := (allPlayers s.playerCount).filter fun p => p != ctrl && s.lifeOf p > 0
    others.all fun p => s.matchesLifeOrdering ctrl p ordering
  | .compareEquipmentToOtherHeroes ordering =>
    let owned := s.controlledEquipmentCount ctrl
    ((allPlayers s.playerCount).filter (fun player => player != ctrl && s.lifeOf player > 0)).all fun player =>
      compare owned (s.controlledEquipmentCount player) == ordering
  | .crowdResponseThisTurn response => s.crowdResponsesThisTurn.contains (ctrl, response)
  | .sourceEquippedFaceDown => (s.equippedCardIds ctrl).contains src && (s.obj? src).any (·.faceDown)
  | .sourceCanTap =>
    ((activationArenaZones s).flatMap s.zone).contains src &&
      (s.obj? src).any (fun object => !object.faceDown && !object.tapped) &&
      (s.characteristics src).any (·.controller == ctrl)
  | .sourceInArena bound =>
    (s.locate (bound.getD src)).any fun
      | .player _ .soul => false
      | zone => zone.isArena
  | .sourceInstalledPermanent =>
    let isPermanent : Zone → Bool
      | .player _ .permanent => true
      | _ => false
    (s.locate src).any isPermanent ||
      s.combat.any (fun chain => chain.links.any fun link =>
        link.attackSource == some src && link.attackSourceOrigin.any isPermanent)
  | .sourceCounterLt k n =>
    match s.obj? src with
    | some o => o.counterCount k < n
    | none => false
  | .sourceInArsenal => (s.zone (.player ctrl .arsenal)).contains src
  | .sourceInFaceUpArsenal =>
    s.locate src == some (.player ctrl .arsenal) && (s.obj? src).any (!·.faceDown)
  | .sourceInFaceDownArsenal =>
    (s.zone (.player ctrl .arsenal)).contains src && (s.obj? src).any (·.faceDown)
  | .and_ a b => evalCondition s ctrl src fromArsenal a && evalCondition s ctrl src fromArsenal b
  | .or_ a b => evalCondition s ctrl src fromArsenal a || evalCondition s ctrl src fromArsenal b
  | .not_ c => !evalCondition s ctrl src fromArsenal c
  -- Combat chain conditions read the active/previous ChainLink (CR 3.5.4, 8.3.6, 8.3.8)
  | .precedingAttackHasSupertype supertype => s.precedingAttackHasSupertype src supertype
  | .chainHitsAtLeast minimum =>
    let links := ((s.combat.map (·.links)).getD []).filter (·.attacker == ctrl)
    decide (minimum ≤ links.foldl (fun count link =>
      count + link.flickedDaggerHits.length + (if link.hit then 1 else 0)) 0)
  | .controlledChainLinksGe supertype minimum => decide (minimum ≤ s.controlledChainLinkCount ctrl supertype)
  | .controlledAttacksGe minimum => decide (minimum ≤ s.attacksThisTurn.count ctrl)
  | .announcedInCurrentReactionStep => s.combat.any fun chain =>
      chain.step == .reaction && chain.activeLink?.any (·.reactionStepAnnouncements.contains ctrl)
  | .anotherWeaponGainedGoAgain => s.anotherWeaponGainedGoAgain ctrl src
  | .playedSupertypeOnLink supertype =>
    (s.combat.bind CombatChain.activeLink?).any (·.playedCardSupertypes.contains (ctrl, supertype))
  | .prevChainLinkNamed name =>
    match s.combat.bind CombatChain.prevLink? with
    | some prev => (s.linkAttackNames prev).contains name
    | none => false
  | .prevChainLinkNameContains phrase =>
    (s.combat.bind CombatChain.prevLink?).any fun prev =>
      ({ name := "", splitNames := s.linkAttackNames prev } : CardFace).containsNameWords phrase
  | .precedingAttackActionColor color =>
    (s.combat.bind (·.prevLinkOf? src)).any fun link =>
      let live := s.liveChainLinkChars link
      let types := (live.map (·.types)).getD link.attackLki.types
      let subtypes := (live.map (·.subtypes)).getD link.attackLki.subtypes
      let actual := (live.map (·.color)).getD link.attackLki.color
      link.attackSource.isNone && types.contains .action && subtypes.contains .attack && actual == some color
  | .precedingAttackHit =>
    (s.combat.bind (·.prevLinkOf? src)).any (·.hit)
  | .missedDefendingHeroOnChain =>
    s.combat.any fun chain => chain.links.any fun link =>
      link.attack == some src && !link.hit && s.turnOrder.contains link.defender && s.lifeOf link.defender > 0
  | .sourceAttackingOrDefending =>
    (s.zone .combatChain).contains src &&
      s.combat.any (fun chain => chain.links.any (fun link =>
        link.attack == some src || link.attackSource == some src || link.defending.contains src))
  | .sourceAttacking => s.isSourceAttacking src
  | .activationUseOrdinal number =>
    (s.pending.findSome? (fun | .finishResolve id => some id | _ => none)).any fun id =>
      (s.layerMeta.get? id.n).any (fun info => info.activationUseOrdinal == some number)
  | .controllerThreatenedWithLethalDamage => false
  | .weaponAttackAboveDoubleBase | .sourceAttackAboveDoubleBase | .controlsAttackAtPower _ => false
  | .sourceDefending => s.isSourceDefending src
  | .sourceTapped => (s.obj? src).any (·.tapped)
  | .involvedInPhysicalDamageThisTurn => s.physicalDamageParticipantsThisTurn.contains ctrl
  | .pitchPowerExceedsSourceBase => s.pitchPowerExceedsBase ctrl src
  | .sourceDefendedByAtLeast minimum => sourceDefendedByAtLeast s src minimum
  | .defendedByDefenseAtLeast _ _ => false
  | .targetAttackDefendedBy filter =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      declaredAttackStillMatches s src link && linkDefendedByMatching s link filter
  | .activeDefenderMarked =>
    (s.combat.bind CombatChain.activeLink?).any (fun link => isPlayerMarked s link.defender)
  | .activeAttackerMarked =>
    (s.combat.bind CombatChain.activeLink?).any (fun link => isPlayerMarked s link.attacker)
  | .opponentMarked =>
    s.turnOrder.any (fun opponent => opponent != ctrl && s.lifeOf opponent > 0 && isPlayerMarked s opponent)
  | .markedHeroAttacking =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      !link.attackLki.subtypes.contains .ally && isPlayerMarked s link.attacker
  | .attackedHeroThisTurn hero =>
    s.heroAttacksThisTurn.contains (ctrl, evalPlayerRef s ctrl hero)
  | .defendingHeroNamed name =>
    (s.combat.bind CombatChain.activeLink?).any fun link => link.targetsHero && heroNamed s link.defender name
  | .sourceDefendedByHandCard =>
    s.combat.any fun chain => chain.links.any fun link =>
      link.attack == some src && link.defendingFromHand.any ((s.zone .combatChain).contains)
  | .hasActiveCombatLink => (s.combat.bind CombatChain.activeLink?).isSome
  | .chainLinkAtLeast minimum =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.attack == some src && decide (minimum ≤ link.linkId.n)
  | .playedAtChainLinkAtLeast minimum =>
    (s.layerMeta.get? src.n).any fun info => decide (minimum ≤ info.paidChainLink)
  | .defendedFromHandThisLink =>
    match s.combat.bind CombatChain.activeLink? with
    | some cur => decide (0 < cur.defendedFromHandCount)
    | none => false
  | .defendedRepeatedAttackName =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.attackSource.isNone && link.defending.contains src &&
        (link.attack.bind s.characteristics).any fun attack =>
          attack.types.contains .action && attack.subtypes.contains .attack &&
            decide (link.playedAttackNames.count attack.name <
              s.cardNamesPlayedThisTurn.countP (fun entry => entry.2 == attack.name))
  | .defendedByAnyCard =>
    s.combat.any fun chain => chain.links.any fun link =>
      link.attack == some src && link.defending.any (fun id => (s.zone .combatChain).contains id)
  | .defendedByActionCard =>
    s.combat.any fun chain => chain.links.any fun link =>
      link.attack == some src && link.defending.any (fun id =>
        (s.zone .combatChain).contains id && (s.characteristics id).any (·.types.contains .action))
  | .activeDefenderSupertype supertype =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.targetsHero && (s.zone (.player link.defender .hero)).any
        (fun hero => (s.characteristics hero).any (·.supertypes.contains supertype))
  | .defendedByMatching filter =>
    s.combat.any fun chain => chain.links.any fun link =>
      (link.attack == some src || link.attackSource == some src) && linkDefendedByMatching s link filter
  | .defendedByCardCountGe minimum =>
    s.combat.any fun chain => chain.links.any fun link =>
      link.attack == some src && minimum ≤ link.defending.countP (s.zone .combatChain).contains
  | .defendedByFewerNonEquip n =>
    match s.combat.bind CombatChain.activeLink? with
    | some cur => decide (nonEquipmentDefenderCount s cur < n)
    | none => false
  | .opposingSoulNonempty => s.opposingSoulNonempty ctrl
  | .additionalCostPaid => s.additionalCostPaidForCard src
  | .resourceAlternativePaid => (s.layerMeta.get? src.n).any (·.resourceAlternativePaid)
  | .scrappedForPlay => decide (0 < s.cardsScrappedForPlay src)
  | .fusedWith talent => s.fusedWith src talent
  | .fusedForPlay => !(s.fusedTalentsForCard src).isEmpty
  | .fusedThisTurn talent => s.hasFusedThisTurn ctrl talent
  | .controllerHasTalent talent => s.heroHasTalent ctrl talent
  | .defendingHeroHasTalent talent =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      link.targetsHero && s.heroHasTalent link.defender talent
  | .chosenBanishMatches _ => false
  | .turnedArsenalCardMatches _ => false
  | .heroInGame who =>
    let hero := evalPlayerRef s ctrl who
    s.turnOrder.contains hero && s.lifeOf hero > 0
  | .noCardEffectGainsThisTurn =>
    !s.effectResourceGainedThisTurn && s.lifeGainsThisTurn.isEmpty && !s.combatStatGainedThisTurn
  | .lastDiscardedMatches filter =>
    let discarded := match s.layerMeta.get? src.n with
      | some info => info.discardedForPlay
      | none =>
        (s.combat.bind CombatChain.activeLink?).bind fun link =>
          if link.attack == some src then link.discardedForPlay else none
    discarded.any (cardFaceMatches filter)
  | .weaponHitThisTurn => hasWeaponHitThisTurn s ctrl
  | .weaponSubtypeHitThisTurn subtype => s.weaponHitSubtypesThisTurn.contains subtype
  | .tookDamageThisTurn => s.tookDamage ctrl
  | .dealtDamageThisTurn => 0 < s.damageDealtThisTurn ctrl
  | .dealtDamageToDefendingHeroThisTurn => s.attackControllerDamagedDefendingHero src
  | .attackedWithWeaponThisTurn => s.weaponAttackersThisTurn.contains ctrl
  | .attackingHeroWithWeapon => (s.combat.bind CombatChain.activeLink?).any fun link =>
    link.attacker == ctrl && link.targetsHero && link.attack.any (s.zone .combatChain).contains &&
      (link.attackSource.bind s.characteristics).any (·.types.contains .weapon)
  | .previousAttackNamedThisTurn name => s.attackNamesThisTurn[1]? == some name
  | .sourceWeaponAttackCount count => s.weaponSourcesAttackedThisTurn.count src == count
  | .weaponAttacksThisTurn minimum subtype =>
    minimum ≤ s.weaponAttacksThisTurn.countP (fun (player, subtypes) =>
      player == ctrl && subtype.all subtypes.contains)
  | .rolledDieResult minimum maximum => s.rolledDieResult ctrl minimum maximum
  | .attackedWithActionCardThisTurn => s.attackCardAttackersThisTurn.contains ctrl
  | .attackedWithNameThisTurn name =>
    (s.attacksThisTurn.zip s.attackNamesThisTurn).contains (ctrl, name)
  | .attackedOrDefendedWithAttackActionThisTurn =>
    s.attackCardAttackersThisTurn.contains ctrl || s.attackCardDefendersThisTurn.contains ctrl
  | .dealtLessArcaneThanSourceCounters counter =>
    let dealt := s.arcaneDamageThisTurn.foldl (fun total hit =>
      if hit.controller == ctrl then total + hit.amount else total) 0
    dealt < effectSourceCounterCount s src counter
  | .anyWeaponAttackedThisTurn => !s.weaponAttackersThisTurn.isEmpty
  | .anyAttackFragmentedThisTurn => !s.attacksFragmentedThisTurn.isEmpty
  | .holoAuraEnteredThisTurn => s.holoAuraEnteredThisTurn.contains ctrl
  | .controlsAttackWithSupertype supertype => s.controlsAttackWithSupertype ctrl supertype
  | .playedInstantCardOnLink defending => s.playedInstantCardOnLink src ctrl defending
  | .defendingWeaponAttack =>
    match s.combat.bind CombatChain.activeLink? with
    | some cur =>
      let source := cur.attackSource.or cur.attack
      let types := (source.bind s.characteristics).map (·.types) |>.getD cur.attackLki.types
      types.contains .weapon
    | none => false
  | .defendingAttackActionCost resources => s.defendsAttackActionCost src resources
  | .targetWeaponCounterGe kind minimum =>
    ((declaredWeapon s src).bind s.obj?).any (fun obj => decide (minimum ≤ obj.counterCount kind))
  | .controllerSharpenedSword => s.hasSharpenedSword ctrl
  | .attackSourceSharpened =>
    let weapon := (s.combat.bind CombatChain.activeLink?).bind (·.attackSource)
    weapon.any fun id => s.sharpenedThisTurn.any (·.target == id)
  | .targetAttackOrdinal attack ordinal =>
    match attack with
    | .declared id =>
      s.combat.any fun chain =>
        chain.links.any fun link => link.attack == some id && link.attacker == ctrl && link.turnAttackOrdinal == ordinal
    | _ => false
  | .targetAttackHasGoAgain _ | .targetAttackHasKeyword _ _ => false
  | .targetAttackAttacksMarkedHero (.declared id) =>
    (s.zone .combatChain).contains id && s.combat.any fun chain =>
      chain.links.any (fun link => link.attack == some id && link.targetsHero && isPlayerMarked s link.defender)
  | .targetAttackAttacksMarkedHero _ => false
  | .sourceNotHitThisTurn => !s.weaponHitsThisTurn.contains src
  | .chargedThisTurn => s.chargedThisTurn.contains ctrl
  | .chargedColorForPlay color => s.chargedColorForCard src == some color
  | .boostedThisTurn n => decide (n ≤ s.boostsThisTurn.count ctrl)
  | .crankedThisTurn => s.crankedThisTurn.contains ctrl
  | .activatedCannonThisTurn => s.cannonActivatedThisTurn.contains ctrl
  | .activatedWeaponThisTurn => s.weaponActivatedThisTurn.contains ctrl
  | .boostedOnChain => s.boostsOnChain.contains ctrl
  | .banishedSixPowerThisTurn => s.banishedSixPowerThisTurn.contains ctrl
  | .usurpedThisTurn => s.usurpersThisTurn.contains ctrl
  | .banishedSupertypeThisTurn supertype => s.banishedCardSupertypesThisTurn.contains (ctrl, supertype)
  | .banishedBloodDebtThisTurn => s.bloodDebtBanishersThisTurn.contains ctrl
  | .stackTargetResourceBelow limit =>
    let baseCost := do
      let target ← (s.layerMeta.get? src.n).bind (·.playObjectTarget)
      if !(s.zone .stack).contains target then none else
        (s.characteristics target).bind (·.baseCost.map AssetCost.resources)
    baseCost.any fun cost => Int.ofNat cost < evalNumExpr s ctrl [] limit (some src)
  | .attacksReceivedThisTurn minimum => decide (minimum ≤ s.attackRecipientsThisTurn.count ctrl)
  | .itemDestroyedThisTurn => s.itemsDestroyedThisTurn.contains ctrl
  | .discardedSixPowerThisTurn => s.discardedSixPowerThisTurn.contains ctrl
  | .pitchedMatchingThisTurn filter => s.pitchedMatchingThisTurn ctrl filter
  | .beatenChestThisTurn => s.beatenChestThisTurn.contains ctrl
  | .heroNamed moniker => heroNamed s ctrl moniker
  | .heroRefNamed player moniker => heroNamed s (evalPlayerRef s ctrl player) moniker
  | .runeGated =>
    (s.layerMeta.get? src.n).any (·.runeGated) ||
      s.combat.any (fun chain => chain.links.any (fun link => link.attack == some src && link.runeGated))
  | .playedFromBanished => s.playedCardFromBanished src
  | .playedFromOwnBanished =>
    s.playedCardFromBanished src &&
      ((s.obj? src).any (·.owner == ctrl) || s.combat.any fun chain =>
        chain.links.any (fun link => link.attack == some src && link.attackLki.owner == ctrl))
  | .playedFromBanishmentThisTurn => s.playedFromBanishmentThisTurn.contains ctrl
  | .defendedOnThisChain => s.combat.any fun chain => chain.links.any (·.defending.contains src)
  | .sourceDefendedThisTurn => s.defendedThisTurn.contains src
  | .defendedColorThisTurn color => s.defendedCardColorsThisTurn.contains (ctrl, color)
  | .attackEnteredOutsideHandOrArsenal => s.attackEnteredOutsideHandOrArsenal src
  | .hitWithWeaponThisChain subtype => s.combat.any (fun chain => chain.hitWithWeapon ctrl subtype)
  | .completedContractThisTurn => s.completedContractsThisTurn.contains ctrl
  | .completedContractsAbove previous => previous < s.completedContractsThisTurn.count ctrl
  | .cardEnteredBanishedThisTurn => s.cardsEnteredBanishedThisTurn.contains ctrl
  | .opposingBanishEntriesAtLeast minimum => s.opposingBanishEntriesAtLeast ctrl minimum
  | .cardEnteredSoulThisTurn => s.cardsEnteredSoulThisTurn.contains ctrl
  | .colorEnteredSoulThisTurn color => s.colorsEnteredSoulThisTurn.contains (ctrl, color)
  | .allyEnteredGraveyardThisTurn => s.alliesEnteredGraveyardThisTurn.contains ctrl
  | .auraActivityThisTurn => s.auraActivityThisTurn.contains ctrl
  | .auraActivityAtLeast minimum => decide (minimum ≤ s.auraActivityCount ctrl)
  | .destroyedMatchingPermanentThisTurn filter =>
    s.destroyedCardsByPlayerThisTurn.any fun (player, face) =>
      player == ctrl && cardFaceMatches filter face
  | .controlledAuraDestroyedThisTurn =>
    s.destroyedCardsThisTurn.any fun (player, face) => player == ctrl && face.hasSubtype .aura
  | .createdObjectThisTurn card => s.objectsCreatedThisTurn.contains (ctrl, card)
  | .objectCreationsAbove card previous => previous < s.objectsCreatedThisTurn.count (ctrl, card)
  | .controlledTokenThisTurn card => s.tokensControlledThisTurn.contains (ctrl, card)
  | .stoleGoldThisTurn => s.stoleGoldThisTurn.contains ctrl
  | .createdCardThisTurn => s.createdCardThisTurn ctrl
  | .playedSupertypeThisTurn supertype => s.supertypesPlayedThisTurn.contains (ctrl, supertype)
  | .playedOtherNonAttackActionThisTurn supertype =>
    hasPlayedOtherNonAttackAction s ctrl src supertype
  | .instantEnteredGraveyardThisTurn => s.instantsEnteredGraveyardThisTurn.contains ctrl
  | .drewCardThisTurn => s.drewCardThisTurn.contains ctrl
  | .attackingHeroDrewCards minimum =>
    (s.combat.bind CombatChain.activeLink?).any fun link =>
      decide (minimum ≤ s.drewCardThisTurn.count link.attacker)
  | .opponentDrewCards minimum =>
    s.turnOrder.any fun hero =>
      hero != ctrl && decide (0 < s.lifeOf hero ∧ minimum ≤ s.drewCardThisTurn.count hero)

/-- Resolve an `ObjRef` to a concrete `ObjId` if available. -/
def evalObjRef (src : ObjId) : ObjRef → Option ObjId
  | .self_ => some src
  | .declared id => some id
  | _ => none

/-- A public non-hero living card and its current life (CR 1.8.5, 8.5.3c). -/
def livingPermanent? (s : GameState) (target : ObjId) : Option (PlayerId × Int) := do
  let inArena := ((permanentGspZones s.playerCount).flatMap s.zone).contains target
  if !inArena then none else
    let obj ← s.obj? target
    match obj.kind with
    | .attackProxy _ _ | .layer _ _ _ _ => none
    | _ =>
      let chars ← s.characteristics target
      let stored := if obj.animatedAlly.isSome && (obj.animatedAllyFace? s.turn).isNone then none else obj.life
      let life ← stored.or chars.life
      if !obj.faceDown && !chars.types.contains .hero && life > 0 then some (chars.controller, life) else none

/-- Replacements that add an extra Sharpen to this player's current Sharpen event. -/
def extraSharpenMatches (ctrl : PlayerId) (subtypes : List Subtype) (effect : ContinuousEffect) : Bool :=
  match effect.target, effect.op with
  | .player player, .extraNextSharpen subtype =>
    player == ctrl && subtypes.contains subtype && !effect.waitsForNextTurn
  | _, _ => false

/-- Resolve a weapon slot or an already bound reference to a public arena object. -/
def sharpenTarget (s : GameState) (src : ObjId) (target : ObjRef) : Option ObjId := do
  let id ← if target == .slot 0 then declaredWeapon s src else evalObjRef src target
  if (s.locate id).any Zone.isArena && (s.obj? id).any (fun obj => !obj.faceDown) then
    some id else none

/-- Construct a token with its entry counters and any Crank payment already applied (CR 8.3.29). -/
def enteringToken (s : GameState) (p : PlayerId) (token : CardId) (cranked : Bool)
    (entryCounters : List (CounterKind × Nat) := []) (copied : Option CardFace := none) : Object :=
  let face := copied.orElse (fun _ => (s.cards.find? token).map (·.front))
  let base : Object :=
    { kind := .token token
      owner := p
      controller := p
      life := face.bind (·.life)
      copiedTokenFace := copied
      timestamp := ⟨s.nextTimestamp⟩ }
  let counters := (face.map (·.entryCounters)).getD []
  let entering := base.withEntryCounters (counters ++ entryCounters)
  if cranked then entering.removeCounterVal .steam 1 else entering

/-- Entry counters and their removal never change a token's identity. -/
theorem enteringToken_nonphysical (s : GameState) (p : PlayerId) (token : CardId) (cranked : Bool)
    (entryCounters : List (CounterKind × Nat) := []) (copied : Option CardFace := none) :
    (enteringToken s p token cranked entryCounters copied).kind.phys? = none := by
  unfold enteringToken
  split
  · rw [Object.removeCounterVal_kind, Object.withEntryCounters_kind] <;> rfl
  · rw [Object.withEntryCounters_kind] <;> rfl

/-- Create copies of a token with their entry counters. The first `cranked` copies pay Crank. -/
def createTokens (s : GameState) (p : PlayerId) (tokId : CardId)
    (count : Nat) (cranked : Nat := 0) (zone : ZoneKind := .permanent)
    (entryCounters : List (CounterKind × Nat) := []) (owner : Option PlayerId := none)
    (copied : Option CardFace := none) : GameState :=
  match count with
  | 0 => s
  | n + 1 =>
    let token := enteringToken s p tokId (decide (0 < cranked)) entryCounters copied
    match addObject s (.player p zone) (owner.elim token (fun player => { token with owner := player })) .top with
    | some (s1, _) => createTokens s1 p tokId n (cranked - 1) zone entryCounters owner copied
    | none => s

/-- Convert a card-creation instruction to its destination zone. -/
def CreatedCardDestination.zone (destination : CreatedCardDestination) (owner : PlayerId) : Zone :=
  match destination with
  | .hand => .player owner .hand
  | .banished _ _ => .player owner .banished

/-- Grant the created card its printed play permission and power modifiers (CR 8.5.40c). -/
def finishCreatedCard (s : GameState) (owner : PlayerId) (source id : ObjId)
    (destination : CreatedCardDestination) : GameState :=
  match destination with
  | .hand => s
  | .banished permission power =>
    let first := s.nextTimestamp
    let base (target : EffectTarget) (op : EffectOp) : ContinuousEffect :=
      { id := first, source, attackReactionSource := attackReactionEffectSource s source
        controller := owner, target, op, timestamp := ⟨first⟩ }
    let play := base (.obj id) (.allowBanishedPlay none)
    let grants := match permission with
      | .none => []
      | .thisTurn => [play]
      | .nextTurn =>
        [{ play with
          duration := .untilEndOfNextTurn
          waitsForNextTurn := true
          endAfterTurnOf := some (owner, s.turn) }]
    let strength := if power == 0 then [] else
      let next := first + grants.length
      [{ base (.playTrackedCard id) (.addPower power) with id := next, timestamp := ⟨next⟩ }]
    let effects := grants ++ strength
    { s with
      cardsEnteredBanishedThisTurn := owner :: s.cardsEnteredBanishedThisTurn
      activeEffects := s.activeEffects ++ effects
      nextTimestamp := first + effects.length }

/-- Adjust one actual ephemeral creation batch and consume its applicable one-shot effects (CR 8.5.40). -/
def adjustEphemeralCreation (s : GameState) (creator : PlayerId) (card : CardId)
    (requested : Nat) : GameState × Nat :=
  if requested != 0 && (s.cards.find? card).any (·.front.keywords.contains .ephemeral) then
    let bonusFor (effect : ContinuousEffect) : Option Nat :=
      match effect.target, effect.op with
      | .player player, .addToNextEphemeralCreation bonus =>
        if player == creator && !effect.waitsForNextTurn then some bonus else none
      | _, _ => none
    let (used, remaining) := s.activeEffects.partition (fun effect => (bonusFor effect).isSome)
    let bonus := (used.filterMap bonusFor).sum
    ({ s with activeEffects := remaining }, requested + bonus)
  else (s, requested)

private theorem adjustEphemeralCreation_fields (s : GameState) (creator : PlayerId)
    (card : CardId) (count : Nat) :
    let ready := (adjustEphemeralCreation s creator card count).1
    ready.config = s.config ∧ ready.zones = s.zones ∧ ready.objects = s.objects ∧
      ready.nextId = s.nextId ∧ ready.physIds = s.physIds ∧ ready.playRollback = s.playRollback ∧
      ready.turn = s.turn ∧ ready.tournament = s.tournament ∧ ready.result = s.result := by
  unfold adjustEphemeralCreation
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A newly created card has a card identity but consumes no starting-pool card (CR 8.5.40b). -/
def createdCardObject (s : GameState) (owner : PlayerId) (card : CardId) : Object :=
  { kind := .createdCard card
    owner
    controller := owner
    timestamp := ⟨s.nextTimestamp⟩ }

/-- Create the specified batch and emit one event per new object (CR 8.5.40). -/
def createCards (s : GameState) (creator owner : PlayerId) (source : ObjId) (card : CardId)
    (destination : CreatedCardDestination) : Nat → GameState × List Event
  | 0 => (s, [])
  | n + 1 =>
    match addObject s (destination.zone owner) (createdCardObject s owner card) with
    | none => (s, [])
    | some (added, id) =>
      let ready := finishCreatedCard added owner source id destination
      let (finished, events) := createCards ready creator owner source card destination n
      (finished, .cardCreated creator owner id card (destination.zone owner) :: events)

private theorem finishCreatedCard_fields (s : GameState) (owner : PlayerId) (source id : ObjId)
    (destination : CreatedCardDestination) :
    let ready := finishCreatedCard s owner source id destination
    ready.config = s.config ∧ ready.zones = s.zones ∧ ready.objects = s.objects ∧
      ready.nextId = s.nextId ∧ ready.physIds = s.physIds ∧ ready.playRollback = s.playRollback ∧
      ready.turn = s.turn ∧ ready.tournament = s.tournament ∧ ready.result = s.result := by
  cases destination <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Card creation preserves the original physical-card pool and the structural invariants. -/
theorem createCards_inv (creator owner : PlayerId) (source : ObjId) (card : CardId)
    (destination : CreatedCardDestination) (n : Nat) {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    let after := (createCards s creator owner source card destination n).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
      after.config = s.config ∧ after.playRollback = s.playRollback := by
  induction n generalizing s with
  | zero => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | succ n ih =>
    unfold createCards
    cases h : addObject s (destination.zone owner) (createdCardObject s owner card) with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some result =>
      obtain ⟨added, id⟩ := result
      have hadd := addObject_physIds hwf (show (createdCardObject s owner card).kind.phys? = none from rfl) h
      have hmeta : added.config = s.config ∧ added.playRollback = s.playRollback := by
        unfold addObject at h
        split at h
        · cases h
          exact ⟨rfl, rfl⟩
        · cases h
      let ready := finishCreatedCard added owner source id destination
      obtain ⟨hconfig, hzones, hobjects, hnext, hphys, hrollback, _, _, _⟩ :=
        finishCreatedCard_fields added owner source id destination
      have hw : ready.WF := GameState.WF.congr (addObject_wf hwf h) hconfig hobjects hzones hnext
      have ho : ready.OwnerOk := GameState.OwnerOk.congr (addObject_ownerOk hwf hok h) hobjects hzones
      obtain ⟨hw', ho', hp, hc, hr⟩ := ih hw ho
      have hperm : ready.physIds.Perm s.physIds := by
        change (finishCreatedCard added owner source id destination).physIds.Perm s.physIds
        rw [hphys]
        exact hadd
      exact ⟨hw', ho', hp.trans hperm, hc.trans (hconfig.trans hmeta.1), hr.trans (hrollback.trans hmeta.2)⟩

private theorem createCards_ttr (creator owner : PlayerId) (source : ObjId) (card : CardId)
    (destination : CreatedCardDestination) (n : Nat) (s : GameState) :
    let after := (createCards s creator owner source card destination n).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  induction n generalizing s with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    unfold createCards
    cases h : addObject s (destination.zone owner) (createdCardObject s owner card) with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some result =>
      obtain ⟨added, id⟩ := result
      have hmeta : added.turn = s.turn ∧ added.tournament = s.tournament ∧ added.result = s.result := by
        unfold addObject at h
        split at h
        · cases h
          exact ⟨rfl, rfl, rfl⟩
        · cases h
      obtain ⟨ht, hc, hr⟩ := ih (finishCreatedCard added owner source id destination)
      obtain ⟨_, _, _, _, _, _, first, second, result⟩ := finishCreatedCard_fields added owner source id destination
      exact ⟨ht.trans (first.trans hmeta.1), hc.trans (second.trans hmeta.2.1), hr.trans (result.trans hmeta.2.2)⟩

/-- Check creation restrictions and identify each independent increase and its controller. -/
def tokenCreationProposalEntries (s : GameState) (p : PlayerId) (token : CardId) (amount : Nat)
    (creator : Option PlayerId := none) (copied : Option CardFace := none) : Nat × List (PlayerId × ContinuousPowerGainKey × Nat) :=
  let opponentForbidden := creator.any (· != p) && s.activeEffects.any fun effect =>
    effect.target == .player p && effect.op == .cantReceiveOpposingTokens && !effect.waitsForNextTurn
  let diseaseForbidden := s.activeEffects.any fun effect =>
    effect.target == .player p && effect.op == .cantCreateDiseaseTokens && !effect.waitsForNextTurn
  let player := creator.getD p
  let tokenFace := copied.orElse (fun _ => (s.cards.find? token).map (·.front))
  let subtypeForbidden := tokenFace.any fun face =>
    (s.activeEffects.any fun effect => match effect.target, effect.op with
      | .player affected, .cantCreateTokenSubtype subtype =>
        affected == player && !effect.waitsForNextTurn && face.hasSubtype subtype
      | .player affected, .cantCreateAurasWithNames names =>
        affected == player && !effect.waitsForNextTurn && face.hasSubtype .aura &&
          face.names.any (fun name => names.any (fun restricted => name.toLower == restricted.toLower))
      | _, _ => false) ||
    s.hasArenaStaticModifier (fun | .cantCreateTokenSubtype subtype => face.hasSubtype subtype | _ => false)
  if amount == 0 || opponentForbidden || subtypeForbidden ||
    (diseaseForbidden && tokenFace.any (·.hasSubtype .disease)) then (0, []) else
    let auraBonus := if tokenFace.any (·.hasSubtype .aura) then
      (s.zone (.player player .hero)).flatMap fun id =>
        if !(s.obj? id).any (!·.faceDown) || !(s.characteristics id).any
            (fun chars => chars.controller == player && chars.types.contains .hero && !chars.abilitiesLost) then [] else
        let stamp := ((s.obj? id).map (·.timestamp)).getD ⟨0⟩
        let abilities := ((s.objectFace? id).map (·.abilities)).getD []
        abilities.zipIdx.filterMap fun (ability, index) =>
          let key : ContinuousPowerGainKey := (id, stamp, 2 * index + 1)
          match ability with
          | .static_ none .self_ (.addAuraTokenCreation extra) =>
            if extra > 0 then some (player, key, extra) else none
          | .static_ (some (.publicBanishedSupertypeCountGe supertype minimum)) .self_
              (.addAuraTokenCreation extra) =>
            if extra > 0 && minimum ≤ s.publicBanishedSupertypeCount player supertype then some (player, key, extra)
            else none
          | _ => none
      else []
    let permanentBonus := ((installedArenaZones s).flatMap s.zone).flatMap fun id =>
      (s.installedStaticModifierEntries id).filterMap fun
        | (controller, key, .self_, .addTokenCreationMatching filter extra) =>
          if extra > 0 && controller == player && tokenFace.any (cardFaceMatches filter) then
            some (controller, key, extra)
          else none
        | _ => none
    let registered := s.activeEffects.filterMap fun effect =>
      match effect.target, effect.op with
      | .player receiver, .addTokenCreation id extra =>
        if receiver == p && id == token && !effect.waitsForNextTurn && extra > 0 then
          some (effect.controller, effect.powerGainKey, extra) else none
      | .allHeroes, .addTokenCreationMatching filter extra =>
        if !effect.waitsForNextTurn && tokenFace.any (cardFaceMatches filter) && extra > 0 then
          some (effect.controller, effect.powerGainKey, extra) else none
      | .player affected, .addTokenCreationMatching filter extra =>
        if affected == player && !effect.waitsForNextTurn && tokenFace.any (cardFaceMatches filter) && extra > 0 then
          some (effect.controller, effect.powerGainKey, extra) else none
      | _, _ => none
    (amount, auraBonus ++ permanentBonus ++ registered)

/-- Project the amount supplied by each token increase. -/
def tokenCreationProposal (s : GameState) (p : PlayerId) (token : CardId) (amount : Nat)
    (creator : Option PlayerId := none) (copied : Option CardFace := none) : Nat × List (PlayerId × Nat) :=
  let (base, entries) := tokenCreationProposalEntries s p token amount creator copied
  (base, entries.map fun (player, _, extra) => (player, extra))

/-- Apply the token count increases when none of them can compete with a reduction (CR 6.4). -/
def tokenCreationCount (s : GameState) (p : PlayerId) (token : CardId) (amount : Nat)
    (creator : Option PlayerId := none) (copied : Option CardFace := none) : Nat :=
  let (original, increases) := tokenCreationProposal s p token amount creator copied
  increases.foldl (fun total (_, increase) => total + increase) original

/-- `createTokens` preserves `WF`. -/
theorem createTokens_wf (p : PlayerId) (tokId : CardId) :
    ∀ (n : Nat) {s : GameState}, s.WF → ∀ (cranked : Nat := 0) (zone : ZoneKind := .permanent)
      (entryCounters : List (CounterKind × Nat) := []) (owner : Option PlayerId := none) (copied : Option CardFace := none),
        (createTokens s p tokId n cranked zone entryCounters owner copied).WF
  | 0, _, hwf, _, _, _, _, _ => hwf
  | n + 1, s, hwf, cranked, zone, counters, owner, copied => by
    unfold createTokens
    dsimp only
    split
    · rename_i s1 id hm
      exact createTokens_wf p tokId n (addObject_wf hwf hm) (cranked - 1) zone counters owner copied
    · exact hwf

/-- `createTokens` preserves `OwnerOk`. -/
theorem createTokens_ownerOk (p : PlayerId) (tokId : CardId) :
    ∀ (n : Nat) {s : GameState}, s.WF → s.OwnerOk → ∀ (cranked : Nat := 0) (zone : ZoneKind := .permanent)
      (entryCounters : List (CounterKind × Nat) := []) (owner : Option PlayerId := none) (copied : Option CardFace := none),
        (createTokens s p tokId n cranked zone entryCounters owner copied).OwnerOk
  | 0, _, _, hok, _, _, _, _, _ => hok
  | n + 1, s, hwf, hok, cranked, zone, counters, owner, copied => by
    unfold createTokens
    dsimp only
    split
    · rename_i s1 id hm
      exact createTokens_ownerOk p tokId n (addObject_wf hwf hm) (addObject_ownerOk hwf hok hm)
        (cranked - 1) zone counters owner copied
    · exact hok

/-- `createTokens` preserves `physIds` (tokens have no `PhysId`: I1). -/
theorem createTokens_physIds (p : PlayerId) (tokId : CardId) :
    ∀ (n : Nat) {s : GameState}, s.WF → ∀ (cranked : Nat := 0) (zone : ZoneKind := .permanent)
      (entryCounters : List (CounterKind × Nat) := []) (owner : Option PlayerId := none) (copied : Option CardFace := none),
        (createTokens s p tokId n cranked zone entryCounters owner copied).physIds.Perm s.physIds
  | 0, _, _, _, _, _, _, _ => List.Perm.refl _
  | n + 1, s, hwf, cranked, zone, counters, owner, copied => by
    unfold createTokens
    dsimp only
    split
    · rename_i s1 id hm
      let token := enteringToken s p tokId (decide (0 < cranked)) counters copied
      have hnonphysical : (owner.elim token (fun player => { token with owner := player })).kind.phys? = none := by
        cases owner <;> exact enteringToken_nonphysical s p tokId _ counters copied
      have hp1 : s1.physIds.Perm s.physIds := addObject_physIds hwf hnonphysical hm
      have hp2 := createTokens_physIds p tokId n (addObject_wf hwf hm) (cranked - 1) zone counters owner copied
      exact hp2.trans hp1
    · exact List.Perm.refl _

/-- `createTokens` preserves `config` and `playRollback`. -/
theorem createTokens_meta (p : PlayerId) (tokId : CardId) :
    ∀ (n : Nat) (s : GameState) (cranked : Nat := 0) (zone : ZoneKind := .permanent)
      (entryCounters : List (CounterKind × Nat) := []) (owner : Option PlayerId := none) (copied : Option CardFace := none),
      (createTokens s p tokId n cranked zone entryCounters owner copied).config = s.config ∧
      (createTokens s p tokId n cranked zone entryCounters owner copied).playRollback = s.playRollback
  | 0, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, s, cranked, zone, counters, owner, copied => by
    unfold createTokens
    dsimp only
    split
    · rename_i s1 id hm
      have h1 : s1.config = s.config ∧ s1.playRollback = s.playRollback := by
        unfold addObject at hm
        split at hm
        · dsimp only at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact ⟨rfl, rfl⟩
        · cases hm
      have h2 := createTokens_meta p tokId n s1 (cranked - 1) zone counters owner copied
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · exact ⟨rfl, rfl⟩

/-- Update a single object `target` in `s.objects` via `f` (if present). -/
def updateSingleObject (s : GameState) (target : ObjId) (f : Object → Object) : GameState :=
  match s.objects[target.n]? with
  | none => s
  | some o => { s with objects := s.objects.insert target.n (f o) }

/-- `updateSingleObject` preserves `WF`. -/
theorem updateSingleObject_wf {s : GameState} (hwf : s.WF) (target : ObjId) (f : Object → Object) :
    (updateSingleObject s target f).WF := by
  unfold updateSingleObject
  cases hg : s.objects[target.n]? with
  | none => exact hwf
  | some o =>
    have hin : target.n ∈ s.objects := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [hg]; rfl)
    refine GameState.WF.congr_mem hwf rfl (fun k => ?_) rfl rfl
    simp only [Std.ExtTreeMap.mem_insert, Nat.compare_eq_eq]
    constructor
    · rintro (rfl | hk); exact hin; exact hk
    · intro hk; exact Or.inr hk

/-- `updateSingleObject` preserves `OwnerOk` when `f` preserves `owner`. -/
theorem updateSingleObject_ownerOk {s : GameState} (hok : s.OwnerOk) (target : ObjId)
    {f : Object → Object} (hown : ∀ o, (f o).owner = o.owner) :
    (updateSingleObject s target f).OwnerOk := by
  unfold updateSingleObject
  cases hg : s.objects[target.n]? with
  | none => exact hok
  | some o =>
    refine ⟨fun p k hk id hid o' hobj => ?_⟩
    change id ∈ s.zone (.player p k) at hid
    change (s.objects.insert target.n (f o))[id.n]? = some o' at hobj
    by_cases he : target.n = id.n
    · rw [← he] at hobj
      simp only [Std.ExtTreeMap.getElem?_insert, Nat.compare_eq_eq, ↓reduceIte,
        Option.some.injEq] at hobj
      subst hobj
      rw [hown o]
      have hg' : s.obj? id = some o := by
        unfold GameState.obj?
        rw [← he]
        exact hg
      exact hok.owner p k hk id hid o hg'
    · simp only [Std.ExtTreeMap.getElem?_insert, Nat.compare_eq_eq, he, ↓reduceIte] at hobj
      exact hok.owner p k hk id hid o' hobj

/-- `updateSingleObject` preserves `physIds` when `f` preserves `kind`. -/
theorem updateSingleObject_physIds (s : GameState) (target : ObjId)
    {f : Object → Object} (hkind : ∀ o, (f o).kind = o.kind) :
    (updateSingleObject s target f).physIds = s.physIds := by
  unfold updateSingleObject
  cases hg : s.objects[target.n]? with
  | none => rfl
  | some o =>
    unfold GameState.physIds
    have hids : ({ s with objects := s.objects.insert target.n (f o) }).zoneIds = s.zoneIds := rfl
    rw [hids]
    apply filterMap_congr_mem
    intro id _
    simp only [GameState.obj?]
    by_cases he : target.n = id.n
    · rw [← he]
      simp [hg, hkind o]
    · simp [Std.ExtTreeMap.getElem?_insert, he]

/-- `updateSingleObject` preserves `config` and `playRollback`. -/
theorem updateSingleObject_meta (s : GameState) (target : ObjId) (f : Object → Object) :
    (updateSingleObject s target f).config = s.config ∧
    (updateSingleObject s target f).playRollback = s.playRollback := by
  unfold updateSingleObject
  cases s.objects[target.n]? <;> exact ⟨rfl, rfl⟩

/-- Changing an object's controller preserves the turn, tournament, and result. -/
private theorem updatePalaceController_ttr (s : GameState) (id : ObjId) (player : PlayerId) :
    let after := updateSingleObject s id (fun object => { object with controller := player })
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  unfold updateSingleObject
  cases s.objects[id.n]? <;> exact ⟨rfl, rfl, rfl⟩

/-- Face-up permanent candidates controlled by the player and already tapped. -/
def untapChoices (s : GameState) (player : PlayerId) (filter : CardFilter) : List ObjId :=
  (permanentDestructionChoices s player filter).filter fun id =>
    (s.obj? id).any (·.tapped) && !s.untapForbidden id

/-- Change a valid permanent's facing to untapped and record the actual change (CR 8.5.56). -/
def untapOne (s : GameState) (player : PlayerId) (target : Option ObjId) : GameState × List Event :=
  match target with
  | none => (s, [])
  | some id =>
    if (s.locate id).any Zone.isArena &&
        (s.obj? id).any (fun obj => !obj.faceDown && obj.tapped) &&
        !s.untapForbidden id &&
        (s.characteristics id).any (·.controller == player) then
      (updateSingleObject s id (fun obj => { obj with tapped := false }), [.untapped player id])
    else (s, [])

private theorem untapOne_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (player : PlayerId) (target : Option ObjId) :
    let ready := (untapOne s player target).1
    ready.WF ∧ ready.OwnerOk ∧ ready.physIds.Perm s.physIds ∧
      ready.config = s.config ∧ ready.playRollback = s.playRollback := by
  unfold untapOne
  cases target with
  | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | some id =>
    dsimp only
    split
    · let untap (o : Object) : Object := { o with tapped := false }
      have phys := updateSingleObject_physIds s id (f := untap) (fun _ => rfl)
      have fields := updateSingleObject_meta s id untap
      refine ⟨updateSingleObject_wf hwf id untap,
        updateSingleObject_ownerOk hok id (f := untap) (fun _ => rfl), ?_, fields.1, fields.2⟩
      change (updateSingleObject s id untap).physIds.Perm s.physIds
      rw [phys]
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩

private theorem untapOne_ttr (s : GameState) (player : PlayerId) (target : Option ObjId) :
    let ready := (untapOne s player target).1
    ready.turn = s.turn ∧ ready.tournament = s.tournament ∧ (ready.result = none → s.result = none) := by
  unfold untapOne
  cases target with
  | none => exact ⟨rfl, rfl, id⟩
  | some target =>
    dsimp only
    split
    · unfold updateSingleObject
      cases s.objects[target.n]? <;> exact ⟨rfl, rfl, id⟩
    · exact ⟨rfl, rfl, id⟩

/-- Turn the indicated cards face up without changing their zone or identity. -/
def turnCardsFaceUp (s : GameState) (ids : List ObjId) : GameState :=
  s.mapObjects (fun object => { object with faceDown := false }) (fun id => !ids.contains id)

private theorem turnCardsFaceUp_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (ids : List ObjId) :
    (turnCardsFaceUp s ids).WF ∧ (turnCardsFaceUp s ids).OwnerOk ∧
      (turnCardsFaceUp s ids).physIds.Perm s.physIds ∧
      (turnCardsFaceUp s ids).config = s.config ∧ (turnCardsFaceUp s ids).playRollback = s.playRollback := by
  unfold turnCardsFaceUp
  let update (object : Object) : Object := { object with faceDown := false }
  refine ⟨GameState.mapObjects_wf hwf update _, GameState.mapObjects_ownerOk hok (f := update) (fun _ => rfl) _,
    ?_, rfl, rfl⟩
  rw [GameState.mapObjects_physIds s (f := update) (fun _ => rfl) _]

/-- Turn cards face down without moving them or changing their object identity. -/
def concealCards (s : GameState) (ids : List ObjId) : GameState :=
  ids.foldl (fun state id => updateSingleObject state id Object.conceal) s

/-- The hero and their public permanents that match the required filter. -/
def heroAndMatchingPermanents (s : GameState) (player : PlayerId) (filter : CardFilter) : List ObjId :=
  (s.heroTargetObject? player).toList ++ permanentDestructionChoices s player filter

/-- Tap permanent `id` (`tapped := true`) (CR 8.2). -/
def tapObject (s : GameState) (id : ObjId) : GameState :=
  updateSingleObject s id fun o => { o with tapped := true }

/-- `tapObject` preserves `WF`, `OwnerOk`, `physIds` (I1), `config`, and `playRollback`. -/
theorem tapObject_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (id : ObjId) :
    (tapObject s id).WF ∧ (tapObject s id).OwnerOk ∧
    (tapObject s id).physIds = s.physIds ∧
    (tapObject s id).config = s.config ∧
    (tapObject s id).playRollback = s.playRollback := by
  unfold tapObject
  have hm := updateSingleObject_meta s id (fun o => { o with tapped := true })
  exact ⟨updateSingleObject_wf hwf id _, updateSingleObject_ownerOk hok id (fun _ => rfl),
         updateSingleObject_physIds s id (fun _ => rfl), hm.1, hm.2⟩

/-- Tap or untap the indicated public arena objects together (CR 8.5.55-56). -/
def changeTapStates (s : GameState) (targets : List ObjId) (tapped : Bool) : GameState × List Event :=
  let arena := (activationArenaZones s).flatMap s.zone
  let changed := targets.eraseDups.filter fun id =>
    arena.contains id &&
      (s.obj? id).any (fun object =>
        !object.faceDown && object.kind.cardId?.isSome && object.tapped != tapped) &&
      (tapped || !s.untapForbidden id)
  let after := s.mapObjects (fun object => { object with tapped }) (fun id => !changed.contains id)
  let events := changed.filterMap fun id =>
    (s.characteristics id).map fun chars =>
      if tapped then Event.tapped chars.controller id else Event.untapped chars.controller id
  (after, events)

/-- Changing tap state preserves the card inventory, structure, and rollback snapshot. -/
theorem changeTapStates_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (targets : List ObjId) (tapped : Bool) :
    let after := (changeTapStates s targets tapped).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
      after.config = s.config ∧ after.playRollback = s.playRollback := by
  unfold changeTapStates
  dsimp only
  let update (object : Object) : Object := { object with tapped }
  refine ⟨GameState.mapObjects_wf hwf update _,
    GameState.mapObjects_ownerOk hok (f := update) (fun _ => rfl) _, ?_, rfl, rfl⟩
  rw [GameState.mapObjects_physIds s (f := update) (fun _ => rfl) _]

/-- Changing tap state leaves the turn, tournament state, and result unchanged. -/
theorem changeTapStates_ttr (s : GameState) (targets : List ObjId) (tapped : Bool) :
    let after := (changeTapStates s targets tapped).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result :=
  ⟨rfl, rfl, rfl⟩

/-- Living Heroes and Allies available to an instruction affecting all of them. -/
def heroesAndAlliesForTap (s : GameState) (controller : Option PlayerId) : List ObjId :=
  let heroes := (allPlayers s.playerCount).filter fun player =>
    decide (0 < s.lifeOf player) && controller.all (· == player)
  let heroCards := heroes.flatMap fun player => s.zone (.player player .hero)
  let allies := ((activationArenaZones s).flatMap s.zone).filter fun id =>
    (livingPermanent? s id).any (fun (player, _) => controller.all (· == player)) &&
      (s.characteristics id).any (·.subtypes.contains .ally)
  heroCards ++ allies

/-- Installed auras that remain in the arena while serving as an attack source. -/
def installedAurasOnChain (s : GameState) : List ObjId :=
  let sources := ((s.combat.map (·.links)).getD []).filterMap (·.attackSource)
  sources.eraseDups.filter fun id =>
    (s.zone .combatChain).contains id && (s.characteristics id).any (·.subtypes.contains .aura)

/-- Installed face-up Auras controlled by any living hero with this class. -/
def classAuraDestructionChoices (s : GameState) (class_ : ClassType) : List ObjId :=
  let controllers := (livingPlayers s).filter fun player =>
    (s.zone (.player player .hero)).any fun hero =>
      (s.characteristics hero).any (·.supertypes.contains (.class_ class_))
  let auras := ((installedArenaZones s).flatMap s.zone) ++ installedAurasOnChain s
  auras.eraseDups.filter fun id =>
    (s.obj? id).any (!·.faceDown) && (s.characteristics id).any fun card =>
      card.subtypes.contains .aura && controllers.contains card.controller

/-- Choose which objects to destroy together for an effect. -/
def cardDestructionChoices (s : GameState) (p : PlayerId) : CardDestruction → List ObjId
  | .arsenal _ => s.zone (.player p .arsenal)
  | .deckTop count => (s.zone (.player p .deck)).take count
  | .permanents filter | .permanentsForAttack filter _ _ _ => permanentDestructionChoices s p filter
  | .allyAtCost (.declared id) _ =>
    if (livingPermanent? s id).isSome && (s.characteristics id).any (·.subtypes.contains .ally) then [id]
    else []
  | .allyAtCost _ _ | .frozenArsenalOrPermanent | .weakenEquipment _ _ _ | .banDestroyedAuraNames _ | .destroyAuraOfHeroClass _ _
  | .eachHeroChooses _ | .eachHeroDestroys .. | .chooseHeroes .. | .collectPermanents .. => []
  | .repeatAuraDestruction _ _ | .chooseCostBoundedAuraAndTokens _ _ | .ownedAuraForHit _
  | .replaceFromHand _ _ | .onePermanent _ | .declaredAuraTokens | .defendingCard | .namedAuraTokensForAttack _ _ => []

/-- The source can change its visibility only while it is the same graveyard object (CR 8.3.41). -/
def wateryGraveObject (s : GameState) (owner : PlayerId) (source : ObjId) : List ObjId :=
  if s.locate source == some (.player owner .graveyard) then [source] else []

/-- Concealing banished cards preserves the board's structural invariants and rollback data. -/
theorem concealCards_inv (ids : List ObjId) {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    (concealCards s ids).WF ∧ (concealCards s ids).OwnerOk ∧
    (concealCards s ids).physIds = s.physIds ∧ (concealCards s ids).config = s.config ∧
    (concealCards s ids).playRollback = s.playRollback := by
  induction ids generalizing s with
  | nil => exact ⟨hwf, hok, rfl, rfl, rfl⟩
  | cons id rest ih =>
    let hide := Object.conceal
    have wf := updateSingleObject_wf hwf id hide
    have own := updateSingleObject_ownerOk hok id (f := hide) (fun _ => rfl)
    have ids := updateSingleObject_physIds s id (f := hide) (fun _ => rfl)
    have unchanged := updateSingleObject_meta s id hide
    have step := ih wf own
    exact ⟨step.1, step.2.1, step.2.2.1.trans ids,
      step.2.2.2.1.trans unchanged.1, step.2.2.2.2.trans unchanged.2⟩

/-- Concealment does not advance the turn or change match data. -/
theorem concealCards_ttr (ids : List ObjId) (s : GameState) :
    (concealCards s ids).turn = s.turn ∧ (concealCards s ids).tournament = s.tournament ∧
    (concealCards s ids).result = s.result := by
  induction ids generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons id rest ih =>
    have h := ih (updateSingleObject s id Object.conceal)
    unfold concealCards
    simp only [List.foldl_cons]
    unfold updateSingleObject at h ⊢
    cases lookup : s.objects[id.n]? <;> simp only [lookup] at h ⊢ <;> exact h

/-- Helper: `pitchOne` preserves `turn`, `tournament`, and `result`. -/
theorem pitchOne_ttr {s s1 : GameState} {p : PlayerId} {id id1 : ObjId} {es : List Event}
    {origin : ZoneKind} {first : Option ObjId} (h : pitchOne s p id origin first = some (s1, id1, es)) :
    s1.turn = s.turn ∧ s1.tournament = s.tournament ∧ s1.result = s.result := by
  unfold pitchOne at h
  split at h
  · cases ho : s.obj? id with
    | none => rw [ho] at h; cases h
    | some o =>
      rw [ho] at h; dsimp only at h
      cases hf : s.activeFace? o with
      | none => rw [hf] at h; cases h
      | some face =>
        rw [hf] at h; dsimp only at h
        cases hp : face.pitch with
        | none => rw [hp] at h; cases h
        | some v =>
          rw [hp] at h; dsimp only at h
          cases hm : moveObj s id (.player p .pitch) .top false with
          | none => rw [hm] at h; cases h
          | some res =>
            obtain ⟨sm, idm⟩ := res
            rw [hm] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            let replacement := (resolvePitchResources s p id face.pitchAsset v first).destroyedSource
            obtain ⟨ht, htn, hr⟩ := moveObj_ttr_core hm
            obtain ⟨_, paidTurn, paidTournament, paidResult⟩ := payPitchReplacement_fields sm replacement
            exact ⟨paidTurn.trans ht, paidTournament.trans htn, paidResult.trans hr⟩
  · cases h

/-- Helper: `checkHeroDefeat` preserves `config` and `playRollback`. -/
theorem checkHeroDefeat_config_rollback (s : GameState) :
    (checkHeroDefeat s).config = s.config ∧ (checkHeroDefeat s).playRollback = s.playRollback := by
  unfold checkHeroDefeat
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- Helper: `checkHeroDefeat` preserves `turn`, `tournament`, and never clears a set `result`. -/
theorem checkHeroDefeat_ttr_core (s : GameState) :
    (checkHeroDefeat s).turn = s.turn ∧ (checkHeroDefeat s).tournament = s.tournament ∧
    ((checkHeroDefeat s).result = none → s.result = none) := by
  unfold checkHeroDefeat
  split
  · exact ⟨rfl, rfl, id⟩
  · cases livingPlayers s with
    | nil => exact ⟨rfl, rfl, fun h => by cases h⟩
    | cons _ ws =>
      cases ws with
      | nil => exact ⟨rfl, rfl, fun h => by cases h⟩
      | cons _ _ => exact ⟨rfl, rfl, id⟩

/-- Check whether a graveyard replacement changes the visibility of an already banished card. -/
def redirectedBanishmentReveals (s : GameState) (id : ObjId) (src dst : Zone)
    (pos : Pos) (fd : Bool) : Bool :=
  let actual := (ruleMoveParameters s id dst pos fd).1
  match dst, actual with
  | .player _ .graveyard, .player _ .banished =>
    actual == src && s.locate id == some src && (s.obj? id).any (·.faceDown)
  | _, _ => false

/-- Execute a move and its events, or turn a redirected card face up in place if its
replacement destination is already its zone (CR 3.0.7b). -/
def applyRuleMove (s : GameState) (id : ObjId) (src dst : Zone) (pos : Pos) (fd : Bool) :
    Option (GameState × ObjId × List Event) :=
  match moveRuleObj s id dst pos fd with
  | some (moved, current) => some (moved, current, ruleMoveEvents s id current src dst)
  | none =>
    if redirectedBanishmentReveals s id src dst pos fd then
      some (updateSingleObject s id (fun object => { object with faceDown := false }),
        id, replacementPublicEvent s id src)
    else none

/-- Executing a rule move or turning the card face up preserves board structure. -/
theorem applyRuleMove_inv {s next : GameState} {id current : ObjId} {src dst : Zone} {pos : Pos}
    {fd : Bool} {events : List Event} (hwf : s.WF) (hok : s.OwnerOk)
    (h : applyRuleMove s id src dst pos fd = some (next, current, events)) :
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧
      next.config = s.config ∧ next.playRollback = s.playRollback := by
  unfold applyRuleMove at h
  cases hm : moveRuleObj s id dst pos fd with
  | none =>
    by_cases hb : redirectedBanishmentReveals s id src dst pos fd = true
    · simp only [hm, hb, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hnext, _, _⟩ := h
      subst next
      let expose (o : Object) := { o with faceDown := false }
      have hphys := updateSingleObject_physIds s id (f := expose) (fun _ => rfl)
      have fields := updateSingleObject_meta s id expose
      have perm : (updateSingleObject s id expose).physIds.Perm s.physIds := by rw [hphys]
      exact ⟨updateSingleObject_wf hwf id expose, updateSingleObject_ownerOk hok id (f := expose) (fun _ => rfl),
        perm, fields.1, fields.2⟩
    · simp [hm, hb] at h
  | some result =>
    obtain ⟨moved, newId⟩ := result
    rw [hm] at h
    cases h
    have fields := moveObj_config_rollback hm
    exact ⟨moveObj_wf hwf hm, moveObj_ownerOk hwf hok hm,
      moveObj_physIds hwf hm, fields.1, fields.2⟩

/-- Executing a rule move or turning the card face up preserves match fields. -/
theorem applyRuleMove_ttr {s next : GameState} {id current : ObjId} {src dst : Zone} {pos : Pos}
    {fd : Bool} {events : List Event}
    (h : applyRuleMove s id src dst pos fd = some (next, current, events)) :
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold applyRuleMove at h
  cases hm : moveRuleObj s id dst pos fd with
  | none =>
    by_cases hb : redirectedBanishmentReveals s id src dst pos fd = true
    · simp only [hm, hb, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hnext, _, _⟩ := h
      subst next
      unfold updateSingleObject
      cases s.objects[id.n]? <;> exact ⟨rfl, rfl, rfl⟩
    · simp [hm, hb] at h
  | some result =>
    obtain ⟨moved, newId⟩ := result
    rw [hm] at h
    cases h
    exact moveObj_ttr_core hm

/-- Move a list of objects to `dst` at `pos` with facing `fd`, skipping any object that cannot be
moved (CR 1.0.1b). -/
def moveManyObjs (s : GameState) (ids : List ObjId) (dst : Zone) (pos : Pos) (fd : Bool) :
    GameState × List Event :=
  match ids with
  | [] => (s, [])
  | id :: rest =>
    let (s1, es1) :=
      match s.locate id with
      | some srcZ =>
        match applyRuleMove s id srcZ dst pos fd with
        | some (sm, _, events) => (sm, events)
        | none => (s, [])
      | none => (s, [])
    let (s2, es2) := moveManyObjs s1 rest dst pos fd
    (s2, es1 ++ es2)

/-- Rule moves preserve structural well-formedness even before owner validity is established. -/
theorem moveManyObjs_wf (dst : Zone) (pos : Pos) (fd : Bool) :
    ∀ (ids : List ObjId) {s : GameState}, s.WF → (moveManyObjs s ids dst pos fd).1.WF
  | [], _, hwf => hwf
  | id :: rest, s, hwf => by
    unfold moveManyObjs
    have before : let first := match s.locate id with
        | some origin =>
          match applyRuleMove s id origin dst pos fd with
          | some (next, _, events) => (next, events)
          | none => (s, [])
        | none => (s, [])
        first.1.WF := by
      cases s.locate id with
      | none => exact hwf
      | some origin =>
        dsimp only
        unfold applyRuleMove
        cases hm : moveRuleObj s id dst pos fd with
        | none =>
          by_cases reveal : redirectedBanishmentReveals s id origin dst pos fd = true
          · simp only [reveal, ite_true]
            exact updateSingleObject_wf hwf id _
          · simp only [reveal]
            exact hwf
        | some moved =>
          obtain ⟨next, current⟩ := moved
          exact moveObj_wf hwf hm
    exact moveManyObjs_wf dst pos fd rest before

/-- `moveManyObjs` preserves `WF`, `OwnerOk`, `physIds` (I1), `config`, and `playRollback`. -/
theorem moveManyObjs_inv (dst : Zone) (pos : Pos) (fd : Bool) :
    ∀ (ids : List ObjId) {s : GameState}, s.WF → s.OwnerOk →
      (moveManyObjs s ids dst pos fd).1.WF ∧
      (moveManyObjs s ids dst pos fd).1.OwnerOk ∧
      (moveManyObjs s ids dst pos fd).1.physIds.Perm s.physIds ∧
      (moveManyObjs s ids dst pos fd).1.config = s.config ∧
      (moveManyObjs s ids dst pos fd).1.playRollback = s.playRollback
  | [], _, hwf, hok => ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | id :: rest, s, hwf, hok => by
    unfold moveManyObjs
    have h1 : let p1 := match s.locate id with
        | some srcZ =>
          match applyRuleMove s id srcZ dst pos fd with
          | some (sm, _, events) => (sm, events)
          | none => (s, [])
        | none => (s, [])
        p1.1.WF ∧ p1.1.OwnerOk ∧ p1.1.physIds.Perm s.physIds ∧
        p1.1.config = s.config ∧ p1.1.playRollback = s.playRollback := by
      cases s.locate id with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some srcZ =>
        dsimp only
        cases hm : applyRuleMove s id srcZ dst pos fd with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some res =>
          rcases res with ⟨moved, current, events⟩
          exact applyRuleMove_inv hwf hok hm
    obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := h1
    obtain ⟨hwf2, hok2, hp2, hc2, hr2⟩ := moveManyObjs_inv dst pos fd rest hwf1 hok1
    exact ⟨hwf2, hok2, hp2.trans hp1, hc2.trans hc1, hr2.trans hr1⟩

/-- `moveManyObjs` preserves `turn`, `tournament`, and `result`. -/
theorem moveManyObjs_ttr (dst : Zone) (pos : Pos) (fd : Bool) :
    ∀ (ids : List ObjId) (s : GameState),
      (moveManyObjs s ids dst pos fd).1.turn = s.turn ∧
      (moveManyObjs s ids dst pos fd).1.tournament = s.tournament ∧
      (moveManyObjs s ids dst pos fd).1.result = s.result
  | [], _ => ⟨rfl, rfl, rfl⟩
  | id :: rest, s => by
    unfold moveManyObjs
    let p1 := match s.locate id with
      | some srcZ =>
        match applyRuleMove s id srcZ dst pos fd with
        | some (sm, _, events) => (sm, events)
        | none => (s, [])
      | none => (s, [])
    have h1 : p1.1.turn = s.turn ∧ p1.1.tournament = s.tournament ∧ p1.1.result = s.result := by
      dsimp only [p1]
      cases s.locate id with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some src =>
        dsimp only
        cases hm : applyRuleMove s id src dst pos fd with
        | none => exact ⟨rfl, rfl, rfl⟩
        | some res =>
          rcases res with ⟨moved, current, events⟩
          exact applyRuleMove_ttr hm
    have h2 := moveManyObjs_ttr dst pos fd rest p1.1
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Remove nonphysical deck arrivals before shuffling, preserving departure events. -/
def removeNonPhysicalObjects (s : GameState) (ids : List ObjId) : GameState :=
  ids.foldl removeNonPhysObj s

private theorem removeNonPhysicalObjects_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (ids : List ObjId) :
    (removeNonPhysicalObjects s ids).WF ∧
    (removeNonPhysicalObjects s ids).OwnerOk ∧
    (removeNonPhysicalObjects s ids).physIds.Perm s.physIds ∧
    (removeNonPhysicalObjects s ids).config = s.config ∧
    (removeNonPhysicalObjects s ids).playRollback = s.playRollback := by
  induction ids generalizing s with
  | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | cons current rest ih =>
    obtain ⟨hw, ho, hp, hc, hr⟩ :=
      ih (removeNonPhysObj_wf hwf current) (removeNonPhysObj_ownerOk hok current)
    have fields := removeNonPhysObj_meta s current
    exact ⟨hw, ho, hp.trans (removeNonPhysObj_physIds hwf current),
      hc.trans fields.1, hr.trans fields.2⟩

private theorem removeNonPhysicalObjects_ttr (s : GameState) (ids : List ObjId) :
    (removeNonPhysicalObjects s ids).turn = s.turn ∧
    (removeNonPhysicalObjects s ids).tournament = s.tournament ∧
    (removeNonPhysicalObjects s ids).result = s.result := by
  induction ids generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons current rest ih =>
    have fields : (removeNonPhysObj s current).turn = s.turn ∧
        (removeNonPhysObj s current).tournament = s.tournament ∧
        (removeNonPhysObj s current).result = s.result := by
      unfold removeNonPhysObj
      split <;> try exact ⟨rfl, rfl, rfl⟩
      split <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨ht, htr, hr⟩ := ih (removeNonPhysObj s current)
    exact ⟨ht.trans fields.1, htr.trans fields.2.1, hr.trans fields.2.2⟩

/-- Objects that reached a deck and the deck of each owner. -/
def deckArrivals (events : List Event) : List (ObjId × Zone) :=
  events.filterMap fun
    | .moved _ id _ (deck@(.player _ .deck)) => some (id, deck)
    | _ => none

/-- Return the deck card a living hero with an empty arsenal can load. -/
def topCardForArsenal (s : GameState) (player : PlayerId) : List ObjId :=
  if s.lifeOf player > 0 && (s.zone (.player player .arsenal)).isEmpty then
    (s.zone (.player player .deck)).take 1
  else []

/-- Load every eligible arsenal before publishing any movement events. -/
def loadEmptyArsenals (s : GameState) : List PlayerId → GameState × List Event
  | [] => (s, [])
  | player :: rest =>
    let moved := moveManyObjs s (topCardForArsenal s player) (.player player .arsenal) .top true
    let settled := loadEmptyArsenals moved.1 rest
    (settled.1, moved.2 ++ settled.2)

private theorem loadEmptyArsenals_inv (players : List PlayerId) {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) :
    (loadEmptyArsenals s players).1.WF ∧ (loadEmptyArsenals s players).1.OwnerOk ∧
    (loadEmptyArsenals s players).1.physIds.Perm s.physIds ∧
    (loadEmptyArsenals s players).1.config = s.config ∧
    (loadEmptyArsenals s players).1.playRollback = s.playRollback := by
  induction players generalizing s with
  | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | cons player rest ih =>
    obtain ⟨wf, owner, phys, config, rollback⟩ :=
      moveManyObjs_inv (.player player .arsenal) .top true (topCardForArsenal s player) hwf hok
    obtain ⟨wf', owner', phys', config', rollback'⟩ := ih wf owner
    exact ⟨wf', owner', phys'.trans phys, config'.trans config, rollback'.trans rollback⟩

private theorem loadEmptyArsenals_ttr (players : List PlayerId) (s : GameState) :
    (loadEmptyArsenals s players).1.turn = s.turn ∧
    (loadEmptyArsenals s players).1.tournament = s.tournament ∧
    (loadEmptyArsenals s players).1.result = s.result := by
  induction players generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons player rest ih =>
    let top := topCardForArsenal s player
    let zone := Zone.player player .arsenal
    obtain ⟨turn, tournament, result⟩ := moveManyObjs_ttr zone .top true top s
    obtain ⟨turn', tournament', result'⟩ := ih (moveManyObjs s top zone .top true).1
    exact ⟨turn'.trans turn, tournament'.trans tournament, result'.trans result⟩

/-- Discard a list of cards from `p`'s hand via `discardOne` (CR 3.0, 3.10). -/
def discardManyObjs (s : GameState) (p : PlayerId) : List ObjId → GameState × List Event
  | [] => (s, [])
  | id :: rest =>
    let (s1, es1) :=
      match discardOne s p id with
      | some (sd, _, es) => (sd, es)
      | none => (s, [])
    let (s2, es2) := discardManyObjs s1 p rest
    (s2, es1 ++ es2)

/-- Preserve the public discard event and record that its instruction selected at random. -/
def markRandomDiscards (events : List Event) : List Event :=
  events.flatMap fun
    | event@(.discarded player object) => [event, .discardedAtRandom player object]
    | event => [event]

/-- `discardManyObjs` preserves `WF`, `OwnerOk`, `physIds` (I1), `config`, and `playRollback`. -/
theorem discardManyObjs_inv (p : PlayerId) :
    ∀ (ids : List ObjId) {s : GameState}, s.WF → s.OwnerOk →
      (discardManyObjs s p ids).1.WF ∧
      (discardManyObjs s p ids).1.OwnerOk ∧
      (discardManyObjs s p ids).1.physIds.Perm s.physIds ∧
      (discardManyObjs s p ids).1.config = s.config ∧
      (discardManyObjs s p ids).1.playRollback = s.playRollback
  | [], _, hwf, hok => ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | id :: rest, s, hwf, hok => by
    unfold discardManyObjs
    have h1 : let p1 := match discardOne s p id with
        | some (sd, _, es) => (sd, es)
        | none => (s, [])
        p1.1.WF ∧ p1.1.OwnerOk ∧ p1.1.physIds.Perm s.physIds ∧
        p1.1.config = s.config ∧ p1.1.playRollback = s.playRollback := by
      cases hd : discardOne s p id with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some res =>
        obtain ⟨sd, idd, esd⟩ := res
        dsimp only
        have hmeta : sd.config = s.config ∧ sd.playRollback = s.playRollback := by
          unfold discardOne at hd
          split at hd
          · cases hm : moveRuleObj s id (.player p .graveyard) .top false with
            | none => rw [hm] at hd; cases hd
            | some rm =>
              obtain ⟨sm, idm⟩ := rm
              rw [hm] at hd; simp only [Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨rfl, rfl, rfl⟩ := hd
              exact moveObj_config_rollback hm
          · cases hd
        exact ⟨discardOne_wf hwf hd, discardOne_ownerOk hwf hok hd,
               discardOne_physIds hwf hd, hmeta.1, hmeta.2⟩
    obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := h1
    obtain ⟨hwf2, hok2, hp2, hc2, hr2⟩ := discardManyObjs_inv p rest hwf1 hok1
    exact ⟨hwf2, hok2, hp2.trans hp1, hc2.trans hc1, hr2.trans hr1⟩

/-- `discardManyObjs` preserves `turn`, `tournament`, and `result`. -/
theorem discardManyObjs_ttr (p : PlayerId) :
    ∀ (ids : List ObjId) (s : GameState),
      (discardManyObjs s p ids).1.turn = s.turn ∧
      (discardManyObjs s p ids).1.tournament = s.tournament ∧
      (discardManyObjs s p ids).1.result = s.result
  | [], _ => ⟨rfl, rfl, rfl⟩
  | id :: rest, s => by
    unfold discardManyObjs
    let p1 := match discardOne s p id with
      | some (sd, _, es) => (sd, es)
      | none => (s, [])
    have h1 : p1.1.turn = s.turn ∧ p1.1.tournament = s.tournament ∧ p1.1.result = s.result := by
      dsimp only [p1]
      cases hd : discardOne s p id with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some res =>
        obtain ⟨sd, idd, esd⟩ := res
        dsimp only
        unfold discardOne at hd
        split at hd
        · cases hm : moveRuleObj s id (.player p .graveyard) .top false with
          | none => rw [hm] at hd; cases hd
          | some rm =>
            obtain ⟨sm, idm⟩ := rm
            rw [hm] at hd; simp only [Option.some.injEq, Prod.mk.injEq] at hd
            obtain ⟨rfl, rfl, rfl⟩ := hd
            exact moveObj_ttr_core hm
        · cases hd
    have h2 := discardManyObjs_ttr p rest p1.1
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Banish a list of objects, crediting the given player for each banishment (CR 3.3). -/
def banishManyObjs (s : GameState) (p : PlayerId) (fd : Bool) :
    List ObjId → GameState × List Event
  | [] => (s, [])
  | id :: rest =>
    let (s1, es1) :=
      match banishOne s id fd (some p) with
      | some (sb, _, es) => (sb, es)
      | none => (s, [])
    let (s2, es2) := banishManyObjs s1 p fd rest
    (s2, es1 ++ es2)

/-- `banishManyObjs` preserves `WF`, `OwnerOk`, `physIds` (I1), `config`, and `playRollback`. -/
theorem banishManyObjs_inv (p : PlayerId) (fd : Bool) :
    ∀ (ids : List ObjId) {s : GameState}, s.WF → s.OwnerOk →
      (banishManyObjs s p fd ids).1.WF ∧
      (banishManyObjs s p fd ids).1.OwnerOk ∧
      (banishManyObjs s p fd ids).1.physIds.Perm s.physIds ∧
      (banishManyObjs s p fd ids).1.config = s.config ∧
      (banishManyObjs s p fd ids).1.playRollback = s.playRollback
  | [], _, hwf, hok => ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | id :: rest, s, hwf, hok => by
    unfold banishManyObjs
    dsimp only
    have h1 : let p1 := match banishOne s id fd (some p) with
        | some (sb, _, es) => (sb, es)
        | none => (s, [])
        p1.1.WF ∧ p1.1.OwnerOk ∧ p1.1.physIds.Perm s.physIds ∧
        p1.1.config = s.config ∧ p1.1.playRollback = s.playRollback := by
      cases hb : banishOne s id fd (some p) with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some res =>
        obtain ⟨sb, idb, esb⟩ := res
        dsimp only
        have hmeta : sb.config = s.config ∧ sb.playRollback = s.playRollback := by
          unfold banishOne at hb
          split at hb
          · rename_i src0 o0 _ _
            dsimp only at hb
            cases hm : moveObj s id (Zone.player o0.owner .banished) .top fd with
            | none => rw [hm] at hb; cases hb
            | some rm =>
              obtain ⟨sm, idm⟩ := rm
              rw [hm] at hb; simp only [Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl, rfl⟩ := hb
              exact moveObj_config_rollback hm
          · cases hb
        have hwf1 := banishOne_wf hwf hb
        have hok1 := banishOne_ownerOk hwf hok hb
        have hp1 := banishOne_physIds hwf hb
        exact ⟨hwf1, hok1, hp1, hmeta.1, hmeta.2⟩
    obtain ⟨hwf1, hok1, hp1, hc1, hr1⟩ := h1
    obtain ⟨hwf2, hok2, hp2, hc2, hr2⟩ := banishManyObjs_inv p fd rest hwf1 hok1
    exact ⟨hwf2, hok2, hp2.trans hp1, hc2.trans hc1, hr2.trans hr1⟩

/-- `banishManyObjs` preserves `turn`, `tournament`, and `result`. -/
theorem banishManyObjs_ttr (p : PlayerId) (fd : Bool) :
    ∀ (ids : List ObjId) (s : GameState),
      (banishManyObjs s p fd ids).1.turn = s.turn ∧
      (banishManyObjs s p fd ids).1.tournament = s.tournament ∧
      (banishManyObjs s p fd ids).1.result = s.result
  | [], _ => ⟨rfl, rfl, rfl⟩
  | id :: rest, s => by
    unfold banishManyObjs
    dsimp only
    let p1 := match banishOne s id fd (some p) with
      | some (sb, _, es) => (sb, es)
      | none => (s, [])
    have h1 : p1.1.turn = s.turn ∧ p1.1.tournament = s.tournament ∧ p1.1.result = s.result := by
      dsimp only [p1]
      cases hb : banishOne s id fd (some p) with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some res =>
        obtain ⟨sb, idb, esb⟩ := res
        dsimp only
        have httr : sb.turn = s.turn ∧ sb.tournament = s.tournament ∧ sb.result = s.result := by
          unfold banishOne at hb
          split at hb
          · rename_i src0 o0 _ _
            dsimp only at hb
            cases hm : moveObj s id (Zone.player o0.owner .banished) .top fd with
            | none => rw [hm] at hb; cases hb
            | some rm =>
              obtain ⟨sm, idm⟩ := rm
              rw [hm] at hb; simp only [Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl, rfl⟩ := hb
              exact moveObj_ttr_core hm
          · cases hb
        exact httr
    have h2 := banishManyObjs_ttr p fd rest p1.1
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Resolve the repeat instruction using remaining life as a bound, even when the deck is empty. -/
def banishUntilPower (player : PlayerId) (minimum : Int) : Nat → GameState →
    GameState × List Event × Option ObjId
  | 0, s => (s, [], none)
  | remaining + 1, s =>
    let (banished, events) := banishManyObjs s player false ((s.zone (.player player .deck)).take 1)
    let paid := banished.loseLife player 1
    let events := events ++ [.lifeLost player 1]
    if paid.lifeOf player ≤ 0 then (paid, events, none) else
      let matchCard := events.findSome? fun
        | .banished _ id false _ =>
          if (paid.characteristics id).any (fun chars => chars.power.any (fun power => decide (minimum ≤ power)))
          then some id else none
        | _ => none
      match matchCard with
      | some id => (paid, events, some id)
      | none =>
        let (settled, rest, card) := banishUntilPower player minimum remaining paid
        (settled, events ++ rest, card)

/-- Repeating a banish and life loss preserves the board and rollback invariants. -/
theorem banishUntilPower_inv (player : PlayerId) (minimum : Int) :
    ∀ (fuel : Nat) {s : GameState}, s.WF → s.OwnerOk →
      let after := (banishUntilPower player minimum fuel s).1
      after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
        after.config = s.config ∧ after.playRollback = s.playRollback := by
  intro fuel
  induction fuel with
  | zero => intro s hwf hok; exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | succ fuel ih =>
    intro s hwf hok
    let cards := (s.zone (.player player .deck)).take 1
    let banished := (banishManyObjs s player false cards).1
    let paid := banished.loseLife player 1
    obtain ⟨hw, ho, hp, hc, hr⟩ := banishManyObjs_inv player false cards hwf hok
    have paidWf : paid.WF := GameState.WF.congr hw rfl rfl rfl rfl
    have paidOwner : paid.OwnerOk := GameState.OwnerOk.congr ho rfl rfl
    dsimp only [banishUntilPower]
    split
    · exact ⟨paidWf, paidOwner, hp, hc, hr⟩
    · split
      · exact ⟨paidWf, paidOwner, hp, hc, hr⟩
      · obtain ⟨hw', ho', hp', hc', hr'⟩ := ih paidWf paidOwner
        exact ⟨hw', ho', hp'.trans hp, hc'.trans hc, hr'.trans hr⟩

/-- Repeating a banish and life loss preserves the turn, tournament state, and outcome. -/
theorem banishUntilPower_ttr (player : PlayerId) (minimum : Int) :
    ∀ (fuel : Nat) (s : GameState),
      let after := (banishUntilPower player minimum fuel s).1
      after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  intro fuel
  induction fuel with
  | zero => intro s; exact ⟨rfl, rfl, rfl⟩
  | succ fuel ih =>
    intro s
    let cards := (s.zone (.player player .deck)).take 1
    let paid := (banishManyObjs s player false cards).1.loseLife player 1
    have h : paid.turn = s.turn ∧ paid.tournament = s.tournament ∧ paid.result = s.result :=
      banishManyObjs_ttr player false cards s
    dsimp only [banishUntilPower]
    split
    · exact h
    · split
      · exact h
      · have next := ih paid
        exact ⟨next.1.trans h.1, next.2.1.trans h.2.1, next.2.2.trans h.2.2⟩

/-- Legal face-up action target in the specified player's banished zone. -/
def matchesBanishedAction (s : GameState) (p : PlayerId) (filter : CardFilter) (id : ObjId) : Bool :=
  (s.zone (.player p .banished)).contains id &&
    (s.obj? id).any (fun obj => !obj.faceDown && obj.kind.isCard) &&
    match s.objectFace? id, s.characteristics id with
    | some face, some chars =>
      chars.types.contains .action && cardFaceMatches filter { face with
        types := chars.types, subtypes := chars.subtypes, keywords := chars.keywords,
        supertypes := chars.supertypes, cost := chars.baseCost }
    | _, _ => false

/-- A face-up arena object counting as a Runechant without changing its actual name. -/
def isControlledRunechant (s : GameState) (p : PlayerId) (id : ObjId) : Bool :=
  (s.obj? id).any (fun obj => !obj.faceDown) &&
    (s.characteristics id).any fun chars =>
      chars.controller == p && (s.objectFace? id).any fun face =>
        ({ face with name := chars.name, abilities := if chars.abilitiesLost then [] else face.abilities }).isRunechant

/-- The public arena Runechants the given player currently controls. -/
def controlledRunechants (s : GameState) (p : PlayerId) : List ObjId :=
  ((activationArenaZones s).flatMap s.zone).filter (isControlledRunechant s p)

/-- Runechants available for the mandatory additional cost on the current card-layer. -/
def usurpChoices (s : GameState) (p : PlayerId) (layer : ObjId) : List ObjId :=
  if !(s.zone .stack).contains layer || (s.layerMeta.get? layer.n).any (·.usurpProcessed) ||
      !(s.characteristics layer).any (fun chars =>
        chars.controller == p && !chars.abilitiesLost && chars.keywords.contains .usurp) then []
  else controlledRunechants s p

/-- Read the destroyed object's public characteristics immediately before destruction. -/
def destroyedArenaCard? (before : GameState) (event : Event) : Option (PlayerId × CardFace) := do
  let .destroyed destroyed := event | none
  let object ← before.obj? destroyed
  let live ← before.characteristics destroyed
  let face ← before.objectFace? destroyed
  if object.faceDown || !(before.locate destroyed).any Zone.isArena then none else
  some (live.controller, { face with
    name := live.name, splitNames := live.names, supertypes := live.supertypes, types := live.types, subtypes := live.subtypes
    keywords := live.keywords, color := live.color, extraColors := live.extraColors, power := live.power, defense := live.defense, cost := live.baseCost })

/-- Credit the responsible player for actual destruction, using the last public face. -/
def playerDestructionHistory (before after : GameState) (events : List Event)
    (destroyer : Option PlayerId) : List (PlayerId × CardFace) :=
  (destroyer.toList.flatMap fun player =>
    events.filterMap fun event => (destroyedArenaCard? before event).map (fun (_, face) => (player, face))) ++
    after.destroyedCardsByPlayerThisTurn

/-- The represented object that Phantasm must destroy for this attack. -/
def phantasmDestructionSource (s : GameState) (attack : ObjId) : ObjId :=
  match (s.obj? attack).map Object.kind with
  | some (ObjectKind.attackProxy source _) => source
  | _ => attack

/-- Record the actual destruction of a Phantasm attack and any narrower attack-action history. -/
def destroyByPhantasm (s : GameState) (attack : ObjId) : GameState × List Event :=
  let id := phantasmDestructionSource s attack
  let destruction := destroyObject s id
  let destroyed := destruction.1
  let events := destruction.2
  let card := (s.obj? id).any fun object => match object.kind with
    | .token _ => true
    | _ => object.kind.isCard
  let attack := (s.characteristics id).filter fun chars =>
    card && chars.types.contains .action && chars.subtypes.contains .attack
  let observed := attack.filter fun _ => events.contains (.destroyed id)
  let history := observed.filter (·.supertypes.contains (.class_ .illusionist))
  let illusionist := (s.characteristics id).filter fun chars =>
    events.contains (.destroyed id) && chars.supertypes.contains (.class_ .illusionist)
  ({ destroyed with
    illusionistAttackDestroyedByPhantasmThisTurn := history.toList.foldl (fun earlier chars =>
      insertUnique chars.controller earlier) destroyed.illusionistAttackDestroyedByPhantasmThisTurn },
    events ++ observed.toList.map (fun chars => .attackActionDestroyedByPhantasm chars.controller id) ++
      illusionist.toList.map (fun chars => .illusionistAttackDestroyedByPhantasm chars.controller id))

/-- Equipment open to inspection in the arena, including on the combat chain. -/
def arenaEquipment (s : GameState) : List ObjId :=
  ((activationArenaZones s).flatMap s.zone).eraseDups.filter fun id =>
    (s.obj? id).any (!·.faceDown) && (s.characteristics id).any (·.types.contains .equipment)

/-- The equipment this hero controls, including its equipment already defending on the chain. -/
def requiredDefenseEquipmentChoices (s : GameState) (player : PlayerId) : List ObjId :=
  (arenaEquipment s ++ s.zone .combatChain).eraseDups.filter fun id =>
    (s.obj? id).any (!·.faceDown) && (s.characteristics id).any fun chars =>
      chars.controller == player && chars.types.contains .equipment

/-- Mandatory equipment choices for putting on defense counters and checking the new value. -/
def weakenEquipmentChoices (s : GameState) (player : PlayerId) (count : Nat)
    (filter : CardFilter := .any) (equippedOnly : Bool := false) : List Effect :=
  if count == 0 then [] else
  let eligible := permanentDestructionChoices s player { filter with types := .equipment :: filter.types }
  let equipped := if equippedOnly then s.equippedCardIds player else []
  (arenaEquipment s).filterMap fun id =>
    if eligible.contains id && (!equippedOnly || equipped.contains id) then
      some (Effect.seqL [
        .prim (.addCounter (.declared id) .minusOneDefense (.const (Int.ofNat count))),
        .ifThen (.declaredDefenseAtMost id 0) (.prim (.destroy (.declared id))) .nop ])
    else none

/-- Register a rule restriction on the specified arena object. -/
def addEquipmentRestriction (s : GameState) (controller : PlayerId) (source target : ObjId)
    (op : EffectOp) (expires : Option PlayerId) : GameState :=
  let effect : ContinuousEffect := {
    id := s.nextTimestamp, source, controller, target := .obj target, op
    duration := if expires.isSome then .untilEndOfNextTurn else .thisTurn
    endAfterTurnOf := expires.map (·, s.turn), timestamp := ⟨s.nextTimestamp⟩ }
  { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }

/-- Public equipment, items, and weapons in the arena or on the stack (CR 1.8.5a). -/
def equipmentItemOrWeaponChoices (s : GameState) : List ObjId :=
  let equipped := (allPlayers s.playerCount).flatMap s.equippedCardIds ++ arenaEquipment s
  let items := destructionCandidates s { subtypes := [.item] }
  (equipped ++ items ++ s.zone .stack).eraseDups.filter fun id =>
    (s.obj? id).any (fun object => !object.faceDown && object.kind.cardId?.isSome) &&
      (s.characteristics id).any fun c =>
        c.types.contains .equipment || c.types.contains .weapon || c.subtypes.contains .item

/-- Destruction by Phantasm preserves the same board invariants as an ordinary destruction. -/
theorem destroyByPhantasm_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (id : ObjId) :
    (destroyByPhantasm s id).1.WF ∧ (destroyByPhantasm s id).1.OwnerOk ∧
    (destroyByPhantasm s id).1.physIds.Perm s.physIds ∧
    (destroyByPhantasm s id).1.config = s.config ∧
    (destroyByPhantasm s id).1.playRollback = s.playRollback := by
  obtain ⟨hw, ho, hp, hc, hr⟩ := destroyManyObjs_inv [phantasmDestructionSource s id] hwf hok
  exact ⟨GameState.WF.congr hw rfl rfl rfl rfl, GameState.OwnerOk.congr ho rfl rfl, hp, hc, hr⟩

/-- Phantasm's own destruction changes neither the turn nor the tournament outcome. -/
theorem destroyByPhantasm_ttr (s : GameState) (id : ObjId) :
    (destroyByPhantasm s id).1.turn = s.turn ∧
    (destroyByPhantasm s id).1.tournament = s.tournament ∧
    (destroyByPhantasm s id).1.result = s.result :=
  destroyManyObjs_ttr [phantasmDestructionSource s id] s

/-- Extract remaining damage amount from a `ProposedEvent` after replacement/prevention. -/
def remainingDamage : ProposedEvent → Nat
  | .damage _ _ d _ => d
  | _ => 0

/-- The still-unused Amp replacements controlled by this hero (CR 8.5.47). -/
def ampReplacements (s : GameState) (controller : PlayerId) : List ReplacementEffect :=
  s.activeReplacements.filter fun effect =>
    effect.controller == controller && match effect.action with
      | .ampDamage _ => true
      | _ => false

/-- One-shot replacements that raise smaller damage events produced by this hero. -/
def outgoingMinimumDamageReplacements (s : GameState) (controller : PlayerId) : List ReplacementEffect :=
  s.activeReplacements.filter fun effect =>
    effect.controller == controller && match effect.action with
      | .raiseSmallDamage _ => true
      | _ => false

/-- Card-bound replacements are available afresh for each damage event from that layer. -/
def sourceArcaneDamageReplacements (s : GameState) : List ReplacementEffect :=
  s.activeEffects.filterMap fun effect =>
    match effect.target, effect.op with
    | .obj card, .replaceArcaneDamageFromSource amount =>
      if effect.waitsForNextTurn then none else
        some {
          id := effect.id, source := effect.source, controller := effect.controller
          stage := .standard, action := .increaseCardArcaneDamage card amount }
    | _, _ => none

/-- Match a damage source's current face or the source snapshot carried by its ability layer. -/
def matchesDamageCard (s : GameState) (id : ObjId) (filter : CardFilter) : Bool :=
  if filter == .any then true else
    let face : Option CardFace := match (s.obj? id).map Object.kind with
      | some (.layer source snapshot _ _) | some (.attackProxy source snapshot) =>
        (liveFace source).orElse (fun _ => snapshot.bind snapshotFace)
      | _ => (liveFace id).orElse fun _ =>
        (s.zone .stack).findSome? fun layer =>
          match (s.obj? layer).map Object.kind with
          | some (.layer source snapshot _ _) =>
            if source == id then snapshot.bind snapshotFace else none
          | _ => none
    face.any (cardFaceMatches filter)
where
  liveFace (id : ObjId) : Option CardFace := do
    let face ← s.objectFace? id
    let live ← s.characteristics id
    return { face with
      name := live.name, splitNames := live.names, supertypes := live.supertypes, types := live.types
      subtypes := live.subtypes, keywords := live.keywords, cost := live.cost
      power := live.power, defense := live.baseDefense, color := live.color, extraColors := live.extraColors }
  snapshotFace (lki : LkiSnapshot) : Option CardFace := do
    let card ← lki.cardId.bind s.cards.find?
    return { card.front with
      name := lki.name, types := lki.types, subtypes := lki.subtypes
      supertypes := lki.supertypes, keywords := lki.keywords, power := lki.power
      defense := lki.defense, color := lki.color, extraColors := lki.extraColors }

/-- Check the exact card tracked by a restriction on increasing its arcane damage. -/
def sourceArcaneIncreasesDenied (s : GameState) (source : ObjId) : Bool :=
  s.activeEffects.any fun effect =>
    effect.target == .playTrackedCard source && effect.op == .denyArcaneDamageIncreases &&
      !effect.waitsForNextTurn

/-- Replacement actions excluded when the source's arcane damage cannot be increased. -/
def ReplacementAction.increasesDamage : ReplacementAction → Bool
  | .modifyDamage delta => decide (0 < delta)
  | .ampDamage _ | .increaseCardArcaneDamage _ _ | .raiseSmallDamage _ => true
  | _ => false

/-- Construct the event-specific replacements supplied by turn effects or active attacks. -/
def withMatchingDamageReplacements (s : GameState) (kind : DamageKind)
    (origin : Option (PlayerId × ObjId)) (base : List ReplacementEffect) : List ReplacementEffect :=
  match origin with
  | none => base
  | some (controller, source) =>
    if kind == .arcane && sourceArcaneIncreasesDenied s source then
      base.filter (!·.action.increasesDamage)
    else
    let qualifies (restriction : Option DamageKind) (attacksOnly : Bool) :=
      restriction.all (· == kind) && (!attacksOnly || s.isAttackDamageSource source)
    let ongoing := s.activeEffects.filterMap fun effect => do
      let .addDamageFromMatching amount restriction attacksOnly := effect.op | none
      if effect.waitsForNextTurn || !qualifies restriction attacksOnly then none else
      let applies := match effect.target with
        | .matchingCard player filter => player == controller && matchesDamageCard s source filter
        | .matchingAllCards filter => matchesDamageCard s source filter
        | _ => false
      if applies then some (effect.source, effect.controller, amount) else none
    let attacks := s.combat.toList.flatMap (fun chain => chain.links.filterMap (·.attack))
    let onChain := attacks.eraseDups.flatMap fun inPlay =>
      if !(s.zone .combatChain).contains inPlay || !(s.obj? inPlay).any (fun obj => !obj.faceDown) then [] else
      let printed := ((s.objectFace? inPlay).map (·.abilities)).getD []
      printed.filterMap fun ability => do
        let .static_ none (.allMatchingCards filter) (.addDamageFromMatching amount restriction attacksOnly) :=
          ability | none
        if !qualifies restriction attacksOnly || !matchesDamageCard s source filter then none else
        let active ← s.characteristics inPlay
        if active.abilitiesLost then none else some (inPlay, active.controller, amount)
    let firstId := base.foldl (fun id effect => max id (effect.id + 1)) s.nextTimestamp
    base ++ (ongoing ++ onChain).zipIdx.map fun ((id, controller, amount), index) =>
      { id := firstId + index, source := id, controller, stage := .standard,
        action := .modifyDamage (Int.ofNat amount), optional := false }

/-- The chain-wide physical damage prevention prohibition is active only during combat. -/
def deniesCombatPhysicalPrevention (s : GameState) (kind : DamageKind) : Bool :=
  kind == .physical && s.combat.isSome && s.activeEffects.any fun effect =>
    effect.op == .denyPhysicalPreventionThisCombatChain && effect.duration == .thisCombatChain

/-- An attack or an ability deals damage through the public card that is its source (CR 1.2.4). -/
def damageSourceCardId (s : GameState) (id : ObjId) : ObjId :=
  match (s.obj? id).map Object.kind with
  | some (.attackProxy source _) | some (.layer source _ _ _) => source
  | _ => id

/-- Check an installed attack ability that prevents reducing damage from its exact paid card. -/
def deniesSourceDamagePrevention (s : GameState) (origin : Option (PlayerId × ObjId)) : Bool :=
  origin.any fun (_, source) =>
    let card := damageSourceCardId s source
    !(s.ordinalAttackActionBonuses card).isEmpty &&
      !(s.characteristics card).any (·.abilitiesLost)

/-- The source-side replacements and raw damage for a living arena card. -/
def livingStandardDamageProposal (s : GameState) (controller : PlayerId) (source : ObjId)
    (targetController : PlayerId) (kind : DamageKind) (amount : Nat) :
    List ReplacementEffect × ReplacementState :=
  let origin := some (controller, source)
  let card := damageSourceCardId s source
  let oneShot := s.activeReplacements.filter fun replacement =>
    replacement.onlyDamageSource == some card && replacement.stage == .standard &&
      replacement.onlyMatchingDamageSource.all (matchesDamageCard s source)
  let effects := withMatchingDamageReplacements s kind origin
    (ampReplacements s controller ++ outgoingMinimumDamageReplacements s controller ++
      sourceArcaneDamageReplacements s ++ oneShot)
  let proposed : ReplacementState := {
    event := .damage targetController kind amount, damageSource := origin
    damagePreventable := !deniesCombatPhysicalPrevention s kind && !deniesSourceDamagePrevention s origin }
  (effects, proposed.armPreventionReductions s.activeReplacements)

/-- Apply source-side damage replacements automatically when there is no ordering choice. -/
def ampDamageToLiving (s : GameState) (controller : PlayerId) (source : ObjId)
    (targetController : PlayerId) (kind : DamageKind) (amount : Nat) : ReplacementState :=
  let (effects, proposed) := livingStandardDamageProposal s controller source targetController kind amount
  applyReplacementStage .standard [] effects proposed

/-- A damage minimum competes with another modifier while both can replace this event. -/
def standardDamageOrderRequired (effects : List ReplacementEffect) (damage : ReplacementState) : Bool :=
  let available := effects.filter (·.eligible .standard damage)
  available.length > 1 && available.any fun effect => match effect.action with
    | .raiseSmallDamage _ => true
    | _ => false

/-- Choose which target receives a shared one-shot damage replacement first. -/
def damageBatchHasSharedReplacement (s : GameState) (controller : PlayerId) (source : ObjId)
    (kind : DamageKind) (amount : Nat) : Bool :=
  amount != 0 && !(kind == .arcane && sourceArcaneIncreasesDenied s source) &&
    ((kind == .arcane && !(ampReplacements s controller).isEmpty) ||
      (outgoingMinimumDamageReplacements s controller).any fun effect =>
        match effect.action with
        | .raiseSmallDamage minimum => decide (amount < minimum)
        | _ => false)

/-- The first applicable counter shield printed on the damaged living object. -/
def livingCounterPrevention (s : GameState) (target : ObjId) (amount : Nat) :
    Option (CounterKind × Nat) := do
  let object ← s.obj? target
  let chars ← s.characteristics target
  if object.faceDown || chars.abilitiesLost || amount == 0 then none else
  let face ← s.objectFace? target
  face.abilities.findSome? fun
    | .static_ none .self_ (.preventOwnDamageWithCounter counter maximum) =>
      if maximum > 0 && object.counterCount counter > 0 then some (counter, maximum) else none
    | _ => none

/-- Record life loss and remove the counter spent by the applied replacement. -/
def settleLivingDamage (life : Int) (amount : Nat) (shield : Option CounterKind) (object : Object) : Object :=
  let target := (shield.map (fun counter => object.removeCounterVal counter 1)).getD object
  { target with life := some (life - Int.ofNat amount) }

@[simp] theorem settleLivingDamage_kind (life : Int) (amount : Nat) (shield : Option CounterKind)
    (object : Object) : (settleLivingDamage life amount shield object).kind = object.kind := by
  cases shield <;> simp [settleLivingDamage, Object.removeCounterVal_kind]

@[simp] theorem settleLivingDamage_owner (life : Int) (amount : Nat) (shield : Option CounterKind)
    (object : Object) : (settleLivingDamage life amount shield object).owner = object.owner := by
  cases shield <;> simp [settleLivingDamage, Object.removeCounterVal_owner]

/-- Track positive physical damage dealt by a source or received by a hero. -/
def physicalDamageParticipants (s : GameState) (kind : DamageKind) (amount : Nat)
    (source recipient : Option PlayerId) : List PlayerId :=
  if kind == .physical && amount > 0 then
    (source.toList ++ recipient.toList).foldl (fun players p => insertUnique p players)
      s.physicalDamageParticipantsThisTurn
  else s.physicalDamageParticipantsThisTurn

/-- Record non-arcane damage after prevention. Arcane damage has its own source history. -/
def recordNonArcaneDamage (s : GameState) (kind : DamageKind) (amount : Nat)
    (controller : Option PlayerId) : List (PlayerId × Nat) :=
  if kind == .arcane || amount == 0 then s.nonArcaneDamageThisTurn
  else controller.toList.map (·, amount) ++ s.nonArcaneDamageThisTurn

/-- Record damage only when the actual source is a public hero or ally (CR 8.5.3a). -/
def livingDamageSource? (s : GameState) (source : ObjId) : Option ObjId := do
  let card := damageSourceCardId s source
  let chars ← s.characteristics card
  if s.isHeroTarget chars.controller card ||
      (chars.subtypes.contains .ally && (livingPermanent? s card).isSome) then
    some card
  else none

/-- Actual damage this player dealt with Daggers on the currently open combat chain. -/
def daggerDamageDealtOnChain (s : GameState) (controller : PlayerId) : Nat :=
  ((s.combat.bind fun chain => chain.daggerDamage.find? (·.1 == controller)).map Prod.snd).getD 0

/-- Attribute completed damage to the current Dagger or its last known characteristics (CR 8.5.3a). -/
def combatWithDaggerDamage (s : GameState) (origin : Option (PlayerId × ObjId)) (amount : Nat) :
    Option CombatChain :=
  if amount == 0 then s.combat else
  match s.combat, origin with
  | some chain, some (controller, source) =>
    let card := damageSourceCardId s source
    let dagger := ((s.characteristics card).map (·.subtypes.contains .dagger)).getD
      (match (s.obj? source).map Object.kind with
       | some (.layer _ (some lki) _ _) => lki.subtypes.contains .dagger
       | _ => chain.links.any fun link =>
           (link.attack == some source || link.attackSource == some card) &&
             link.attackLki.subtypes.contains .dagger)
    if dagger then
      let total := daggerDamageDealtOnChain s controller + amount
      some { chain with daggerDamage := (controller, total) :: chain.daggerDamage.filter (·.1 != controller) }
    else s.combat
  | _, _ => s.combat

/-- Deduct resolved damage, preserving the source and recipient history. -/
def applyResolvedDamage (s : GameState) (target : PlayerId) (kind : DamageKind)
    (amount : Nat) (origin : Option (PlayerId × ObjId)) : GameState :=
  let history := match kind, origin with
    | .arcane, some (controller, source) =>
      { controller, source, target, amount } :: s.arcaneDamageThisTurn
    | _, _ => s.arcaneDamageThisTurn
  let dealt := if amount == 0 then s.heroDamageThisTurn
    else insertUnique (origin.map Prod.fst, target) s.heroDamageThisTurn
  { s.loseLife target amount with
    combat := combatWithDaggerDamage s origin amount
    arcaneDamageThisTurn := history
    nonArcaneDamageThisTurn := recordNonArcaneDamage s kind amount (origin.map Prod.fst)
    heroDamageThisTurn := dealt
    livingSourcesDamagingHeroesThisTurn :=
      if amount == 0 then s.livingSourcesDamagingHeroesThisTurn else
      ((origin.bind fun (_, src) => livingDamageSource? s src).map fun card =>
        insertUnique (card, target) s.livingSourcesDamagingHeroesThisTurn).getD s.livingSourcesDamagingHeroesThisTurn
    physicalDamageParticipantsThisTurn := physicalDamageParticipants s kind amount (origin.map Prod.fst) (some target) }

/-- Creating tokens preserves the turn, tournament, and game result. -/
theorem createTokens_ttr (p : PlayerId) (tokId : CardId) (k : Nat) (st : GameState) (cranked : Nat := 0) (zone : ZoneKind := .permanent)
    (entryCounters : List (CounterKind × Nat) := []) (owner : Option PlayerId := none)
    (copied : Option CardFace := none) :
    (createTokens st p tokId k cranked zone entryCounters owner copied).turn = st.turn ∧
    (createTokens st p tokId k cranked zone entryCounters owner copied).tournament = st.tournament ∧
    (createTokens st p tokId k cranked zone entryCounters owner copied).result = st.result := by
  induction k generalizing st cranked with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    unfold createTokens
    dsimp only
    split
    · rename_i next _ ha
      have h1 : next.turn = st.turn ∧ next.tournament = st.tournament ∧ next.result = st.result := by
        unfold addObject at ha; split at ha
        · simp only [Option.some.injEq, Prod.mk.injEq] at ha
          obtain ⟨rfl, _⟩ := ha
          exact ⟨rfl, rfl, rfl⟩
        · cases ha
      have h2 := ih next (cranked - 1)
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
    · exact ⟨rfl, rfl, rfl⟩

/-- Consume used shields and register the delayed destruction of paid Quell sources (CR 8.3.19). -/
def damagePreventionBoard (s : GameState) (result : ReplacementState) : GameState :=
  let sources := result.quellMarked.filterMap fun source => do
    let chars ← s.characteristics source
    return (source, chars.controller)
  let delayed := sources.zipIdx.map fun ((source, controller), index) =>
    { id := s.nextTimestamp + index, controller, source,
      sourceLki := some (captureLki s source controller), watch := .phase .endPhase,
      effect := .prim (.destroy .self_) : DelayedTrigger }
  { s with
    activeReplacements := keepDamageReplacements s.activeReplacements result
    heroesWithDamageProposedThisTurn := match result.event with
      | .damage player _ _ =>
        if result.positiveDamageProposed then insertUnique player s.heroesWithDamageProposedThisTurn
        else s.heroesWithDamageProposedThisTurn
      | _ => s.heroesWithDamageProposedThisTurn
    firstDamagePreventionsThisTurn :=
      result.firstDamagePreventions.foldl (fun used source => insertUnique source used) s.firstDamagePreventionsThisTurn
    delayedTriggers := s.delayedTriggers ++ delayed
    nextTimestamp := s.nextTimestamp + delayed.length }

/-- Commit each removal and record any resulting zero-counter transition. -/
def removeCountersFromObjects (s : GameState) : List (ObjId × CounterKind × Nat) → GameState × List Event
  | [] => (s, [])
  | (source, kind, amount) :: rest =>
    let changed := updateSingleObject s source (·.removeCounterVal kind amount)
    let (settled, events) := removeCountersFromObjects changed rest
    (settled, counterRemovalEvents s source kind amount ++ events)

/-- Controllers of live, unconditional reductions to an action-card token event. -/
def activeActionCardTokenReducers (s : GameState) : List PlayerId :=
  s.activeEffects.filterMap fun effect =>
    if effect.op == .reduceTokensFromActionEffects && !effect.waitsForNextTurn then
      some effect.controller
    else none

/-- The number of live, unconditional reductions to an action-card token event. -/
def activeActionCardTokenReduction (s : GameState) : Nat := (activeActionCardTokenReducers s).length

/-- Identify a prevention reward whose token count can depend on how replacements are ordered. -/
def preventionRewardGroups (s : GameState) (player : PlayerId) (token : CardId)
    (fromActionCard : Bool) : Option (Nat × List (PlayerId × Nat × Nat)) := do
  if !fromActionCard then none else
  let reducers := activeActionCardTokenReducers s
  if reducers.isEmpty then none else
  let (base, increases) := tokenCreationProposal s player token 1 (some player)
  if base == 0 || increases.isEmpty then none else
  let players := ((increases.map Prod.fst) ++ reducers).eraseDups
  let groups := players.map fun owner =>
    let bonus := ((increases.filter (·.1 == owner)).map Prod.snd).sum
    (owner, bonus, reducers.count owner)
  some (base, groups)

/-- Attach each selected reward count to its exact token event. -/
def ReplacementState.orderedPreventionRewards (result : ReplacementState) :
    List (PlayerId × CardId × Bool × Option Nat) :=
  result.preventionRewards.zipIdx.map fun ((player, token, actionCard), index) =>
    (player, token, actionCard, result.preventionRewardCounts.lookup index)


/-- Create the tokens awarded by prevention, applying live token-creation modifiers. -/
def settlePreventionRewards (s : GameState) : List (PlayerId × CardId × Bool × Option Nat) → GameState × List Event
  | [] => (s, [])
  | (player, token, actionCard, chosen) :: rest =>
    let count := chosen.getD (tokenCreationCount s player token 1 (some player) -
      (if actionCard then activeActionCardTokenReduction s else 0))
    let created := createTokens s player token count
    let (after, events) := settlePreventionRewards created rest
    (after, List.replicate (created.nextId - s.nextId) (.tokenCreated player player token) ++ events)

private theorem settlePreventionRewards_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (rewards : List (PlayerId × CardId × Bool × Option Nat)) :
    let after := (settlePreventionRewards s rewards).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  induction rewards generalizing s with
  | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | cons reward rest ih =>
    obtain ⟨player, token, actionCard, chosen⟩ := reward
    let count := chosen.getD (tokenCreationCount s player token 1 (some player) -
      (if actionCard then activeActionCardTokenReduction s else 0))
    obtain ⟨hw, ho, hp, hc, hr⟩ := ih (createTokens_wf player token count hwf)
      (createTokens_ownerOk player token count hwf hok)
    have phys := createTokens_physIds player token count hwf
    have metadata := createTokens_meta player token count s
    exact ⟨hw, ho, hp.trans phys, hc.trans metadata.1, hr.trans metadata.2⟩

private theorem settlePreventionRewards_ttr (s : GameState) (rewards : List (PlayerId × CardId × Bool × Option Nat)) :
    let after := (settlePreventionRewards s rewards).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  induction rewards generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons reward rest ih =>
    obtain ⟨player, token, actionCard, chosen⟩ := reward
    let count := chosen.getD (tokenCreationCount s player token 1 (some player) -
      (if actionCard then activeActionCardTokenReduction s else 0))
    obtain ⟨ht, htn, hr⟩ := ih (createTokens s player token count)
    have fields := createTokens_ttr player token count s
    exact ⟨ht.trans fields.1, htn.trans fields.2.1, hr.trans fields.2.2⟩

/-- Banish prevention sources under the damaged hero's authority (CR 6.4.10). -/
def banishPaidDamagePreventionSources (s : GameState) (result : ReplacementState) : GameState × List Event :=
  match result.event with
  | .damage target .. => banishManyObjs s target false result.banishedSources
  | _ => (s, [])

/-- Positive prevention from an Ally can banish it if it is still a living Shadow Ally. -/
def banishShadowAlly (s : GameState) (player : PlayerId) (source : ObjId) : GameState × List Event :=
  let canBanish := (livingPermanent? s source).isSome && (s.characteristics source).any (fun chars =>
    chars.subtypes.contains .ally && chars.supertypes.contains (.talent .shadow))
  let (settled, events) := banishManyObjs s player true (if canBanish then [source] else [])
  (settled, events ++ if events.isEmpty then [] else [.allyDiedInBanishment source])

/-- Settle source-side banishment in the order of the applied prevention effects. -/
def settleAllyDamagePreventions (s : GameState) : List (PlayerId × ObjId) → GameState × List Event
  | [] => (s, [])
  | (player, source) :: rest =>
    let (settled, events) := banishShadowAlly s player source
    let (after, later) := settleAllyDamagePreventions settled rest
    (after, events ++ later)

theorem settleAllyDamagePreventions_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (sources : List (PlayerId × ObjId)) :
    let after := (settleAllyDamagePreventions s sources).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
      after.config = s.config ∧ after.playRollback = s.playRollback := by
  induction sources generalizing s with
  | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | cons entry rest ih =>
    obtain ⟨player, source⟩ := entry
    have h : let after := (banishShadowAlly s player source).1
        after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
          after.config = s.config ∧ after.playRollback = s.playRollback := by
      exact banishManyObjs_inv player true _ hwf hok
    obtain ⟨hw, ho, hp, hc, hr⟩ := h
    obtain ⟨hw', ho', hp', hc', hr'⟩ := ih hw ho
    exact ⟨hw', ho', hp'.trans hp, hc'.trans hc, hr'.trans hr⟩

theorem settleAllyDamagePreventions_ttr (s : GameState) (sources : List (PlayerId × ObjId)) :
    let after := (settleAllyDamagePreventions s sources).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  induction sources generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons entry rest ih =>
    obtain ⟨player, source⟩ := entry
    have h : let after := (banishShadowAlly s player source).1
        after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
      exact banishManyObjs_ttr player true _ s
    have later := ih (banishShadowAlly s player source).1
    exact ⟨later.1.trans h.1, later.2.1.trans h.2.1, later.2.2.trans h.2.2⟩

/-- Banish both the paid prevention sources and any eligible Shadow Ally sources. -/
def banishDamagePreventionSources (s : GameState) (result : ReplacementState) : GameState × List Event :=
  let (settled, events) := banishPaidDamagePreventionSources s result
  let (after, later) := settleAllyDamagePreventions settled result.allySourcePreventions
  (after, events ++ later)

/-- An optional Shatter replacement belongs to the current controller of the granted weapon ability. -/
def weaponShatterController? (s : GameState) (effect : ContinuousEffect) : Option PlayerId :=
  match effect.target, effect.op with
  | .weaponAttacks weapon, .weaponDamageMayShatter => (s.characteristics weapon).map (·.controller)
  | _, _ => none

/-- Settle costs and consumed effects before making the life change of a damage event. -/
def settleDamagePrevention (s : GameState) (result : ReplacementState) : GameState × List Event :=
  let (paid, spent) := removeCountersFromObjects (damagePreventionBoard s result) result.counterRemovals
  let (settled, destroyed) := destroyManyObjs paid result.destroyedSources
  let (banished, moved) := banishDamagePreventionSources settled result
  let (rewarded, created) := settlePreventionRewards banished result.orderedPreventionRewards
  let shatter := s.activeEffects.findSome? fun effect =>
    if result.usedIds.contains effect.id then weaponShatterController? s effect else none
  let actor := shatter.orElse fun _ => match result.event with
    | .damage target .. => some target
    | _ => none
  let logged := { rewarded with
    destroyedCardsByPlayerThisTurn := playerDestructionHistory paid rewarded destroyed actor }
  let preventionEvents := result.arcanePreventions.map fun (source, amount) =>
    Event.arcaneDamagePrevented source amount
  (logged, spent ++ destroyed ++ moved ++ created ++ preventionEvents)

/-- Removing counters preserves board, ownership, physical cards, and rollback fields. -/
theorem removeCountersFromObjects_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (removals : List (ObjId × CounterKind × Nat)) :
    let paid := (removeCountersFromObjects s removals).1
    paid.WF ∧ paid.OwnerOk ∧ paid.physIds = s.physIds ∧ paid.config = s.config ∧
      paid.playRollback = s.playRollback := by
  induction removals generalizing s with
  | nil => exact ⟨hwf, hok, rfl, rfl, rfl⟩
  | cons removal rest ih =>
    obtain ⟨source, kind, amount⟩ := removal
    let pay (object : Object) := object.removeCounterVal kind amount
    have hphys := updateSingleObject_physIds s source (f := pay) (Object.removeCounterVal_kind · kind amount)
    obtain ⟨hc, hr⟩ := updateSingleObject_meta s source pay
    obtain ⟨hw, ho, hp, hc', hr'⟩ := ih (updateSingleObject_wf hwf source pay)
      (updateSingleObject_ownerOk hok source (f := pay) (Object.removeCounterVal_owner · kind amount))
    exact ⟨hw, ho, hp.trans hphys, hc'.trans hc, hr'.trans hr⟩

/-- Removing counters leaves the turn, tournament counters, and result unchanged. -/
theorem removeCountersFromObjects_ttr (s : GameState) (removals : List (ObjId × CounterKind × Nat)) :
    let paid := (removeCountersFromObjects s removals).1
    paid.turn = s.turn ∧ paid.tournament = s.tournament ∧ paid.result = s.result := by
  induction removals generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons removal rest ih =>
    obtain ⟨source, kind, amount⟩ := removal
    let pay (object : Object) := object.removeCounterVal kind amount
    let updated := updateSingleObject s source pay
    have unchanged : updated.turn = s.turn ∧ updated.tournament = s.tournament ∧ updated.result = s.result := by
      unfold updated updateSingleObject
      split <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨ht, htn, hr⟩ := ih updated
    exact ⟨ht.trans unchanged.1, htn.trans unchanged.2.1, hr.trans unchanged.2.2⟩

private theorem banishPaidDamagePreventionSources_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (result : ReplacementState) :
    let moved := (banishPaidDamagePreventionSources s result).1
    moved.WF ∧ moved.OwnerOk ∧ moved.physIds.Perm s.physIds ∧ moved.config = s.config ∧
      moved.playRollback = s.playRollback := by
  unfold banishPaidDamagePreventionSources
  cases result.event with
  | damage target kind amount tag => exact banishManyObjs_inv target false result.banishedSources hwf hok
  | _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩

private theorem banishPaidDamagePreventionSources_ttr (s : GameState) (result : ReplacementState) :
    let moved := (banishPaidDamagePreventionSources s result).1
    moved.turn = s.turn ∧ moved.tournament = s.tournament ∧ moved.result = s.result := by
  unfold banishPaidDamagePreventionSources
  cases result.event with
  | damage target kind amount tag => exact banishManyObjs_ttr target false result.banishedSources s
  | _ => exact ⟨rfl, rfl, rfl⟩

private theorem banishDamagePreventionSources_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (result : ReplacementState) :
    let after := (banishDamagePreventionSources s result).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
      after.config = s.config ∧ after.playRollback = s.playRollback := by
  obtain ⟨hw, ho, hp, hc, hr⟩ := banishPaidDamagePreventionSources_inv hwf hok result
  obtain ⟨hw', ho', hp', hc', hr'⟩ := settleAllyDamagePreventions_inv hw ho result.allySourcePreventions
  exact ⟨hw', ho', hp'.trans hp, hc'.trans hc, hr'.trans hr⟩

private theorem banishDamagePreventionSources_ttr (s : GameState) (result : ReplacementState) :
    let after := (banishDamagePreventionSources s result).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  have h := banishPaidDamagePreventionSources_ttr s result
  have later := settleAllyDamagePreventions_ttr (banishPaidDamagePreventionSources s result).1
    result.allySourcePreventions
  exact ⟨later.1.trans h.1, later.2.1.trans h.2.1, later.2.2.trans h.2.2⟩

/-- Settling prevention costs preserves the structural and rollback invariants. -/
theorem settleDamagePrevention_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (result : ReplacementState) :
    let settled := (settleDamagePrevention s result).1
    settled.WF ∧ settled.OwnerOk ∧ settled.physIds.Perm s.physIds ∧ settled.config = s.config ∧
      settled.playRollback = s.playRollback := by
  let board := damagePreventionBoard s result
  obtain ⟨hw, ho, hp, hc, hr⟩ := removeCountersFromObjects_inv
    (GameState.WF.congr (s2 := board) hwf rfl rfl rfl rfl)
    (GameState.OwnerOk.congr (s2 := board) hok rfl rfl) result.counterRemovals
  obtain ⟨hw', ho', hp', hc', hr'⟩ := destroyManyObjs_inv result.destroyedSources hw ho
  obtain ⟨hw'', ho'', hp'', hc'', hr''⟩ := banishDamagePreventionSources_inv hw' ho' result
  obtain ⟨hwFinal, hoFinal, hpFinal, hcFinal, hrFinal⟩ := settlePreventionRewards_inv hw'' ho'' result.orderedPreventionRewards
  exact ⟨GameState.WF.congr hwFinal rfl rfl rfl rfl, GameState.OwnerOk.congr hoFinal rfl rfl,
    hp ▸ (hpFinal.trans (hp''.trans hp')),
    hcFinal.trans (hc''.trans (hc'.trans hc)), hrFinal.trans (hr''.trans (hr'.trans hr))⟩

/-- Settling prevention costs preserves turn, tournament, and game result. -/
theorem settleDamagePrevention_ttr (s : GameState) (result : ReplacementState) :
    let settled := (settleDamagePrevention s result).1
    settled.turn = s.turn ∧ settled.tournament = s.tournament ∧ settled.result = s.result := by
  let board := damagePreventionBoard s result
  let paid := (removeCountersFromObjects board result.counterRemovals).1
  obtain ⟨ht, htn, hr⟩ := removeCountersFromObjects_ttr board result.counterRemovals
  obtain ⟨ht', htn', hr'⟩ := destroyManyObjs_ttr result.destroyedSources paid
  let destroyed := (destroyManyObjs paid result.destroyedSources).1
  let banished := (banishDamagePreventionSources destroyed result).1
  obtain ⟨ht'', htn'', hr''⟩ := banishDamagePreventionSources_ttr destroyed result
  obtain ⟨htFinal, htnFinal, hrFinal⟩ := settlePreventionRewards_ttr banished result.orderedPreventionRewards
  exact ⟨htFinal.trans (ht''.trans (ht'.trans ht)), htnFinal.trans (htn''.trans (htn'.trans htn)),
    hrFinal.trans (hr''.trans (hr'.trans hr))⟩

/-- Emit damage and its lethal attribution from the exact post-prevention amount. -/
def heroDamageEvents (s : GameState) (target : PlayerId) (kind : DamageKind) (amount : Nat)
    (controller : Option PlayerId) : List Event :=
  if amount == 0 then [] else
  let life := s.lifeOf target
  let lethal := controller.filter (fun source => source != target &&
    decide (0 < life ∧ life ≤ Int.ofNat amount))
  .damageDealt target kind amount :: lethal.toList.map (fun source => .heroDealtLethalDamage source target)

/-- Commit damage after replacement choices, consuming shields and destroying prevention sources
before updating life (CR 6.4, 6.5). -/
def settleHeroDamage (s : GameState) (target : PlayerId) (kind : DamageKind) (result : ReplacementState) :
    GameState × List Event :=
  let (settled, events) := settleDamagePrevention s result
  let amount := remainingDamage result.event
  if amount = 0 then (settled, events)
  else (checkHeroDefeat (applyResolvedDamage settled target kind amount result.damageSource),
    events ++ heroDamageEvents settled target kind amount (result.damageSource.map Prod.fst))

/-- Settling an event preserves structural and rollback invariants. -/
private theorem settleHeroDamage_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (p : PlayerId)
    (kind : DamageKind) (damage : ReplacementState) :
    (settleHeroDamage s p kind damage).1.WF ∧
    (settleHeroDamage s p kind damage).1.OwnerOk ∧
    (settleHeroDamage s p kind damage).1.physIds.Perm s.physIds ∧
    (settleHeroDamage s p kind damage).1.config = s.config ∧
    (settleHeroDamage s p kind damage).1.playRollback = s.playRollback := by
  have costs := settleDamagePrevention_inv hwf hok damage
  unfold settleHeroDamage
  generalize settleDamagePrevention s damage = payment at costs ⊢
  obtain ⟨settled, _⟩ := payment
  dsimp only at costs ⊢
  split
  · exact costs
  · obtain ⟨hw, ho, hp, hc, hr⟩ := costs
    let damaged := applyResolvedDamage settled p kind (remainingDamage damage.event) damage.damageSource
    have fields := checkHeroDefeat_config_rollback damaged
    exact ⟨checkHeroDefeat_wf (GameState.WF.congr hw rfl rfl rfl rfl),
      checkHeroDefeat_ownerOk (GameState.OwnerOk.congr ho rfl rfl),
      by rw [checkHeroDefeat_physIds]; exact hp, fields.1.trans hc, fields.2.trans hr⟩

/-- Settling damage preserves turn and tournament state, and never reopens a finished game. -/
private theorem settleHeroDamage_ttr (s : GameState) (p : PlayerId) (kind : DamageKind) (damage : ReplacementState) :
    (settleHeroDamage s p kind damage).1.turn = s.turn ∧
    (settleHeroDamage s p kind damage).1.tournament = s.tournament ∧
    ((settleHeroDamage s p kind damage).1.result = none → s.result = none) := by
  let settled := (settleDamagePrevention s damage).1
  have hb := settleDamagePrevention_ttr s damage
  unfold settleHeroDamage
  dsimp only
  split
  · exact ⟨hb.1, hb.2.1, fun hr => hb.2.2 ▸ hr⟩
  · have hc := checkHeroDefeat_ttr_core
      (applyResolvedDamage settled p kind (remainingDamage damage.event) damage.damageSource)
    exact ⟨hc.1.trans hb.1, hc.2.1.trans hb.2.1, fun hr => hb.2.2 ▸ hc.2.2 hr⟩

/-- Record a flick hit on the weapon and link without marking the attacking card as having hit. -/
def recordFlickHit (s : GameState) (controller victim : PlayerId) (dagger : ObjId)
    (amount : Nat) : GameState :=
  let hit := decide (0 < amount)
  { s with
    combat := if hit then s.combat.map (fun chain => chain.updateActiveLink fun link =>
      { link with flickedDaggerHits := dagger :: link.flickedDaggerHits }) else s.combat
    heroesHitByPlayerThisTurn := if hit then insertUnique controller s.heroesHitByPlayerThisTurn
      else s.heroesHitByPlayerThisTurn
    weaponHitsThisTurn := if hit then dagger :: s.weaponHitsThisTurn else s.weaponHitsThisTurn
    weaponHitSubtypesThisTurn := if hit then
      ((s.characteristics dagger).map (·.subtypes)).getD [.dagger] ++ s.weaponHitSubtypesThisTurn
      else s.weaponHitSubtypesThisTurn
    markedPlayers := if hit && controller != victim then s.markedPlayers.filter (· != victim)
      else s.markedPlayers }

/-- Drawing one card preserves the turn, tournament, and result. -/
theorem drawOne_turn_tournament_result (s : GameState) (player : PlayerId) :
    (drawOne s player).1.turn = s.turn ∧ (drawOne s player).1.tournament = s.tournament ∧
      (drawOne s player).1.result = s.result := by
  unfold drawOne
  split
  · exact ⟨rfl, rfl, rfl⟩
  · cases s.zone (.player player .deck) with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons id _ =>
      dsimp only
      cases hm : moveObj s id (.player player .hand) .top false with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some res =>
        obtain ⟨next, _⟩ := res
        exact moveObj_ttr_core (s' := next) hm

/-- Preserve a dagger whose flick does not instruct its destruction. -/
def destroyFlickedDagger (s : GameState) (dagger : ObjId) (outcome : DaggerFlickOutcome) :
    GameState × List Event :=
  if outcome == .keep then (s, []) else destroyManyObjs s [dagger]

/-- Draw and destroy through ordinary effect frames so the draw can be replaced. -/
def flickDrawRewardFrames (s : GameState) (outcome : Option DaggerFlickOutcome)
    (events : List Event) : List Frame :=
  if outcome != some .drawAndDestroy || s.result.isSome then [] else
  events.filterMap fun
    | .flickedDaggerHit controller _ dagger _ =>
      some (.run controller dagger false [] [
        .prim (.draw .controller (.const 1)), .prim (.destroy (.declared dagger)) ])
    | _ => none

/-- Finish a flick after prevention has established the actual damage. -/
def finishFlickDamage (s : GameState) (controller victim : PlayerId) (dagger : ObjId)
    (amount : Nat) (outcome : DaggerFlickOutcome) : GameState × List Event :=
  let recorded := recordFlickHit s controller victim dagger amount
  let hits := if amount = 0 then [] else
    let attack := (recorded.combat.bind CombatChain.activeLink?).bind (·.attack)
    .flickedDaggerHit controller victim dagger amount :: attack.toList.map (.heroHitOnLink controller victim)
  if outcome == .drawAndDestroy && amount > 0 && recorded.result.isNone then
    (recorded, hits)
  else
    let destroyed := destroyFlickedDagger recorded dagger outcome
    (destroyed.1, hits ++ destroyed.2)

/-- Commit actual damage, including the hit and destruction effects of a flicked dagger. -/
def settleDamage (s : GameState) (target : PlayerId) (kind : DamageKind) (result : ReplacementState) :
    GameState × List Event :=
  let dealt := settleHeroDamage s target kind result
  match result.daggerFlick, result.damageSource with
  | some outcome, some (controller, dagger) =>
    let finished := finishFlickDamage dealt.1 controller target dagger (remainingDamage result.event) outcome
    (finished.1, dealt.2 ++ finished.2)
  | _, _ => dealt

private theorem destroyFlickedDagger_inv {s : GameState} (dagger : ObjId) (outcome : DaggerFlickOutcome)
    (hwf : s.WF) (hok : s.OwnerOk) :
    let next := (destroyFlickedDagger s dagger outcome).1
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧ next.config = s.config ∧
      next.playRollback = s.playRollback := by
  unfold destroyFlickedDagger
  split
  · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  · exact destroyManyObjs_inv [dagger] hwf hok

private theorem destroyFlickedDagger_ttr (s : GameState) (dagger : ObjId) (outcome : DaggerFlickOutcome) :
    let next := (destroyFlickedDagger s dagger outcome).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold destroyFlickedDagger
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact destroyManyObjs_ttr [dagger] s

/-- Settling damage and the dagger's follow-up preserves structural invariants. -/
theorem settleDamage_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (p : PlayerId)
    (kind : DamageKind) (damage : ReplacementState) :
    (settleDamage s p kind damage).1.WF ∧
    (settleDamage s p kind damage).1.OwnerOk ∧
    (settleDamage s p kind damage).1.physIds.Perm s.physIds ∧
    (settleDamage s p kind damage).1.config = s.config ∧
    (settleDamage s p kind damage).1.playRollback = s.playRollback := by
  let settled := (settleHeroDamage s p kind damage).1
  obtain ⟨hw, ho, hp, hc, hr⟩ := settleHeroDamage_inv hwf hok p kind damage
  cases mode : damage.daggerFlick with
  | none =>
    simp only [settleDamage, mode]
    exact ⟨hw, ho, hp, hc, hr⟩
  | some outcome =>
    cases origin : damage.damageSource with
    | none =>
      simp only [settleDamage, mode, origin]
      exact ⟨hw, ho, hp, hc, hr⟩
    | some source =>
      obtain ⟨controller, dagger⟩ := source
      simp only [settleDamage, mode, origin]
      let amount := remainingDamage damage.event
      let recorded := recordFlickHit settled controller p dagger amount
      have rwf : recorded.WF := GameState.WF.congr hw rfl rfl rfl rfl
      have rowner : recorded.OwnerOk := GameState.OwnerOk.congr ho rfl rfl
      unfold finishFlickDamage
      dsimp only
      split
      · exact ⟨rwf, rowner, hp, hc, hr⟩
      · obtain ⟨fw, fo, fp, fc, fr⟩ := destroyFlickedDagger_inv (s := recorded) dagger outcome rwf rowner
        exact ⟨fw, fo, fp.trans hp, fc.trans hc, fr.trans hr⟩

/-- Damage and its attached flick effect preserve turn and tournament state. -/
theorem settleDamage_ttr (s : GameState) (p : PlayerId) (kind : DamageKind) (damage : ReplacementState) :
    (settleDamage s p kind damage).1.turn = s.turn ∧
    (settleDamage s p kind damage).1.tournament = s.tournament ∧
    ((settleDamage s p kind damage).1.result = none → s.result = none) := by
  let settled := (settleHeroDamage s p kind damage).1
  obtain ⟨ht, htn, hr⟩ := settleHeroDamage_ttr s p kind damage
  cases mode : damage.daggerFlick with
  | none =>
    simp only [settleDamage, mode]
    exact ⟨ht, htn, hr⟩
  | some outcome =>
    cases origin : damage.damageSource with
    | none =>
      simp only [settleDamage, mode, origin]
      exact ⟨ht, htn, hr⟩
    | some source =>
      obtain ⟨controller, dagger⟩ := source
      simp only [settleDamage, mode, origin]
      let amount := remainingDamage damage.event
      let recorded := recordFlickHit settled controller p dagger amount
      unfold finishFlickDamage
      dsimp only
      split
      · exact ⟨ht, htn, hr⟩
      · obtain ⟨ft, fn, fr⟩ := destroyFlickedDagger_ttr recorded dagger outcome
        exact ⟨ft.trans ht, fn.trans htn, fun empty => hr (fr.symm.trans empty)⟩

/-- Exact held cards that can pay an optional prevention cost. -/
def heldPreventionCards (s : GameState) (p : PlayerId) (name : String) : List ObjId :=
  (s.zone (.player p .hand) ++ s.zone (.player p .arsenal)).filter fun id =>
    (s.obj? id).any (·.kind.isCard) &&
      (s.objectFace? id).any (fun face => face.names.any (fun candidate => candidate.toLower == name.toLower))

/-- Printed prevention from public permanents controlled by the affected player. -/
def activeDamageReplacements (s : GameState) (p : PlayerId) (kind : DamageKind := .physical)
    (origin : Option (PlayerId × ObjId) := none) (minimumGeneratedId : Nat := 0) : List ReplacementEffect :=
  let sources := ((activationArenaZones s).flatMap s.zone).eraseDups
  let shields := sources.flatMap fun source =>
    if !(s.obj? source).any (fun obj => !obj.faceDown) then [] else
      match s.characteristics source with
      | some chars =>
        if chars.controller != p || chars.abilitiesLost then [] else
          let abilities := ((s.objectFace? source).map (·.abilities)).getD []
          let (keywords, variableWard) := abilities.foldl (fun (keywords, variableWard) ability =>
            match ability with
            | .static_ none .self_ (.wardByPitchCount filter factor) =>
              let amount := factor * s.pitchedMatchingCountThisTurn p filter
              if keywords.contains (.ward amount) then
                (keywords.erase (.ward amount),
                  (source, ReplacementAction.wardPrevent amount, some (filter, factor)) :: variableWard)
              else (keywords, variableWard)
            | _ => (keywords, variableWard)) (chars.keywords, [])
          let printed := keywords.filterMap fun
            | .ward amount => some (source, ReplacementAction.wardPrevent amount)
            | .arcaneShelter (amount + 1) =>
              if kind == .arcane then some (source, .wardPrevent (amount + 1)) else none
            | _ => none
          let constant := abilities.filterMap fun
            | .static_ none .self_ (.destroySelfToPreventDamage (amount + 1)) =>
              some (source, .wardPrevent (amount + 1))
            | .static_ none .self_ (.banishSelfToPreventDamage (amount + 1)) =>
              if (s.obj? source).any (·.kind.isCard) then some (source, .banishPrevent (amount + 1)) else none
            | .static_ none .self_ (.preventDamagePerEvent (amount + 1) only combatOnly) =>
              if only.all (· == kind) && (!combatOnly || s.isSourceAttacking source || s.isSourceDefending source) then
                some (source, .fixedPrevent (amount + 1))
              else none
            | .static_ condition .self_ (.preventFirstDamageEachTurn (amount + 1) earlierDamageCounts) =>
              if s.firstDamagePreventionsThisTurn.contains source ||
                  (earlierDamageCounts && s.heroesWithDamageProposedThisTurn.contains p) ||
                  !condition.all (evalCondition s p source false) then none
              else some (source, .firstDamagePrevent (amount + 1))
            | .static_ none .self_ (.preventExactDamage (amount + 1)) =>
              some (source, .exactPrevent (amount + 1))
            | .static_ none .self_ (.removeCountersToPreventDamage counter) =>
              let amount := ((s.obj? source).map (·.counterCount counter)).getD 0
              if amount == 0 then none else some (source, .counterPrevent counter amount)
            | .static_ none .self_ .destroyRunechantsToPreventDamage =>
              let runeChants := (controlledRunechants s p).eraseDups
              if runeChants.isEmpty then none else some (source, .permanentPrevent runeChants)
            | _ => none
          let payments : List (ObjId × ReplacementAction) := abilities.zipIdx.flatMap fun (ability, index) =>
            match ability with
            | .static_ none .self_ (.preventArcaneWithControlledCounter filter counter) =>
              if kind != .arcane then [] else
              (permanentDestructionChoices s p filter).eraseDups.filterMap fun card =>
                let available := ((s.obj? card).map (·.counterCount counter)).getD 0
                if available == 0 then none else
                  some (source, .controlledCounterPrevent card counter available index)
            | .static_ none .self_ mod =>
              let payment : Option (ObjId → Nat → ReplacementAction) := match mod with
                | .preventWithSoulAndDestroyAtEnd => some .soulCardPrevent
                | .mandatorySoulPrevention => some .mandatorySoulCardPrevent
                | _ => none
              payment.toList.flatMap fun action =>
                (s.zone (.player p .soul)).filterMap fun card =>
                  if (s.obj? card).any (·.kind.cardId?.isSome) then
                    some (source, action card index) else none
            | _ => []
          (printed ++ constant ++ payments).map (fun (source, action) => (source, action, none)) ++ variableWard
      | none => []
  let stackShields := (s.zone .stack).flatMap fun source =>
    if !(s.obj? source).any (fun card => !card.faceDown && card.kind.isCard) ||
        !(s.characteristics source).any (fun chars => chars.controller == p && !chars.abilitiesLost) then []
    else
      let abilities := ((s.objectFace? source).map (·.abilities)).getD []
      abilities.filterMap fun
        | .static_ none .self_ (.preventDamagePerEvent (amount + 1) only true) =>
          if only.all (· == kind) then some (source, ReplacementAction.fixedPrevent (amount + 1), none) else none
        | _ => none
  let damageSource := origin.map fun (_, id) => damageSourceCardId s id
  let applicable := s.activeReplacements.filter fun effect =>
    (match effect.action with
      | .redirectDamageToHero hero _ => s.lifeOf hero > 0 && s.isHeroTarget hero effect.source
      | _ => true) &&
    effect.onlyDamageSource.all (fun id => some id == damageSource) &&
      effect.onlyMatchingDamageSource.all (fun filter =>
        origin.any (fun (_, source) => matchesDamageCard s source filter))
  let prepared := applicable.map fun effect => match effect.action with
    | .lethalDamageHeldCardShield name _ _ =>
      if effect.controller != p then effect else { effect with
        action := .lethalDamageHeldCardShield name (s.lifeOf p) (heldPreventionCards s p name) }
    | _ => effect
  let active := withMatchingDamageReplacements s kind origin
    (prepared ++ (if kind == .arcane then sourceArcaneDamageReplacements s else []))
  let firstId := active.foldl (fun id effect => max id (effect.id + 1)) (max s.nextTimestamp minimumGeneratedId)
  active ++ (shields ++ stackShields).zipIdx.map fun ((source, action, wardPitchCount), index) =>
    { id := firstId + index, source, controller := p, stage := .prevention
      action, wardPitchCount, optional := match action with
        | .banishPrevent _ | .controlledCounterPrevent .. | .soulCardPrevent .. => true
        | _ => false }

/-- Whether a live effect forbids the receiving hero from preventing arcane damage from this source. -/
def deniesArcanePrevention (s : GameState) (target : PlayerId) (kind : DamageKind)
    (origin : Option (PlayerId × ObjId)) : Bool :=
  kind == .arcane && origin.any fun (lastController, source) =>
    let controller := ((s.characteristics source).map (·.controller)).getD lastController
    s.activeEffects.any fun effect =>
      effect.controller == controller && effect.target == .player target &&
        effect.op == .denyArcanePreventionFromController && !effect.waitsForNextTurn

/-- Apply damage through the four-stage pipeline when there are no prevention choices
(CR 6.4, 6.5, 7.5). -/
def applyDamageWithPrevention (s : GameState) (target : PlayerId) (kind : DamageKind) (amt : Nat)
    (origin : Option (PlayerId × ObjId) := none) (preventable : Bool := true)
    (daggerFlick : Option DaggerFlickOutcome := none) : GameState × List Event :=
  if amt = 0 then (s, [])
  else
    let replacements := activeDamageReplacements s target kind origin
    let proposed : ReplacementState :=
      { event := .damage target kind amt, availResources := (s.poolOf target).resources
        damageSource := origin
        damagePreventable := preventable && !deniesCombatPhysicalPrevention s kind &&
          !deniesArcanePrevention s target kind origin && !deniesSourceDamagePrevention s origin
        positiveDamageProposed := true, daggerFlick }
    settleDamage s target kind (applyReplacementPipeline [] replacements (proposed.armPreventionReductions replacements))

/-- Exact-source shields protect every recipient, including living permanents. -/
def allySourcePreventionEffects (s : GameState) (source : ObjId) : List ReplacementEffect :=
  let sourceCard := damageSourceCardId s source
  s.activeReplacements.filter fun effect =>
    match effect.action with
    | .preventAllFromAlly ally => ally == sourceCard
    | _ => false

/-- Recheck prevention supplies for a living card after its damage amount is set. -/
def livingPreventionEffects (s : GameState) (src target : ObjId) (controller : PlayerId)
    (damage : ReplacementState) (standard : List ReplacementEffect := []) : List ReplacementEffect :=
  if !damage.damagePreventable then [] else
  let recipientShields := s.activeReplacements.filter fun effect =>
    effect.controller == controller &&
      effect.additionalLivingRecipients.any (matchesDamageCard s target) &&
      effect.onlyDamageSource.all (· == damageSourceCardId s src) &&
      effect.onlyMatchingDamageSource.all (matchesDamageCard s src)
  let sources := allySourcePreventionEffects s src ++ recipientShields
  let counter := livingCounterPrevention s target (remainingDamage damage.event)
  let nextId := (standard ++ sources).foldl (fun id effect => max id (effect.id + 1)) s.nextTimestamp
  let shields := counter.toList.map fun (kind, maximum) =>
    { id := nextId, source := target, controller, stage := .prevention,
      action := .counterPrevent kind maximum, counterPayment := some 1 : ReplacementEffect }
  sources ++ shields

/-- Prepare the same replacement event for automatic or explicitly ordered living-card prevention. -/
def prepareLivingDamageEvent (s : GameState) (ctrl : PlayerId) (src target : ObjId)
    (controller : PlayerId) (kind : DamageKind) (amount : Nat) (preventable : Bool) :
    List ReplacementEffect × ReplacementState :=
  let (standard, proposed) := livingStandardDamageProposal s ctrl src controller kind amount
  let amplified := applyReplacementStage .standard [] standard proposed
  let damage := { amplified with
    livingTarget := some target
    damagePreventable := preventable && amplified.damagePreventable }
  (livingPreventionEffects s src target controller damage standard, damage)

/-- Carry living-card prevention through the existing affected-player ordering decision. -/
def livingDamagePreventionFrame? (s : GameState) (ctrl : PlayerId) (src target : ObjId)
    (kind : DamageKind) (amount : Nat) (preventable : Bool)
    (attack : Option ObjId := none) (batch : Option DamageBatch := none) : Option Frame := do
  if amount == 0 then none else
  let (controller, _) ← livingPermanent? s target
  let (standard, proposed) := livingStandardDamageProposal s ctrl src controller kind amount
  if standardDamageOrderRequired standard proposed then
    let proposed := { proposed with
      batch := batch
      livingTarget := some target
      damagePreventable := preventable && proposed.damagePreventable }
    some (.arcaneDamage controller standard proposed .startStandard attack)
  else
    let (effects, damage) := prepareLivingDamageEvent s ctrl src target controller kind amount preventable
    let eligible := effects.countP (·.eligible .prevention damage)
    if batch.isNone && eligible < 2 then none else
      some (.arcaneDamage controller effects { damage with batch } .offer attack)

/-- The counter payment is one counter, even when it covers multiple points of living-card damage. -/
def livingShieldUsed (damage : ReplacementState) : Option CounterKind :=
  damage.counterRemovals.head?.map (fun (_, kind, _) => kind)

/-- A completed living replacement event can be retained until all recipients are ready. -/
def preparedLivingDamage (target : ObjId) (controller : PlayerId)
    (damage : ReplacementState) : PreparedLivingDamage :=
  { target, controller, amount := remainingDamage damage.event, shield := livingShieldUsed damage,
    allySourcePreventions := damage.allySourcePreventions }

/-- Commit life loss and damage history for one living arena recipient. -/
def recordSingleLivingDamage (s : GameState) (ctrl : PlayerId) (src id : ObjId)
    (kind : DamageKind) (controller : PlayerId) (life : Int) (amount : Nat)
    (shield : Option CounterKind) (damage : ReplacementState) : GameState :=
  let hit := updateSingleObject s id (settleLivingDamage life amount shield)
  let history := if kind == .arcane then
      { controller := ctrl, source := src, target := controller, amount, permanentTarget := some id } ::
        s.arcaneDamageThisTurn
    else s.arcaneDamageThisTurn
  { hit with
    combat := combatWithDaggerDamage s (some (ctrl, src)) amount
    arcaneDamageThisTurn := history
    nonArcaneDamageThisTurn := recordNonArcaneDamage s kind amount (some ctrl)
    physicalDamageParticipantsThisTurn := physicalDamageParticipants s kind amount (some ctrl) none
    activeReplacements := keepDamageReplacements hit.activeReplacements damage }

private theorem recordSingleLivingDamage_ttr (s : GameState) (ctrl : PlayerId) (src id : ObjId)
    (kind : DamageKind) (controller : PlayerId) (life : Int) (amount : Nat)
    (shield : Option CounterKind) (damage : ReplacementState) :
    let next := recordSingleLivingDamage s ctrl src id kind controller life amount shield damage
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  simp only [recordSingleLivingDamage, updateSingleObject]
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- Commit the life, counter and source changes of a single resolved damage event. -/
def commitLivingDamage (s : GameState) (ctrl : PlayerId) (src id : ObjId)
    (kind : DamageKind) (controller : PlayerId) (life : Int) (damage : ReplacementState) :
    GameState × List Event :=
  let amount := remainingDamage damage.event
  let shield := livingShieldUsed damage
  let settled := recordSingleLivingDamage s ctrl src id kind controller life amount shield damage
  let counters := shield.toList.flatMap (fun counter => counterRemovalEvents s id counter 1)
  let (after, banished) := settleAllyDamagePreventions settled damage.allySourcePreventions
  (after, banished ++ counters ++ [.damageDealtToLivingCard id kind amount])

theorem commitLivingDamage_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (ctrl : PlayerId) (src id : ObjId) (kind : DamageKind) (controller : PlayerId)
    (life : Int) (damage : ReplacementState) :
    let after := (commitLivingDamage s ctrl src id kind controller life damage).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
      after.config = s.config ∧ after.playRollback = s.playRollback := by
  let amount := remainingDamage damage.event
  let shield := livingShieldUsed damage
  let hurt := settleLivingDamage life amount shield
  let settled := recordSingleLivingDamage s ctrl src id kind controller life amount shield damage
  have hw := updateSingleObject_wf hwf id hurt
  have ho := updateSingleObject_ownerOk hok id (f := hurt) (fun _ => by simp [hurt])
  have hp := updateSingleObject_physIds s id (f := hurt) (fun _ => by simp [hurt])
  have hm := updateSingleObject_meta s id hurt
  have hperm : settled.physIds.Perm s.physIds := by
    change (updateSingleObject s id hurt).physIds.Perm s.physIds
    rw [hp]
  obtain ⟨hw', ho', hp', hc', hr'⟩ := settleAllyDamagePreventions_inv
    (GameState.WF.congr (s2 := settled) hw rfl rfl rfl rfl)
    (GameState.OwnerOk.congr (s2 := settled) ho rfl rfl) damage.allySourcePreventions
  exact ⟨hw', ho', hp'.trans hperm, hc'.trans hm.1, hr'.trans hm.2⟩

theorem commitLivingDamage_ttr (s : GameState) (ctrl : PlayerId) (src id : ObjId)
    (kind : DamageKind) (controller : PlayerId) (life : Int) (damage : ReplacementState) :
    let next := (commitLivingDamage s ctrl src id kind controller life damage).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  let settled := recordSingleLivingDamage s ctrl src id kind controller life
    (remainingDamage damage.event) (livingShieldUsed damage) damage
  have recorded := recordSingleLivingDamage_ttr s ctrl src id kind controller life
    (remainingDamage damage.event) (livingShieldUsed damage) damage
  have paid := settleAllyDamagePreventions_ttr settled damage.allySourcePreventions
  exact ⟨paid.1.trans recorded.1, paid.2.1.trans recorded.2.1, paid.2.2.trans recorded.2.2⟩

/-- Prompt for competing replacements, or solve the living-card event immediately. -/
def executeSingleLivingDamage (s : GameState) (ctrl : PlayerId) (src id : ObjId) (kind : DamageKind)
    (controller : PlayerId) (life : Int) (amount : Nat) (preventable : Bool) :
    GameState × List Event × List Frame :=
  match livingDamagePreventionFrame? s ctrl src id kind amount preventable with
  | some frame => (s, [], [frame])
  | none =>
    let (effects, damage) := prepareLivingDamageEvent s ctrl src id controller kind amount preventable
    let result := applyReplacementStage .prevention [] effects damage
    let (after, events) := commitLivingDamage s ctrl src id kind controller life result
    (after, events, [])

/-- Prepare damage to each surviving living target, consuming one-shot source replacements in order. -/
def prepareLivingDamage (s : GameState) (batch : DamageBatch) :
    List ReplacementEffect × List PreparedLivingDamage :=
  batch.livingRemaining.foldl (fun (replacements, settled) (target, amount) =>
    if amount == 0 then (replacements, settled) else
    match livingPermanent? s target with
    | none => (replacements, settled)
    | some (controller, _) =>
      let current := { s with activeReplacements := replacements }
      let (effects, damage) := prepareLivingDamageEvent current batch.controller batch.source target
        controller batch.kind amount true
      let adjusted := applyReplacementStage .prevention [] effects damage
      let result := preparedLivingDamage target controller adjusted
      (keepDamageReplacements replacements adjusted, settled ++ [result]))
    (s.activeReplacements, batch.livingSettled)

/-- Apply all prepared life changes of one simultaneous damage event (CR 4.5.4a). -/
def applyDamageBatchLosses (s : GameState) (batch : DamageBatch) : GameState :=
  let damage := batch.settled.reverse.filter (fun (_, amount) => decide (0 < amount))
  let eventAttack := (s.combat.bind CombatChain.activeLink?).any fun link =>
    link.attack == some batch.source && link.isPalaceEventAttack
  let dealer := if eventAttack then none else some batch.controller
  let life := damage.foldl (fun totals (target, amount) =>
    totals.insert target.n (totals.getD target.n 0 - Int.ofNat amount)) s.heroLife
  let arcane := if batch.kind == .arcane then damage.foldl (fun history (target, amount) =>
      { controller := batch.controller, source := batch.source, target, amount } :: history) s.arcaneDamageThisTurn
    else s.arcaneDamageThisTurn
  let nonArcane := if batch.kind != .arcane && !eventAttack then
      damage.foldl (fun history (_, amount) => (batch.controller, amount) :: history) s.nonArcaneDamageThisTurn
    else s.nonArcaneDamageThisTurn
  let physical := if batch.kind == .physical && !damage.isEmpty then
      damage.foldl (fun seen (target, _) => insertUnique target seen)
        ((dealer.map (fun player => insertUnique player s.physicalDamageParticipantsThisTurn)).getD
          s.physicalDamageParticipantsThisTurn)
    else s.physicalDamageParticipantsThisTurn
  let dealt := damage.foldl (fun seen (target, _) =>
    insertUnique (dealer, target) seen) s.heroDamageThisTurn
  let sources := match livingDamageSource? s batch.source with
    | none => s.livingSourcesDamagingHeroesThisTurn
    | some card => damage.foldl (fun seen (target, _) => insertUnique (card, target) seen)
        s.livingSourcesDamagingHeroesThisTurn
  let total := (damage.map Prod.snd).sum
  { s with
    combat := combatWithDaggerDamage s (some (batch.controller, batch.source)) total
    heroLife := life, arcaneDamageThisTurn := arcane, nonArcaneDamageThisTurn := nonArcane
    physicalDamageParticipantsThisTurn := physical, heroDamageThisTurn := dealt
    livingSourcesDamagingHeroesThisTurn := sources }

/-- Commit life changes and shield payments from the living targets of one damage batch. -/
def applyLivingDamageLosses (batch : DamageBatch) (s : GameState) :
    List PreparedLivingDamage → GameState × List Event
  | [] => (s, [])
  | damage :: rest =>
    match (livingPermanent? s damage.target).filter (·.1 == damage.controller) with
    | none => applyLivingDamageLosses batch s rest
    | some (_, life) =>
      let hit := updateSingleObject s damage.target (settleLivingDamage life damage.amount damage.shield)
      let settled := if damage.amount == 0 || batch.kind != .arcane then
        let history := recordNonArcaneDamage hit batch.kind damage.amount (some batch.controller)
        { hit with nonArcaneDamageThisTurn := history }
      else
        { hit with arcaneDamageThisTurn := {
            controller := batch.controller, source := batch.source, target := damage.controller,
            amount := damage.amount, permanentTarget := some damage.target } :: hit.arcaneDamageThisTurn }
      let removed := damage.shield.toList.flatMap (counterRemovalEvents s damage.target · 1)
      let dealt := if damage.amount == 0 then [] else
        [.damageDealtToLivingCard damage.target batch.kind damage.amount]
      let later := applyLivingDamageLosses batch settled rest
      (later.1, removed ++ dealt ++ later.2)

theorem applyLivingDamageLosses_inv (batch : DamageBatch) (damages : List PreparedLivingDamage)
    {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    let after := (applyLivingDamageLosses batch s damages).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  induction damages generalizing s with
  | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | cons damage rest ih =>
    simp only [applyLivingDamageLosses]
    split
    · exact ih hwf hok
    · rename_i controller life _
      let update := settleLivingDamage life damage.amount damage.shield
      have hw := updateSingleObject_wf hwf damage.target update
      have ho := updateSingleObject_ownerOk hok damage.target (f := update) (fun obj => by simp [update])
      have hp := updateSingleObject_physIds s damage.target (f := update) (fun obj => by simp [update])
      have hm := updateSingleObject_meta s damage.target update
      split
      · let hit := updateSingleObject s damage.target update
        let history := recordNonArcaneDamage hit batch.kind damage.amount (some batch.controller)
        let recorded := { hit with nonArcaneDamageThisTurn := history }
        have hwr : recorded.WF := GameState.WF.congr hw rfl rfl rfl rfl
        have hor : recorded.OwnerOk := GameState.OwnerOk.congr ho rfl rfl
        obtain ⟨hw', ho', hp', hc', hr'⟩ := ih hwr hor
        exact ⟨hw', ho', hp'.trans (List.Perm.of_eq hp), hc'.trans hm.1, hr'.trans hm.2⟩
      · let recorded := { updateSingleObject s damage.target update with arcaneDamageThisTurn := {
          controller := batch.controller, source := batch.source, target := damage.controller,
          amount := damage.amount, permanentTarget := some damage.target } ::
            (updateSingleObject s damage.target update).arcaneDamageThisTurn }
        have hwr : recorded.WF := GameState.WF.congr hw rfl rfl rfl rfl
        have hor : recorded.OwnerOk := GameState.OwnerOk.congr ho rfl rfl
        obtain ⟨hw', ho', hp', hc', hr'⟩ := ih hwr hor
        exact ⟨hw', ho', hp'.trans (List.Perm.of_eq hp), hc'.trans hm.1, hr'.trans hm.2⟩

theorem applyLivingDamageLosses_ttr (batch : DamageBatch) (damages : List PreparedLivingDamage)
    (s : GameState) :
    let after := (applyLivingDamageLosses batch s damages).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  induction damages generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons damage rest ih =>
    simp only [applyLivingDamageLosses]
    split
    · exact ih _
    · rename_i controller life _
      let update := settleLivingDamage life damage.amount damage.shield
      have stable : let hit := updateSingleObject s damage.target update
          hit.turn = s.turn ∧ hit.tournament = s.tournament ∧ hit.result = s.result := by
        unfold updateSingleObject
        split <;> exact ⟨rfl, rfl, rfl⟩
      split <;> rename_i hzero <;> obtain ⟨ht, hm, hr⟩ := ih _ <;>
        exact ⟨ht.trans stable.1, hm.trans stable.2.1, hr.trans stable.2.2⟩

/-- Commit all life changes of a simultaneous damage batch and collect the resulting damage events. -/
def applyDamageBatch (s : GameState) (batch : DamageBatch) : GameState × List Event :=
  let (replacements, living) := prepareLivingDamage s batch
  let (ready, banished) := settleAllyDamagePreventions { s with activeReplacements := replacements }
    (living.flatMap (·.allySourcePreventions))
  let (livingLosses, livingEvents) := applyLivingDamageLosses batch ready living
  let heroes := batch.settled.reverse.flatMap fun (target, amount) =>
    heroDamageEvents livingLosses target batch.kind amount (some batch.controller)
  let events := if batch.livingSettled.isEmpty then heroes ++ livingEvents else livingEvents ++ heroes
  (applyDamageBatchLosses livingLosses batch, banished ++ events)

/-- Automatic damage preserves the structural and rollback invariants. -/
theorem applyDamageWithPrevention_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (target : PlayerId) (kind : DamageKind) (amt : Nat) (origin : Option (PlayerId × ObjId) := none)
    (preventable : Bool := true) (daggerFlick : Option DaggerFlickOutcome := none) :
    (applyDamageWithPrevention s target kind amt origin preventable daggerFlick).1.WF ∧
    (applyDamageWithPrevention s target kind amt origin preventable daggerFlick).1.OwnerOk ∧
    (applyDamageWithPrevention s target kind amt origin preventable daggerFlick).1.physIds.Perm s.physIds ∧
    (applyDamageWithPrevention s target kind amt origin preventable daggerFlick).1.config = s.config ∧
    (applyDamageWithPrevention s target kind amt origin preventable daggerFlick).1.playRollback = s.playRollback := by
  unfold applyDamageWithPrevention
  split
  · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  · exact settleDamage_inv hwf hok _ _ _

/-- Automatic damage preserves turn and tournament state, and never reopens a finished game. -/
theorem applyDamageWithPrevention_ttr (s : GameState) (target : PlayerId)
    (kind : DamageKind) (amt : Nat) (origin : Option (PlayerId × ObjId) := none)
    (preventable : Bool := true) (daggerFlick : Option DaggerFlickOutcome := none) :
    (applyDamageWithPrevention s target kind amt origin preventable daggerFlick).1.turn = s.turn ∧
    (applyDamageWithPrevention s target kind amt origin preventable daggerFlick).1.tournament = s.tournament ∧
    ((applyDamageWithPrevention s target kind amt origin preventable daggerFlick).1.result = none → s.result = none) := by
  unfold applyDamageWithPrevention
  split
  · exact ⟨rfl, rfl, id⟩
  · exact settleDamage_ttr _ _ _ _

/-- Collect optional prevention abilities from public sources in the arena (CR 8.3). -/
def arenaKeywordPrevention (s : GameState) (p : PlayerId) (firstAvailableId : Nat)
    (keywordEffect : KeywordInst → Option ReplacementAction) : List ReplacementEffect :=
  let sources := ((activationArenaZones s).flatMap s.zone).eraseDups
  let matching := sources.flatMap fun source =>
    if !(s.obj? source).any (fun obj => !obj.faceDown) then [] else
      match s.characteristics source with
      | some chars =>
        if chars.controller == p && !chars.abilitiesLost then
          (chars.keywords.filterMap keywordEffect).map (source, ·)
        else []
      | none => []
  let firstId := s.activeReplacements.foldl (fun id effect => max id (effect.id + 1))
    (max s.nextTimestamp firstAvailableId)
  matching.zipIdx.map fun ((source, action), index) =>
    { id := firstId + index, source, controller := p, stage := .prevention, action, optional := true }

/-- Arcane Barrier offers a resource payment for each applicable keyword (CR 8.3.8). -/
def arcaneBarrierEffects (s : GameState) (p : PlayerId) (firstAvailableId : Nat := 0) :
    List ReplacementEffect :=
  arenaKeywordPrevention s p firstAvailableId fun
    | .arcaneBarrier (n + 1) => some (.arcaneBarrierPrevent (n + 1))
    | .arcaneBarrierVariable => some .variableArcaneBarrierPrevent
    | _ => none

/-- Spellvoid offers destruction of its source instead of a resource payment (CR 8.3.11). -/
def spellvoidEffects (s : GameState) (p : PlayerId) (firstAvailableId : Nat := 0) :
    List ReplacementEffect :=
  arenaKeywordPrevention s p firstAvailableId fun
    | .spellvoid (n + 1) => some (.spellvoidPrevent (n + 1))
    | .spellvoidByEquipmentName words => some (.spellvoidByEquipmentNamePrevent words)
    | _ => none

/-- Collect the affected hero's printed Quell effects for any damage kind (CR 8.3.19). -/
def quellEffects (s : GameState) (p : PlayerId) (firstAvailableId : Nat := 0) :
    List ReplacementEffect :=
  arenaKeywordPrevention s p firstAvailableId fun
    | .quell (n + 1) => some (.quellPrevent (n + 1))
    | _ => none

/-- Collect Resist effects only when the hero behind the damage has the indicated supertype. -/
def resistEffects (s : GameState) (affected : PlayerId) (origin : Option PlayerId)
    (firstAvailableId : Nat := 0) : List ReplacementEffect :=
  let shadow := origin.any fun source =>
    (s.zone (.player source .hero)).any fun hero =>
      (s.obj? hero).any (fun obj => !obj.faceDown) &&
        (s.characteristics hero).any (fun chars => chars.supertypes.contains (.talent .shadow))
  if shadow then
    arenaKeywordPrevention s affected firstAvailableId fun
      | .shadowResist (n + 1) => some (.resistPrevent (n + 1))
      | _ => none
  else []

/-- Resource cost of a paid prevention effect (CR 8.3.8). -/
def preventionResourceCost (effect : ReplacementEffect) : Nat :=
  match effect.action with
  | .arcaneBarrierPrevent n | .quellPrevent n => n
  | _ => 0

theorem applyDamageBatch_inv (batch : DamageBatch) {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    let after := (applyDamageBatch s batch).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  let prepared := prepareLivingDamage s batch
  let ready := { s with activeReplacements := prepared.1 }
  let sources := prepared.2.flatMap (·.allySourcePreventions)
  have hw : ready.WF := GameState.WF.congr hwf rfl rfl rfl rfl
  have ho : ready.OwnerOk := GameState.OwnerOk.congr hok rfl rfl
  obtain ⟨hpw, hpo, hpp, hpc, hpr⟩ := settleAllyDamagePreventions_inv hw ho sources
  obtain ⟨hw', ho', hp', hc', hr'⟩ := applyLivingDamageLosses_inv batch prepared.2 hpw hpo
  exact ⟨GameState.WF.congr hw' rfl rfl rfl rfl, GameState.OwnerOk.congr ho' rfl rfl,
    hp'.trans hpp, hc'.trans hpc, hr'.trans hpr⟩

theorem applyDamageBatch_ttr (batch : DamageBatch) (s : GameState) :
    let after := (applyDamageBatch s batch).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  let prepared := prepareLivingDamage s batch
  let ready := { s with activeReplacements := prepared.1 }
  let sources := prepared.2.flatMap (·.allySourcePreventions)
  have paid := settleAllyDamagePreventions_ttr ready sources
  have losses := applyLivingDamageLosses_ttr batch prepared.2
    (settleAllyDamagePreventions ready sources).1
  exact ⟨losses.1.trans paid.1, losses.2.1.trans paid.2.1, losses.2.2.trans paid.2.2⟩

/-- Inventory active and printed prevention for the original or a redirected hero. -/
def damagePreventionEffects (s : GameState) (p : PlayerId) (kind : DamageKind)
    (origin : Option (PlayerId × ObjId)) (attack : Option ObjId)
    (minimumGeneratedId : Nat := 0) : List ReplacementEffect :=
  let replacements := activeDamageReplacements s p kind origin minimumGeneratedId
  let firstId := replacements.foldl (fun id effect => max id (effect.id + 1)) (max s.nextTimestamp minimumGeneratedId)
  let barriers := if kind == .arcane then arcaneBarrierEffects s p firstId else []
  let nextId := (barriers.getLast?.map (fun effect => effect.id + 1)).getD firstId
  let spellvoid := if kind == .arcane then spellvoidEffects s p nextId else []
  let finalId := (spellvoid.getLast?.map (fun effect => effect.id + 1)).getD nextId
  let quell := quellEffects s p finalId
  let nextAfterQuell := (quell.getLast?.map (fun effect => effect.id + 1)).getD finalId
  let attacker := attack.bind fun id =>
    ((s.combat.bind CombatChain.activeLink?).filter (·.attack == some id)).map (·.attacker)
  let source := (origin.map (·.1)).or attacker
  let resist := resistEffects s p source nextAfterQuell
  replacements ++ barriers ++ spellvoid ++ quell ++ resist

/-- Find the exact weapon underlying a physical damage event or attack proxy. -/
def physicalDamageWeapon? (s : GameState) (origin : Option (PlayerId × ObjId)) : Option ObjId := do
  let (_, source) ← origin
  match (s.obj? source).map Object.kind with
  | some (.attackProxy weapon _) =>
    if (s.characteristics weapon).any (·.types.contains .weapon) then some weapon else none
  | _ => if (s.characteristics source).any (·.types.contains .weapon) then some source else none

/-- Standard replacements granted by each Shatter effect to the weapon that dealt the damage. -/
def weaponDamageReplacements (s : GameState) (origin : Option (PlayerId × ObjId)) : List ReplacementEffect :=
  match physicalDamageWeapon? s origin with
  | none => []
  | some weapon =>
    s.activeEffects.filterMap fun effect => do
      if effect.target != .weaponAttacks weapon || effect.waitsForNextTurn then none else
      let controller ← weaponShatterController? s effect
      some { id := effect.id, source := weapon, controller, stage := .standard
             action := .shatterEquipment, optional := true }

/-- Open a prevention choice when Arcane Barrier is available or fixed prevention competes
with another eligible effect (CR 6.4.10, 6.5.1). -/
def damagePreventionFrame? (s : GameState) (p : PlayerId) (kind : DamageKind) (amount : Nat)
    (attack : Option ObjId := none) (origin : Option (PlayerId × ObjId) := none)
    (batch : Option DamageBatch := none) (preventable : Bool := true)
    (daggerFlick : Option DaggerFlickOutcome := none) : Option Frame :=
  if amount = 0 then none
  else
    let weaponReplacements := if kind == .physical then weaponDamageReplacements s origin else []
    let effects := damagePreventionEffects s p kind origin attack ++ weaponReplacements
    let inherentlyPreventable := preventable && !deniesCombatPhysicalPrevention s kind &&
      !deniesSourceDamagePrevention s origin
    let proposed : ReplacementState :=
      { event := .damage p kind amount, damageSource := origin
        damagePreventable := inherentlyPreventable && !deniesArcanePrevention s p kind origin
        inherentlyPreventable, preventionRecipients := [p], positiveDamageProposed := true, batch, daggerFlick }
    let afterIdentity := applyReplacementStage .selfOrIdentity [] effects (proposed.armPreventionReductions effects)
    if !weaponReplacements.isEmpty || standardDamageOrderRequired effects afterIdentity then
      some (.arcaneDamage p effects afterIdentity .startStandard attack)
    else
      let damage := applyReplacementStage .standard [] effects afterIdentity
      let candidates := effects.filter fun effect =>
        let offeredEnergy := max (preventionResourceCost effect) (s.poolOf p).totalEnergy
        effect.eligible .prevention { damage with availResources := offeredEnergy }
      let canRequireOrder := candidates.any fun effect =>
        match effect.action with
        | .fixedPrevent _ _ | .fixedPreventAll | .preventAllFromAlly _ | .firstDamagePrevent _ | .exactPrevent _ | .boundedPrevent _
        | .wardPrevent _ | .counterPrevent _ _
        | .shieldPrevent _ (some _) => true
        | _ => effect.rewardToken.isSome
      let needsChoice := candidates.any fun effect =>
        match effect.action with
        | .banishPrevent _ | .spellvoidPrevent _ | .spellvoidByEquipmentNamePrevent _
        | .quellPrevent _ | .resistPrevent _
        | .permanentPrevent _ | .controlledCounterPrevent .. | .soulCardPrevent ..
        | .mandatorySoulCardPrevent .. => true
        | _ => false
      let expiresOnLethal := effects.any fun effect => match effect.action with
        | .lethalDamageHeldCardShield _ life _ =>
          let hurt := remainingDamage damage.event
          effect.controller == p && decide (0 < life ∧ life ≤ Int.ofNat hurt)
        | _ => false
      let rewardOrder := candidates.any fun effect =>
        effect.rewardFromActionCard && effect.rewardToken.isSome && activeActionCardTokenReduction s > 0
      let preventionDependsOnOrder := canRequireOrder || !damage.preventionReductions.isEmpty
      let barriers := effects.any fun effect => match effect.action with
        | .arcaneBarrierPrevent _ | .variableArcaneBarrierPrevent => true
        | _ => false
      if batch.isSome || barriers || needsChoice || rewardOrder || expiresOnLethal || (preventionDependsOnOrder && candidates.length > 1) then
        some (.arcaneDamage p effects damage .offer attack)
      else none

/-- Prepare prevention for the next target without changing any hero's life. -/
def nextDamageBatchFrame (s : GameState) (batch : DamageBatch) : List Frame :=
  let living := batch.livingRemaining.zipIdx.findSome? (fun ((target, amount), index) =>
    livingDamagePreventionFrame? s batch.controller batch.source target batch.kind amount true
      (batch := some { batch with livingRemaining := batch.livingRemaining.drop (index + 1) }))
  let hero := batch.remaining.zipIdx.findSome? (fun ((target, amount), index) =>
    damagePreventionFrame? s target batch.kind amount none (some (batch.controller, batch.source))
      (some { batch with remaining := batch.remaining.drop (index + 1) }))
  (if batch.livingFirst then living.or hero else hero.or living).toList

/-- Whether public board state presents a possible replacement for damage to a hero. -/
def hasDamageReplacement (s : GameState) (target : PlayerId) (kind : DamageKind) (amount : Nat)
    (source : Option PlayerId := none) : Bool :=
  !(resistEffects s target source).isEmpty ||
  (kind == .arcane && (!(arcaneBarrierEffects s target).isEmpty || !(spellvoidEffects s target).isEmpty)) ||
    !(quellEffects s target).isEmpty || (activeDamageReplacements s target kind).any fun effect =>
      let offer : ReplacementState :=
        { event := .damage target kind amount, availResources := (s.poolOf target).totalEnergy }
      effect.controller == target && effect.eligible effect.stage offer

/-- Banish the first card in a hand and schedule its return at the beginning of the end phase. -/
def intimidateHandFront (s : GameState) (ctrl target : PlayerId) : GameState × List Event × List Frame :=
  let history := if ctrl == target then s.intimidatedOpponentsThisTurn
    else insertUnique ctrl s.intimidatedOpponentsThisTurn
  match s.zone (.player target .hand) with
  | [] => ({ s with intimidatedOpponentsThisTurn := history }, [], [])
  | cid :: _ =>
    match banishOne s cid true with
    | none => ({ s with intimidatedOpponentsThisTurn := history }, [], [])
    | some (s1, banId, es) =>
      let dt : DelayedTrigger :=
        { id := s1.nextTimestamp
          controller := ctrl
          source := banId
          watch := .intimidationReturn s.turn
          effect := .prim (.moveCard .self_ .hand .top false) }
      ({ s1 with
          delayedTriggers := s1.delayedTriggers ++ [dt]
          intimidatedOpponentsThisTurn := history
          nextTimestamp := s1.nextTimestamp + 1 }, es, [])

/-- Intimidate preserves physical cards, ownership, board well-formedness, and rollback metadata. -/
theorem intimidateHandFront_inv {s : GameState} (ctrl target : PlayerId) (hwf : s.WF) (hok : s.OwnerOk) :
    (intimidateHandFront s ctrl target).1.WF ∧
    (intimidateHandFront s ctrl target).1.OwnerOk ∧
    (intimidateHandFront s ctrl target).1.physIds.Perm s.physIds ∧
    (intimidateHandFront s ctrl target).1.config = s.config ∧
    (intimidateHandFront s ctrl target).1.playRollback = s.playRollback := by
  unfold intimidateHandFront
  cases s.zone (.player target .hand) with
  | nil => exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
      List.Perm.refl _, rfl, rfl⟩
  | cons cid _ =>
    dsimp only
    cases hb : banishOne s cid true with
    | none => exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
      List.Perm.refl _, rfl, rfl⟩
    | some res =>
      obtain ⟨s1, banId, es1⟩ := res
      dsimp only
      have hmeta : s1.config = s.config ∧ s1.playRollback = s.playRollback := by
        unfold banishOne at hb
        split at hb
        · rename_i src0 o0 _ _
          dsimp only at hb
          cases hm : moveObj s cid (Zone.player o0.owner .banished) .top true with
          | none => rw [hm] at hb; cases hb
          | some rm =>
            obtain ⟨sm, idm⟩ := rm
            rw [hm] at hb; simp only [Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl, rfl⟩ := hb
            exact moveObj_config_rollback hm
        · cases hb
      have hp := banishOne_physIds hwf hb
      exact ⟨GameState.WF.congr (banishOne_wf hwf hb) rfl rfl rfl rfl,
             GameState.OwnerOk.congr (banishOne_ownerOk hwf hok hb) rfl rfl,
             hp, hmeta.1, hmeta.2⟩

/-- Intimidate preserves turn, tournament state, and result. -/
theorem intimidateHandFront_ttr (s : GameState) (ctrl target : PlayerId) :
    (intimidateHandFront s ctrl target).1.turn = s.turn ∧
    (intimidateHandFront s ctrl target).1.tournament = s.tournament ∧
    ((intimidateHandFront s ctrl target).1.result = none → s.result = none) := by
  unfold intimidateHandFront
  cases s.zone (.player target .hand) with
  | nil => exact ⟨rfl, rfl, id⟩
  | cons cid _ =>
    dsimp only
    cases hb : banishOne s cid true with
    | none => exact ⟨rfl, rfl, id⟩
    | some res =>
      obtain ⟨s1, _, _⟩ := res; dsimp only
      unfold banishOne at hb; split at hb
      · rename_i src0 o0 _ _
        dsimp only at hb
        cases hm : moveObj s cid (Zone.player o0.owner .banished) .top true with
        | none => rw [hm] at hb; cases hb
        | some rm =>
          obtain ⟨sm, idm⟩ := rm
          rw [hm] at hb; simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl, rfl⟩ := hb
          have h := moveObj_ttr_core hm
          exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
      · cases hb

/-- Keep a pair only when its two positions satisfy the filters in either order. -/
def matchingRevealedPair (s : GameState) (first second : CardFilter) : List ObjId → List ObjId
  | [a, b] =>
    let fits (id : ObjId) (filter : CardFilter) :=
      (s.revealedObjectFace? id).any (cardFaceMatches filter)
    if (fits a first && fits b second) || (fits a second && fits b first) then
      [a, b]
    else []
  | _ => []

/-- Sum the functional staff bonuses for this player's first arcane damage card of the turn. -/
def firstArcaneCardDamageBonus (s : GameState) (source : ObjId) : Nat :=
  match s.cardPlaysThisTurn.find? (·.object == source) with
  | some played =>
    let first := s.cardPlaysThisTurn.reverse.find? fun card =>
      card.player == played.player && card.arcaneEffect
    if !(first.any (·.object == source)) then 0 else
      ((activationArenaZones s).flatMap s.zone).foldl (fun amount staff =>
        let grants := (s.installedStaticModifiers staff).any fun
          | (controller, _, .self_, .firstArcaneCardBonusFromSourceDamage) => controller == played.player
          | _ => false
        if grants then amount + s.arcaneDamageFrom staff else amount) 0
  | none => 0

/-- Add bonuses bound to this damage source before applying prevention (CR 6.4). -/
def modifiedDamageAmount (s : GameState) (source : ObjId) (kind : DamageKind) (amount : Nat) : Nat :=
  if kind != .arcane || amount == 0 || sourceArcaneIncreasesDenied s source then amount else
    s.activeEffects.foldl (fun total effect =>
      match effect.target, effect.op with
      | .obj object, .addArcaneDamageFromSource additional =>
        if object == source && !effect.waitsForNextTurn then total + additional else total
      | _, _ => total) (amount + firstArcaneCardDamageBonus s source)

/-- **Transcend** (CR 8.5.48): flip double-faced card `id` from `.front` to `.back` and move it to
its owner's hand, preserving `faceState = .back` on the newly created hand object so its back face
(e.g. Inner Chi) can be pitched for `{c}`. -/
def transcendCard (s : GameState) (id : ObjId) : Option (GameState × ObjId × List Event) :=
  match s.locate id, s.obj? id, s.cardDefOf? id with
  | some srcZ, some o, some c =>
    if c.back.isSome && o.faceState == .front then
      let sFlipped := updateSingleObject s id fun obj => { obj with faceState := .back }
      match moveObj sFlipped id (.player o.owner .hand) .top false with
      | some (s1, id') => some (s1, id', [.moved id id' srcZ (.player o.owner .hand)])
      | none => none
    else
      none
  | _, _, _ => none

/-- `transcendCard` preserves `WF`, `OwnerOk`, `physIds` (I1), `config`, and `playRollback`. -/
theorem transcendCard_inv {s s' : GameState} {id id' : ObjId} {es : List Event}
    (hwf : s.WF) (hok : s.OwnerOk) (h : transcendCard s id = some (s', id', es)) :
    s'.WF ∧ s'.OwnerOk ∧ s'.physIds.Perm s.physIds ∧
    s'.config = s.config ∧ s'.playRollback = s.playRollback := by
  unfold transcendCard at h
  cases hloc : s.locate id with
  | none => rw [hloc] at h; cases h
  | some srcZ =>
    cases ho : s.obj? id with
    | none => rw [hloc, ho] at h; cases h
    | some o =>
      cases hc : s.cardDefOf? id with
      | none => rw [hloc, ho, hc] at h; cases h
      | some c =>
        rw [hloc, ho, hc] at h
        dsimp only at h
        split at h
        · let f : Object → Object := fun obj => { obj with faceState := .back }
          have hwf1 := updateSingleObject_wf hwf id f
          have hok1 := updateSingleObject_ownerOk (f := f) hok id (fun _ => rfl)
          have hp1 := updateSingleObject_physIds (f := f) s id (fun _ => rfl)
          have hm1 := updateSingleObject_meta s id f
          cases hm : moveObj (updateSingleObject s id f)
              id (.player o.owner .hand) .top false with
          | none => rw [hm] at h; cases h
          | some res =>
            obtain ⟨s1, newId⟩ := res
            rw [hm] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            have hmeta := moveObj_config_rollback hm
            exact ⟨moveObj_wf hwf1 hm, moveObj_ownerOk hwf1 hok1 hm,
                   (moveObj_physIds hwf1 hm).trans (by rw [hp1]),
                   hmeta.1.trans hm1.1, hmeta.2.trans hm1.2⟩
        · cases h

/-- `transcendCard` preserves the turn, tournament, and result. -/
theorem transcendCard_ttr {s s' : GameState} {id id' : ObjId} {es : List Event}
    (h : transcendCard s id = some (s', id', es)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold transcendCard at h
  cases hloc : s.locate id with
  | none => rw [hloc] at h; cases h
  | some srcZ =>
    cases ho : s.obj? id with
    | none => rw [hloc, ho] at h; cases h
    | some o =>
      cases hc : s.cardDefOf? id with
      | none => rw [hloc, ho, hc] at h; cases h
      | some c =>
        rw [hloc, ho, hc] at h
        dsimp only at h
        split at h
        · let f : Object → Object := fun obj => { obj with faceState := .back }
          cases hm : moveObj (updateSingleObject s id f)
              id (.player o.owner .hand) .top false with
          | none => rw [hm] at h; cases h
          | some res =>
            obtain ⟨s1, newId⟩ := res
            rw [hm] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            have ht := moveObj_ttr_core hm
            have preserved : (updateSingleObject s id f).turn = s.turn ∧
                (updateSingleObject s id f).tournament = s.tournament ∧
                (updateSingleObject s id f).result = s.result := by
              unfold updateSingleObject
              split <;> exact ⟨rfl, rfl, rfl⟩
            exact ⟨ht.1.trans preserved.1, ht.2.1.trans preserved.2.1, ht.2.2.trans preserved.2.2⟩
        · cases h

/-- Face-up weapons the player currently controls, including transformed permanents. -/
def controlledWeapons (s : GameState) (player : PlayerId) : List ObjId :=
  ((activationArenaZones s).flatMap s.zone).filter fun id =>
    (s.obj? id).any (fun obj => !obj.faceDown && obj.kind.cardId?.isSome) &&
      (s.characteristics id).any (fun chars => chars.controller == player && chars.types.contains .weapon)

/-- Record a delayed effect and its source identity at creation (CR 6.6.3). -/
def registerDelayedEffect (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (watch : DelayedTriggerWatch) (body : Effect) (count : Nat := 1) (onlyIfLinkMissed : Bool := false) :
    GameState :=
  let delayed : DelayedTrigger :=
    { id := s.nextTimestamp, controller := ctrl, source := src
      sourceLki := some (captureLki s src ctrl)
      watch := watch, onlyIfLinkMissed
      effect := body }
  let triggers := (List.range count).map fun offset => { delayed with id := delayed.id + offset }
  { s with delayedTriggers := s.delayedTriggers ++ triggers, nextTimestamp := s.nextTimestamp + count }

/-- Resolve the wager's attack using a declared target or the active link. -/
def wagerAttack? (s : GameState) (source : ObjId) (reference : ObjRef)
    (opponent : Option PlayerId := none) : Option (CombatChain × ChainLink × ObjId) := do
  let chain ← s.combat
  let link ← chain.activeLink?
  let attack ← link.attack
  let qualifies := match reference with
    | .currentAttack => true
    | .slot 0 => declaredAttackStillMatches s source link
    | .self_ => attack == source
    | .declared target => attack == target
    | _ => false
  let recipient := opponent.getD link.defender
  let targeted := if opponent.isSome then link.attackedHeroes.contains recipient else link.targetsHero
  if qualifies && chain.step != .resolution && chain.step != .damage &&
      (s.zone .combatChain).contains attack && targeted && s.turnOrder.contains recipient then
    some (chain, link, attack)
  else none

/-- Public Disease objects that can be selected by a Cure effect, in clockwise order. -/
def cureCandidates (s : GameState) (ctrl : PlayerId) (scope : CureScope) :
    List (ObjId × DerivedChars) :=
  let players := (rotateTurnOrderFrom s.turnOrder ctrl).filter fun p =>
    if scope == .controlled then p == ctrl else p != ctrl
  players.flatMap fun p => (s.zone (.player p .permanent)).filterMap fun id => do
    let obj ← s.obj? id
    let chars ← s.characteristics id
    if obj.faceDown || chars.controller != p || !chars.subtypes.contains .disease ||
        (scope == .distinctOpposing && chars.name.isEmpty) then none
    else some (id, chars)

/-- Add a selection only if the opponent and Disease names satisfy the same equivalence rule. -/
def newCureChoices (s : GameState) (ctrl : PlayerId) (selected : List ObjId) :
    List (ObjId × DerivedChars) :=
  let seen := selected.filterMap s.characteristics
  (cureCandidates s ctrl .distinctOpposing).filter fun (_, chars) =>
    seen.all fun earlier => earlier.controller == chars.controller && earlier.name != chars.name

/-- Return the public banished cards whose live characteristics match the filter. -/
def matchingBanishedCards (s : GameState) (owner : PlayerId) (filter : CardFilter) : List ObjId :=
  (s.zone (.player owner .banished)).filter fun id =>
    (s.obj? id).any (fun card => !card.faceDown && card.kind.isCard) &&
      (s.objectFace? id).any (cardFaceMatches filter)

/-- Cards available to turn face down are the public ones matching the effect's current filter. -/
def publicConcealCandidates (s : GameState) (ctrl : PlayerId) (choice : PublicConcealChoice) :
    List ObjId :=
  match choice.scope with
  | .banished player => matchingBanishedCards s (evalPlayerRef s ctrl player) choice.filter
  | .anyBanished => (allPlayers s.playerCount).flatMap fun player => matchingBanishedCards s player choice.filter
  | .graveyard player =>
    let owners := player.map (fun ref => [evalPlayerRef s ctrl ref]) |>.getD (allPlayers s.playerCount)
    (owners.flatMap s.faceUpGraveyardContents).filter fun id =>
      (s.objectFace? id).any (cardFaceMatches choice.filter)
  | .equippedCloaked player =>
    let holder := evalPlayerRef s ctrl player
    (s.equippedCardIds holder).filter fun id =>
      (s.obj? id).any (!·.faceDown) &&
      (s.characteristics id).any (fun chars =>
        chars.controller == holder && chars.types.contains .equipment && chars.keywords.contains .cloaked) &&
      (s.objectFace? id).any (cardFaceMatches choice.filter)

/-- Read the eligible, distinct choices in their declared order. -/
def selectedPublicConceal (s : GameState) (ctrl : PlayerId) (choice : PublicConcealChoice)
    (selected : List ObjId) : List ObjId :=
  let matched := (selected.filter (publicConcealCandidates s ctrl choice).contains).eraseDups
  if choice.unlimited then matched else matched.take choice.limit

/-- Select the requested cards without changing them until the choice is complete. -/
def publicConcealFrame (s : GameState) (ctrl : PlayerId) (src : ObjId) (env : List (VarId × Int))
    (choice : PublicConcealChoice) (selected : List ObjId) : Frame :=
  let finish := Effect.prim (.concealPublicCards (.finish choice selected))
  let remaining := (publicConcealCandidates s ctrl choice).filter (!selected.contains ·)
  if remaining.isEmpty || (!choice.unlimited && choice.limit ≤ selected.length) then
    .run ctrl src false env [finish]
  else
    let picks := remaining.map fun id =>
      let chosen := selected ++ [id]
      if !choice.unlimited && chosen.length == choice.limit then
        Effect.prim (.concealPublicCards (.finish choice chosen))
      else .prim (.concealPublicCards (.choose choice chosen))
    let options := if choice.optional then finish :: picks else picks
    match options with
    | [only] => .run ctrl src false env [only]
    | _ => .chooseModal ctrl src false env options

/-- Validate the chosen Cure set immediately before applying the destruction effect. -/
def selectedCureCards (s : GameState) (ctrl : PlayerId) (scope : CureScope)
    (selected : List ObjId) : List ObjId :=
  let candidates := cureCandidates s ctrl scope
  match scope with
  | .distinctOpposing =>
    selected.foldl (fun accepted id =>
      if (newCureChoices s ctrl accepted).any (·.1 == id) then id :: accepted else accepted) []
    |>.reverse
  | .controlled | .opposing =>
    (selected.filter fun id => candidates.any (·.1 == id)).take 1

/-- Select a Cure set during resolution, preserving the right to select zero distinct Diseases. -/
def cureSelectionFrame (s : GameState) (ctrl : PlayerId) (src : ObjId) (scope : CureScope)
    (award : CureAward) (selected : List ObjId) : Frame :=
  let finish := Effect.prim (.finishCure scope award selected)
  let distinct := scope == .distinctOpposing
  let candidates := if distinct then newCureChoices s ctrl selected else cureCandidates s ctrl scope
  let options := candidates.map fun (id, _) =>
    if distinct then Effect.prim (.selectCure award (selected ++ [id]))
    else .prim (.finishCure scope award [id])
  match (if distinct then finish :: options else options) with
  | [] => .run ctrl src false [] []
  | [only] => .run ctrl src false [] [only]
  | many => .chooseModal ctrl src false [] many

/-- Capture only Diseases that actually left the arena as part of the Cure effect. -/
def curedEvents (before after : GameState) (ids : List ObjId) : List Event :=
  ids.filterMap fun id =>
    if (after.locate id).any Zone.isArena then none
    else (before.characteristics id).map fun chars => .cured chars.controller id

/-- Installed abilities can supply a keyword to a matching object's prospective entry. -/
def arenaEntryKeywordGranted (s : GameState) (player : PlayerId) (face : CardFace)
    (keyword : KeywordInst) : Bool :=
  ((installedArenaZones s).flatMap s.zone).any fun source =>
    (s.obj? source).any (!·.faceDown) &&
    (s.characteristics source).any (fun chars => chars.controller == player && !chars.abilitiesLost) &&
    (s.objectFace? source).any fun installed => installed.abilities.any fun
      | .static_ none (.allMatching .controller filter) (.grantKeyword granted) =>
        granted == keyword && cardFaceMatches filter face
      | _ => false

/-- Check whether this card can pay its optional steam cost on entry. -/
def physicalCardCanCrank (s : GameState) (card : ObjId) (controller : PlayerId)
    (extraCounter : Option CounterKind := none) : Bool :=
  (s.obj? card).any (·.kind.isCard) &&
    (s.locate card).any (!·.isArena) &&
    (s.characteristics card).any (fun chars => !chars.abilitiesLost &&
      (chars.keywords.contains .crank ||
        (s.objectFace? card).any (fun face => arenaEntryKeywordGranted s controller face .crank))) &&
    (extraCounter == some .steam ||
      (s.locate card == some .stack && (s.obj? card).any (fun object => 0 < object.counterCount .steam)) ||
      (arenaEntryCounters s card controller).any (fun (kind, count) => kind == .steam && 0 < count))

/-- The entry payment consumes a counter and grants the recipient its action point when allowed. -/
def settleCardCrank (s : GameState) (controller : PlayerId) (card : ObjId) (pay : Bool) :
    GameState × List Event :=
  if pay && (s.locate card == some (.player controller .permanent)) &&
      (s.obj? card).any (fun object => 0 < object.counterCount .steam) then
    let updated := updateSingleObject s card (·.removeCounterVal .steam 1)
    let drained := { updated with crankedThisTurn := insertUnique controller s.crankedThisTurn }
    let paid := if s.active == some controller && s.phase == .actionPhase then
        drained.setPool controller ((drained.poolOf controller).addActionPoints 1)
      else drained
    (paid, [.cranked controller card])
  else (s, [])

/-- Crank changes only an arena object's counters and the controlling player's assets. -/
theorem settleCardCrank_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (controller : PlayerId) (card : ObjId) (pay : Bool) :
    let after := (settleCardCrank s controller card pay).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  unfold settleCardCrank
  split
  · let drain (object : Object) := object.removeCounterVal .steam 1
    have hw := updateSingleObject_wf hwf card drain
    have ho := updateSingleObject_ownerOk hok card (Object.removeCounterVal_owner · .steam 1)
    have hp := updateSingleObject_physIds s card (Object.removeCounterVal_kind · .steam 1)
    have hm := updateSingleObject_meta s card drain
    dsimp only
    split
    · exact ⟨GameState.WF.congr hw rfl rfl rfl rfl,
        GameState.OwnerOk.congr ho rfl rfl, by change (updateSingleObject s card drain).physIds.Perm s.physIds; rw [hp],
        hm.1, hm.2⟩
    · exact ⟨GameState.WF.congr hw rfl rfl rfl rfl,
        GameState.OwnerOk.congr ho rfl rfl,
        by change (updateSingleObject s card drain).physIds.Perm s.physIds; rw [hp],
        hm.1, hm.2⟩
  · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩

/-- Settling Crank preserves turn, tournament state, and the outcome. -/
theorem settleCardCrank_ttr (s : GameState) (controller : PlayerId) (card : ObjId) (pay : Bool) :
    let after := (settleCardCrank s controller card pay).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  unfold settleCardCrank
  split
  · dsimp only
    split <;> unfold updateSingleObject <;> split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- Can this token pay Crank with its printed or instructed entry counters? -/
def tokenCanCrank (s : GameState) (recipient : PlayerId) (token : CardId)
    (entryCounters : List (CounterKind × Nat) := []) (copied : Option CardFace := none) : Bool :=
  (copied.orElse (fun _ => (s.cards.find? token).map (·.front))).any fun face =>
    (face.keywords.contains .crank || arenaEntryKeywordGranted s recipient face .crank) &&
      (face.entryCounters ++ entryCounters).any (fun (kind, count) => kind == .steam && decide (0 < count))

/-- Continue a copied or directly installed Bind permanent's entry before returning priority. -/
def bindEntrant (s : GameState) (controller : PlayerId) (entrant : ObjId) : List Frame := Id.run do
  if !(s.characteristics entrant).any (fun chars => chars.keywords.contains .binds && !chars.abilitiesLost) then
    return []
  let some face := s.objectFace? entrant | return []
  let some { body := body, .. } := face.playEffect | return []
  let .prim (.transform (.bindAsEntering filter none)) := body | return []
  return [.run controller entrant false [] [.prim (.transform (.bindAsEntering filter))]]

/-- Commit an adjusted token batch, observing each actual creation and Crank payment. -/
def finishTokenEntry (s : GameState) (src : ObjId) (creator recipient : PlayerId) (token : CardId)
    (count cranked : Nat) (entryCounters : List (CounterKind × Nat) := [])
    (reward : Option TokenCounterReward := none) (goAgainThreshold : Option Nat := none)
    (copied : Option CardFace := none) : GameState × List Event × List Frame :=
  let after := createTokens s recipient token count cranked .permanent entryCounters (owner := some creator) (copied := copied)
  let created := after.nextId - s.nextId
  let paid := min cranked created
  let face := copied.orElse (fun _ => (s.cards.find? token).map (·.front))
  let watched := (face.map (·.abilities)).getD [] |>.filterMap fun
    | .triggered (.onCountersEmptied kind) .. => some kind
    | _ => none
  let emptyCounters := (List.range created).flatMap fun index =>
    let id : ObjId := ⟨s.nextId + index⟩
    watched.eraseDups.filterMap fun kind =>
      if (after.obj? id).any (fun object => object.counterCount kind == 0) then
        some (.countersEmptied id kind)
      else none
  let entries := if copied.isSome then
      (List.range created).map (fun index => Event.tokenCopyEnteredArena ⟨s.nextId + index⟩)
    else []
  let events := List.replicate created (.tokenCreated creator recipient token) ++ entries ++
    (List.range paid).map (fun index => Event.cranked recipient ⟨s.nextId + index⟩) ++ emptyCounters
  let frames : List Frame := if paid == 0 then [] else
    [.run creator src false [] [.prim (.gainAP (.seated recipient) (.const paid))]]
  let counters := reward.toList.flatMap fun bonus =>
    (List.range created).map fun index =>
      let id : ObjId := ⟨s.nextId + index⟩
      Frame.run recipient id false [] [
        .ifThen (.controlsOtherPermanent bonus.other) .nop
          (.prim (.addCounter .self_ bonus.kind (.const (Int.ofNat bonus.count)))) ]
  let goAgain := if goAgainThreshold.any (· ≤ created) then
    [Frame.run creator src false [] [.grant .self_ (.grantKeyword .goAgain) .thisChainLink]]
    else []
  let binding := (List.range created).flatMap fun index => bindEntrant after recipient ⟨s.nextId + index⟩
  (after, events, binding ++ frames ++ counters ++ goAgain)

/-- Retrieve the resolving ability's source even when that object left play to pay its costs. -/
def resolvingAbilityLki (s : GameState) (source : ObjId) : Option LkiSnapshot := do
  let id ← s.pending.findSome? fun
    | .finishResolve id => some id
    | _ => none
  let .layer original lki _ _ ← (s.obj? id).map Object.kind | none
  if original == source || id == source then lki else none

/-- Identify a hero ability by the source recorded on its resolving layer. -/
def heroAbilitySource (s : GameState) (source : ObjId) : Bool :=
  (resolvingAbilityLki s source).any fun lki => lki.types.contains .hero || lki.types.contains .demiHero

/-- Check card and token creation restrictions against the source of the resolving ability. -/
def heroCreationForbidden (s : GameState) (source : ObjId) : Bool :=
  heroAbilitySource s source && s.hasArenaStaticModifier (· == .forbidHeroCreation)

/-- Apply all applicable creation modifiers to one token batch. -/
def sourceTokenCreationCount (s : GameState) (source : ObjId) (recipient creator : PlayerId)
    (token : CardId) (requested : Nat) : Nat :=
  if heroCreationForbidden s source then 0
  else tokenCreationCount s recipient token requested (some creator)

/-- Identify the owner of an exact physical card still face up in their banished zone. -/
def banishedReturnOwner (s : GameState) (card : ObjId) : Option PlayerId := do
  let object ← s.obj? card
  if object.faceDown || !object.kind.isCard || s.locate card != some (Zone.player object.owner .banished) then
    none
  else some object.owner

/-- Apply a pre-entry Crank choice and return the exact banished source under its owner. -/
def returnBanishedTapped (s : GameState) (source : ObjId) (counter : CounterKind)
    (card : Option ObjId) (paid : Option Bool) : GameState × List Event × List Frame :=
  match card.bind (fun id => (banishedReturnOwner s id).map (id, ·)) with
  | none => (s, [], [])
  | some (id, owner) =>
    if paid.isNone && physicalCardCanCrank s id owner (some counter) then
      let resume (cranked : Bool) := Effect.prim (.banishedCardEffect (.returnTappedWithCounter counter (some id) (some cranked)))
      (s, [], [.chooseModal owner source false [] [resume false, resume true]])
    else
      match applyRuleMove s id (.player owner .banished) (.player owner .permanent) .top false with
      | none => (s, [], [])
      | some (moved, current, events) =>
        let entered := updateSingleObject moved current (fun object => { object.addCounterVal counter 1 with tapped := true })
        let settled := settleCardCrank entered owner current (paid.getD false)
        (settled.1, events ++ settled.2, [])

private theorem returnBanishedTapped_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (source : ObjId) (counter : CounterKind) (card : Option ObjId) (paid : Option Bool) :
    let after := (returnBanishedTapped s source counter card paid).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  unfold returnBanishedTapped
  split
  · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  · rename_i id owner _
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · cases hm : applyRuleMove s id (.player owner .banished) (.player owner .permanent) .top false with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some result =>
        obtain ⟨moved, current, events⟩ := result
        dsimp only
        obtain ⟨w, o, permutation, cfg, rollback⟩ := applyRuleMove_inv hwf hok hm
        let enter (object : Object) : Object := { object.addCounterVal counter 1 with tapped := true }
        let entered := updateSingleObject moved current enter
        have w' := updateSingleObject_wf w current enter
        have o' := updateSingleObject_ownerOk o current (f := enter) (Object.addCounterVal_owner · counter 1)
        have ids := updateSingleObject_physIds moved current (f := enter) (Object.addCounterVal_kind · counter 1)
        have fields := updateSingleObject_meta moved current enter
        obtain ⟨ws, os, ps, cs, rs⟩ := settleCardCrank_inv w' o' owner current (paid.getD false)
        exact ⟨ws, os, (ps.trans (List.Perm.of_eq ids)).trans permutation, cs.trans (fields.1.trans cfg),
          rs.trans (fields.2.trans rollback)⟩

private theorem returnBanishedTapped_ttr (s : GameState) (source : ObjId) (counter : CounterKind)
    (card : Option ObjId) (paid : Option Bool) :
    let after := (returnBanishedTapped s source counter card paid).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  unfold returnBanishedTapped
  split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i id owner _
    split
    · exact ⟨rfl, rfl, rfl⟩
    · cases hm : applyRuleMove s id (.player owner .banished) (.player owner .permanent) .top false with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some result =>
        obtain ⟨moved, current, events⟩ := result
        dsimp only
        let enter (object : Object) : Object := { object.addCounterVal counter 1 with tapped := true }
        let entered := updateSingleObject moved current enter
        have henter : entered.turn = moved.turn ∧ entered.tournament = moved.tournament ∧
            entered.result = moved.result := by
          unfold entered updateSingleObject
          split <;> exact ⟨rfl, rfl, rfl⟩
        obtain ⟨t, c, r⟩ := applyRuleMove_ttr hm
        obtain ⟨t', c', r'⟩ := settleCardCrank_ttr entered owner current (paid.getD false)
        exact ⟨t'.trans (henter.1.trans t), c'.trans (henter.2.1.trans c), r'.trans (henter.2.2.trans r)⟩

/-- Live optional replacements of this hero's pending Frostbite creation. -/
def frostbiteCreationReplacements (s : GameState) (player : PlayerId) (declined : List ObjId) :
    List (ObjId × Effect) :=
  let installed := ((activationArenaZones s).flatMap s.zone).eraseDups.filterMap fun id =>
    if !declined.contains id && (s.obj? id).any (!·.faceDown) &&
        (s.installedStaticModifiers id).any (fun (controller, _, scope, modifier) =>
          controller == player && scope == .self_ && modifier == .replaceFrostbiteCreationByDestroyingSelf) then
      some (id, Effect.prim (.destroy (.declared id)))
    else none
  let graveyard := (s.faceUpGraveyardContents player).filterMap fun id =>
    if !declined.contains id && (s.obj? id).any (·.kind.isCard) &&
        (s.objectFace? id).any (fun face => face.abilities.contains
          (.static_ none .self_ .replaceFrostbiteCreationByBanishFromGraveyard)) then
      some (id, Effect.prim (.banish (.declared id) false))
    else none
  installed ++ graveyard

/-- Offer Frostbite replacement once per installed source before committing the whole token batch. -/
def resolveTokenEntry (s : GameState) (src : ObjId) (creator recipient : PlayerId) (token : CardId)
    (count cranked : Nat) (entryCounters : List (CounterKind × Nat) := [])
    (reward : Option TokenCounterReward := none) (goAgainThreshold : Option Nat := none)
    (copiedFrom : Option ObjId := none) (declined : List ObjId := []) :
    GameState × List Event × List Frame :=
  let copied := copiedFrom.bind s.copiableObjectFace?
  let face := copied.orElse fun _ => (s.cards.find? token).map (·.front)
  let replacements := if count != 0 && face.any (·.name == "Frostbite") then
      frostbiteCreationReplacements s recipient declined else []
  if replacements.isEmpty then
    finishTokenEntry s src creator recipient token count cranked entryCounters reward goAgainThreshold copied
  else
    let passed := replacements.map Prod.fst ++ declined
    let resume := Effect.prim (.equipmentOperation (.resumeTokenEntry creator token count cranked
      entryCounters reward goAgainThreshold copiedFrom passed))
    (s, [], [.chooseModal recipient src false [] (resume :: replacements.map Prod.snd)])

/-- Resolving a token creation replacement either offers a choice or adds only nonphysical cards. -/
theorem resolveTokenEntry_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (src : ObjId) (creator recipient : PlayerId) (token : CardId) (count cranked : Nat)
    (counters : List (CounterKind × Nat)) (reward : Option TokenCounterReward) (goAgain : Option Nat)
    (copiedFrom : Option ObjId := none) (declined : List ObjId := []) :
    let after := (resolveTokenEntry s src creator recipient token count cranked counters reward goAgain copiedFrom declined).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  let copied := copiedFrom.bind s.copiableObjectFace?
  have fields := createTokens_meta recipient token count s cranked .permanent counters (owner := some creator) (copied := copied)
  have inserted :
      let after := createTokens s recipient token count cranked .permanent counters (owner := some creator) (copied := copied)
      after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
        after.config = s.config ∧ after.playRollback = s.playRollback :=
    ⟨createTokens_wf recipient token count hwf cranked .permanent counters (owner := some creator) (copied := copied),
    createTokens_ownerOk recipient token count hwf hok cranked .permanent counters (owner := some creator) (copied := copied),
    createTokens_physIds recipient token count hwf cranked .permanent counters (owner := some creator) (copied := copied),
    fields.1, fields.2⟩
  unfold resolveTokenEntry
  dsimp only
  repeat' first
    | exact inserted
    | exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | split

/-- A token creation replacement preserves the turn, tournament, and result fields. -/
theorem resolveTokenEntry_ttr (s : GameState) (src : ObjId) (creator recipient : PlayerId) (token : CardId)
    (count cranked : Nat) (counters : List (CounterKind × Nat)) (reward : Option TokenCounterReward)
    (goAgain : Option Nat) (copiedFrom : Option ObjId := none) (declined : List ObjId := []) :
    let after := (resolveTokenEntry s src creator recipient token count cranked counters reward goAgain copiedFrom declined).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ (after.result = none → s.result = none) := by
  have fields := createTokens_ttr recipient token count s cranked .permanent counters
    (owner := some creator) (copied := copiedFrom.bind s.copiableObjectFace?)
  unfold resolveTokenEntry
  dsimp only
  repeat' first
    | exact ⟨fields.1, fields.2.1, fun result => fields.2.2 ▸ result⟩
    | exact ⟨rfl, rfl, id⟩
    | split

/-- Identify the action card that generated the current effect, including a sacrificed item. -/
def effectFromActionCard (s : GameState) (source : ObjId) (rest : List Frame) : Bool :=
  let isAction (id : ObjId) := (s.characteristics id).any (·.types.contains .action)
  match rest.findSome? (fun | .finishResolve id => some id | _ => none) with
  | none => isAction source
  | some layer =>
    if (s.zone .stack).head? != some layer then isAction source else
    match (s.obj? layer).map Object.kind with
    | some (.layer _ lki _ _) => lki.any (·.types.contains .action)
    | _ => isAction layer

/-- Reduce this action card effect's positive token count by each active replacement. -/
def actionCardTokenReduction (s : GameState) (source : ObjId) : Nat :=
  if effectFromActionCard s source s.pending then activeActionCardTokenReduction s else 0

/-- Once reductions cancel a token event, later increases cannot reactivate it. -/
def applyTokenCountReplacements (count increase early total : Nat) : Nat :=
  if count ≤ early then 0 else count + increase - total

/-- Finish each controller's single-kind replacements while this token event still exists. -/
def orderedSingleKindTokenEffects (finish : Nat → Effect) (owner : PlayerId)
    (optional : List Effect) : List (PlayerId × Nat × Nat) → Nat → Effect
  | [], count => finish count
  | (player, added, reduce) :: rest, count =>
    if count == 0 then finish 0 else
    let outcomes := (List.range (reduce + 1)).map fun early =>
      applyTokenCountReplacements count added early reduce
    let ordinary := outcomes.eraseDups.map (orderedSingleKindTokenEffects finish owner optional rest)
    let choices := (ordinary ++ (if player == owner then optional else [])).eraseDups
    match choices with
    | [] => finish count
    | [only] => only
    | _ => .chooseOneL choices (.seated player)

/-- Ask the turn player which controller applies the first active token replacement. -/
def orderedTokenCreation (s : GameState) (source : ObjId) (creator recipient : PlayerId)
    (token : CardId) (amount : Nat) (finish : Nat → List ObjId → Effect)
    (copied : Option CardFace := none) : Option Frame := do
  if !effectFromActionCard s source s.pending then none else
  let reducers := activeActionCardTokenReducers s
  if reducers.isEmpty then none else
  let (base, increases) := tokenCreationProposal s recipient token amount (some creator) copied
  if base == 0 then none else
  let face := copied.orElse fun _ => (s.cards.find? token).map (·.front)
  let replacements := if face.any (·.name == "Frostbite") then frostbiteCreationReplacements s recipient [] else []
  if increases.isEmpty && replacements.isEmpty then none else
  let optionalOwners := if replacements.isEmpty then [] else [recipient]
  let players := ((increases.map Prod.fst) ++ reducers ++ optionalOwners).eraseDups
  let complete (count : Nat) := finish count (replacements.map Prod.fst)
  let plan (first : PlayerId) :=
    let clockwise := (rotateTurnOrderFrom s.turnOrder first).filter players.contains
    let groups := ((first :: clockwise) ++ players).eraseDups.map fun player =>
      let added := ((increases.filter (·.1 == player)).map Prod.snd).sum
      (player, added, reducers.count player)
    orderedSingleKindTokenEffects complete recipient (replacements.map Prod.snd) groups base
  let options := (players.map plan).eraseDups
  match options with
  | [] => none
  | [only] => some (.run recipient source false [] [only])
  | _ => some (.chooseModal recipient source false [] options (s.active.or (some creator)))

/-- Apply creation restrictions and obtain any Crank choices before entering (CR 8.3.29, 8.5.2). -/
def createTokenBatch (s : GameState) (src : ObjId) (creator recipient : PlayerId) (token : CardId)
    (requested : Nat) (entryCounters : List (CounterKind × Nat) := [])
    (reward : Option TokenCounterReward := none) (goAgainThreshold : Option Nat := none) :
    GameState × List Event × List Frame :=
  let original := sourceTokenCreationCount s src recipient creator token requested
  let count := original - actionCardTokenReduction s src
  let finish (count : Nat) (declined : List ObjId) :=
    let enter (cranked : Nat) := Effect.prim (.equipmentOperation
      (.resumeTokenEntry creator token count cranked entryCounters reward goAgainThreshold none declined))
    if count == 0 || !tokenCanCrank s recipient token entryCounters then enter 0
    else Effect.chooseOneL ((List.range (count + 1)).map enter) (.seated recipient)
  if let some choice := orderedTokenCreation s src creator recipient token
      (if heroCreationForbidden s src then 0 else requested) finish then
    (s, [], [choice])
  else if count == 0 || !tokenCanCrank s recipient token entryCounters then
    resolveTokenEntry s src creator recipient token count 0 entryCounters reward goAgainThreshold
  else
    let choices := (List.range (count + 1)).map fun cranked =>
      Effect.prim (.finishTokenEntry creator token count cranked entryCounters reward goAgainThreshold)
    (s, [], [.chooseModal recipient src false [] choices])

/-- Capture a permanent's copiable face without its counters, current life, or later modifications. -/
def tokenCopyFace? (s : GameState) (player : PlayerId) (filter : CardFilter)
    (id : ObjId) : Option (CardId × CardFace) := do
  if !(permanentDestructionChoices s player filter).contains id then none else
    let obj ← s.obj? id
    let card ← obj.kind.cardId?
    let face ← s.copiableObjectFace? id
    let printing := if (s.cards.find? card).any (fun original => original.front == face ||
        original.back == some face || original.splitRight == some face) then card else
      ((s.cards.cards.find? (fun original => original.front == face ||
        original.back == some face || original.splitRight == some face)).map (·.id)).getD card
    some (printing, face)

/-- Resolve a copy from a public choice and offer its optional entry payment before creation. -/
def copyPermanentTokenStep (s : GameState) (player : PlayerId) (src : ObjId) (env : List (VarId × Int))
    (filter : CardFilter) (selected : Option ObjId) (cranked : Option Nat) :
    GameState × List Event × List Frame :=
  let choose (id : ObjId) (paid : Option Nat := none) :=
    Effect.prim (.transform (.copyPermanentAsToken filter (some id) paid))
  match selected with
  | none =>
    let candidates := (permanentDestructionChoices s player filter).filter fun id =>
      (tokenCopyFace? s player filter id).isSome
    let options := candidates.map (fun id => choose id)
    (s, [], match options with
      | [] => []
      | [only] => [.run player src false env [only]]
      | _ => [.chooseModal player src false env options])
  | some id =>
    match tokenCopyFace? s player filter id with
    | none => (s, [], [])
    | some (token, face) =>
      let original := tokenCreationCount s player token 1 (some player) (some face)
      let count := original - actionCardTokenReduction s src
      let finish (count : Nat) (declined : List ObjId) :=
        let commit (paid : Nat) := Effect.prim (.equipmentOperation
          (.resumeTokenEntry player token count paid [] none none (some id) declined))
        if count == 0 || !tokenCanCrank s player token (copied := some face) then commit 0
        else Effect.chooseOneL ((List.range (count + 1)).map commit) (.seated player)
      let choice := if cranked.isSome then none else
        orderedTokenCreation s src player player token 1 finish (some face)
      if let some choice := choice then (s, [], [choice])
      else if count == 0 then (s, [], [])
      else if cranked.isNone && tokenCanCrank s player token (copied := some face) then
        let options := (List.range (count + 1)).map (fun paid => choose id (some paid))
        (s, [], [.chooseModal player src false env options])
      else resolveTokenEntry s src player player token count (min count (cranked.getD 0))
        [] none none (copiedFrom := some id)

/-- Count available weapon zones, including equipment currently on the combat chain. -/
def emptyWeaponZones (s : GameState) (p : PlayerId) : Nat :=
  let chain := s.zone .combatChain
  let attacking := ((s.combat.map (·.links)).getD []).filterMap fun link =>
    if link.attackSourceOrigin == some (.player p .weapon) then link.attackSource else none
  let offHands := chain.filter fun id =>
    (s.objectFace? id).any (·.subtypes.contains .offHand) &&
      (s.obj? id).any (·.owner == p)
  let equipped := (s.zone (.player p .weapon) ++ attacking.filter chain.contains ++ offHands).eraseDups
  let occupied := equipped.foldl (fun count id =>
    count + if (s.objectFace? id).any (·.subtypes.contains .twoHanded) then 2 else 1) 0
  if s.forbidsWeaponEquip p then 0 else s.weaponZoneCapacity p - occupied

/-- Creation restrictions still apply before a weapon token can enter equipped (CR 8.5.41d). -/
def equippedWeaponTokenCount (s : GameState) (player : PlayerId) (token : CardId) (limit : Nat) : Nat :=
  let available := emptyWeaponZones s player
  let valid := (s.cards.find? token).any fun card =>
    card.front.hasType .token && card.front.hasType .weapon && card.front.hasSubtype .oneHanded
  let requested := min limit available
  if !valid || requested == 0 then 0
  else min available (tokenCreationCount s player token requested (some player))

/-- Offer a defending card to banish without disturbing its controller's other cards. -/
def banishDefendingCardFrame (player : PlayerId) (source : ObjId) (candidates : List ObjId)
    (optional : Bool) : List Frame :=
  let choice : DeckSearchChoice := {
    destination := .player player .banished, reveal := false, mayFail := optional
    shuffleAfter := false, searchesDeck := false, banishingPlayer := some player
    banishingSource := some (player, source) }
  if candidates.isEmpty then [] else [Frame.chooseShuffleCards player 1 candidates [] false (some choice)]

/-- Failed reveal instructions expose and select no private cards. -/
def cardsForReveal (s : GameState) (cards : List ObjId) : List ObjId :=
  if s.drawRevealSearchProhibited then [] else cards

/-- Reveal a card on behalf of the specified hero, keeping the physical card in its deck. -/
def revealForClash (s : GameState) (revealer : PlayerId) (id : ObjId) : Option Event :=
  (s.cardDefOf? id).map (fun card => Event.revealed revealer id card.id)

/-- Compare two revealed properties. A missing value ranks below every present value (CR 8.5.45b). -/
def clashWinner (p q : PlayerId) (first second : Option Int) : Option PlayerId :=
  match first, second with
  | some a, some b => if a > b then some p else if b > a then some q else none
  | some _, none => some p
  | none, some _ => some q
  | none, none => none

/-- Determine whether a hero's first failed clash has a functional Gold replacement. -/
def offersClashReplacement (s : GameState) (p : PlayerId) : Bool :=
  !s.failedClashThisTurn.contains p &&
    (s.zone (.player p .hero)).any fun hero =>
      (s.obj? hero).any (!·.faceDown) &&
      (s.characteristics hero).any (fun chars => chars.controller == p && !chars.abilitiesLost) &&
      (s.objectFace? hero).any (fun face =>
        face.abilities.contains (.static_ none .self_ .goldToRepeatFirstFailedClash))

/-- Both participants must still have a living hero when they begin a clash. -/
def canClash (s : GameState) (first second : PlayerId) : Bool :=
  let hasHero (p : PlayerId) : Bool :=
    decide (0 < s.lifeOf p) && (s.zone (.player p .hero)).any fun hero =>
      (s.characteristics hero).any (·.types.contains .hero)
  first != second && hasHero first && hasHero second

/-- Consume first-reveal modifiers once, and remember the exact cards for a possible replacement. -/
def clashRevealBonuses (s : GameState) (first second : PlayerId)
    (firstCard secondCard : Option ObjId) :
    List ClashRevealBonus × List ContinuousEffect :=
  let boost (effect : ContinuousEffect) : Option ClashRevealBonus := do
    let .player player := effect.target | none
    let .nextClashRevealBonus amount reward := effect.op | none
    if effect.waitsForNextTurn || (player != first && player != second) then none else
      let revealed ← if player == first then firstCard else secondCard
      some {
        benefited := player, beneficiary := effect.controller, source := effect.source
        card := some revealed, amount, reward }
  (s.activeEffects.filterMap boost, s.activeEffects.filter (fun effect => (boost effect).isNone))

/-- Supply a hero's face-up printed Clash outcome ability only when they revealed their own card. -/
def overturnClashCard (s : GameState) (hero : PlayerId)
    (card : Option ObjId) (comparison : ClashComparison) : Option ObjId := do
  let id ← card
  if (s.obj? id).any (·.owner == hero) && !comparison.appliedOutcomeCards.contains id &&
      (s.characteristics id).any (!·.abilitiesLost) &&
      (s.objectFace? id).any (·.abilities.contains (.static_ none .self_ .winOwnRevealedClashInstead))
    then some id else none

/-- Resolve a Clash with the cards and revealers fixed before any outcome replacement. -/
def clashResolution (s : GameState) (ctrl opposing : PlayerId) (src : ObjId) (award : ClashAward)
    (mayBottomOwnReveal : Bool) (comparison : Option ClashComparison) (switchEffect : Option Nat) :
    List ContinuousEffect × List PlayerId × List Event × List Frame :=
  let order := (rotateTurnOrderFrom s.turnOrder (s.active.getD ctrl)).filter (fun p => p == ctrl || p == opposing)
  let unchanged := (s.activeEffects, s.failedClashThisTurn, [], [])
  if !canClash s ctrl opposing then unchanged else
  match comparison with
  | none =>
    let switches := s.activeEffects.filter fun effect =>
      effect.op == .replaceNextClashReveals && !effect.waitsForNextTurn &&
        ((effect.controller == ctrl && effect.target == .player opposing) ||
          (effect.controller == opposing && effect.target == .player ctrl))
    let selected := switchEffect.bind (fun id => switches.find? (·.id == id))
    if selected.isNone && switches.length > 1 then
      let chooser := order.head?.getD ctrl
      let options := switches.map fun effect =>
        Effect.prim (.clash (.seated opposing) award mayBottomOwnReveal none (some effect.id))
      (s.activeEffects, s.failedClashThisTurn, [], [.chooseModal ctrl src false [] options (some chooser)])
    else
      let switched := selected.orElse (fun _ => switches.head?)
      let (firstDeck, secondDeck) := if switched.isSome then (opposing, ctrl) else (ctrl, opposing)
      let firstCard := (cardsForReveal s (s.zone (.player firstDeck .deck))).head?
      let secondCard := (cardsForReveal s (s.zone (.player secondDeck .deck))).head?
      let (revealBonuses, remaining) := clashRevealBonuses s ctrl opposing firstCard secondCard
      let power (player : PlayerId) (candidate : Option ObjId) :=
        let bonus := revealBonuses.foldl (fun total modifier =>
          if modifier.benefited == player then total + modifier.amount else total) 0
        ((candidate.bind s.characteristics).bind (·.power)).map (· + bonus)
      let winner := clashWinner ctrl opposing (power ctrl firstCard) (power opposing secondCard)
      let switchAward := switched.map fun effect =>
        (effect.controller, if effect.controller == ctrl then opposing else ctrl)
      let comparison : ClashComparison := { firstCard, secondCard, firstDeck, secondDeck, winner, switchAward, revealBonuses }
      let effects := remaining.filter fun effect => switched.all (·.id != effect.id)
      let reveals := (firstCard.bind (revealForClash s ctrl)).toList ++
        (secondCard.bind (revealForClash s opposing)).toList
      let next := Effect.prim (.clash (.seated opposing) award mayBottomOwnReveal (some comparison))
      (effects, s.failedClashThisTurn, reveals, [.run ctrl src false [] [next]])
  | some comparison =>
    let winner := comparison.winner
    let failed := order.filter (fun player => winner != some player)
    let revealedBy := fun player => if player == ctrl then comparison.firstCard else comparison.secondCard
    let revealedFrom := fun player => if player == ctrl then comparison.firstDeck else comparison.secondDeck
    let eligibleGold := fun player =>
      !comparison.skippedGold.contains player && offersClashReplacement s player &&
        !(permanentDestructionChoices s player { goldObject := true }).isEmpty
    let selected := comparison.selectedGold.filter (fun player => failed.contains player && eligibleGold player)
    let replacement := (selected.map (fun player => (player, none))).orElse fun _ => failed.findSome? fun player =>
      let overturn := overturnClashCard s player (revealedBy player) comparison
      if overturn.isSome || eligibleGold player then some (player, overturn) else none
    let continueWith := fun state => Effect.prim (.clash (.seated opposing) award mayBottomOwnReveal (some state))
    let bottomCard := fun (deck : PlayerId) (card : ObjId) =>
      Effect.prim (.putChosenDeckCardsOnBottom (.seated deck) [card])
    let bottomBoth := [ctrl, opposing].flatMap fun player =>
      (revealedBy player).toList.map (bottomCard (revealedFrom player))
    match replacement with
    | some (chooser, overturn) =>
      let overturnEffects := overturn.map fun card => Effect.seqL [
        .prim (.crowdRespond (.player (.seated chooser)) .boo),
        continueWith { comparison with
          winner := some chooser
          appliedOutcomeCards := card :: comparison.appliedOutcomeCards }]
      let retry := Effect.prim (.clash (.seated opposing) award mayBottomOwnReveal)
      let paid := match bottomBoth with
        | [] => retry
        | [one] => .seqL [one, retry]
        | cards => Effect.chooseOneL (cards.map (fun card => .seqL [card, retry])) (.seated chooser)
      let declined := continueWith { comparison with
        selectedGold := none, skippedGold := chooser :: comparison.skippedGold }
      let offer := Effect.destroyPermanentChoice (.seated chooser) { goldObject := true } true paid declined
      let effect := match overturnEffects, eligibleGold chooser with
        | some win, true =>
          .chooseOneL [win, continueWith { comparison with selectedGold := some chooser }] (.seated chooser)
        | some win, false => win
        | none, _ => offer
      let consumed := if overturn.isNone then insertUnique chooser s.failedClashThisTurn else s.failedClashThisTurn
      (s.activeEffects, consumed, [], [.run ctrl src false [] [effect]])
    | none =>
      let history := (failed ++ comparison.skippedGold).foldl
        (fun seen player => insertUnique player seen) s.failedClashThisTurn
      let otherHero := fun player => if player == ctrl then opposing else ctrl
      let continuation := winner.toList.flatMap fun player =>
        let (resolver, effects) : PlayerId × List Effect := match award with
          | .noAward => (ctrl, [])
          | .winnerToken token => (player, [.prim (.createToken .controller token 1)])
          | .loserDiscards => (player, [.prim (.discardChoice (.seated (otherHero player)) .any (.const 1))])
          | .destroyLosersAura =>
            (player, [.destroyPermanentChoice .controller { subtypes := [.aura] } false .nop .nop
              (some (.seated (otherHero player)))])
          | .destroyLosersDeckTop =>
            (player, [.destroyDeckTop (.seated (otherHero player)) .any .nop])
          | .winnerDamageAndEachMayBottom amount =>
            (player, [.prim (.dealDamage .generic (.seated (otherHero player)) (.const (Int.ofNat amount)))])
          | .loserEquipmentCounterOrLife subtype =>
            let loser := otherHero player
            let gear := (s.equippedCardIds loser).filter fun id =>
              (s.obj? id).any (!·.faceDown) &&
                (s.characteristics id).any (fun card => card.controller == loser && card.subtypes.contains subtype)
            let options := gear.map fun id =>
              Effect.prim (.addCounter (.declared id) .minusOneDefense (.const 1))
            let penalty := match options with
              | [] => .prim (.loseLife .controller (.const 1))
              | [only] => only
              | _ => .chooseOneL options
            (loser, [penalty])
          | .sourceDefenseOnWin amount =>
            (ctrl, if player == ctrl then [.grant .self_ (.addDefense (.const amount)) .thisTurn] else [])
          | .grindstone =>
            (ctrl, if player == ctrl then [.prim (.destroyCards (.seated opposing) (.deckTop 1))]
              else [.prim (.addCounter .self_ .minusOnePower (.const 1))])
          | .repeatAfterBottom _ => (ctrl, [])
          | .winBoth earlier rewards =>
            (player, if earlier == some player then rewards.map (fun token => .prim (.createToken .controller token 1))
              else [])
        if effects.isEmpty then [] else [Frame.run resolver src false [] effects]
      let winningCard := winner.bind fun player =>
        (revealedBy player).filter (fun id => (s.obj? id).any (·.owner == player)) |>.map
          (.clashWonWith player (otherHero player))
      let switchReward := comparison.switchAward.toList.filterMap fun (installer, target) =>
        if winner == some installer then some (.run installer src false []
          [.prim (.discardChoice (.seated target) .any (.const 1))]) else none
      let revealers := match award with
        | .winnerDamageAndEachMayBottom _ => order
        | _ => if mayBottomOwnReveal then [ctrl] else []
      let bottom := revealers.filterMap fun player =>
        (revealedBy player).map fun id =>
          Frame.run player src false [] [.may (bottomCard (revealedFrom player) id) .nop]
      let repeats := match award with
        | .repeatAfterBottom rewards =>
          let next := Effect.prim (.clash (.seated opposing) (.winBoth winner rewards))
          [.run ctrl src false [] (bottomBoth ++ [next])]
        | _ => []
      (s.activeEffects, history, [.clashed ctrl opposing winner] ++ winningCard.toList,
        switchReward ++ continuation ++ bottom ++ repeats)

/-- Track bonuses on the exact card that entered arsenal through its subsequent play. -/
def arsenalEntryBonuses (s : GameState) (player : PlayerId) (source card : ObjId)
    (bonus : ArsenalEntryBonus) (first : Nat) : List ContinuousEffect :=
  let ops := match bonus with
    | .power amount => [EffectOp.addPower amount]
    | .keyword keyword => [.grantKeyword keyword]
    | .powerAndDestroyArsenalOnHit amount =>
      let destruction : EffectDef := { body := .prim (.destroyOneArsenal .defendingHero) }
      [.addPower amount, .grantAttackAbility (.triggered .onHitHero false none none destruction)]
  ops.zipIdx.map fun (op, index) =>
    let timestamp := first + index
    { id := timestamp, source, controller := player, target := .playTrackedCard card
      op, duration := .thisTurn, attackReactionSource := attackReactionEffectSource s source
      timestamp := ⟨timestamp⟩ }

/-- Prepare an arsenal placement using the instructed hand filter. -/
def handArsenalFrames (s : GameState) (player : PlayerId) (source : ObjId)
    (filter : CardFilter) (required drawAfter : Bool) (bonus : Option ArsenalEntryBonus) (faceDown : Bool := false) : List Frame :=
  let hand := s.zone (.player player .hand)
  let arsenal := Zone.player player .arsenal
  let matching := hand.filter fun id => (s.objectFace? id).any (cardFaceMatches filter)
  if hand.isEmpty || !s.hasArsenalSpace player || (required && matching.isEmpty) then []
  else
    let choice : DeckSearchChoice :=
      { destination := arsenal, reveal := false, mayFail := !required, shuffleAfter := false,
        searchesDeck := false, moveFaceDown := faceDown
        arsenalEntryBonus := bonus.map (source, ·) }
    [.chooseShuffleCards player 1 matching [] drawAfter (some choice)]

/-- Whether the printing satisfies a naming instruction restricted to the game's format. -/
def canNameCardInFormat (config : GameConfig) (card : CardDef) : Bool :=
  let bans := config.banList
  !bans.banned.contains card.front.name && !bans.bannedUnique.contains card.uniqueKey &&
    (config.format != .classicConstructed || !bans.livingLegendHeroes.contains card.front.name) &&
    (!(card.front.hasType .hero) || card.isAdultHero == config.format.spec.requiresAdultHero) &&
    (config.format != .silverAge || card.front.hasType .token || card.front.keywords.contains .ephemeral ||
      config.silverAgeEligible.contains card.uniqueKey) &&
    (if config.format == .draft || config.format == .sealed then
      config.limitedSet.all card.sets.contains else true)

/-- Deduplicate the full card names available to a naming effect (CR 8.5.21). -/
def knownCardNames (s : GameState) (formatLegal : Bool := false) : List String :=
  (s.cards.cards.flatMap fun card =>
    if formatLegal && !canNameCardInFormat s.config card then [] else
    (card.front :: card.back.toList ++ card.splitRight.toList).filterMap fun face =>
      if face.hasType .macro || face.hasType .placeholder then none else some face.name)
    |>.filter (fun name => !name.isEmpty)
    |>.eraseDups

/-- Read the current top card when a resolving effect instructs a reveal (CR 8.5.17). -/
def revealedDeckTop (s : GameState) (player : PlayerId) : Option (ObjId × CardDef) := do
  let id ← (cardsForReveal s (s.zone (.player player .deck))).head?
  let card ← s.cardDefOf? id
  some (id, card)

/-- Look up the most recent public declaration for this exact source. -/
def chosenChainCardName (s : GameState) (src : ObjId) : Option String :=
  s.activeEffects.reverse.findSome? fun effect =>
    match effect.target, effect.op with
    | .obj id, .chosenCardName name => if id == src then some name else none
    | _, _ => none

/-- Include the first card that fails the name test, then stop (CR 8.5.1). -/
def namedBanishPrefix (s : GameState) (player : PlayerId) (source : ObjId) : List ObjId :=
  let deck := s.zone (.player player .deck)
  let name := chosenChainCardName s source
  let hasName (id : ObjId) := name.any fun named =>
    (s.objectFace? id).any (fun face => face.names.contains named)
  deck.take ((deck.takeWhile hasName).length + 1)

/-- Select the top card only if its current public face matches after revealing it. -/
def matchingRevealedDeckTop (s : GameState) (player : PlayerId) (filter : CardFilter) : List ObjId :=
  (revealedDeckTop s player).toList.filterMap fun (id, _) =>
    if (s.revealedObjectFace? id).any (cardFaceMatches filter) then some id else none

/-- The zero or one revealed attack action below a strict resource cost limit. -/
def topAttackBelowCost (s : GameState) (player : PlayerId) (limit : Int) : List ObjId :=
  if limit ≤ 0 then [] else matchingRevealedDeckTop s player
    { CardFilter.attackAction with maxCost := some (limit.toNat - 1) }

/-- Grant instant-speed play to the exact, successfully banished card if it qualifies (CR 5.1.1a). -/
def grantInstantBanishPermission (s : GameState) (ctrl : PlayerId) (source : ObjId)
    (filter : CardFilter) (events : List Event) : GameState :=
  let target := events.findSome? fun
    | .banished _ id false _ =>
      if (s.objectFace? id).any (cardFaceMatches filter) then some id else none
    | _ => none
  match target with
  | none => s
  | some id =>
    let permission : ContinuousEffect := {
      id := s.nextTimestamp, source, controller := ctrl, target := .obj id
      op := .allowBanishedPlayAsInstant 0, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
    { s with activeEffects := s.activeEffects ++ [permission], nextTimestamp := s.nextTimestamp + 1 }

/-- Defending cards that are still on the chain, optionally restricted to an exact link. -/
def currentDefendingCards (s : GameState) (onlyLink : Option LinkId := none) : List ObjId :=
  let links := (s.combat.map (·.links)).getD []
  let defending := (links.filter fun link => onlyLink.all (· == link.linkId)).flatMap (·.defending)
  (s.zone .combatChain).filter defending.contains

/-- The old source and remaining defenders on the link where its hit occurred. -/
def attackAndDefendingCards (s : GameState) (src : ObjId) (link : Option LinkId) : List ObjId :=
  match link with
  | some id => ((s.zone .combatChain).filter (· == src)) ++ currentDefendingCards s (some id)
  | none => []

/-- The revealed top card eligible for a named-card banishment (CR 8.5.1). -/
def banishMatchingDeckTop (s : GameState) (player : PlayerId) (name : String) : List ObjId :=
  (revealedDeckTop s player).toList.filterMap fun (id, _) =>
    if (s.objectFace? id).any (·.name == name) then some id else none

/-- Check whether the visible object remains a controlled Item. -/
def controlledItem (s : GameState) (controller : PlayerId) (id : ObjId) : Bool :=
  (s.obj? id).any (fun obj => !obj.faceDown) &&
    (s.characteristics id).any (fun chars =>
      chars.controller == controller && chars.subtypes.contains .item)

/-- Public Items the resolver may select for Galvanize (CR 8.4.12). -/
def galvanizeTargets (s : GameState) (controller : PlayerId) : List ObjId :=
  ((activationArenaZones s).flatMap s.zone).filter (controlledItem s controller)

/-- Map an armor slot to its corresponding arena zone kind. -/
def EquipSlot.zoneKind : EquipSlot → ZoneKind
  | .head => .head
  | .chest => .chest
  | .arms => .arms
  | .legs => .legs

/-- Map an `EquipSlot` to player `p`'s corresponding Arena equipment `Zone`. -/
def equipSlotZone (p : PlayerId) (slot : EquipSlot) : Zone := .player p slot.zoneKind

/-- Material objects in their owners' rule-storage zones (CR 3.0.14). -/
def physicalSubcards (s : GameState) : List ObjId :=
  (allPlayers s.playerCount).flatMap fun owner => s.zone (.player owner .subcards)

/-- Sub-cards whose top-card ceased to exist are cleared with that top-card (CR 3.0.14e). -/
def orphanedSubcards (s : GameState) : List ObjId :=
  (physicalSubcards s).filter fun id =>
    !(s.obj? id).any fun card => card.subCardOf.any fun host =>
      (s.locate host).any fun zone => zone.isArena && !(match zone with
        | .player _ .soul => true
        | _ => false)

/-- Clear each orphaned sub-card to its owner's graveyard or replacement destination. -/
def clearOrphanedSubcards (s : GameState) : GameState × List Event :=
  moveManyObjs s (orphanedSubcards s) (.player ⟨0⟩ .graveyard) .top false

/-- Re-equipping an armor card changes its controller and applies Cloaked within the arena. -/
def installEquipmentObject (player : PlayerId) (faceDown : Bool) (card : Object) : Object :=
  { card with
    controller := player
    faceDown := card.faceDown || faceDown
    concealments := card.concealments + if faceDown && !card.faceDown then 1 else 0 }

/-- The armor equipped to a slot may be defending on the combat chain (CR 7.3). -/
def equippedArmor? (s : GameState) (player : PlayerId) (slot : EquipSlot) : Option ObjId :=
  let zone := equipSlotZone player slot
  (s.zone zone).head?.orElse fun _ =>
    (s.combat.toList.flatMap (·.links)).findSome? fun link =>
      link.defendingEquipmentOrigins.findSome? fun (id, origin) =>
        if origin == zone && (s.zone .combatChain).contains id then some id else none

/-- Physical sub-cards under the equipment currently at this slot. -/
def underlyingEquipment (s : GameState) (player : PlayerId) (slot : EquipSlot) : List ObjId :=
  match equippedArmor? s player slot with
  | none => []
  | some host => (physicalSubcards s).filter fun id => (s.obj? id).any (·.subCardOf == some host)

/-- The new sub-card and the materials that were already under the previous permanent. -/
def evoSubcardIds (s : GameState) (oldBase newBase : ObjId) : List ObjId :=
  (physicalSubcards s).filter fun id => id == newBase || (s.obj? id).any (·.subCardOf == some oldBase)

/-- Assign physical sub-cards to their new top-card in order (CR 3.0.14). -/
def rehostSubcards (s : GameState) (cards : List ObjId) (host : ObjId) : GameState :=
  cards.foldl (fun state id => updateSingleObject state id (fun card => { card with subCardOf := some host })) s

/-- Rehosting changes only the physical sub-cards' top-card reference. -/
theorem rehostSubcards_inv (cards : List ObjId) (host : ObjId) {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) :
    let after := rehostSubcards s cards host
    after.WF ∧ after.OwnerOk ∧ after.physIds = s.physIds ∧
    after.config = s.config ∧ after.playRollback = s.playRollback := by
  induction cards generalizing s with
  | nil => exact ⟨hwf, hok, rfl, rfl, rfl⟩
  | cons card cards ih =>
    let attach (object : Object) : Object := { object with subCardOf := some host }
    have ⟨hw, ho, hp, hc, hr⟩ := ih (updateSingleObject_wf hwf card attach)
      (updateSingleObject_ownerOk hok card (f := attach) (fun _ => rfl))
    have hp' := updateSingleObject_physIds s card (f := attach) (fun _ => rfl)
    have fields := updateSingleObject_meta s card attach
    exact ⟨hw, ho, hp.trans hp', hc.trans fields.1, hr.trans fields.2⟩

/-- Rehosting does not change the turn, result, or tournament data. -/
theorem rehostSubcards_ttr (s : GameState) (cards : List ObjId) (host : ObjId) :
    let after := rehostSubcards s cards host
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  induction cards generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons card cards ih =>
    let attach (object : Object) : Object := { object with subCardOf := some host }
    have h := ih (updateSingleObject s card attach)
    unfold rehostSubcards
    simp only [List.foldl_cons]
    unfold updateSingleObject at h ⊢
    cases lookup : s.objects[card.n]? <;> simp only [lookup] at h ⊢ <;> exact h

/-- Find the base and its original zone and owner at the time the Evo resolves. -/
def eligibleEvoBase? (s : GameState) (player : PlayerId) (slot : EquipSlot) :
    Option (ObjId × Zone × PlayerId) := do
  let base ← equippedArmor? s player slot
  let object ← s.obj? base
  let chars ← s.characteristics base
  if object.faceDown || !chars.types.contains .equipment || !chars.subtypes.contains .base ||
      chars.controller != player then none else return (base, ← s.locate base, object.owner)

/-- The empty armor slot a matching Proto can enter from this player's inventory (CR 8.5.41c). -/
def protoInventorySlot? (s : GameState) (player : PlayerId) (id : ObjId) : Option Zone := do
  if s.locate id != some (.player player .inventory) then none else
    let card ← s.cardDefOf? id
    let slot ← card.equipSlot?
    if card.front.hasType .equipment && card.front.hasSubtype .base &&
        (card.front.name.splitOn "Proto").length > 1 && (equippedArmor? s player slot).isNone then
      some (equipSlotZone player slot)
    else none

/-- Public Evo permanents controlled by a player, including equipment currently defending. -/
def controlledEvoPermanents (s : GameState) (player : PlayerId) : List ObjId :=
  let filter : CardFilter := { subtypes := [.evo] }
  let defending := (s.equippedCardIds player).filter fun id =>
    (s.obj? id).any (!·.faceDown) && (s.characteristics id).any fun chars =>
      chars.controller == player && chars.subtypes.contains .evo
  (controlledPermanentsMatching s player filter ++ defending).eraseDups

/-- Transform the equipped Base into the Evo and put the Base and its materials under it (CR 8.5.36). -/
def equipEvo (s : GameState) (player : PlayerId) (evo : ObjId) (slot : EquipSlot) :
    Option (GameState × ObjId × List Event) :=
  match s.locate evo, s.cardDefOf? evo, eligibleEvoBase? s player slot with
  | some origin, some next, some (base, baseOrigin, owner) =>
    if next.isEvoDeckEquipment && next.equipSlot? == some slot then
      let subcards := Zone.player owner .subcards
      let destination := equipSlotZone player slot
      match moveObj s base subcards .top false with
      | none => none
      | some (transformed, newBase) =>
        match moveObj transformed evo destination .top (s.equipmentEquipsFaceDown evo) with
        | none => none
        | some (equipped, newEvo) =>
          let installed := updateSingleObject equipped newEvo
            (installEquipmentObject player (s.equipmentEquipsFaceDown evo))
          some (rehostSubcards installed (evoSubcardIds installed base newBase) newEvo, newEvo,
            [.moved base newBase baseOrigin subcards, .moved evo newEvo origin destination,
              .transformedCard base newEvo])
    else none
  | _, _, _ => none

/-- Transforming a Base preserves physical identities and structural state invariants. -/
theorem equipEvo_inv {s s' : GameState} {p : PlayerId} {evo newEvo : ObjId} {slot : EquipSlot}
    {events : List Event} (hwf : s.WF) (hok : s.OwnerOk)
    (h : equipEvo s p evo slot = some (s', newEvo, events)) :
    s'.WF ∧ s'.OwnerOk ∧ s'.physIds.Perm s.physIds ∧
    s'.config = s.config ∧ s'.playRollback = s.playRollback := by
  unfold equipEvo at h
  split at h
  · rename_i origin next base baseOrigin owner hOrigin hCard hEligible
    split at h
    · dsimp only at h
      split at h
      · cases h
      · rename_i transformed newBase hBase
        try dsimp only at h
        split at h
        · cases h
        · rename_i equipped newEvo hEvo
          try dsimp only at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          let control := installEquipmentObject p (s.equipmentEquipsFaceDown evo)
          let installed := updateSingleObject equipped newEvo control
          have wfBase := moveObj_wf hwf hBase
          have wfEvo := moveObj_wf wfBase hEvo
          have ownEvo := moveObj_ownerOk wfBase (moveObj_ownerOk hwf hok hBase) hEvo
          have hChange := updateSingleObject_meta equipped newEvo control
          have hIdentity := updateSingleObject_physIds equipped newEvo (f := control) (fun _ => rfl)
          have hMetaBase := moveObj_config_rollback hBase
          have hMetaEvo := moveObj_config_rollback hEvo
          have ⟨hw, ho, hp, hc, hr⟩ := rehostSubcards_inv (evoSubcardIds installed base newBase) newEvo
            (updateSingleObject_wf wfEvo newEvo control)
            (updateSingleObject_ownerOk ownEvo newEvo (f := control) (fun _ => rfl))
          refine ⟨hw, ho, ?_, hc.trans (hChange.1.trans (hMetaEvo.1.trans hMetaBase.1)),
            hr.trans (hChange.2.trans (hMetaEvo.2.trans hMetaBase.2))⟩
          rw [hp, hIdentity]
          exact (moveObj_physIds wfBase hEvo).trans (moveObj_physIds hwf hBase)
    · cases h
  · cases h

/-- Transforming a Base preserves turn, tournament, and result. -/
theorem equipEvo_ttr {s s' : GameState} {p : PlayerId} {evo newEvo : ObjId} {slot : EquipSlot}
    {events : List Event} (h : equipEvo s p evo slot = some (s', newEvo, events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold equipEvo at h
  split at h
  · rename_i origin next base baseOrigin owner hOrigin hCard hEligible
    split at h
    · dsimp only at h
      split at h
      · cases h
      · rename_i transformed newBase hBase
        try dsimp only at h
        split at h
        · cases h
        · rename_i equipped newEvo hEvo
          try dsimp only at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          let control := installEquipmentObject p (s.equipmentEquipsFaceDown evo)
          let installed := updateSingleObject equipped newEvo control
          have hControl : installed.turn = equipped.turn ∧ installed.tournament = equipped.tournament ∧
              installed.result = equipped.result := by
            unfold installed updateSingleObject
            cases equipped.objects[newEvo.n]? <;> exact ⟨rfl, rfl, rfl⟩
          have hBase := moveObj_ttr_core hBase
          have hEvo := moveObj_ttr_core hEvo
          have hMaterial := rehostSubcards_ttr installed (evoSubcardIds installed base newBase) newEvo
          exact ⟨hMaterial.1.trans (hControl.1.trans (hEvo.1.trans hBase.1)),
            hMaterial.2.1.trans (hControl.2.1.trans (hEvo.2.1.trans hBase.2.1)),
            hMaterial.2.2.trans (hControl.2.2.trans (hEvo.2.2.trans hBase.2.2))⟩
    · cases h
  · cases h

/-- Whether a weapon zone currently holds a two-handed weapon (CR 3.16). -/
def GameState.hasTwoHandedEquipped (s : GameState) (p : PlayerId) : Bool :=
  (s.zone (.player p .weapon)).any fun wid =>
    match s.cardDefOf? wid with
    | some c => c.isTwoHanded
    | none => false

/-- Whether this card can occupy a weapon zone with the player's installed loadout. -/
def GameState.canEquipInWeaponZone (s : GameState) (p : PlayerId) (card : CardDef) : Bool :=
  s.allowsWeaponEquip (.player p .weapon) (some card) &&
  ((s.zone (.player p .weapon)).mapM s.cardDefOf?).any fun equipped =>
    weaponZoneCardsFit (card :: equipped) (s.weaponZoneCapacity p)

/-- Find an empty armor or weapon zone for an equipment card in its owner's graveyard. -/
def returningEquipmentZone? (s : GameState) (p : PlayerId) (source : ObjId) : Option Zone := do
  if s.locate source != some (.player p .graveyard) then none else
    let card ← s.cardDefOf? source
    match card.equipSlot? with
    | some slot =>
      let zone := equipSlotZone p slot
      if (s.zone zone).isEmpty then some zone else none
    | none =>
      let hands := Zone.player p .weapon
      if card.isEquipment && s.canEquipInWeaponZone p card then some hands
      else none

/-- Find the slot used when gaining or returning an equipped permanent. -/
def permanentControlDestination (s : GameState) (receiving : PlayerId) (id : ObjId)
    (instruction : PermanentControl) : Zone :=
  let equipped := match instruction with
    | .stealUntilActionPhaseEnd .. =>
      (s.locate id).any fun | .player _ .weapon => true | _ => false
    | .returnAfterActionPhase _ _ _ wasEquipped => wasEquipped
    | _ => false
  .player receiving (if equipped && (s.cardDefOf? id).any (s.canEquipInWeaponZone receiving)
    then .weapon else .permanent)

/-- Explore each distinct intermediate state of one controller's token-count replacements. -/
def multiKindTokenOrderingStates : Nat →
    List (List (List (CardId × Nat)) × Nat × List (CardId × Nat)) →
    List (List (List (CardId × Nat)) × Nat × List (CardId × Nat))
  | 0, states => states
  | fuel + 1, states =>
    let next := states.flatMap fun (increases, reductions, counts) =>
      if counts.all (·.2 == 0) then [([], 0, counts)] else
      if reductions == 0 then
        [([], 0, counts.map fun (card, count) =>
          let bonus := (increases.map fun increase => (increase.lookup card).getD 0).sum
          (card, applyTokenCountReplacements count bonus 0 0))]
      else if increases.isEmpty then
        [([], 0, counts.map fun (card, count) => (card, count - reductions))]
      else
        let reduced := (increases, reductions - 1, counts.map fun (card, count) => (card, count - 1))
        let increased := increases.eraseDups.map fun increase =>
          let counts := counts.map fun (card, count) =>
            (card, applyTokenCountReplacements count ((increase.lookup card).getD 0) 0 0)
          (increases.erase increase, reductions, counts)
        increased ++ [reduced]
    multiKindTokenOrderingStates fuel next.eraseDups

/-- Compile independent multi-kind effects into choices for their respective controllers. -/
def multiKindTokenReplacementGroups (finish : List (CardId × Nat) → Effect) :
    List (PlayerId × List (List (CardId × Nat)) × Nat) → List (CardId × Nat) → Effect
  | [], counts => finish counts
  | (player, increases, reduce) :: rest, counts =>
    let outcomes := if counts.length ≤ 1 then
      let added := (increases.map fun effect => (effect.map Prod.snd).sum).sum
      ((List.range (reduce + 1)).map (fun early => counts.map fun (card, count) =>
        (card, applyTokenCountReplacements count added early reduce))).eraseDups
      else (multiKindTokenOrderingStates (increases.length + reduce) [(increases, reduce, counts)]).map (·.2.2)
    let choices := (outcomes.map (multiKindTokenReplacementGroups finish rest)).eraseDups
    match choices with
    | [] => finish counts
    | [only] => only
    | _ => .chooseOneL choices (.seated player)

/-- Compile the selected prize into ordinary effects for its winning player. -/
def wagerPrizeEffect (s : GameState) (source : ObjId) (ctrl winner other : PlayerId) : WagerPrize → Effect
  | .tokens cards =>
    let reduces := effectFromActionCard s source s.pending
    let addition := s.activeEffects.filterMap fun effect =>
      if effect.waitsForNextTurn then none else
      match effect.op with
      | .wagerTokenBonus amount =>
        if amount == 0 then none else some (effect.controller, effect.powerGainKey, amount)
      | _ => none
    let repeaters := if reduces then activeActionCardTokenReducers s else []
    let original := cards.eraseDups.map fun card => (card, cards.count card)
    let proposals := original.map fun (card, count) => (card, tokenCreationProposalEntries s winner card count (some winner))
    if repeaters.isEmpty || (addition.isEmpty && proposals.all (fun (_, _, increases) => increases.isEmpty)) then
      let increase := (addition.map (·.2.2)).sum
      .seqL (original.map fun (card, count) => .prim (.createToken (.seated winner) card (count + increase)))
    else
      let counts := proposals.map fun (card, count, _) => (card, count)
      let finish (settled : List (CardId × Nat)) :=
        Effect.seqL (settled.map fun (card, count) =>
          let commit (cranked : Nat) := Effect.prim (.finishTokenEntry winner card count cranked (recipient := some winner))
          if count == 0 || !tokenCanCrank s winner card then commit 0
          else Effect.chooseOneL ((List.range (count + 1)).map commit) (.seated winner))
      let additions : List (PlayerId × ContinuousPowerGainKey × CardId × Nat) :=
        proposals.flatMap fun (card, _, increases) =>
          (addition ++ increases).map fun (player, key, amount) => (player, key, card, amount)
      let players := ((additions.map Prod.fst) ++ repeaters).eraseDups
      let ordered (first : PlayerId) :=
        let seats := (rotateTurnOrderFrom s.turnOrder first).filter players.contains
        let groups := ((first :: seats) ++ players).eraseDups.map fun player =>
          let owned := additions.filter (·.1 == player)
          let keys := (owned.map (·.2.1)).eraseDups
          let vectors := keys.map fun key => owned.filterMap fun (_, exact, card, amount) =>
            if key == exact then some (card, amount) else none
          (player, vectors, repeaters.count player)
        multiKindTokenReplacementGroups finish groups counts
      let choices := (players.map ordered).eraseDups
      match choices with
      | [] => finish counts
      | [only] => only
      | _ => .chooseOneL choices (.seated (s.active.getD ctrl))
  | .draw => .prim (.draw (.seated winner) (.const 1))
  | .drawAndOtherDiscards =>
    .seqL [.prim (.draw (.seated winner) (.const 1)),
      .prim (.discardChoice (.seated other) .any (.const 1))]
  | .loseLife amount => .prim (.loseLife (.seated winner) (.const amount))
  | .discard => .prim (.discardChoice (.seated winner) .any (.const 1))
  | .destroyOwnArsenal => .prim (.destroyOneArsenal (.seated winner))
  | .nextEndPhaseIntellect => .grant (.hero (.seated winner)) (.addIntellect 1) .nextEndPhase
  | .equipFromGraveyard =>
    let choices := (s.zone (.player winner .graveyard)).filter fun id =>
      (s.obj? id).any (!·.faceDown) && (s.characteristics id).any (·.types.contains .equipment) &&
        (returningEquipmentZone? s winner id).isSome
    if choices.isEmpty then .nop
    else .chooseOneL
      (.nop :: choices.map fun id => .prim (.equipFromGraveyard (.declared id)))
  | .takeAllGold =>
    let gold : CardFilter := { CardFilter.gold with types := [.token] }
    .seqL ((transferablePermanents s other gold).map fun id =>
      .prim (.permanentControl (.transfer (.seated other) (.seated winner) gold false (some id))))

/-- Check whether this exact public object is still an awakenable Figment controlled by this hero. -/
def canAwakenFigment (s : GameState) (player : PlayerId) (id : ObjId) : Bool :=
  (s.locate id).any Zone.isArena &&
    (s.obj? id).any (fun obj => obj.kind.isCard && !obj.faceDown && obj.faceState == .front) &&
    (s.characteristics id).any (fun card => card.controller == player && card.subtypes.contains .figment) &&
    (s.cardDefOf? id).any (·.back.isSome)

/-- Flip a Figment without changing its physical object or counters. -/
def awakenFigment (object : Object) : Object :=
  { object with faceState := .back, life := none }

/-- Match public materials controlled by the resolver, including physical cards and tokens. -/
def transformationChoices (s : GameState) (player : PlayerId) (filter : CardFilter) : List ObjId :=
  (permanentDestructionChoices s player filter).filter fun id =>
    (s.obj? id).any fun object => object.kind.isCard || match object.kind with
      | .token _ => true
      | _ => false

/-- One public candidate group for each printed material requirement. -/
def constructMaterialGroups (s : GameState) (player : PlayerId)
    (requirements : List (CardFilter × Nat)) : List (List ObjId × Nat) :=
  requirements.map fun (filter, count) => ((transformationChoices s player filter).eraseDups, count)

/-- Add the token part of the transformation's material to the new top-card. -/
def retainTransformationTokens (material target : Object) : Object :=
  let tokens := match material.kind with
    | .token card => card :: material.tokenMaterials
    | _ => material.tokenMaterials
  { target with tokenMaterials := tokens ++ target.tokenMaterials }

/-- Whether this object is a token that can be kept as a construct material. -/
def ObjectKind.isTokenMaterial : ObjectKind → Bool
  | .token _ => true
  | _ => false

/-- Put the chosen material and its underlying sub-cards under the new permanent. -/
def attachTransformationMaterial (s : GameState) (material host : ObjId)
    (keepTokens : Bool := false) : Option (GameState × List Event) :=
  match s.obj? material, s.locate material with
  | some object, some origin =>
    if keepTokens && object.kind.isTokenMaterial then
      -- Construct materials remain individual sub-cards, including Hyper Driver tokens.
      let destination := Zone.player object.owner .subcards
      match moveObj s material destination .top false with
      | none => none
      | some (moved, subcard) =>
        some (rehostSubcards moved (evoSubcardIds moved material subcard) host,
          [.moved material subcard origin destination])
    else
      let installed := updateSingleObject s host (retainTransformationTokens object)
      match object.kind with
      | .token _ =>
        let children := (physicalSubcards installed).filter fun id =>
          (installed.obj? id).any (·.subCardOf == some material)
        some (removeNonPhysObj (rehostSubcards installed children host) material, [.transformedToken material host])
      | _ =>
        if !object.kind.isCard then none else
        let destination := Zone.player object.owner .subcards
        match moveObj installed material destination .top false with
        | none => none
        | some (moved, subcard) =>
          some (rehostSubcards moved (evoSubcardIds moved material subcard) host,
            [.moved material subcard origin destination])
  | _, _ => none

/-- Attach all selected materials atomically, carrying each material's sub-cards with it. -/
def attachTransformationMaterials (host : ObjId) :
    List ObjId → GameState → (keepTokens : Bool := false) → Option (GameState × List Event)
  | [], s, _ => some (s, [])
  | id :: remaining, s, keepTokens => do
    let (attached, first) ← attachTransformationMaterial s id host keepTokens
    let (finished, rest) ← attachTransformationMaterials host remaining attached keepTokens
    some (finished, first ++ rest)

/-- Resolve a construct atomically, leaving every object in place if a material cannot move. -/
def performConstructTransformation (s : GameState) (player : PlayerId) (layer : ObjId)
    (requirements : List (CardFilter × Nat)) : Option (GameState × List Event) := do
  let card ← s.cardDefOf? layer
  let info ← s.layerMeta.get? layer.n
  let selected := info.playControlledTargets
  let groups := constructMaterialGroups s player requirements
  if s.locate layer != some .stack || !card.front.hasSubtype .construct || card.back.isNone ||
      !decide selected.Nodup || !completeGroupedSelection (groupedMaterialSlots groups) selected selected then none else
  let destination := Zone.player player .permanent
  let (entered, host) ← moveObj s layer destination .top false
  let (attached, events) ← attachTransformationMaterials host selected entered true
  return (attached, events ++ [.moved layer host .stack destination])

/-- The Hyper Drivers controlled in the arena or on the stack (CR 1.3.1). -/
def evoBreakerDrivers (s : GameState) (controller : PlayerId) (source : ObjId) : List ObjId :=
  let driver : CardFilter := { nameIn := ["Hyper Driver"] }
  let pending := (s.zone .stack).filter fun id =>
    (s.characteristics id).any (·.controller == controller) &&
      (s.obj? id).any (fun object => !object.faceDown && object.kind.cardId?.isSome) &&
      (s.characteristics id).any (fun chars => chars.name == "Hyper Driver" || chars.names.contains "Hyper Driver")
  (controlledPermanentsMatching s controller driver ++ pending).eraseDups.filter (· != source)

/-- The available physical and token sub-cards under the specified top-card. -/
def evoSubcards (s : GameState) (source : ObjId) : List EvoMaterial :=
  let physical := (physicalSubcards s).filter fun id => (s.obj? id).any fun card =>
    card.kind.isCard && card.subCardOf == some source
  let tokens := (s.obj? source).map (·.tokenMaterials.length) |>.getD 0
  physical.map .physical ++ (List.range tokens).map .token

/-- Count printed matching physical and token cards currently under this exact top-card. -/
def matchingSubcardCount (s : GameState) (host : ObjId) (filter : CardFilter) : Nat :=
  let physical := (physicalSubcards s).countP fun id =>
    (s.obj? id).any (·.subCardOf == some host) &&
      (s.objectFace? id).any (cardFaceMatches filter)
  let tokens := ((s.obj? host).map (·.tokenMaterials)).getD []
  physical + tokens.countP (fun id => (s.cards.find? id).any (cardFaceMatches filter ∘ CardDef.front))

/-- The effect that follows successfully destroying an Evo's sub-card. -/
def evoMaterialReward : EvoMaterialReward → Effect
  | .shuffleAttacks => .prim (.shufflePublicCards (.selectedFrom .banished 2) .attackAction)
  | .resources => .prim (.gainResource .controller (.const 2))
  | .attackPower attack =>
    (attack.map fun id => Effect.grant (.paidAttack id) (.addPower (.const 2)) .thisChainLink).getD .nop
  | .quicken => .prim (.createToken .controller ⟨"WTR_225"⟩ 1)
  | .gainLowCostItem previous (.declared target) => .prim (.permanentControl (.gainLowCostItem previous target))
  | .gainLowCostItem _ _ => .nop

/-- The current hero, a controlled equipped weapon, and four controlled equipped Evos. -/
def singularityMaterials? (s : GameState) (player : PlayerId) (weapon : ObjId) : Option (List ObjId) := do
  let hero ← s.heroTargetObject? player
  let evos := (s.equippedCardIds player).filter fun id =>
    (s.obj? id).any (!·.faceDown) && (s.characteristics id).any fun chars =>
      chars.controller == player && chars.subtypes.contains .evo
  let materials := [hero, weapon] ++ evos
  if evos.length == 4 && (controlledWeapons s player).contains weapon && decide materials.Nodup
    then some materials else none

/-- The physical cards underneath the objects transformed along with them. -/
def singularitySubcards (s : GameState) (materials : List ObjId) : List ObjId :=
  (physicalSubcards s).filter fun id =>
    (s.obj? id).any (fun object => object.subCardOf.any materials.contains)

/-- Represent already-existing token materials in the new hero's soul after transformation. -/
def putSoulTokenMaterials (player : PlayerId) : List CardId → GameState → GameState
  | [], s => s
  | token :: rest, s => putSoulTokenMaterials player rest (createTokens s player token 1 (zone := .soul))

/-- Turn the back face into the new hero at the life total carried over from the old hero. -/
def installDemiHero (player : PlayerId) (startingLife : Int) (object : Object) : Object :=
  { object with faceState := .back, controller := player, life := none, demiHeroBaseLife := some startingLife }

/-- The original hero and printed life of the selected demi-hero face. -/
def inventoryDemiHeroPlan? (s : GameState) (player : PlayerId) (source : ObjId)
    (backFace : Bool) : Option (ObjId × Zone × CardId × Int) := do
  if !(s.zone (.player player .inventory)).contains source then none else
    let prior ← s.heroTargetObject? player
    let priorZone ← s.locate prior
    let card ← s.baseCardDefOf? source
    let face ← if backFace then card.back else some card.front
    if !face.types.contains .demiHero then none else
      face.life.map fun life => (prior, priorZone, card.id, life)

/-- Move a real demi-hero card into the hero zone as a new object with its printed life. -/
def replaceHeroFromInventory (s : GameState) (player : PlayerId) (source : ObjId)
    (backFace : Bool) : Option (GameState × List Event) :=
  match inventoryDemiHeroPlan? s player source backFace with
  | none => none
  | some (prior, priorZone, card, life) =>
    let soul := Zone.player player .soul
    let heroZone := Zone.player player .hero
    match moveObj s prior soul .top false with
    | none => none
    | some (departed, oldHero) =>
      match moveObj departed source heroZone .top false with
      | none => none
      | some (entered, hero) =>
        let install (object : Object) := {
          installDemiHero player life object with faceState := if backFace then .back else .front }
        let installed := updateSingleObject entered hero install
        let settled := (installed.setLife player life)
        let moved := [Event.moved prior oldHero priorZone soul,
          Event.moved source hero (.player player .inventory) heroZone, Event.becameDemiHero player hero card]
        some ({ settled with replacedHeroes := insertUnique player settled.replacedHeroes }, moved)

private theorem replaceHeroFromInventory_inv {s after : GameState} {player : PlayerId}
    {source : ObjId} {backFace : Bool} {events : List Event} (hwf : s.WF) (hok : s.OwnerOk)
    (h : replaceHeroFromInventory s player source backFace = some (after, events)) :
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
      after.config = s.config ∧ after.playRollback = s.playRollback := by
  unfold replaceHeroFromInventory at h
  split at h
  · cases h
  · rename_i prior priorZone card life _
    dsimp only at h
    split at h
    · cases h
    · rename_i departed oldHero leaving
      split at h
      · cases h
      · rename_i entered hero arriving
        have state := congrArg Prod.fst (Option.some.inj h)
        dsimp only at state
        subst after
        let install (object : Object) := {
          installDemiHero player life object with faceState := if backFace then .back else .front }
        have hwDeparted := moveObj_wf hwf leaving
        have hoDeparted := moveObj_ownerOk hwf hok leaving
        have hwEntered := moveObj_wf hwDeparted arriving
        have hoEntered := moveObj_ownerOk hwDeparted hoDeparted arriving
        have hw := updateSingleObject_wf hwEntered hero install
        have ho := updateSingleObject_ownerOk hoEntered hero (f := install) (fun _ => rfl)
        have ids := updateSingleObject_physIds entered hero (f := install) (fun _ => rfl)
        have props := updateSingleObject_meta entered hero install
        have left := moveObj_config_rollback leaving
        have arrived := moveObj_config_rollback arriving
        exact ⟨GameState.WF.congr hw rfl rfl rfl rfl, GameState.OwnerOk.congr ho rfl rfl,
          (List.Perm.of_eq ids).trans ((moveObj_physIds hwDeparted arriving).trans (moveObj_physIds hwf leaving)),
          props.1.trans (arrived.1.trans left.1), props.2.trans (arrived.2.trans left.2)⟩

private theorem replaceHeroFromInventory_ttr {s after : GameState} {player : PlayerId}
    {source : ObjId} {backFace : Bool} {events : List Event}
    (h : replaceHeroFromInventory s player source backFace = some (after, events)) :
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  unfold replaceHeroFromInventory at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · rename_i departed oldHero leaving
      split at h
      · cases h
      · rename_i entered hero arriving
        have state := congrArg Prod.fst (Option.some.inj h)
        dsimp only at state
        subst after
        obtain ⟨lt, ltn, lr⟩ := moveObj_ttr_core leaving
        obtain ⟨arrivedTurn, arrivedTournament, arrivedResult⟩ := moveObj_ttr_core arriving
        have unchanged (install : Object → Object) :
            let settled := updateSingleObject entered hero install
            settled.turn = entered.turn ∧ settled.tournament = entered.tournament ∧
              settled.result = entered.result := by
          unfold updateSingleObject
          split <;> exact ⟨rfl, rfl, rfl⟩
        obtain ⟨ht, htn, hr⟩ := unchanged (fun object => {
          installDemiHero player _ object with faceState := if backFace then .back else .front })
        exact ⟨ht.trans (arrivedTurn.trans lt), htn.trans (arrivedTournament.trans ltn),
          hr.trans (arrivedResult.trans lr)⟩

/-- Resolve the transformation as one rule event, moving all of its material into the soul. -/
def formMechropotent (s : GameState) (player : PlayerId) (source weapon : ObjId) :
    Option (GameState × List Event) :=
  match singularityMaterials? s player weapon with
  | none => none
  | some materials =>
    let hero := Zone.player player .hero
    let soul := Zone.player player .soul
    let physical := materials ++ singularitySubcards s materials
    let tokens := materials.flatMap fun id => ((s.obj? id).map (·.tokenMaterials)).getD []
    let collected := moveManyObjs s physical soul .top false
    if collected.2.countP (fun | .moved _ _ _ destination => destination == soul | _ => false) != physical.length then none else
    match moveObj collected.1 source hero .top false with
    | none => none
    | some (entered, id) =>
      let installed := updateSingleObject entered id (installDemiHero player (s.lifeOf player))
      let finished := putSoulTokenMaterials player tokens installed
      let transformed := materials.map (Event.transformedCard · id)
      some ({ finished with replacedHeroes := insertUnique player finished.replacedHeroes },
        .moved source id .stack hero :: collected.2 ++ transformed)

private theorem putSoulTokenMaterials_inv (player : PlayerId) (tokens : List CardId)
    {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    let after := putSoulTokenMaterials player tokens s
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
      after.config = s.config ∧ after.playRollback = s.playRollback := by
  induction tokens generalizing s with
  | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | cons token tokens ih =>
    obtain ⟨hw, ho, hp, hc, hr⟩ :=
      ih (createTokens_wf player token 1 hwf (zone := .soul))
        (createTokens_ownerOk player token 1 hwf hok (zone := .soul))
    have fields := createTokens_meta player token 1 s (zone := .soul)
    exact ⟨hw, ho, hp.trans (createTokens_physIds player token 1 hwf (zone := .soul)),
      hc.trans fields.1, hr.trans fields.2⟩

private theorem formMechropotent_inv {s after : GameState} {player : PlayerId} {source weapon : ObjId}
    {events : List Event} (hwf : s.WF) (hok : s.OwnerOk)
    (h : formMechropotent s player source weapon = some (after, events)) :
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧
      after.config = s.config ∧ after.playRollback = s.playRollback := by
  unfold formMechropotent at h
  split at h
  · cases h
  · rename_i materials _
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i entered host move
        have state := congrArg Prod.fst (Option.some.inj h)
        dsimp only at state
        subst after
        let physical := materials ++ singularitySubcards s materials
        obtain ⟨hwg, hog, hpg, hcg, hrg⟩ :=
          moveManyObjs_inv (.player player .soul) .top false physical hwf hok
        let install := installDemiHero player (s.lifeOf player)
        have fields := moveObj_config_rollback move
        have props := updateSingleObject_meta entered host install
        have identity := updateSingleObject_physIds entered host (f := install) (fun _ => rfl)
        have hw := moveObj_wf hwg move
        have ho := moveObj_ownerOk hwg hog move
        let tokens := materials.flatMap fun id => ((s.obj? id).map (·.tokenMaterials)).getD []
        obtain ⟨hwt, hot, hpt, hct, hrt⟩ := putSoulTokenMaterials_inv player tokens
          (updateSingleObject_wf hw host install) (updateSingleObject_ownerOk ho host (f := install) (fun _ => rfl))
        exact ⟨GameState.WF.congr hwt rfl rfl rfl rfl, GameState.OwnerOk.congr hot rfl rfl,
          hpt.trans ((List.Perm.of_eq identity).trans ((moveObj_physIds hwg move).trans hpg)),
          hct.trans (props.1.trans (fields.1.trans hcg)), hrt.trans (props.2.trans (fields.2.trans hrg))⟩

/-- Transform the selected material into a token, retaining it underneath the new permanent. -/
def performTokenTransformation (s : GameState) (player : PlayerId) (id : ObjId)
    (filter : CardFilter) (result : CardId) : Option (GameState × ObjId × Nat × List Event) :=
  let total := tokenCreationCount s player result 1 (some player)
  if total == 0 || !(transformationChoices s player filter).contains id then none else
  match addObject s (.player player .permanent) (enteringToken s player result false) with
  | none => none
  | some (entered, host) =>
    match attachTransformationMaterial entered id host with
    | none => none
    | some (attached, events) =>
      some (createTokens attached player result (total - 1), host, total, events)

/-- Resolve an invocation using its own physical card as the transformed permanent. -/
def performInvocationTransformation (s : GameState) (player : PlayerId) (invocation material : ObjId)
    (filter : CardFilter) : Option (GameState × List Event) :=
  match s.cardDefOf? invocation with
  | none => none
  | some card =>
    if s.locate invocation != some .stack || !card.front.hasSubtype .invocation ||
        card.back.isNone || !(transformationChoices s player filter).contains material then none else
    let destination := Zone.player player .permanent
    match moveObj s invocation destination .top false with
    | none => none
    | some (entered, host) =>
      match attachTransformationMaterial entered material host with
      | none => none
      | some (attached, events) =>
        some (attached, events ++ [.moved invocation host .stack destination])

private theorem addObject_transformationFields {s s' : GameState} {zone : Zone} {object : Object}
    {position : Pos} {id : ObjId} (h : addObject s zone object position = some (s', id)) :
    s'.config = s.config ∧ s'.playRollback = s.playRollback ∧ s'.turn = s.turn ∧
      s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold addObject at h
  split at h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

private theorem attachTransformationMaterial_inv {s s' : GameState} {material host : ObjId}
    {events : List Event} {keepTokens : Bool} (hwf : s.WF) (hok : s.OwnerOk)
    (h : attachTransformationMaterial s material host keepTokens = some (s', events)) :
    s'.WF ∧ s'.OwnerOk ∧ s'.physIds.Perm s.physIds ∧
      s'.config = s.config ∧ s'.playRollback = s.playRollback := by
  unfold attachTransformationMaterial at h
  split at h
  · rename_i object origin hObject hOrigin
    dsimp only at h
    split at h
    · split at h
      · cases h
      · rename_i moved subcard movement
        have hs := congrArg Prod.fst (Option.some.inj h)
        dsimp only at hs
        subst s'
        have metadata := moveObj_config_rollback movement
        have roots := rehostSubcards_inv (evoSubcardIds moved material subcard) host
          (moveObj_wf hwf movement) (moveObj_ownerOk hwf hok movement)
        exact ⟨roots.1, roots.2.1,
          (List.Perm.of_eq roots.2.2.1).trans (moveObj_physIds hwf movement),
          roots.2.2.2.1.trans metadata.1, roots.2.2.2.2.trans metadata.2⟩
    · let retain := retainTransformationTokens object
      let installed := updateSingleObject s host retain
      have hw := updateSingleObject_wf hwf host retain
      have ho := updateSingleObject_ownerOk hok host (f := retain) (fun _ => rfl)
      have hp := updateSingleObject_physIds s host (f := retain) (fun _ => rfl)
      have hmeta := updateSingleObject_meta s host retain
      split at h
      · have hs := congrArg Prod.fst (Option.some.inj h)
        dsimp only at hs
        subst s'
        let children := (physicalSubcards installed).filter fun id =>
          (installed.obj? id).any (·.subCardOf == some material)
        let rehosted := rehostSubcards installed children host
        have hroots := rehostSubcards_inv children host hw ho
        have hm := removeNonPhysObj_meta rehosted material
        exact ⟨removeNonPhysObj_wf hroots.1 material, removeNonPhysObj_ownerOk hroots.2.1 material,
          (removeNonPhysObj_physIds hroots.1 material).trans (List.Perm.of_eq (hroots.2.2.1.trans hp)),
          hm.1.trans (hroots.2.2.2.1.trans hmeta.1), hm.2.trans (hroots.2.2.2.2.trans hmeta.2)⟩
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i moved subcard hm
            have hs := congrArg Prod.fst (Option.some.inj h)
            dsimp only at hs
            subst s'
            have movedMeta := moveObj_config_rollback hm
            have hroots := rehostSubcards_inv (evoSubcardIds moved material subcard) host
              (moveObj_wf hw hm) (moveObj_ownerOk hw ho hm)
            exact ⟨hroots.1, hroots.2.1,
              (List.Perm.of_eq hroots.2.2.1).trans ((moveObj_physIds hw hm).trans (List.Perm.of_eq hp)),
              hroots.2.2.2.1.trans (movedMeta.1.trans hmeta.1),
              hroots.2.2.2.2.trans (movedMeta.2.trans hmeta.2)⟩
  · cases h

private theorem attachTransformationMaterials_inv (host : ObjId) (materials : List ObjId)
    {s s' : GameState} {events : List Event} {keepTokens : Bool} (hwf : s.WF) (hok : s.OwnerOk)
    (h : attachTransformationMaterials host materials s keepTokens = some (s', events)) :
    s'.WF ∧ s'.OwnerOk ∧ s'.physIds.Perm s.physIds ∧
      s'.config = s.config ∧ s'.playRollback = s.playRollback := by
  induction materials generalizing s s' events with
  | nil =>
    cases h
    exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | cons material materials ih =>
    simp only [attachTransformationMaterials] at h
    obtain ⟨⟨attached, first⟩, hfirst, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨finished, rest⟩, hrest, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨hw₁, ho₁, hp₁, hc₁, hr₁⟩ := attachTransformationMaterial_inv hwf hok hfirst
    obtain ⟨hw₂, ho₂, hp₂, hc₂, hr₂⟩ := ih hw₁ ho₁ hrest
    exact ⟨hw₂, ho₂, hp₂.trans hp₁, hc₂.trans hc₁, hr₂.trans hr₁⟩

private theorem performConstructTransformation_inv {s s' : GameState} {player : PlayerId} {layer : ObjId}
    {requirements : List (CardFilter × Nat)} {events : List Event} (hwf : s.WF) (hok : s.OwnerOk)
    (run : performConstructTransformation s player layer requirements = some (s', events)) :
    s'.WF ∧ s'.OwnerOk ∧ s'.physIds.Perm s.physIds ∧
      s'.config = s.config ∧ s'.playRollback = s.playRollback := by
  unfold performConstructTransformation at run
  obtain ⟨card, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨info, _, run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  split at run
  · cases run
  · obtain ⟨⟨entered, host⟩, movement, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨attached, transformed⟩, materials, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj run)
    have moved := moveObj_config_rollback movement
    have result := attachTransformationMaterials_inv host info.playControlledTargets (moveObj_wf hwf movement)
      (moveObj_ownerOk hwf hok movement) materials
    exact ⟨result.1, result.2.1, result.2.2.1.trans (moveObj_physIds hwf movement),
      result.2.2.2.1.trans moved.1, result.2.2.2.2.trans moved.2⟩

private theorem performTokenTransformation_inv {s s' : GameState} {player : PlayerId} {id newId : ObjId}
    {filter : CardFilter} {result : CardId} {count : Nat} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk)
    (h : performTokenTransformation s player id filter result = some (s', newId, count, events)) :
    s'.WF ∧ s'.OwnerOk ∧ s'.physIds.Perm s.physIds ∧
      s'.config = s.config ∧ s'.playRollback = s.playRollback := by
  unfold performTokenTransformation at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i added host hadd
      split at h
      · cases h
      · rename_i attached es ha
        have hstate := congrArg Prod.fst (Option.some.inj h)
        dsimp only at hstate
        subst s'
        let total := tokenCreationCount s player result 1 (some player)
        have hp := addObject_physIds hwf
          (by exact enteringToken_nonphysical s player result false) hadd
        have fields := addObject_transformationFields hadd
        have hAttach := attachTransformationMaterial_inv (addObject_wf hwf hadd)
          (addObject_ownerOk hwf hok hadd) ha
        have created := createTokens_meta player result (total - 1) attached
        exact ⟨createTokens_wf player result _ hAttach.1,
          createTokens_ownerOk player result _ hAttach.1 hAttach.2.1,
          (createTokens_physIds player result _ hAttach.1).trans (hAttach.2.2.1.trans hp),
          created.1.trans (hAttach.2.2.2.1.trans fields.1),
          created.2.trans (hAttach.2.2.2.2.trans fields.2.1)⟩

private theorem performInvocationTransformation_inv {s s' : GameState} {player : PlayerId}
    {invocation material : ObjId} {filter : CardFilter} {events : List Event}
    (hwf : s.WF) (hok : s.OwnerOk)
    (h : performInvocationTransformation s player invocation material filter = some (s', events)) :
    s'.WF ∧ s'.OwnerOk ∧ s'.physIds.Perm s.physIds ∧
      s'.config = s.config ∧ s'.playRollback = s.playRollback := by
  unfold performInvocationTransformation at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · rename_i entered host hm
        split at h
        · cases h
        · rename_i attached es ha
          have hs := congrArg Prod.fst (Option.some.inj h)
          dsimp only at hs
          subst s'
          have hMove := moveObj_config_rollback hm
          have hAttach := attachTransformationMaterial_inv (moveObj_wf hwf hm)
            (moveObj_ownerOk hwf hok hm) ha
          exact ⟨hAttach.1, hAttach.2.1, hAttach.2.2.1.trans (moveObj_physIds hwf hm),
            hAttach.2.2.2.1.trans hMove.1, hAttach.2.2.2.2.trans hMove.2⟩

/-- Whether a layer is eligible to have Go Again under active player restrictions (CR 8.3.5). -/
def layerCanGainGoAgain (s : GameState) (id : ObjId) (p : PlayerId) : Bool :=
  if s.ownedCardGoAgainDenied id || (s.layerMeta.get? id.n).any (·.attackGoAgainForbidden) then false
  else if s.nonAttackActionGoAgainDenied && (s.obj? id).any (·.kind.isCard) &&
      (s.characteristics id).any (fun chars => chars.types.contains .action && !chars.subtypes.contains .attack) then false
  else if (s.afflictionModifiers p).contains .denyAttackGainedGoAgain &&
      ((s.obj? id).any (fun obj => match obj.kind with | .attackProxy _ _ => true | _ => false) ||
        (s.characteristics id).any (·.subtypes.contains .attack)) then false
  else if !s.hasActionPhaseEffect p .cantGainGoAgain then true else
  match (s.obj? id).map Object.kind with
  | some (.attackProxy _ _) => false
  | some (.layer _ _ _ triggered) => triggered
  | _ => !(s.characteristics id).any (fun c => c.types.contains .action)

/-- Whether a current action-phase effect restricts attack action power gains. -/
def actionPhaseRestrictsPower (s : GameState) : Bool :=
  s.active.any (fun player => s.hasActionPhaseEffect player .cantGainAttackActionPower)

/-- Find a power-gain restriction bound to this exact attack instance. -/
def exactPowerGainRestriction (s : GameState) (card : ObjId) : Option ContinuousEffect :=
  s.activeEffects.find? fun effect => effect.target == .obj card && effect.op == .cantGainAttackActionPower

/-- Find any restriction applying to a live attack, including a weapon or ally proxy. -/
def attackPowerRestriction (s : GameState) (card : ObjId) : Option ContinuousEffect :=
  (exactPowerGainRestriction s card).orElse fun _ =>
    let restrictions := s.activeEffects.filterMap fun effect => match effect.target, effect.op with
      | .playerAttacks player, .cantGainAttackActionPower =>
        if effect.waitsForNextTurn then none else some (player, effect)
      | _, _ => none
    if restrictions.isEmpty || !s.isAttackDamageSource card then none else
    let source := match (s.obj? card).map Object.kind with
      | some (.attackProxy source _) => source
      | _ => card
    let controller := ((s.characteristics source).map (·.controller)).or
      ((s.obj? card).map (·.controller))
    (restrictions.find? fun (player, _) => controller == some player).map Prod.snd

/-- Whether this card is restricted from gaining power. -/
def cardPowerGainForbidden (s : GameState) (card : ObjId) : Bool :=
  (attackPowerRestriction s card).isSome ||
    (actionPhaseRestrictsPower s && (s.characteristics card).any (·.powerGainForbidden))

/-- Whether the attack can receive only non-positive power adjustments. -/
def attackPowerGainForbidden (s : GameState) (link : ChainLink) : Bool :=
  link.attack.any (fun id => (attackPowerRestriction s id).isSome) ||
    (actionPhaseRestrictsPower s &&
      match link.attack.bind s.characteristics with
      | some chars => chars.powerGainForbidden
      | none =>
        link.attackLki.types.contains .action && link.attackLki.subtypes.contains .attack &&
          s.hasActionPhaseEffect link.attacker .cantGainAttackActionPower)

/-- Whether an attack action's own and Attack Reaction power gains are restricted. -/
def attackOwnOrReactionPowerForbidden (s : GameState) (link : ChainLink) : Bool :=
  link.attackSource.isNone &&
    match link.attack.bind s.characteristics with
    | some chars => chars.ownOrReactionPowerForbidden
    | none =>
      link.attackLki.types.contains .action && link.attackLki.subtypes.contains .attack &&
        s.activeEffects.any (·.op == .cantGainOwnOrReactionPower)

/-- Record an attack layer's adjustment together with the portion restricted by source. -/
def LayerInfo.addAttackPower (info : LayerInfo) (amount : Int) (ownOrReaction : Bool) : LayerInfo :=
  { info with
    attackPowerBonus := info.attackPowerBonus + amount
    attackPowerGains := info.attackPowerGains + amount.toNat
    attackOwnOrReactionPowerGains := info.attackOwnOrReactionPowerGains +
      (if ownOrReaction then amount.toNat else 0) }

/-- The static power bonuses evaluated against the combat link. -/
def Ability.isConditionalAttackPower : Ability → Bool
  | .static_ none .self_ (.addPowerWithKeyword _ _)
  | .static_ none .self_ (.addPowerPerControlledToken _) => true
  | .static_ (some _) .self_ (.addPower (.const _)) => true
  | _ => false

/-- Read the announced layer's unmodified cost, including any chosen X (CR 2.2.4, 5.1.3). -/
def announcedFace (s : GameState) (layer : ObjId) (face : CardFace) : CardFace :=
  let x := s.declaredCardX layer
  { face with cost := face.cost.map fun cost =>
      { cost with resources := cost.resources + face.xCostFactor * x } }

/-- Read the face used to match a pending attack and whether the attack is a proxy (CR 1.4.3a). -/
def attackLayerFace? (s : GameState) (layerId : ObjId)
    (beforePayment : Bool := false) : Option (CardFace × Bool) :=
  match (s.obj? layerId).map Object.kind with
  | some (.attackProxy source _) => (s.objectFace? source).map fun face => (face, true)
  | some (.card _ _) | some (.createdCard _) => do
    let state := if beforePayment then { s with layerMeta := s.layerMeta.erase layerId.n } else s
    let face ← state.objectFace? layerId
    if face.hasType .action && face.hasSubtype .attack then
      let announced := announcedFace s layerId face
      let supertypes := ((s.characteristics layerId).map (·.supertypes)).getD announced.supertypes
      some ({ announced with supertypes }, false)
    else none
  | _ => none

/-- Exhaust the pending reductions only while a positive gain remains. -/
def reduceIncomingAttackPower (amount : Int) (reductions : List Nat) : Int × List Nat :=
  reductions.foldl (fun (remaining, waiting) reduction =>
    if remaining ≤ 0 then (remaining, waiting ++ [reduction])
    else (max 0 (remaining - Int.ofNat reduction), waiting)) (amount, [])

/-- Apply turn-wide replacements to one attack gain, consuming only the effects that replaced it. -/
def improveAttackPowerEvent (effects : List ContinuousEffect) (delta : Int) :
    List ContinuousEffect × Int :=
  if delta ≤ 0 then (effects, delta) else
    effects.foldr (fun effect (remaining, amount) =>
      match effect.op with
      | .improveAttackPowerGain extra once =>
        if effect.waitsForNextTurn then (effect :: remaining, amount) else
          (if once then remaining else effect :: remaining, amount + Int.ofNat extra)
      | _ => (effect :: remaining, amount)) ([], delta)

/-- Apply printed and turn-wide increases before the pending reductions by default. -/
def increasePowerGain (s : GameState) (target : ObjId) (delta : Int) : List ContinuousEffect × Int :=
  let amount := s.printedPowerGainAdjustment target delta
  if (attackLayerFace? s target).isSome then improveAttackPowerEvent s.activeEffects amount
  else (s.activeEffects, amount)

/-- Model both orders in which opposing controllers can replace the current increase. -/
def attackPowerReplacementResult (s : GameState) (target : ObjId) (link : ChainLink)
    (raw : Int) (reduceFirst : Bool) : List ContinuousEffect × Int × List Nat :=
  if reduceFirst then
    let (remaining, waiting) := reduceIncomingAttackPower raw link.pendingPowerGainReductions
    let (effects, amount) := increasePowerGain s target remaining
    (effects, amount, waiting)
  else
    let (effects, increased) := increasePowerGain s target raw
    let (amount, waiting) := reduceIncomingAttackPower increased link.pendingPowerGainReductions
    (effects, amount, waiting)

/-- Predict whether waiting turn replacements can change a positive attack gain. -/
def activeAttackPowerReplacements (effects : List ContinuousEffect) : List ContinuousEffect :=
  effects.filter fun effect =>
    match effect.op with
    | .improveAttackPowerGain .. => !effect.waitsForNextTurn
    | _ => false

/-- Compute the amount, waiting replacements and extra turn bonus for either order. -/
def continuousAttackPowerReplacementResult (effects : List ContinuousEffect) (link : ChainLink)
    (raw bonus : Int) (reduceFirst : Bool) : List ContinuousEffect × Int × List Nat × Int :=
  if reduceFirst then
    let (remaining, waiting) := reduceIncomingAttackPower raw link.pendingPowerGainReductions
    let printed := if remaining > 0 then remaining + bonus else remaining
    let (effects, amount) := improveAttackPowerEvent effects printed
    (effects, amount, waiting, amount - printed)
  else
    let (effects, increased) := improveAttackPowerEvent effects (raw + bonus)
    let (amount, waiting) := reduceIncomingAttackPower increased link.pendingPowerGainReductions
    (effects, amount, waiting, increased - raw - bonus)

/-- Persist a turn replacement on the corresponding gain until that gain stops applying. -/
def storeContinuousAttackPowerBonus (s : GameState) (attack : ObjId)
    (key : ContinuousPowerGainKey) (amount : Int) : GameState :=
  if amount == 0 then s else
    let stored := (s.continuousPowerGainBonuses.lookup attack).getD []
    let total := (stored.lookup key).getD 0 + amount
    let bonuses := (key, total) :: stored.filter (·.1 != key)
    let other := s.continuousPowerGainBonuses.filter (·.1 != attack)
    { s with continuousPowerGainBonuses := (attack, bonuses) :: other }

/-- Settle a simultaneous or competing continuous increase before the next rules event. -/
def continueContinuousAttackPowerReplacement (s : GameState) (attack : ObjId)
    (link : ChainLink) (gains : List (ContinuousPowerGainKey × Int × Int))
    (firstChosen : Bool := false) (reduceFirst : Option Bool := none) : GameState × ChainLink × List Frame :=
  let link := { link with deferredContinuousPowerGains := [] }
  match gains with
  | [] => (s, link, [])
  | (key, raw, bonus) :: rest =>
    let turnReplacements := activeAttackPowerReplacements s.activeEffects
    if link.pendingPowerGainReductions.isEmpty && turnReplacements.isEmpty then (s, link, []) else
    let next (gains : List (ContinuousPowerGainKey × Int × Int)) (first : Bool) (reduce : Option Bool) :=
      Effect.prim (.heroGroup (.settleContinuousAttackPowerReplacement attack link.linkId gains first reduce))
    let offer (choices : List Effect) :=
      let deferred := gains.map fun (key, raw, bonus) => (key, (raw + bonus).toNat)
      (s, { link with deferredContinuousPowerGains := deferred },
        [Frame.chooseModal link.attacker attack false [] choices s.active])
    let tied := gains.takeWhile (fun gain => gain.1.2.1 == key.2.1)
    let matters := !link.pendingPowerGainReductions.isEmpty || turnReplacements.any fun effect =>
      match effect.op with
      | .improveAttackPowerGain _ once => once
      | _ => false
    if !firstChosen && matters && tied.length > 1 then
      offer (tied.zipIdx.map fun (gain, index) =>
        next (gain :: (gains.take index ++ gains.drop (index + 1))) true none)
    else
      let bonusFirst := continuousAttackPowerReplacementResult s.activeEffects link raw bonus false
      let reductionFirst := continuousAttackPowerReplacementResult s.activeEffects link raw bonus true
      let outcome (result : List ContinuousEffect × Int × List Nat × Int) :=
        (result.1.map (·.id), result.2)
      if reduceFirst.isNone && outcome bonusFirst != outcome reductionFirst then
        offer [next gains true (some false), next gains true (some true)]
      else
        let (effects, amount, waiting, extra) := if reduceFirst.getD false then reductionFirst else bonusFirst
        let applied := link.appliedContinuousPowerReductions
        let reduction := (raw + bonus + extra - amount).toNat
        let applied := if reduction == 0 then applied else
          let total := (applied.lookup key).getD 0 + reduction
          (applied.filter (·.1 != key)) ++ [(key, total)]
        let updated := { link with pendingPowerGainReductions := waiting, appliedContinuousPowerReductions := applied }
        let s := storeContinuousAttackPowerBonus { s with activeEffects := effects } attack key extra
        continueContinuousAttackPowerReplacement s attack updated rest
termination_by gains.length

/-- Resume a decision only while the same attack occupies the same link. -/
def resumeContinuousAttackPowerReplacement (s : GameState) (attack : ObjId) (exactLink : LinkId)
    (gains : List (ContinuousPowerGainKey × Int × Int)) (firstChosen : Bool)
    (reduceFirst : Option Bool) : GameState × List Frame :=
  let decision := s.combat.bind fun chain =>
    chain.activeLink?.filter (fun link => link.linkId == exactLink && link.attack == some attack) |>.map fun link =>
      let (settled, updated, choices) := continueContinuousAttackPowerReplacement s attack link gains firstChosen reduceFirst
      (settled, chain.updateActiveLink (fun _ => updated), choices)
  ({ s with
      activeEffects := (decision.map (·.1.activeEffects)).getD s.activeEffects
      continuousPowerGainBonuses := (decision.map (·.1.continuousPowerGainBonuses)).getD s.continuousPowerGainBonuses
      combat := (decision.map (·.2.1)).or s.combat },
    (decision.map (·.2.2)).getD [])

/-- Commit the ordered replacement for exactly the link that began the decision. -/
def settleChosenAttackPower (s : GameState) (target : ObjId) (exactLink : LinkId) (raw : Int)
    (ownOrReaction reduceFirst : Bool) : GameState :=
  let valid := (s.combat.bind CombatChain.activeLink?).filter fun link =>
    link.linkId == exactLink && link.attack == some target
  let result := valid.map fun link => attackPowerReplacementResult s target link raw reduceFirst
  { s with
    activeEffects := (result.map (·.1)).getD s.activeEffects
    combat := s.combat.map fun chain => chain.updateActiveLink fun link =>
      match result with
      | none => link
      | some (_, amount, waiting) =>
        { link with
          powerBonus := link.powerBonus + amount
          powerGains := link.powerGains + amount.toNat
          ownOrReactionPowerGains := link.ownOrReactionPowerGains + (if ownOrReaction then amount.toNat else 0)
          pendingPowerGainReductions := waiting } }

/-- Each bonus from a wager is its own increase and may require its own replacement order. -/
def pendingWagerPowerEffects (s : GameState) (attack : ObjId) (link : ChainLink) :
    List (Int × Bool) → Effect
  | [] => .nop
  | (amount, own) :: rest =>
    let option (reduceFirst : Bool) :=
      let (effects, _, pending) := attackPowerReplacementResult s attack link amount reduceFirst
      let next := { link with pendingPowerGainReductions := pending }
      Effect.seqL [
        .prim (.heroGroup (.settleAttackPowerReplacement attack link.linkId amount own reduceFirst)),
        pendingWagerPowerEffects { s with activeEffects := effects } attack next rest ]
    let outcome (reduceFirst : Bool) : List Nat × Int × List Nat :=
      let (effects, amount, waiting) := attackPowerReplacementResult s attack link amount reduceFirst
      (effects.map (·.id), amount, waiting)
    if outcome false == outcome true then option false
    else Effect.chooseOneL [option false, option true] (.seated (s.active.getD link.attacker))

/-- Apply replacements to an individual power gain on an active link, a pending layer, or a card. -/
def applyPowerGainReplacements (s : GameState) (target _effectSource : ObjId)
    (exactLink : Option LinkId) (delta : Int) : GameState × Int :=
  let applicable := (s.combat.bind CombatChain.activeLink?).filter fun link =>
    exactLink == some link.linkId && link.attack == some target && delta > 0
  match applicable with
  | none =>
    let (effects, amount) := increasePowerGain s target delta
    ({ s with activeEffects := effects }, amount)
  | some link =>
    let (effects, amount, waiting) := attackPowerReplacementResult s target link delta false
    ({ s with activeEffects := effects, combat := s.combat.map fun chain =>
       chain.updateActiveLink fun current => { current with pendingPowerGainReductions := waiting } }, amount)

/-- Apply matching attack modifiers after successful payment. Card-cost filters read
the unmodified cost (CR 2.2.4b, 5.1.7, 5.2.2a). -/
def consumeNextAttackEffects (s : GameState) (layerId : ObjId) (info : LayerInfo)
    (paidPlay : Bool := true) :
    LayerInfo × List ContinuousEffect :=
  match attackLayerFace? s layerId (beforePayment := true) with
  | none => (info, s.activeEffects)
  | some (face, isProxy) =>
    let isWeapon := isProxy && face.hasType .weapon
    let addPower (effect : ContinuousEffect) (delta : Int) (layer : LayerInfo)
        (rest replacements : List ContinuousEffect) : LayerInfo × List ContinuousEffect × List ContinuousEffect :=
      let amount := permittedPowerDelta (cardPowerGainForbidden s layerId) delta
      let (changed, adjusted) := applyPowerGainReplacements
        { s with activeEffects := replacements } layerId effect.source none amount
      (layer.addAttackPower adjusted (effect.isOwnOrReaction layerId), rest, changed.activeEffects)
    let (layer, remaining, replacements) := s.activeEffects.foldr (fun effect (layer, rest, replacements) =>
      let affected := match effect.target, effect.op with
        | .nextAttackBy player, _ => player
        | .nextWeaponAttack _, .addPower _ | .nextPermanentAttack _, _ => info.controller
        | _, _ => effect.controller
      let eligible := match effect.target with
        | .nextAttackCard filter fromArsenalOnly =>
          paidPlay && !isProxy && !filter.isWeaponAttack && (!fromArsenalOnly || info.fromArsenal) &&
            cardFaceMatches filter face
        | .nextAttack filter | .allAttacks filter =>
          (!filter.isWeaponAttack || isWeapon) && cardFaceMatches filter face
        | .allFaceUpArsenalAttacks filter =>
          paidPlay && !isProxy && info.faceUpFromArsenal && cardFaceMatches filter face
        | .playTrackedCard id =>
          paidPlay && id == layerId && (match effect.op with | .grantAttackAbility _ => true | _ => false)
        | .nextAttackBy _ =>
          effect.op != .halveBasePowerRoundedUp || (paidPlay && !isProxy)
        | .nextAttackWithCost .fusion => !info.fusedTalents.isEmpty
        | .nextAttackWithCost .charge => info.chargedForPlay
        | .nextAttackWithCost .boost => !info.boostBanishedForPlay.isEmpty
        | .nextAttackWithCost .runeGate => paidPlay && !isProxy && info.runeGated
        | .nextWeaponAttack weapon =>
          isWeapon && damageSourceCardId s layerId == weapon
        | .nextPermanentAttack source => isProxy && damageSourceCardId s layerId == source
        | _ => false
      if affected == info.controller && eligible && !effect.waitsForNextTurn then
        let spent := effect.afterUse?.toList ++ rest
        match effect.op with
        | .addPower bonus =>
          let remaining := match effect.target with
            | .allAttacks _ => effect :: rest
            | _ => spent
          addPower effect bonus layer remaining replacements
        | .nextPlayedCardPowerFromBase =>
          let base := ((s.characteristics layerId).bind (·.basePower)).getD 0
          addPower effect base layer spent replacements
        | .addPowerIfFewerDefenders limit bonus =>
          let entry := (effect.powerGainKey, limit, bonus, effect.isOwnOrReaction layerId)
          ({ layer with attackPowerForFewerDefenders := entry :: layer.attackPowerForFewerDefenders }, rest, replacements)
        | .grantKeyword keyword =>
          let remaining := match effect.target with
            | .allFaceUpArsenalAttacks _ => effect :: rest
            | _ => rest
          if keyword == .goAgain && !layerCanGainGoAgain s layerId info.controller then (layer, remaining, replacements)
          else ({ layer with attackKeywords := insertUnique keyword layer.attackKeywords }, remaining, replacements)
        | .suppressPhantasm =>
          (layer, { effect with target := .playTrackedCard layerId } :: rest, replacements)
        | .halveBasePowerRoundedUp =>
          (layer, { effect with target := .playTrackedCard layerId } :: rest, replacements)
        | .attackAnyOpposingHero =>
          (layer, { effect with target := .playTrackedCard layerId } :: spent, replacements)
        | .grantAttackAbility (.static_ (some (.attackMatchesAtStart filter)) .self_ (.addPower (.const bonus))) =>
          if cardFaceMatches filter face then
            addPower effect bonus layer spent replacements
          else (layer, spent, replacements)
        | .grantAttackAbility (.static_ (some (.attackMatchesAtStart filter)) .self_ (.grantKeyword keyword)) =>
          if cardFaceMatches filter face && (keyword != .goAgain || layerCanGainGoAgain s layerId info.controller) then
            ({ layer with attackKeywords := insertUnique keyword layer.attackKeywords }, spent, replacements)
          else (layer, spent, replacements)
        | .grantAttackAbility (.static_ (some .fusedForPlay) .self_ (.addPower (.const bonus))) =>
          if info.fusedTalents.isEmpty then (layer, rest, replacements)
          else addPower effect bonus layer rest replacements
        | .grantAttackAbility (.static_ (some .fusedForPlay) .self_ (.grantKeyword keyword)) =>
          if info.fusedTalents.isEmpty || (keyword == .goAgain && !layerCanGainGoAgain s layerId info.controller) then
            (layer, rest, replacements)
          else ({ layer with attackKeywords := insertUnique keyword layer.attackKeywords }, rest, replacements)
        | .grantAttackAbility (.static_ condition .self_ modifier@(.modifyMatchingDefendersDefense _ _)) =>
          let source := damageSourceCardId s layerId
          if condition.all (evalCondition s info.controller source info.fromArsenal) then
            let reified := Ability.static_ none .self_ modifier
            ({ layer with attackAbilities := reified :: layer.attackAbilities }, spent, replacements)
          else (layer, spent, replacements)
        | .grantAttackAbility ability =>
          let remaining := match effect.target with
            | .allAttacks _ => effect :: rest
            | _ => spent
          if ability.isConditionalAttackPower then
            ({ layer with
              attackPowerAbilities := (ability, effect.isOwnOrReaction layerId) :: layer.attackPowerAbilities
              attackPowerAbilityOrigins := effect.powerGainKey :: layer.attackPowerAbilityOrigins }, remaining, replacements)
          else ({ layer with attackAbilities := ability :: layer.attackAbilities }, remaining, replacements)
        | .addCostRes _ | .subCostRes _ =>
          match effect.target with
          | .nextAttackCard _ | .nextAttackBy _ | .nextWeaponAttack _ | .nextAttack _ =>
            (layer, if paidPlay then rest else effect :: rest, replacements)
          | _ => (layer, effect :: rest, replacements)
        | _ => (layer, effect :: rest, replacements)
      else (layer, effect :: rest, replacements)) (info, [], s.activeEffects)
    (layer, remaining.filter fun effect => match effect.op with
      | .improveAttackPowerGain .. => replacements.any (·.id == effect.id)
      | _ => true)

/-- Install a replacement attack on the same link without an additional attack event (CR 7.0.4a).
The original attack's effects stay with that object, while the link keeps its defenses and target. -/
def installSubstituteAttack (s : GameState) (chain : CombatChain) (link : ChainLink)
    (oldAttack current : ObjId) : GameState :=
  let (info, effects) := consumeNextAttackEffects s current { controller := link.attacker } false
  let replacement : ChainLink := {
    linkId := link.linkId
    turnAttackOrdinal := (s.attacksThisTurn.filter (· == link.attacker)).length + 1
    attacker := link.attacker
    defender := link.defender
    attackRecipient := link.attackRecipient
    additionalAttackRecipients := link.additionalAttackRecipients
    defendingFor := link.defendingFor
    attack := some current
    attackLki := captureLki s current link.attacker
    powerBonus := info.attackPowerBonus
    powerGains := info.attackPowerGains
    ownOrReactionPowerGains := info.attackOwnOrReactionPowerGains
    powerForFewerDefenders := info.attackPowerForFewerDefenders
    defenseBonus := link.defenseBonus
    grantedKeywords := info.attackKeywords
    grantedAbilities := info.attackAbilities
    grantedPowerAbilities := info.attackPowerAbilities
    grantedPowerAbilityOrigins := info.attackPowerAbilityOrigins
    defending := link.defending
    defendedFromHandCount := link.defendedFromHandCount
    defendingFromHand := link.defendingFromHand
    defendedActionCount := link.defendedActionCount
    attackReactionUsed := link.attackReactionUsed
    attackReactionCount := link.attackReactionCount
    reactionCardPlayers := link.reactionCardPlayers
    instantCardPlayers := link.instantCardPlayers
    reactionStepAnnouncements := link.reactionStepAnnouncements
    playedCardSupertypes := link.playedCardSupertypes
    hitTriggersSuppressed := link.hitTriggersSuppressed
    pendingWagers := link.pendingWagers
    flickedDaggerHits := link.flickedDaggerHits }
  let defenseEffects := effects.map fun effect =>
    match effect.target with
    | .attackDefenders attack filter =>
      if attack == oldAttack then { effect with target := .attackDefenders current filter } else effect
    | _ => effect
  { s with
    combat := some (chain.updateActiveLink fun _ => replacement)
    activeEffects := defenseEffects
    attacksThisTurn := link.attacker :: s.attacksThisTurn
    attackNamesThisTurn := ((s.characteristics current).map (·.name)).getD replacement.attackLki.name ::
      s.attackNamesThisTurn
    attackCardAttackersThisTurn := insertUnique link.attacker s.attackCardAttackersThisTurn }

/-- The current attack stops existing when its proxy is cleared (CR 1.4.3, 7.0.4a). -/
def clearSubstitutedProxy (s : GameState) (link : ChainLink) : GameState :=
  match link.attackSource, link.attack with
  | some _, some proxy => removeNonPhysObj s proxy
  | _, _ => s

/-- A card goes to its owner's deck if it can be there. Tokens cease to exist (CR 3.0.11, 3.0.12a). -/
def clearSubstitutedCard (s : GameState) (id : ObjId) : GameState × List Event :=
  match s.obj? id with
  | none => (s, [])
  | some card =>
    if !card.kind.isCard then (removeNonPhysObj s id, [])
    else
      let fitsDeck := (s.cardDefOf? id).any CardDef.isDeckCard
      let destination := Zone.player card.owner (if fitsDeck then .deck else .graveyard)
      match moveRuleObj s id destination (if fitsDeck then .bottom else .top) false with
      | some (next, moved) => (next, ruleMoveEvents s id moved .combatChain destination)
      | none => (s, [])

private theorem clearSubstitutedProxy_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (link : ChainLink) :
    let state := clearSubstitutedProxy s link
    state.WF ∧ state.OwnerOk ∧ state.physIds.Perm s.physIds ∧ state.config = s.config ∧
      state.playRollback = s.playRollback := by
  cases source : link.attackSource <;> cases attack : link.attack <;>
    simp only [clearSubstitutedProxy, source, attack]
  all_goals try exact ⟨hwf, hok, List.Perm.refl _, trivial, trivial⟩
  rename_i origin proxy
  have hm := removeNonPhysObj_meta s proxy
  exact ⟨removeNonPhysObj_wf hwf proxy, removeNonPhysObj_ownerOk hok proxy,
    removeNonPhysObj_physIds hwf proxy, hm.1, hm.2⟩

private theorem clearSubstitutedCard_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (id : ObjId) :
    let state := (clearSubstitutedCard s id).1
    state.WF ∧ state.OwnerOk ∧ state.physIds.Perm s.physIds ∧ state.config = s.config ∧
      state.playRollback = s.playRollback := by
  unfold clearSubstitutedCard
  split
  · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  · dsimp only
    split
    · have hm := removeNonPhysObj_meta s id
      exact ⟨removeNonPhysObj_wf hwf id, removeNonPhysObj_ownerOk hok id,
        removeNonPhysObj_physIds hwf id, hm.1, hm.2⟩
    · split
      · rename_i moved current hm
        have metadata := moveObj_config_rollback hm
        exact ⟨moveObj_wf hwf hm, moveObj_ownerOk hwf hok hm, moveObj_physIds hwf hm,
          metadata.1, metadata.2⟩
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩

private theorem clearSubstitutedProxy_ttr (s : GameState) (link : ChainLink) :
    let state := clearSubstitutedProxy s link
    state.turn = s.turn ∧ state.tournament = s.tournament ∧ state.result = s.result := by
  cases source : link.attackSource <;> cases attack : link.attack <;>
    simp only [clearSubstitutedProxy, source, attack]
  all_goals try exact ⟨trivial, trivial, trivial⟩
  unfold removeNonPhysObj
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem clearSubstitutedCard_ttr (s : GameState) (id : ObjId) :
    let state := (clearSubstitutedCard s id).1
    state.turn = s.turn ∧ state.tournament = s.tournament ∧ state.result = s.result := by
  unfold clearSubstitutedCard
  split
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only
    split
    · unfold removeNonPhysObj
      split
      · split <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    · split
      · rename_i moved current hm
        exact moveObj_ttr_core hm
      · exact ⟨rfl, rfl, rfl⟩

/-- Replace the previous attacking card and put the payment on its link as a single effect. -/
def substituteAttackMoves (s : GameState) (p : PlayerId) (oldCard paidCard : ObjId) :
    Option (GameState × List Event) := do
  let chain ← s.combat
  let link ← chain.activeLink?
  let active ← link.attack
  if link.attackingCard? != some oldCard || !(s.zone .combatChain).contains oldCard then none else
  let proxyCleared := clearSubstitutedProxy s link
  let cleared := clearSubstitutedCard proxyCleared oldCard
  let (placed, current) ← moveRuleObj cleared.1 paidCard .combatChain .top false
  let events := cleared.2 ++ ruleMoveEvents cleared.1 paidCard current (.player p .banished) .combatChain
  some (installSubstituteAttack placed chain link active current, events)

/-- Reveal the actual payment and apply the substitution only for an eligible attack action. -/
def resolveAttackSubstitution (s : GameState) (p : PlayerId) (target payment : Option ObjId) :
    GameState × List Event :=
  match target, payment with
  | some oldAttack, some paidCard =>
    if !(s.zone (.player p .banished)).contains paidCard ||
        !(s.obj? paidCard).any Object.faceDown then (s, []) else
    match s.cardDefOf? paidCard with
    | none => (s, [])
    | some card =>
      let faceUp := updateSingleObject s paidCard (fun object => { object with faceDown := false })
      let reveal := Event.revealed p paidCard card.id
      let eligible := (faceUp.characteristics paidCard).any fun chars =>
        chars.types.contains .action && chars.subtypes.contains .attack &&
          chars.baseCost.any (fun cost => decide (cost.resources ≤ 2))
      if eligible then
        match substituteAttackMoves faceUp p oldAttack paidCard with
        | some (placed, events) => (placed, reveal :: events)
        | none => (faceUp, [reveal])
      else (faceUp, [reveal])
  | _, _ => (s, [])

set_option maxHeartbeats 1000000 in
private theorem substituteAttackMoves_inv {s next : GameState} {p : PlayerId} {old paid : ObjId}
    {events : List Event} (hwf : s.WF) (hok : s.OwnerOk)
    (h : substituteAttackMoves s p old paid = some (next, events)) :
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧ next.config = s.config ∧
      next.playRollback = s.playRollback := by
  unfold substituteAttackMoves at h
  obtain ⟨chain, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨link, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨active, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨⟨placed, current⟩, hplace, h⟩ := Option.bind_eq_some_iff.mp h
    have eq : installSubstituteAttack placed chain link active current = next :=
      congrArg Prod.fst (Option.some.inj h)
    subst next
    obtain ⟨wp, op, pp, cp, rp⟩ := clearSubstitutedProxy_inv hwf hok link
    obtain ⟨wc, oc, pc, cc, rc⟩ := clearSubstitutedCard_inv wp op old
    have hm := moveObj_config_rollback hplace
    exact ⟨GameState.WF.congr (moveObj_wf wc hplace) rfl rfl rfl rfl,
      GameState.OwnerOk.congr (moveObj_ownerOk wc oc hplace) rfl rfl,
      (moveObj_physIds wc hplace).trans (pc.trans pp), hm.1.trans (cc.trans cp), hm.2.trans (rc.trans rp)⟩

/-- Revealing and moving the two cards keeps ownership, identity conservation and configuration. -/
theorem resolveAttackSubstitution_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (p : PlayerId) (target payment : Option ObjId) :
    let next := (resolveAttackSubstitution s p target payment).1
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧ next.config = s.config ∧
      next.playRollback = s.playRollback := by
  cases target <;> cases payment <;> dsimp only [resolveAttackSubstitution]
  all_goals try exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  rename_i old paid
  split
  · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  · split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · let uncover (object : Object) : Object := { object with faceDown := false }
      let visible := updateSingleObject s paid uncover
      have hwf' := updateSingleObject_wf hwf paid uncover
      have hok' := updateSingleObject_ownerOk hok paid (f := uncover) (fun _ => rfl)
      have hp := updateSingleObject_physIds s paid (f := uncover) (fun _ => rfl)
      have hm := updateSingleObject_meta s paid uncover
      have stays : visible.WF ∧ visible.OwnerOk ∧ visible.physIds.Perm s.physIds ∧
          visible.config = s.config ∧ visible.playRollback = s.playRollback :=
        ⟨hwf', hok', hp ▸ List.Perm.refl _, hm.1, hm.2⟩
      split
      · split
        · rename_i placed events hs
          have moved := substituteAttackMoves_inv hwf' hok' hs
          exact ⟨moved.1, moved.2.1, hp ▸ moved.2.2.1,
            moved.2.2.2.1.trans hm.1, moved.2.2.2.2.trans hm.2⟩
        · exact stays
      · exact stays

private theorem substituteAttackMoves_ttr {s next : GameState} {p : PlayerId} {old paid : ObjId}
    {events : List Event} (h : substituteAttackMoves s p old paid = some (next, events)) :
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold substituteAttackMoves at h
  obtain ⟨chain, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨link, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨active, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨⟨placed, current⟩, hplace, h⟩ := Option.bind_eq_some_iff.mp h
    have eq : installSubstituteAttack placed chain link active current = next :=
      congrArg Prod.fst (Option.some.inj h)
    subst next
    have proxy := clearSubstitutedProxy_ttr s link
    have cleared := clearSubstitutedCard_ttr (clearSubstitutedProxy s link) old
    have placed := moveObj_ttr_core hplace
    exact ⟨placed.1.trans (cleared.1.trans proxy.1), placed.2.1.trans (cleared.2.1.trans proxy.2.1),
      placed.2.2.trans (cleared.2.2.trans proxy.2.2)⟩

private theorem resolveAttackSubstitution_ttr (s : GameState) (p : PlayerId)
    (target payment : Option ObjId) :
    let next := (resolveAttackSubstitution s p target payment).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  cases target <;> cases payment <;> dsimp only [resolveAttackSubstitution]
  all_goals try exact ⟨rfl, rfl, rfl⟩
  rename_i old paid
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · let uncover (object : Object) : Object := { object with faceDown := false }
      let visible := updateSingleObject s paid uncover
      have stays : visible.turn = s.turn ∧ visible.tournament = s.tournament ∧ visible.result = s.result := by
        unfold visible updateSingleObject
        split <;> exact ⟨rfl, rfl, rfl⟩
      split
      · split
        · rename_i placed events hs
          obtain ⟨turn, tournament, result⟩ := substituteAttackMoves_ttr hs
          exact ⟨turn.trans stays.1, tournament.trans stays.2.1, result.trans stays.2.2⟩
        · exact stays
      · exact stays

/-- Match a controlled public Dagger, including Dagger attack action cards (CR 2.10). -/
def controlsDagger (s : GameState) (controller : PlayerId) (dagger : ObjId) (offLink : Bool) : Bool :=
  ((activationArenaZones s).flatMap s.zone).contains dagger &&
    (s.obj? dagger).any (fun obj => !obj.faceDown) &&
    (s.characteristics dagger).any (fun value =>
      value.controller == controller && value.subtypes.contains .dagger) &&
    (!offLink || !(s.combat.bind CombatChain.activeLink?).any (fun link =>
      link.attack == some dagger || link.attackSource == some dagger || link.defending.contains dagger))

/-- Check for a controlled public Dagger off the active chain link. -/
def canFlickDagger (s : GameState) (controller : PlayerId) (dagger : ObjId) : Bool :=
  controlsDagger s controller dagger true

/-- A defending hero exists only when the active attack actually targets a hero. -/
def daggerFlickRecipient (s : GameState) (controller : PlayerId) (target : PlayerRef) : Option PlayerId :=
  if target == .defendingHero then
    ((s.combat.bind CombatChain.activeLink?).filter (·.targetsHero)).map (·.defender)
  else some (evalPlayerRef s controller target)

/-- Propose damage from the exact dagger and carry its follow-up through prevention. -/
def flickDagger (s : GameState) (controller : PlayerId) (dagger : Option ObjId) (target : Option PlayerId)
    (offLink : Bool) (outcome : DaggerFlickOutcome) : GameState × List Event × List Frame :=
  match dagger with
  | none => (s, [], [])
  | some id =>
    if !controlsDagger s controller id offLink then (s, [], [])
    else
      match target.filter (fun player => s.turnOrder.contains player && 0 < s.lifeOf player) with
      | none =>
        let destroyed := destroyFlickedDagger s id outcome
        (destroyed.1, destroyed.2, [])
      | some victim =>
        let origin := some (controller, id)
        match damagePreventionFrame? s victim .physical 1 (origin := origin) (daggerFlick := some outcome) with
        | some frame => (s, [], [frame])
        | none =>
          let dealt := applyDamageWithPrevention s victim .physical 1 origin (daggerFlick := some outcome)
          (dealt.1, dealt.2, flickDrawRewardFrames dealt.1 (some outcome) dealt.2)

private theorem flickDagger_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (controller : PlayerId) (dagger : Option ObjId) (target : Option PlayerId) (offLink : Bool)
    (outcome : DaggerFlickOutcome) :
    let next := (flickDagger s controller dagger target offLink outcome).1
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧ next.config = s.config ∧
      next.playRollback = s.playRollback := by
  cases dagger with
  | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | some id =>
    simp only [flickDagger]
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · split
      · exact destroyFlickedDagger_inv id outcome hwf hok
      · rename_i victim _
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · exact applyDamageWithPrevention_inv hwf hok victim .physical 1
            (some (controller, id)) (daggerFlick := some outcome)

private theorem flickDagger_ttr (s : GameState) (controller : PlayerId) (dagger : Option ObjId)
    (target : Option PlayerId) (offLink : Bool) (outcome : DaggerFlickOutcome) :
    let next := (flickDagger s controller dagger target offLink outcome).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  cases dagger with
  | none => exact ⟨rfl, rfl, fun h => h⟩
  | some id =>
    simp only [flickDagger]
    split
    · exact ⟨rfl, rfl, fun h => h⟩
    · split
      · obtain ⟨ht, htn, hr⟩ := destroyFlickedDagger_ttr s id outcome
        exact ⟨ht, htn, fun h => hr.symm.trans h⟩
      · rename_i victim _
        split
        · exact ⟨rfl, rfl, fun h => h⟩
        · exact applyDamageWithPrevention_ttr s victim .physical 1
            (some (controller, id)) (daggerFlick := some outcome)

/-- Deal every Dagger's damage in order, keeping them in the arena until afterward. -/
def orderedDaggerFlickEffects (recipient : PlayerId) (daggers : List ObjId) : List Effect :=
  (daggers.map fun dagger => .prim (.flickDagger (.declared dagger) (.seated recipient) false .keep)) ++
    daggers.map fun dagger => .prim (.destroy (.declared dagger))

/-- Find the one living hero strictly above or below every other living hero. -/
def uniqueLifeExtreme? (s : GameState) (highest : Bool) : Option PlayerId :=
  let living := (allPlayers s.playerCount).filter (fun player => s.lifeOf player > 0)
  let comparison := if highest then Ordering.gt else .lt
  let candidates := living.filter fun player => living.all fun other =>
    player == other || s.matchesLifeOrdering player other comparison
  match candidates with
  | [player] => some player
  | _ => none

/-- Life-gain restrictions are evaluated with the life totals at the time of the gain. -/
def lifeGainForbidden (s : GameState) (target : PlayerId) : Bool :=
  let isLeader := uniqueLifeExtreme? s true == some target
  s.hasActionPhaseEffect target .cantGainLife ||
    s.activeEffects.any (fun effect =>
      effect.target == .player target && effect.op == .cantGainLife && effect.duration == .thisTurn) ||
    ((activationArenaZones s).flatMap s.zone).any fun source =>
      (s.obj? source).any (fun obj => !obj.faceDown) &&
      (s.characteristics source).any (fun chars => !chars.abilitiesLost) &&
      (s.objectFace? source).any (fun face => face.abilities.any fun
        | .static_ none .self_ (.preventLifeGain leaderOnly) => !leaderOnly || isLeader
        | _ => false)

/-- The exact face-up object from the triggering banish, if it still exists in that zone. -/
def banishedEventCard (s : GameState) (controller : PlayerId) (card : Option ObjId) : List ObjId :=
  card.toList.filter fun id =>
    (s.zone (.player controller .banished)).contains id &&
      (s.obj? id).any (fun obj => !obj.faceDown)

/-- Living heroes in clockwise order starting at the controller of a multi-player effect. -/
def heroEffectOrder (s : GameState) (controller : PlayerId) (includeController : Bool := true) :
    List PlayerId :=
  (rotateTurnOrderFrom s.turnOrder controller).filter fun player =>
    decide (0 < s.lifeOf player) && (includeController || player != controller)

/-- Reveal unmodified hand positions one at a time and delay all discards until the reveals finish. -/
def randomHandColorStep (s : GameState) (ctrl : PlayerId) (src : ObjId) (env : List (VarId × Int))
    (color : ColorStrip) (remaining : Option (List PlayerId)) (discards : List (PlayerId × ObjId))
    (selected : Option ObjId) : List Event × List Frame :=
  let run (effects : List Effect) := Frame.run ctrl src false env effects
  let resume (players : List PlayerId) (matchesColor : List (PlayerId × ObjId)) (chosen : Option ObjId) :=
    Effect.prim (.privateCardMove (.revealRandomHandsByColor color (some players) matchesColor chosen))
  match remaining.getD (heroEffectOrder s ctrl) with
  | [] =>
    let discard := discards.map fun (owner, card) => Effect.prim (.discardInspectedCard owner card false)
    ([], if discard.isEmpty then [] else [run discard])
  | owner :: rest =>
    let hand := s.zone (.player owner .hand)
    match selected with
    | none =>
      let outcomes := hand.map fun card => resume (owner :: rest) discards (some card)
      let next := match outcomes with
        | [] => run [resume rest discards none]
        | [only] => run [only]
        | _ => Frame.chanceEffect ctrl src false env outcomes
      ([], [next])
    | some id =>
      let card := if (cardsForReveal s hand).contains id then s.cardDefOf? id else none
      let revealed := card.toList.map fun definition => Event.revealed owner id definition.id
      let hasColor := card.isSome && (s.characteristics id).any (·.hasColor color)
      let matchesColor := if hasColor then discards ++ [(owner, id)] else discards
      (revealed, [run [resume rest matchesColor none]])

/-- Eligible cards and their original zone for a compulsory group arsenal load. -/
def groupArsenalLoadChoices (s : GameState) (player : PlayerId) (instruction : GroupArsenalLoad) :
    Zone × List ObjId :=
  let source := Zone.player player (match instruction with
    | .attackFromGraveyard => .graveyard
    | .deckTop _ | .shuffledDeckTop => .deck)
  let choices := if !s.hasArsenalSpace player then [] else match instruction with
    | .attackFromGraveyard => (s.zone source).filter (fun id =>
      (s.obj? id).any (!·.faceDown) && (s.objectFace? id).any (cardFaceMatches .attackAction))
    | .deckTop _ | .shuffledDeckTop => (s.zone source).take 1
  (source, choices)

/-- Freeze the chosen objects independently through the start of the controller's next turn. -/
def freezeObjects (s : GameState) (ctrl : PlayerId) (source : ObjId) (objects : List ObjId)
    (expiresOn : Option PlayerId := none) (whileSourceInArena : Bool := false) : GameState :=
  let effects : List ContinuousEffect := objects.zipIdx.map fun (id, index) =>
    let timestamp := s.nextTimestamp + index
    { id := timestamp
      source := source
      controller := ctrl
      target := .obj id
      op := .freeze
      duration := if whileSourceInArena then .whileSourceInArena else .untilStartOfNextTurn
      turnStartExpiry := expiresOn
      timestamp := ⟨timestamp⟩ }
  { s with activeEffects := s.activeEffects ++ effects, nextTimestamp := s.nextTimestamp + effects.length }

/-- End existing explicit and static-aura freezes for the same card (CR 8.5.37). -/
def unfreezeObject (s : GameState) (ctrl : PlayerId) (target : Option ObjId) : GameState :=
  let freezeSources := target.toList.flatMap fun id =>
    (allPlayers s.playerCount).flatMap fun player =>
      if (s.zone (.player player .arsenal)).contains id then
        (s.arsenalCardFreezeSources player id).map (·, id)
      else []
  let exemptions : List ContinuousEffect := freezeSources.zipIdx.map fun ((source, id), index) =>
    let timestamp := s.nextTimestamp + index
    { id := timestamp, source, controller := ctrl, target := .obj id
      op := .unfrozenFromAura, duration := .whileSourceInArena, timestamp := ⟨timestamp⟩ }
  { s with
    activeEffects := s.activeEffects.filter (fun effect => target.all (fun id => effect.target != .obj id) || effect.op != .freeze) ++ exemptions
    nextTimestamp := s.nextTimestamp + exemptions.length }

/-- Find freeze candidates without exposing the faces of arsenal cards. -/
def freezeCandidates (s : GameState) (player : PlayerId) (choices : FreezeChoices) : List ObjId :=
  let arsenal := s.zone (.player player .arsenal)
  let allies (_ : Unit) := ((activationArenaZones s).flatMap s.zone).filter fun id =>
    (livingPermanent? s id).any (·.1 == player) &&
      (s.characteristics id).any (·.subtypes.contains .ally)
  match choices with
  | .arsenal => arsenal
  | .ally => allies ()
  | .arsenalOrAlly => arsenal ++ allies ()
  | .declaredAllies => []

/-- Whether a revealed card qualifies for one required talent, including multiple talents. -/
def revealsTalent (s : GameState) (id : ObjId) (talent : Talent) : Bool :=
  (s.revealedObjectFace? id).any (cardFaceMatches { supertypes := [.talent talent] })

/-- Each talent needs a card, and the same card can satisfy several talents. -/
def revealCardsCoverTalents (s : GameState) (cards : List ObjId) (talents : List Talent) : Bool :=
  talents.all (fun talent => cards.any (fun id => revealsTalent s id talent))

/-- Public reveal events for the cards currently in this hero's hand. -/
def handRevealEvents (s : GameState) (player : PlayerId) : List Event :=
  (cardsForReveal s (s.zone (.player player .hand))).filterMap fun id =>
    (s.cardDefOf? id).map (fun card => .revealed player id card.id)

/-- Whether the object remains a public, living and frozen Ally. -/
def isFrozenAlly (s : GameState) (id : ObjId) : Bool :=
  s.isFrozen id && (livingPermanent? s id).isSome &&
    (s.characteristics id).any (·.subtypes.contains .ally)

/-- Recheck the exact frozen Ally at resolution (CR 1.8.5a). -/
def frozenAllyTargets (s : GameState) (source : ObjId) (ref : ObjRef) : List ObjId :=
  (evalObjRef source ref).toList.filter (isFrozenAlly s)

/-- Public allies, auras, items, and equipment eligible for a declared freeze. -/
def freezablePermanents (s : GameState) : List ObjId :=
  let equipped := (allPlayers s.playerCount).flatMap s.equippedCardIds
  ((destructionCandidates s .any) ++ equipped).eraseDups.filter fun id =>
    (s.obj? id).any (!·.faceDown) && (s.characteristics id).any fun chars =>
      !chars.types.contains .hero && (chars.types.contains .equipment ||
        chars.subtypes.any ([.ally, .aura, .item].contains ·))

/-- The unselected graveyard cards are eligible even if they will fail the later filter. -/
def graveyardSampleCandidates (s : GameState) (player : PlayerId) (selected : List ObjId) : List ObjId :=
  (s.zone (.player player .graveyard)).filter (!selected.contains ·)

/-- Match a public target card's live properties during declaration and resolution (CR 1.8.5a). -/
def matchesPublicCombatCard (s : GameState) (filter : CardFilter) (id : ObjId)
    (announced : Bool := false) (includeTokens : Bool := false) : Bool :=
  (s.obj? id).any (fun obj => !obj.faceDown &&
      (if includeTokens then obj.kind.cardId?.isSome else obj.kind.isCard)) &&
    match s.objectFace? id, s.characteristics id with
    | some face, some live =>
      let effective := { face with
        name := live.name, splitNames := live.names, types := live.types
        subtypes := live.subtypes, supertypes := live.supertypes, color := live.color, extraColors := live.extraColors
        keywords := live.keywords, cost := live.baseCost, power := live.power, defense := live.defense }
      cardFaceMatches filter (if announced then announcedFace s id effective else effective)
    | _, _ => false

/-- Resolve destruction restrictions without restricting what an effect may target. -/
def protectedFromOpposingDestruction (s : GameState) (effectController : PlayerId) (target : ObjId) : Bool :=
  (s.locate target).any Zone.isArena && (s.characteristics target).any fun chars =>
    chars.controller != effectController && ((activationArenaZones s).flatMap s.zone).any fun source =>
      (s.installedStaticModifiers source).any fun
        | (controller, _, .self_, .protectControlledFromOpposingDestruction filter) =>
          controller == chars.controller && matchesPublicCombatCard s filter target (includeTokens := true)
        | _ => false

/-- Filter simultaneous destruction against the same pre-destruction set of installed effects. -/
abbrev destroyManyObjsByEffect (s : GameState) (effectController : PlayerId) (targets : List ObjId) :
    GameState × List Event :=
  destroyManyObjs s (targets.filter fun id => !protectedFromOpposingDestruction s effectController id)

/-- Destruction instructions preserve the same structural invariants as an ordinary destruction. -/
theorem destroyManyObjsByEffect_inv (effectController : PlayerId) (targets : List ObjId)
    {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    (destroyManyObjsByEffect s effectController targets).1.WF ∧
    (destroyManyObjsByEffect s effectController targets).1.OwnerOk ∧
    (destroyManyObjsByEffect s effectController targets).1.physIds.Perm s.physIds ∧
    (destroyManyObjsByEffect s effectController targets).1.config = s.config ∧
    (destroyManyObjsByEffect s effectController targets).1.playRollback = s.playRollback :=
  destroyManyObjs_inv _ hwf hok

/-- Destruction instructions preserve turn, tournament, and result. -/
theorem destroyManyObjsByEffect_ttr (effectController : PlayerId) (targets : List ObjId) (s : GameState) :
    (destroyManyObjsByEffect s effectController targets).1.turn = s.turn ∧
    (destroyManyObjsByEffect s effectController targets).1.tournament = s.tournament ∧
    (destroyManyObjsByEffect s effectController targets).1.result = s.result :=
  destroyManyObjs_ttr _ s

/-- The public low-cost items controlled by this player in the arena or on the stack (CR 1.8.5a). -/
def controlledLowCostItems (s : GameState) (player : PlayerId) : List ObjId :=
  ((installedArenaZones s).flatMap s.zone ++ s.zone .stack).filter fun id =>
    (s.characteristics id).any (·.controller == player) &&
      matchesPublicCombatCard s .lowCostItem id (includeTokens := true)

/-- Find the owner's matching public cards that remain on the combat chain (CR 3.5). -/
def ownedCombatCardsMatching (s : GameState) (owner : PlayerId) (filter : CardFilter) : List ObjId :=
  (s.zone .combatChain).filter fun id =>
    (s.obj? id).any (·.owner == owner) && matchesPublicCombatCard s filter id

/-- Draw the cards of one instruction as a single event (CR 1.9.3, 8.5.6). -/
def drawEffectCards (s : GameState) (player : PlayerId) : Nat → GameState × List Event
  | 0 => (s, [])
  | count + 1 =>
    let first := drawOne s player
    if first.2.isEmpty then first else
      let rest := drawEffectCards first.1 player count
      (rest.1, first.2 ++ rest.2)

private theorem drawEffectCards_inv (player : PlayerId) (count : Nat) {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) :
    (drawEffectCards s player count).1.WF ∧ (drawEffectCards s player count).1.OwnerOk ∧
      (drawEffectCards s player count).1.physIds.Perm s.physIds ∧
      (drawEffectCards s player count).1.config = s.config ∧
      (drawEffectCards s player count).1.playRollback = s.playRollback := by
  induction count generalizing s with
  | zero => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | succ count ih =>
    let first := drawOne s player
    have wf := drawOne_wf (p := player) hwf
    have owner := drawOne_ownerOk (p := player) hwf hok
    have physical := drawOne_physIds (p := player) hwf
    have fields := drawOne_meta s player
    simp only [drawEffectCards]
    split
    · exact ⟨wf, owner, physical, fields.1, fields.2⟩
    · obtain ⟨w, o, p, c, r⟩ := ih (s := first.1) wf owner
      exact ⟨w, o, p.trans physical, c.trans fields.1, r.trans fields.2⟩

private theorem drawEffectCards_ttr (s : GameState) (player : PlayerId) (count : Nat) :
    (drawEffectCards s player count).1.turn = s.turn ∧
      (drawEffectCards s player count).1.tournament = s.tournament ∧
      (drawEffectCards s player count).1.result = s.result := by
  induction count generalizing s with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ count ih =>
    have first := drawOne_turn_tournament_result s player
    simp only [drawEffectCards]
    split
    · exact first
    · obtain ⟨t, h, r⟩ := ih (drawOne s player).1
      exact ⟨t.trans first.1, h.trans first.2.1, r.trans first.2.2⟩

/-- Schedule a card effect's draw instruction while retaining its resolution context. -/
def effectDrawFrame (controller : PlayerId) (source : ObjId) (recipient : PlayerId) (count : Nat) : Frame :=
  .run controller source false [] [.prim (.draw (.seated recipient) (.const count))]

/-- Public cards of the chosen name in opposing graveyards. -/
def namedOpposingGraveyardCards (s : GameState) (controller : PlayerId) (name : String) : List ObjId :=
  (s.turnOrder.filter (· != controller)).flatMap fun player =>
    (s.zone (.player player .graveyard)).filter fun id =>
      matchesPublicCombatCard s { nameIn := [name] } id

/-- A mandatory replacement of a draw instruction. -/
inductive ActionPhaseDrawReplacement where
  /-- Destroy the replacement source and reduce the number of cards drawn. -/
  | destroyAndReduce (amount : Nat)
  /-- Banish the cards and allow the recipient to play them for this turn. -/
  | banishAndAllowPlay
  /-- Instead of drawing, the recipient creates the same number of these tokens. -/
  | createTokens (token : CardId)
  /-- Consume one scheduled Gold token draw replacement and draw two instead. -/
  | drawTwoFromGoldAbility (effectId : Nat)
  /-- Assign one card of this draw to a different hero and consume the effect. -/
  | redirectOne (recipient : PlayerId) (effectId : Nat)

/-- Find functional sources that can replace this particular draw. -/
def actionPhaseDrawReplacements (s : GameState) (request : DrawReplacementRequest) : List (ObjId × ActionPhaseDrawReplacement) :=
  if request.count == 0 || (s.zone (.player request.recipient .deck)).isEmpty ||
      drawForbidden s request.recipient then [] else
  let scheduled := if request.origin != .goldTokenAbility then [] else
    s.activeEffects.filterMap fun effect =>
      if effect.waitsForNextTurn then none else
      match effect.op with
      | .replaceNextGoldAbilityDraw =>
        if request.count == 1 && effect.target == .player request.recipient then
          some (effect.source, ActionPhaseDrawReplacement.drawTwoFromGoldAbility effect.id)
        else none
      | .replaceNextOpposingGoldDraw =>
        if effect.controller != request.recipient && !request.applied.contains effect.source then
          some (effect.source, ActionPhaseDrawReplacement.redirectOne effect.controller effect.id)
        else none
      | _ => none
  let arena := if s.phase != .actionPhase then [] else
    ((activationArenaZones s).flatMap s.zone).eraseDups.filterMap fun source => do
      if request.applied.contains source || (s.obj? source).any (·.faceDown) then none else
      let chars ← (s.characteristics source).filter (!·.abilitiesLost)
      let face ← s.objectFace? source
      face.abilities.findSome? fun
        | .static_ none .self_ (.reduceOpposingActionPhaseDraw amount) =>
          if s.active == some chars.controller && chars.controller != request.recipient && 0 < amount then
            some (source, .destroyAndReduce amount)
          else none
        | .static_ none .self_ .banishInsteadOfActionPhaseDraw => some (source, .banishAndAllowPlay)
        | .static_ none .self_ (.createTokensInsteadOfActionPhaseDraw token) => some (source, .createTokens token)
        | _ => none
  scheduled ++ arena

/-- Apply one replacement or perform the resulting draw as a single event. -/
def finishDrawEffect (s : GameState) (controller : PlayerId) (source : ObjId)
    (request : DrawReplacementRequest) : GameState × List Event × List Frame :=
  if s.drawRevealSearchProhibited then (s, [], []) else
  let candidates := actionPhaseDrawReplacements s request
  let selected := (request.chosen.bind (fun id => candidates.find? (·.1 == id))).or
    (match candidates with | [only] => some only | _ => none)
  match selected with
  | some (_, .drawTwoFromGoldAbility effectId) =>
    let remaining := s.activeEffects.filter (fun effect => effect.id != effectId)
    let updated := { request with count := 2, chosen := none }
    ({ s with activeEffects := remaining }, [],
      [.run controller source false [] [.prim (.finishDraw updated)]])
  | some (_, .banishAndAllowPlay) =>
    let banish := Effect.prim (.banishTopWithPlayPermission .any .thisTurn (.topCount request.count))
    (s, [], [.run request.recipient source false [] [banish]])
  | some (replacer, .createTokens token) =>
    let create := Effect.prim (.createToken .controller token request.count)
    (s, [], [.run request.recipient replacer false [] [create]])
  | some (replacer, .destroyAndReduce amount) =>
    let (destroyed, events) := destroyManyObjs s [replacer]
    let updated := { request with count := request.count - amount, applied := replacer :: request.applied, chosen := none }
    let next := if updated.count == 0 then [] else [.run controller source false [] [.prim (.finishDraw updated)]]
    (destroyed, events, next)
  | some (replacer, .redirectOne recipient effectId) =>
    let consumed := { s with activeEffects := s.activeEffects.filter (·.id != effectId) }
    let updated := { request with count := request.count - 1, applied := replacer :: request.applied, chosen := none }
    let remaining := if updated.count == 0 then [] else
      [.run controller source false [] [.prim (.finishDraw updated)]]
    (consumed, [], effectDrawFrame controller source recipient 1 :: remaining)
  | none =>
    if candidates.isEmpty then
      let (drawn, events) := drawEffectCards s request.recipient request.count
      (drawn, events, [])
    else
      let options := candidates.map fun (id, _) => Effect.prim (.finishDraw { request with chosen := some id })
      (s, [], [.chooseModal request.recipient source false [] options])

private theorem finishDrawEffect_inv (controller : PlayerId) (source : ObjId) (request : DrawReplacementRequest)
    {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    (finishDrawEffect s controller source request).1.WF ∧
      (finishDrawEffect s controller source request).1.OwnerOk ∧
      (finishDrawEffect s controller source request).1.physIds.Perm s.physIds ∧
      (finishDrawEffect s controller source request).1.config = s.config ∧
      (finishDrawEffect s controller source request).1.playRollback = s.playRollback := by
  unfold finishDrawEffect
  dsimp only
  split
  · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  · split
    · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact destroyManyObjs_inv _ hwf hok
    · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    · split
      · exact drawEffectCards_inv request.recipient request.count hwf hok
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩

private theorem finishDrawEffect_ttr (s : GameState) (controller : PlayerId) (source : ObjId)
    (request : DrawReplacementRequest) :
    (finishDrawEffect s controller source request).1.turn = s.turn ∧
      (finishDrawEffect s controller source request).1.tournament = s.tournament ∧
      (finishDrawEffect s controller source request).1.result = s.result := by
  unfold finishDrawEffect
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact destroyManyObjs_ttr _ s
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · exact drawEffectCards_ttr s request.recipient request.count
      · exact ⟨rfl, rfl, rfl⟩

/-- Cards and macros in public arena and stack zones may be chosen as damage sources (CR 1.2.4). -/
def publicDamageSources (s : GameState) : List ObjId :=
  (((activationArenaZones s).flatMap s.zone) ++ s.zone .stack ++ s.zone .combatChain).eraseDups.filter fun id =>
    (s.obj? id).any (fun object => !object.faceDown && object.kind.cardId?.isSome)

/-- Choose one card from a hero's arsenal without exposing any face-down identities. -/
def arsenalCardChoice (s : GameState) (ctrl target : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (effect : ObjId → Effect)
    (eligible : ObjId → Bool := fun _ => true) (mayDecline : Bool := false) : List Frame :=
  let candidates := (s.zone (.player target .arsenal)).filter eligible
  let options := if mayDecline && !candidates.isEmpty then .nop :: candidates.map effect
    else candidates.map effect
  match options with
  | [] => []
  | [only] => [.run ctrl src false env [only]]
  | _ => [.chooseModal ctrl src false env options]

/-- Banish the selected cards of a simultaneous choice, crediting each hero for their own card. -/
def banishChosenByOwners (s : GameState) : List ObjId → GameState × List Event
  | [] => (s, [])
  | id :: remaining =>
    let owner := ((s.obj? id).map (·.owner)).getD ⟨0⟩
    let (banished, events) := banishManyObjs s owner false [id]
    let (finished, later) := banishChosenByOwners banished remaining
    (finished, events ++ later)

/-- Banishing the full selection preserves the board and physical cards. -/
theorem banishChosenByOwners_inv :
    ∀ (ids : List ObjId) {s : GameState}, s.WF → s.OwnerOk →
      (banishChosenByOwners s ids).1.WF ∧ (banishChosenByOwners s ids).1.OwnerOk ∧
      (banishChosenByOwners s ids).1.physIds.Perm s.physIds ∧
      (banishChosenByOwners s ids).1.config = s.config ∧
      (banishChosenByOwners s ids).1.playRollback = s.playRollback
  | [], _, hwf, hok => ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | id :: rest, s, hwf, hok => by
    let owner := ((s.obj? id).map (·.owner)).getD ⟨0⟩
    obtain ⟨hw, ho, hp, hc, hr⟩ := banishManyObjs_inv owner false [id] hwf hok
    obtain ⟨hw', ho', hp', hc', hr'⟩ := banishChosenByOwners_inv rest hw ho
    exact ⟨hw', ho', hp'.trans hp, hc'.trans hc, hr'.trans hr⟩

/-- Banishing the full selection preserves match fields. -/
theorem banishChosenByOwners_ttr :
    ∀ (ids : List ObjId) (s : GameState),
      (banishChosenByOwners s ids).1.turn = s.turn ∧
      (banishChosenByOwners s ids).1.tournament = s.tournament ∧
      (banishChosenByOwners s ids).1.result = s.result
  | [], _ => ⟨rfl, rfl, rfl⟩
  | id :: rest, s => by
    let owner := ((s.obj? id).map (·.owner)).getD ⟨0⟩
    let first := banishManyObjs s owner false [id]
    have hfirst := banishManyObjs_ttr owner false [id] s
    have hrest := banishChosenByOwners_ttr rest first.1
    exact ⟨hrest.1.trans hfirst.1, hrest.2.1.trans hfirst.2.1, hrest.2.2.trans hfirst.2.2⟩

/-- Obtain one private choice per eligible hero before applying any of those movements (CR 1.8.6a). -/
def heldCardBatchFrames (s : GameState) (batch : HeldCardBatch) : List Frame :=
  let origin := if batch.fromArsenal then ZoneKind.arsenal else .hand
  let eligible := batch.remaining.dropWhile fun hero => s.lifeOf hero ≤ 0 || (s.zone (.player hero origin)).isEmpty
  match eligible with
  | [] =>
    if batch.selected.isEmpty then [] else
      [.run batch.controller batch.source false []
        [.prim (.moveChosenHeldCards batch.selected.reverse batch.destination)]]
  | hero :: later =>
    let bottom := batch.destination != .banish
    let choice : DeckSearchChoice :=
      { destination := .player hero (if bottom then .deck else .banished)
        reveal := false, mayFail := false, shuffleAfter := false, searchesDeck := false
        moveFaceDown := bottom
        bottomSelection := if bottom then some (.moveToBottom 1) else none
        heldCardBatch := some { batch with remaining := later } }
    [.chooseShuffleCards hero 1 (s.zone (.player hero origin)) [] false (some choice)]

/-- Attach resource waivers to the exact public objects banished by an instruction. -/
def grantBanishedCardWaivers (s : GameState) (controller : PlayerId) (source : ObjId)
    (events : List Event) : GameState :=
  let ids := events.filterMap fun
    | .banished _ id false _ => some id
    | _ => none
  let permissions := ids.zipIdx.map fun (id, index) =>
    let timestamp := s.nextTimestamp + index
    { id := timestamp, source, controller, target := .obj id
      op := .waiveBanishedCardResources, duration := .thisCombatChain, timestamp := ⟨timestamp⟩ : ContinuousEffect }
  { s with activeEffects := s.activeEffects ++ permissions, nextTimestamp := s.nextTimestamp + permissions.length }

/-- The top card or first matching card selected for a banished play permission. -/
def banishedPlayFromDeckCards (s : GameState) (ctrl : PlayerId) (filter : CardFilter) :
    BanishedDeckSource → List ObjId
  | .top owner => (s.zone (.player (evalPlayerRef s ctrl owner) .deck)).take 1
  | .topCount count => (s.zone (.player ctrl .deck)).take count
  | .revealThroughMatch =>
    ((cardsForReveal s (s.zone (.player ctrl .deck))).find? (fun id =>
      (s.revealedObjectFace? id).any (cardFaceMatches filter))).toList
  | .eachTop => (heroEffectOrder s ctrl).flatMap fun player => (s.zone (.player player .deck)).take 1

/-- The public reveal of the deck prefix through a selected card, or the whole deck if none matches. -/
def revealThroughDeckSelection (s : GameState) (ctrl : PlayerId) (selected : List ObjId) : List Event :=
  let cards := (s.zone (.player ctrl .deck)).takeWhile (fun id => !selected.contains id) ++ selected
  (cardsForReveal s cards).filterMap fun id => (s.cardDefOf? id).map (fun card => .revealed ctrl id card.id)

/-- Flip the exact declared equipment and award tokens only after checking its exposed Ward. -/
def turnTargetEquipmentFaceUp (s : GameState) (ctrl : PlayerId) (src : ObjId) (target : ObjRef)
    (token : CardId) (count : Nat) : GameState × List Event × List Frame :=
  match evalObjRef src target with
  | none => (s, [], [])
  | some id =>
    if !s.isEquippedFaceDownEquipment ctrl id then (s, [], []) else
    match s.obj? id, s.cardDefOf? id with
    | some object, some card =>
      let exposed := updateSingleObject s id (fun gear => { gear with faceDown := false })
      let ward := (exposed.characteristics id).any fun chars =>
        !chars.abilitiesLost && chars.keywords.any fun
          | .ward _ => true
          | _ => false
      let reward := if ward then [.run ctrl src false [] [.prim (.createToken .controller token count)]] else []
      (exposed, [.madePublic object.owner id card.id], reward)
    | _, _ => (s, [], [])

/-- Reveal an accepted hidden ability or turn equipped gear face up. -/
def equipmentFaceStep (s : GameState) (ctrl : PlayerId) (src : ObjId) (action : EquipmentFaceEffect) :
    GameState × List Event × List Frame :=
  if let .turnTargetFaceUpWithWardReward target token count := action then
    turnTargetEquipmentFaceUp s ctrl src target token count
  else match s.obj? src, s.cardDefOf? src with
  | some object, some card =>
    if !object.faceDown || !(s.equippedCardIds ctrl).contains src || object.controller != ctrl then
      (s, [], [])
    else
      let shown := [Event.madePublic object.owner src card.id]
      match action with
      | .turnTargetFaceUpWithWardReward .. => (s, [], [])
      | .turnSourceFaceUp =>
        (updateSingleObject s src (fun obj => { obj with faceDown := false }), shown, [])
      | .announceOptionalEquippedTrigger index =>
        match (s.objectFace? src).bind (fun face => face.abilities[index]?) with
        | some (.triggered .onOptionalStartOfTurnFaceDownEquipped false none none effect)
        | some (.triggered (.onOptionalHitFaceDownEquipped _) false none none effect) =>
          let trigger : PendingTrigger := {
            id := s.nextTimestamp, source := src, sourceLki := captureLki s src ctrl,
            controller := ctrl, abilityIdx := index, effect := effect.body }
          ({ s with pendingTriggers := s.pendingTriggers ++ [trigger], nextTimestamp := s.nextTimestamp + 1 }, shown, [])
        | _ => (s, [], [])
  | _, _ => (s, [], [])

/-- Empty replacement slots for a modular card, including those occupied by chain defenders. -/
def modularEquipChoices (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (allowOpponent : Bool) : List (PlayerId × EquipSlot) :=
  match s.equippedArmorZone? src with
  | none => []
  | some (_, current) =>
    if !(s.obj? src).any (!·.faceDown) ||
        !(s.characteristics src).any (fun face => face.types.contains .equipment) then [] else
    let players := if allowOpponent then livingPlayers s else [ctrl]
    players.flatMap fun player =>
      ([.head, .chest, .arms, .legs] : List EquipSlot).filterMap fun slot =>
        if equipSlotZone player slot == .player player current || (equippedArmor? s player slot).isSome
        then none else some (player, slot)

/-- Re-equip the same arena object, transferring its control if it changes players' zones. -/
def moveModularEquipment (s : GameState) (ctrl : PlayerId) (src : ObjId) (allowOpponent : Bool)
    (destination : Option (PlayerId × EquipSlot)) : GameState × List Event × List Frame :=
  let choices := modularEquipChoices s ctrl src allowOpponent
  match destination with
  | none =>
    let options := choices.map fun choice =>
      Effect.prim (.equipmentOperation (.moveModular allowOpponent (some choice)))
    (s, [], if options.isEmpty then [] else [.chooseModal ctrl src false [] options])
  | some (player, slot) =>
    if !(choices.contains (player, slot)) then (s, [], []) else
    let zone := equipSlotZone player slot
    match s.locate src with
    | none => (s, [], [])
    | some origin =>
      let faceDown := s.equipmentEquipsFaceDown src
      match applyRuleMove s src origin zone .top faceDown with
      | none => (s, [], [])
      | some (moved, id, events) =>
        let previous := ((s.characteristics src).map (·.controller)).getD ctrl
        let changed := if previous == player then [] else [Event.changedControl id previous player]
        (updateSingleObject moved id (installEquipmentObject player faceDown), events ++ changed, [])

/-- Read a hero's equipped slots, including objects that entered the chain while equipped. -/
def equippedSlotEntries (s : GameState) (player : PlayerId) : List (ObjId × ZoneKind) :=
  let slots := ZoneKind.equipmentSlots
  let installed := slots.flatMap fun slot => (s.zone (.player player slot)).map (·, slot)
  let remote := (s.combat.toList.flatMap (·.links)).flatMap fun link =>
    let defenders := link.defendingEquipmentOrigins.filter (fun (id, _) => link.defending.contains id)
    let attacker := link.attackSource.toList.flatMap fun id => link.attackSourceOrigin.toList.map (id, ·)
    (defenders ++ attacker).filterMap fun (id, origin) => match origin with
      | .player controller slot =>
        if controller == player && slots.contains slot && (s.zone .combatChain).contains id then some (id, slot)
        else none
      | _ => none
  (installed ++ remote).eraseDups

/-- Keep an equipped chain participant assigned to its new slot for the eventual chain close. -/
def reassignEquipmentOrigins (s : GameState) (id : ObjId) (destination : Zone) : GameState :=
  let combat := s.combat.map fun chain =>
    { chain with
      links := chain.links.map fun link =>
        let defenders := link.defendingEquipmentOrigins.map fun (defender, zone) =>
          (defender, if defender == id then destination else zone)
        { link with
          defendingEquipmentOrigins := defenders
          attackSourceOrigin := if link.attackSource == some id then some destination else link.attackSourceOrigin } }
  { s with combat }

/-- Equip an arena object while preserving all counters, facing, and combat participation. -/
def equipExistingEquipment (s : GameState) (id : ObjId) (previous player : PlayerId) (slot : ZoneKind) :
    GameState × List Event × List Frame :=
  let destination := Zone.player player slot
  let control := installEquipmentObject player (s.equipmentEquipsFaceDown id)
  if s.locate id == some .combatChain then
    (updateSingleObject (reassignEquipmentOrigins s id destination) id control,
      [.changedControl id previous player, .equippedOnChain id player], [])
  else
    match s.locate id with
    | none => (s, [], [])
    | some origin =>
      let faceDown := s.equipmentEquipsFaceDown id || (s.obj? id).any (·.faceDown)
      match applyRuleMove s id origin destination .top faceDown with
      | none => (s, [], [])
      | some (moved, current, events) =>
        (updateSingleObject moved current control, events ++ [.changedControl current previous player], [])

private theorem equipExistingEquipment_inv (id : ObjId) (previous player : PlayerId) (slot : ZoneKind)
    {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    let next := (equipExistingEquipment s id previous player slot).1
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧ next.config = s.config ∧ next.playRollback = s.playRollback := by
  let control := installEquipmentObject player (s.equipmentEquipsFaceDown id)
  unfold equipExistingEquipment
  dsimp only
  split
  · let equipped := reassignEquipmentOrigins s id (.player player slot)
    have hw := GameState.WF.congr (s2 := equipped) hwf rfl rfl rfl rfl
    have ho := GameState.OwnerOk.congr (s2 := equipped) hok rfl rfl
    have fields := updateSingleObject_meta equipped id control
    exact ⟨updateSingleObject_wf hw id control,
      updateSingleObject_ownerOk ho id (f := control) (fun _ => rfl),
      by rw [updateSingleObject_physIds equipped id (f := control) (fun _ => rfl)]; exact List.Perm.refl _,
      fields.1, fields.2⟩
  · split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · rename_i moved current events hm
        obtain ⟨hw, ho, hp, hc, hr⟩ := applyRuleMove_inv hwf hok hm
        have fields := updateSingleObject_meta moved current control
        exact ⟨updateSingleObject_wf hw current control,
          updateSingleObject_ownerOk ho current (f := control) (fun _ => rfl),
          by rw [updateSingleObject_physIds moved current (f := control) (fun _ => rfl)]; exact hp,
          fields.1.trans hc, fields.2.trans hr⟩

private theorem equipExistingEquipment_ttr (id : ObjId) (previous player : PlayerId) (slot : ZoneKind)
    (s : GameState) :
    let next := (equipExistingEquipment s id previous player slot).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
  unfold equipExistingEquipment
  dsimp only
  split
  · unfold updateSingleObject
    split <;> exact ⟨rfl, rfl, fun hr => hr⟩
  · split
    · exact ⟨rfl, rfl, fun hr => hr⟩
    · split
      · exact ⟨rfl, rfl, fun hr => hr⟩
      · rename_i moved current events hm
        obtain ⟨turn, tournament, result⟩ := applyRuleMove_ttr hm
        unfold updateSingleObject
        split <;> exact ⟨turn, tournament, fun hr => result ▸ hr⟩

/-- Recheck the receiving hero's equipped loadout, including occupied slots on the chain. -/
def equipmentFitsSlot (s : GameState) (player : PlayerId) (id : ObjId) (slot : ZoneKind) : Bool :=
  let occupied := equippedSlotEntries s player
  if slot == .weapon then
    let loadout := occupied.filterMap fun (card, slot) => if slot == .weapon then some card else none
    s.allowsWeaponEquip (.player player .weapon) (s.cardDefOf? id) &&
      ((id :: loadout).mapM s.cardDefOf?).any (weaponZoneCardsFit · (s.weaponZoneCapacity player))
  else !occupied.any (·.2 == slot)

/-- A chosen weapon position or armor slot for a card in inventory. -/
def inventoryEquipmentZoneKind : Option EquipSlot → ZoneKind
  | none => .weapon
  | some .head => .head
  | some .chest => .chest
  | some .arms => .arms
  | some .legs => .legs

/-- Registered cards and all matching empty zones in which the hero can equip each card. -/
def inventoryEquipmentChoices (s : GameState) (player : PlayerId) : List (ObjId × Option EquipSlot) :=
  (s.zone (.player player .inventory)).flatMap fun id =>
    match s.cardDefOf? id with
    | none => []
    | some card =>
      let slots := [none, some .head, some .chest, some .arms, some .legs].filter fun
        | none => card.isWeapon || card.isEquipment
        | some .head => card.isEquipment && (card.front.hasSubtype .head || card.front.keywords.contains .modular)
        | some .chest => card.isEquipment && (card.front.hasSubtype .chest || card.front.keywords.contains .modular)
        | some .arms => card.isEquipment && (card.front.hasSubtype .arms || card.front.keywords.contains .modular)
        | some .legs => card.isEquipment && (card.front.hasSubtype .legs || card.front.keywords.contains .modular)
      (slots.filter (fun slot => equipmentFitsSlot s player id (inventoryEquipmentZoneKind slot))).map (id, ·)

/-- Choose an equipment the other hero has equipped, then check whether it fits the receiver's loadout. -/
def takeEquippedEquipment (s : GameState) (ctrl : PlayerId) (src : ObjId) (player : PlayerRef)
    (selected : Option ObjId) : GameState × List Event × List Frame :=
  let previous := evalPlayerRef s ctrl player
  let candidates := (equippedSlotEntries s previous).filter fun (id, _) =>
    previous != ctrl && (s.characteristics id).any (fun chars =>
      chars.controller == previous && chars.types.contains .equipment)
  match selected with
  | none =>
    let choices := candidates.map fun (id, _) =>
      Effect.prim (.equipmentOperation (.takeEquippedEquipment (.seated previous) (some id)))
    let frames := match choices with
      | [] => []
      | [only] => [.run ctrl src false [] [only]]
      | _ => [.chooseModal ctrl src false [] choices]
    (s, [], frames)
  | some id =>
    match candidates.find? (·.1 == id) with
    | none => (s, [], [])
    | some (_, slot) =>
      if equipmentFitsSlot s ctrl id slot then equipExistingEquipment s id previous ctrl slot
      else (s, [], [])

/-- The exposed armor slots available to the effect (CR 3.0.1a). -/
def exposedFrostbiteChoices (s : GameState) (ctrl : PlayerId) (placement : ExposedArmorPlacement) :
    List (PlayerId × EquipSlot) :=
  let players := match placement with
    | .chooseAny => livingPlayers s
    | .chooseOpposing => (livingPlayers s).filter (· != ctrl)
    | .eachOf player => (livingPlayers s).filter (· == evalPlayerRef s ctrl player)
  players.flatMap fun player =>
    ([.head, .chest, .arms, .legs] : List EquipSlot).filterMap fun slot =>
      if (equippedArmor? s player slot).isNone then some (player, slot) else none

/-- Place a Frostbite batch in each selected zone, keeping creation credit with its creator. -/
def fillExposedFrostbiteZones (creator : PlayerId) (s : GameState) :
    List (PlayerId × EquipSlot) → GameState × List Event
  | [] => (s, [])
  | (player, slot) :: rest =>
    let frostbite : CardId := ⟨"ELE_111"⟩
    let count := 1
    let created := createTokens s player frostbite count 0 slot.zoneKind [] (some creator)
    let (after, events) := fillExposedFrostbiteZones creator created rest
    (after, List.replicate (created.nextId - s.nextId) (.tokenCreated creator player frostbite) ++ events)

/-- Placing Frostbite tokens only adds nonphysical objects to the board. -/
theorem fillExposedFrostbiteZones_inv (creator : PlayerId) (targets : List (PlayerId × EquipSlot))
    {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    let next := (fillExposedFrostbiteZones creator s targets).1
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧
      next.config = s.config ∧ next.playRollback = s.playRollback := by
  induction targets generalizing s with
  | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | cons target rest ih =>
    obtain ⟨player, slot⟩ := target
    let frostbite : CardId := ⟨"ELE_111"⟩
    let count := 1
    have wf := createTokens_wf player frostbite count hwf 0 slot.zoneKind [] (some creator)
    have owners := createTokens_ownerOk player frostbite count hwf hok 0 slot.zoneKind [] (some creator)
    have phys := createTokens_physIds player frostbite count hwf 0 slot.zoneKind [] (some creator)
    have fields := createTokens_meta player frostbite count s 0 slot.zoneKind [] (some creator)
    obtain ⟨hw, ho, hp, hc, hr⟩ := ih wf owners
    exact ⟨hw, ho, hp.trans phys, hc.trans fields.1, hr.trans fields.2⟩

/-- Placing Frostbite tokens preserves turn and tournament fields. -/
theorem fillExposedFrostbiteZones_ttr (creator : PlayerId) (s : GameState)
    (targets : List (PlayerId × EquipSlot)) :
    let next := (fillExposedFrostbiteZones creator s targets).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  induction targets generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons target rest ih =>
    obtain ⟨player, slot⟩ := target
    let frostbite : CardId := ⟨"ELE_111"⟩
    let count := 1
    let created := createTokens s player frostbite count 0 slot.zoneKind [] (some creator)
    obtain ⟨turn, tournament, result⟩ :=
      createTokens_ttr player frostbite count s 0 slot.zoneKind [] (some creator)
    obtain ⟨nextTurn, nextTournament, nextResult⟩ := ih created
    exact ⟨nextTurn.trans turn, nextTournament.trans tournament, nextResult.trans result⟩

/-- Select all eligible armor slots or revalidate the resolver's one selection. -/
def selectedExposedFrostbiteZones (choices : List (PlayerId × EquipSlot))
    (placement : ExposedArmorPlacement) (selected : Option (PlayerId × EquipSlot)) :
    List (PlayerId × EquipSlot) :=
  match placement with
  | .eachOf _ => choices
  | _ => (selected.filter choices.contains).toList

/-- Distribute the replaced Frostbite event among its original exposed slots. -/
def finishExposedFrostbite (s : GameState) (creator : PlayerId) (src : ObjId)
    (slots : List (PlayerId × EquipSlot)) (declined : List ObjId) (count : Nat) :
    GameState × List Event × List Frame :=
  match slots with
  | [] => (s, [], [])
  | (recipient, _) :: _ =>
    if count == 0 then (s, [], []) else
    let resume (selected : List (PlayerId × EquipSlot)) (passed : List ObjId) :=
      Effect.prim (.equipmentOperation (.resumeExposedFrostbite creator selected passed true count))
    let replacements := frostbiteCreationReplacements s recipient declined
    if !replacements.isEmpty then
      let passed := replacements.map Prod.fst ++ declined
      (s, [], [.chooseModal recipient src false [] (resume slots passed :: replacements.map Prod.snd)])
    else if count == slots.length then
      let placed := fillExposedFrostbiteZones creator s slots
      (placed.1, placed.2, [])
    else
      let options := slots.eraseDups.map fun slot =>
        resume (if count < slots.length then slots.erase slot else slots ++ [slot]) declined
      let frames := match options with
        | [] => []
        | [one] => [.run creator src false [] [one]]
        | _ => [.chooseModal creator src false [] options]
      (s, [], frames)

/-- Apply the ordinary token replacements to one Frostbite event in exposed armor slots. -/
def resolveExposedFrostbite (s : GameState) (creator : PlayerId) (src : ObjId)
    (slots : List (PlayerId × EquipSlot)) (declined : List ObjId := [])
    (countAdjusted : Bool := false) (count : Nat := 0) :
    GameState × List Event × List Frame :=
  match slots with
  | [] => (s, [], [])
  | (recipient, _) :: _ =>
    if countAdjusted then finishExposedFrostbite s creator src slots declined count else
      let frostbite : CardId := ⟨"ELE_111"⟩
      let finish (amount : Nat) (passed : List ObjId) :=
        Effect.prim (.equipmentOperation (.resumeExposedFrostbite creator slots passed true amount))
      if let some choice := orderedTokenCreation s src creator recipient frostbite slots.length finish then
        (s, [], [choice])
      else
        let amount := tokenCreationCount s recipient frostbite slots.length (some creator) -
          actionCardTokenReduction s src
        finishExposedFrostbite s creator src slots declined amount

/-- The exposed-slot replacement choice preserves the same invariants as ordinary creation. -/
theorem resolveExposedFrostbite_inv (creator : PlayerId) (src : ObjId) (targets : List (PlayerId × EquipSlot))
    {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (declined : List ObjId := [])
    (countAdjusted : Bool := false) (reductionsRemaining : Nat := 0) :
    let next := (resolveExposedFrostbite s creator src targets declined countAdjusted reductionsRemaining).1
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧
      next.config = s.config ∧ next.playRollback = s.playRollback := by
  unfold resolveExposedFrostbite finishExposedFrostbite
  dsimp only
  repeat' first
    | exact fillExposedFrostbiteZones_inv creator _ hwf hok
    | exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | split

/-- The exposed-slot replacement choice leaves the turn and tournament fields intact. -/
theorem resolveExposedFrostbite_ttr (creator : PlayerId) (src : ObjId) (s : GameState)
    (targets : List (PlayerId × EquipSlot)) (declined : List ObjId := [])
    (countAdjusted : Bool := false) (reductionsRemaining : Nat := 0) :
    let next := (resolveExposedFrostbite s creator src targets declined countAdjusted reductionsRemaining).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold resolveExposedFrostbite finishExposedFrostbite
  dsimp only
  repeat' first
    | exact fillExposedFrostbiteZones_ttr creator s _
    | exact ⟨rfl, rfl, rfl⟩
    | split

/-- Place Frostbite in all indicated slots or offer a single exposed slot during resolution. -/
def placeFrostbiteInExposed (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (placement : ExposedArmorPlacement) (selected : Option (PlayerId × EquipSlot)) :
    GameState × List Event × List Frame :=
  let choices := exposedFrostbiteChoices s ctrl placement
  let each := match placement with | .eachOf _ => true | _ => false
  let targets := selectedExposedFrostbiteZones choices placement selected
  let placed := resolveExposedFrostbite s ctrl src targets
  let options := choices.map fun choice =>
    Effect.prim (.equipmentOperation (.createFrostbiteAt placement (some choice)))
  (placed.1, placed.2.1, placed.2.2 ++
    if each || selected.isSome || options.isEmpty then [] else [.chooseModal ctrl src false [] options])

/-- The relevant links when a return effect may choose a defending card. -/
def defendingReturnLinks (s : GameState) (includePriorLinks : Bool)
    (exactLink : Option LinkId := none) : List ChainLink :=
  let links := if includePriorLinks then (s.combat.map (·.links)).getD []
    else (s.combat.bind CombatChain.activeLink?).toList
  links.filter fun link => exactLink.all (· == link.linkId)

/-- Check the weapon behind a link, using the attack snapshot if the weapon has left the arena. -/
def linkUsesControlledWeaponSubtype (s : GameState) (link : ChainLink) (controller : PlayerId)
    (subtype : Subtype) : Bool :=
  let live := (link.attackSource.filter (fun id => (s.locate id).any Zone.isArena)).bind s.characteristics
  let weaponMatches (types : List CardType) (subtypes : List Subtype) :=
    types.contains .weapon && subtypes.contains subtype
  link.attacker == controller &&
    ((live.map fun weapon => weaponMatches weapon.types weapon.subtypes).getD
      (weaponMatches link.attackLki.types link.attackLki.subtypes))

/-- Named Aura permanents, including Auras that originated in the arena and are attacking. -/
def controlledNamedAuras (s : GameState) (player : PlayerId) : List (ObjId × String) :=
  let arena := (installedArenaZones s).flatMap s.zone ++ installedAurasOnChain s
  arena.eraseDups.flatMap fun id =>
    ((s.characteristics id).filter (fun chars => chars.controller == player && chars.subtypes.contains .aura &&
      (s.obj? id).any (!·.faceDown))).toList.flatMap fun chars =>
        (chars.allNames.filter (!·.isEmpty)).map (id, ·)

/-- The interpreter's next choice or a validated transfer of one object. -/
inductive PermanentControlPlan where
  /-- Run the next frames without moving a permanent. -/
  | proceed (frames : List Frame)
  /-- Transfer a permanent and use the follow-up corresponding to the result. -/
  | change (giving receiving : PlayerId) (id : ObjId) (stealing : Bool) (success failure : List Frame)
  /-- Change control of a card that has yet to resolve, without moving it off the stack. -/
  | changeStack (giving receiving : PlayerId) (id : ObjId)

/-- Construct the choice or move from public control information at resolution. -/
def preparePermanentControl (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (instruction : PermanentControl) : PermanentControlPlan :=
  let effect (next : PermanentControl) := Effect.prim (.permanentControl next)
  let run (effects : List Effect) := Frame.run ctrl src false env effects
  let gold : CardFilter := { CardFilter.gold with types := [.token] }
  let modes (choices : List Effect) (chooser : Option PlayerId := none) :=
    PermanentControlPlan.proceed [.chooseModal ctrl src false env choices chooser]
  let select (giving receiving : PlayerId) (candidates : List ObjId) (chosen : ObjId)
      (success failure : List Frame) (stealing : Bool := false) :=
    if candidates.contains chosen then PermanentControlPlan.change giving receiving chosen stealing success failure
    else .proceed failure
  match instruction with
  | .gainLowCostItem previous id =>
    let giving := evalPlayerRef s ctrl previous
    if giving == ctrl || !(livingPlayers s).contains ctrl || !(controlledLowCostItems s giving).contains id then
      .proceed []
    else if (s.zone .stack).contains id then .changeStack giving ctrl id
    else .change giving ctrl id false [] []
  | .stealUntilActionPhaseEnd victim filter untapFirst chosen =>
    let giving := evalPlayerRef s ctrl victim
    let eligible := if giving == ctrl || !(livingPlayers s).contains ctrl then [] else
      (permanentDestructionChoices s giving filter).filter fun id =>
        (s.locate id).any fun
          | .player _ .permanent | .player _ .weapon => true
          | _ => false
    let equippedCanTransfer (id : ObjId) :=
      (s.locate id).any fun zone =>
        match zone with
        | .player _ .weapon => (s.cardDefOf? id).any (s.canEquipInWeaponZone ctrl)
        | .player _ .permanent => true
        | _ => false
    match chosen with
    | some id => select giving ctrl (eligible.filter equippedCanTransfer) id [] [] true
    | none =>
      let choices := eligible.map fun id =>
        let changes := if untapFirst then [Effect.prim (.tapCards (.selected (.declared id) false))] else []
        Effect.seqL (changes ++ [effect (.stealUntilActionPhaseEnd (.seated giving) filter untapFirst (some id))])
      match choices with
      | [] => .proceed []
      | [one] => .proceed [run [one]]
      | _ => modes choices
  | .returnAfterActionPhase previous borrower id _ =>
    if previous != borrower && (livingPlayers s).contains previous &&
        (permanentDestructionChoices s borrower .any).contains id then
      .change borrower previous id false [] []
    else .proceed []
  | .stealItems victim amount chosen =>
    let giving := evalPlayerRef s ctrl victim
    let candidates := (transferablePermanents s giving { subtypes := [.item] }).filter (!chosen.contains ·)
    if giving == ctrl || amount == 0 || !(livingPlayers s).contains ctrl then .proceed []
    else if amount ≤ chosen.length || candidates.isEmpty then
      .proceed [run (chosen.map (fun id => effect (.stealSelectedItem giving id)))]
    else if candidates.length + chosen.length ≤ amount then
      .proceed [run ((chosen ++ candidates).map (fun id => effect (.stealSelectedItem giving id)))]
    else
      modes (candidates.map (fun id => effect (.stealItems (.seated giving) amount (chosen ++ [id]))))
  | .stealSelectedItem giving id =>
    select giving ctrl (transferablePermanents s giving { subtypes := [.item] }) id [] [] true
  | .takeAuraTokenUntilEnd previous chosen =>
    let giving := evalPlayerRef s ctrl previous
    let candidates := transferCandidates s giving ctrl { types := [.token], subtypes := [.aura] }
    match chosen, candidates with
    | some id, _ => select giving ctrl candidates id [] []
    | none, [] => .proceed []
    | none, [id] => .change giving ctrl id false [] []
    | none, _ =>
      let choice : DeckSearchChoice := {
        destination := .player giving .permanent, reveal := false, mayFail := false,
        shuffleAfter := false, searchesDeck := false, exactSelectionCount := some 1,
        borrowAuraFrom := some (src, giving) }
      .proceed [.chooseShuffleCards ctrl 1 candidates [] false (some choice)]
  | .returnBorrowedPermanent owner borrower target =>
    if (transferCandidates s borrower owner .any).contains target then .change borrower owner target false [] []
    else .proceed []
  | .nameAndReturnAura owner chosen =>
    let candidates := controlledNamedAuras s (evalPlayerRef s ctrl owner)
    match chosen with
    | none => if candidates.isEmpty then .proceed [] else
      modes (.nop :: candidates.map fun choice => effect (.nameAndReturnAura owner (some choice)))
    | some (object, name) =>
      if !candidates.contains (object, name) then .proceed [] else
        .proceed [run [.prim (.nameCardForChain (some name)), .prim (.moveCard (.declared object) .hand .top false)]]
  | .returnNamedAuras owner =>
    let name := chosenChainCardName s src
    let returning := (controlledNamedAuras s (evalPlayerRef s ctrl owner)).filterMap fun (id, printed) =>
      if name == some printed then some id else none
    let moves := returning.eraseDups.map fun id => Effect.prim (.moveCard (.declared id) .hand .top false)
    .proceed (if moves.isEmpty then [] else [run moves])
  | .returnControlledToHand filter =>
    let options := (permanentDestructionChoices s ctrl filter).eraseDups.map fun id =>
      Effect.prim (.moveCard (.declared id) .hand .top false)
    match options with
    | [] => .proceed []
    | [only] => .proceed [run [only]]
    | _ => modes options
  | .stealOpposing filter =>
    let choices := (heroEffectOrder s (s.active.getD ctrl)).flatMap fun giving =>
      (transferCandidates s giving ctrl filter).map fun id =>
        effect (.transfer (.seated giving) (.seated ctrl) filter false (some id))
    match choices with
    | [] => .proceed []
    | [only] => .proceed [run [only]]
    | _ => modes choices
  | .transfer fromPlayer toPlayer filter drawIfUnchanged chosen =>
    let giving := evalPlayerRef s ctrl fromPlayer
    let receiving := evalPlayerRef s ctrl toPlayer
    let candidates := transferCandidates s giving receiving filter
    let fallback := if drawIfUnchanged then [effectDrawFrame ctrl src ctrl 1] else []
    match chosen with
    | none =>
      if candidates.isEmpty then .proceed fallback
      else modes (candidates.map fun id =>
        effect (.transfer (.seated giving) (.seated receiving) filter drawIfUnchanged (some id)))
    | some id => select giving receiving candidates id [] fallback (receiving == ctrl)
  | .stealGold previous createIfUnchanged chosen damageIfUnchanged =>
    let giving := evalPlayerRef s ctrl previous
    let candidates := transferCandidates s giving ctrl gold
    let fallback := (createIfUnchanged.toList.map fun token => run [.prim (.createToken .controller token 1)]) ++
      (if damageIfUnchanged == 0 || !(livingPlayers s).contains giving then [] else
        [run [.prim (.dealDamage .physical (.seated giving) (.const (Int.ofNat damageIfUnchanged)))]])
    match chosen with
    | none =>
      if candidates.isEmpty then .proceed fallback
      else modes (candidates.map fun id =>
        effect (.stealGold (.seated giving) createIfUnchanged (some id) damageIfUnchanged))
    | some id => select giving ctrl candidates id [] fallback true
  | .giveGold recipient chosen =>
    let others := (livingPlayers s).filter (· != ctrl)
    let candidates := transferablePermanents s ctrl gold
    if others.isEmpty || candidates.isEmpty then .proceed [] else
    match recipient.or (if others.length == 1 then others.head? else none) with
    | none => modes (.nop :: others.map fun player => effect (.giveGold (some player)))
    | some receiving =>
      if !others.contains receiving then .proceed [] else
      match chosen with
      | none => modes (.nop :: candidates.map fun id => effect (.giveGold (some receiving) (some id)))
      | some id => select ctrl receiving candidates id [run [.prim (.moveCard .self_ .deck .bottom false)]] []
  | .demandGold victim damage remaining chosen =>
    let giving := evalPlayerRef s ctrl victim
    let thief := (s.zone (.player ctrl .hero)).any fun id =>
      (s.characteristics id).any (·.supertypes.contains (.class_ .thief))
    let count := remaining.getD (if thief then 2 else 1)
    if count == 0 || !(livingPlayers s).contains giving then .proceed [] else
    let again := if count > 1 then [effect (.demandGold (.seated giving) damage (some (count - 1)))] else []
    let decline := Effect.prim (.dealDamage .generic (.seated giving) (.const (Int.ofNat damage)))
    let failure := [run (decline :: again)]
    let candidates := transferCandidates s giving ctrl gold
    match chosen with
    | none =>
      if candidates.isEmpty then .proceed failure
      else modes (.seqL (decline :: again) :: candidates.map fun id =>
        effect (.demandGold (.seated giving) damage (some count) (some id))) (some giving)
    | some id => select giving ctrl candidates id [run again] failure
  | .raidGold reward remaining gained chosen =>
    let own := s.controlledGoldCount ctrl
    let eligible := remaining.getD ((livingPlayers s).filter fun player =>
      player != ctrl && own < s.controlledGoldCount player)
    match eligible with
    | [] =>
      let bonus := match reward with
        | .power amount => ContinuousMod.addPower (.const amount)
        | .keyword keyword => .grantKeyword keyword
      .proceed (if gained then [run [.grant (.nextAttack .any) bonus .thisTurn]] else [])
    | giving :: rest =>
      let candidates := transferCandidates s giving ctrl gold
      let resume (tookGold : Bool) := [run [effect (.raidGold reward (some rest) (gained || tookGold))]]
      match chosen with
      | none =>
        if candidates.isEmpty then .proceed (resume false)
        else modes (candidates.map fun id => effect (.raidGold reward (some eligible) gained (some id)))
      | some id => select giving ctrl candidates id (resume true) (resume false) true

/-- Prepare a shared macro counter change and any Gold tokens it awards (TRP A.7). -/
def resolveTreasureIsland (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (instruction : TreasureIslandEffect) : Option TreasureIsland × List Frame :=
  match s.treasureIsland with
  | none => (none, [])
  | some island =>
    let thief := (s.zone (.player ctrl .hero)).any fun id =>
      (s.characteristics id).any (·.supertypes.contains (.class_ .thief))
    let claim (requested : Nat) (reward : Bool) :=
      let amount := min island.gold requested
      let frames := if reward && amount > 0 then
          [Frame.run ctrl src false env [.prim (.createToken .controller ⟨"DYN_243"⟩ amount)]]
        else []
      (some { island with gold := island.gold - amount }, frames)
    let offer (choice : TreasureIslandEffect) :=
      (some island, [Frame.chooseModal ctrl src false env [.prim (.treasureIsland choice), .nop]])
    match instruction with
    | .addGold false => (some { island with gold := island.gold + 1 }, [])
    | .addGold true => offer (.addGold false)
    | .claimDamage amount => claim amount true
    | .divvyUp => claim (if thief then island.gold else (island.gold + 1) / 2) true
    | .takeOne false => if island.gold == 0 then (some island, []) else offer (.takeOne true)
    | .takeOne true => claim 1 thief

/-- Prepare a mixed arcane batch from the announced hero and Ally targets. -/
def mixedArcaneDamagePlan (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (amount : Nat) (first : Option ArcaneDamageFirst) :
    List ReplacementEffect × List Frame :=
  let info := s.layerMeta.getD src.n { controller := ctrl }
  match info.heroTarget.filter (fun hero => s.turnOrder.contains hero && s.lifeOf hero > 0) with
  | none => (s.activeReplacements, [])
  | some hero =>
    let allies := info.playLivingTargets.filter fun id =>
      (livingPermanent? s id).any (·.1 == hero) && (s.characteristics id).any (·.subtypes.contains .ally)
    let damage := modifiedDamageAmount s src .arcane amount
    let batch : DamageBatch :=
      { controller := ctrl, source := src, remaining := [(hero, damage)]
        livingRemaining := allies.map (·, damage) }
    match first with
    | none =>
      if allies.isEmpty || !damageBatchHasSharedReplacement s ctrl src .arcane damage then
        (s.activeReplacements, nextDamageBatchFrame s batch)
      else
        let choices := (ArcaneDamageFirst.hero :: allies.map ArcaneDamageFirst.ally).map fun recipient =>
          Effect.prim (.arcaneDamageToMany (.declaredHeroAndAllies amount (some recipient)))
        (s.activeReplacements, [.chooseModal ctrl src false env choices])
    | some .hero => (s.activeReplacements, nextDamageBatchFrame s batch)
    | some (.ally first) =>
      if !allies.contains first then (s.activeReplacements, nextDamageBatchFrame s batch) else
        let ordered := { batch with
          livingRemaining := (first :: allies.erase first).map (·, damage)
          livingFirst := true }
        (s.activeReplacements, nextDamageBatchFrame s ordered)

/-- Collect a batch from the selected living objects, ordering one-shot replacements when needed. -/
def livingArcaneDamagePlan (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (amount : Nat) (targets : List ObjId) (first : Option ObjId) :
    List ReplacementEffect × DamageBatch × List Frame :=
  let damage := modifiedDamageAmount s src .arcane amount
  let ordered := if let some id := first then
      if targets.contains id then id :: targets.erase id else targets
    else targets
  let heroOf := fun id => s.turnOrder.find? fun player => s.isHeroTarget player id && s.lifeOf player > 0
  let heroes := ordered.filterMap fun id => (heroOf id).map (·, damage)
  let living := ordered.filterMap fun id => if (livingPermanent? s id).isSome then some (id, damage) else none
  let batch : DamageBatch := { controller := ctrl, source := src, remaining := heroes, livingRemaining := living }
  let shared := damageBatchHasSharedReplacement s ctrl src .arcane damage
  let orderMatters := shared || heroes.countP (fun (player, n) => hasDamageReplacement s player .arcane n (some ctrl)) > 1
  if damage == 0 then (s.activeReplacements, { batch with livingRemaining := [] }, [])
  else if first.isNone && ordered.length > 1 && orderMatters then
    let choices := ordered.map fun id => Effect.prim (.arcaneDamageToMany (.livingObjects amount targets (some id)))
    (s.activeReplacements, batch, [.chooseModal (s.active.getD ctrl) src false env choices])
  else if let some id := ordered.head? then
    let prepared := { batch with livingRemaining := living.filter (fun (other, _) => other != id) }
    let livingFirst := livingDamagePreventionFrame? s ctrl src id .arcane damage true (batch := some prepared)
    (s.activeReplacements, batch, livingFirst.elim (nextDamageBatchFrame s batch) (· :: []))
  else (s.activeReplacements, batch, [])

/-- Prepare one damage event affecting all living opponents, possibly including its controller. -/
def opposingDamageBatchFrames (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (kind : DamageKind) (amount : Nat) (includeController : Bool := false) : List Frame :=
  if amount == 0 then [] else
  let damage := modifiedDamageAmount s src kind amount
  let remaining := (heroEffectOrder s ctrl includeController).map (·, damage)
  let canReplace := remaining.countP fun (player, power) =>
    hasDamageReplacement s player kind power (some ctrl)
  let shared := damageBatchHasSharedReplacement s ctrl src kind damage
  if remaining.length > 1 && (shared || canReplace > 1) then
    [.chooseDamageOrder (s.active.getD ctrl) ctrl src remaining kind]
  else nextDamageBatchFrame s { controller := ctrl, source := src, remaining, kind }

/-- Prepare one non-combat damage event for all living Allies controlled by the hit hero. -/
def allyHitDamageBatch (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (victim : PlayerId) (amount : Nat) : DamageBatch :=
  let allies := (permanentDestructionChoices s victim { subtypes := [.ally] }).filter fun id =>
    (livingPermanent? s id).any (·.1 == victim)
  { controller := ctrl, source := src, remaining := [], kind := .generic
    livingRemaining := allies.map (·, amount) }

/-- Installed abilities replacing a first positive life gain by any of their controller's opponents. -/
def firstOpposingLifeGainReplacements (s : GameState) (player : PlayerId) (amount : Nat) :
    List (PlayerId × Effect) :=
  ((activationArenaZones s).flatMap s.zone).eraseDups.flatMap fun source =>
    if (s.obj? source).any (·.faceDown) then [] else
    let live := s.characteristics source
    if !live.any (fun chars => chars.controller != player && !chars.abilitiesLost &&
        !(s.lifeGainsThisTurn.any (fun (hero, _) => hero != chars.controller))) then [] else
    let owner := (live.map (·.controller)).getD player
    let abilities := ((s.objectFace? source).map (·.abilities)).getD []
    abilities.zipIdx.filterMap fun
      | (.static_ none .self_ (.replaceFirstOpposingLifeGain token), index) =>
        if s.triggeredThisTurn.contains (source, index) then none else
          some (owner, Effect.prim (.lifeGainEffect (.applyOpposingLossAndTokens source index owner amount token)))
      | _ => none

/-- Resolve a life gain, giving the turn player the first replacement controller choice (CR 6.5.2). -/
def gainLifeStep (s : GameState) (ctrl : PlayerId) (src : ObjId) (player : PlayerId) (amount : Nat) :
    GameState × List Event × List Frame :=
  if amount == 0 || lifeGainForbidden s player then (s, [], []) else
  let ongoing := s.activeEffects.filterMap fun effect =>
    if effect.op == .replaceNextLifeGainWithLoss then
      some (effect.controller, Effect.prim (.lifeGainEffect (.applyLossReplacement effect.id player amount)))
    else none
  let replacements := ongoing ++ firstOpposingLifeGainReplacements s player amount
  let players := (replacements.map Prod.fst).eraseDups
  let firstChoice (owner : PlayerId) : Effect :=
    let choices := (replacements.filter (·.1 == owner)).map Prod.snd
    match choices with
    | [choice] => choice
    | _ => .chooseOneL choices (.seated owner)
  match players with
  | [] =>
    let updated := s.setLife player (s.lifeOf player + Int.ofNat amount)
    ({ updated with lifeGainsThisTurn := (player, amount) :: s.lifeGainsThisTurn }, [.lifeGained player amount], [])
  | [owner] => (s, [], [.run ctrl src false [] [firstChoice owner]])
  | _ =>
    let decision := Effect.chooseOneL (players.map firstChoice) (.seated (s.active.getD ctrl))
    (s, [], [.run ctrl src false [] [decision]])

/-- Public objects controlled by the player that can receive a counter instruction. -/
def controlledCounterTargets (s : GameState) (player : PlayerId) (filter : CardFilter)
    (includeStack : Bool) : List ObjId :=
  let zones := if includeStack then .stack :: activationArenaZones s else activationArenaZones s
  (zones.flatMap s.zone).filter fun id =>
    (s.obj? id).any (fun obj => !obj.faceDown) &&
      (s.characteristics id).any (fun chars =>
        chars.controller == player && !chars.types.contains .hero &&
          (s.objectFace? id).any (fun base => cardFaceMatches filter { base with
            name := chars.name, splitNames := chars.names, supertypes := chars.supertypes, types := chars.types,
            subtypes := chars.subtypes, keywords := chars.keywords, color := chars.color, extraColors := chars.extraColors,
            cost := chars.cost, power := chars.power, defense := chars.defense }))

/-- Counter donors may be either public cards on the stack or controlled arena objects. -/
def counterGatherChoices (s : GameState) (ctrl : PlayerId) (src : ObjId) (kind : CounterKind)
    (filter : CardFilter) : List (ObjId × Nat) :=
  (((activationArenaZones s).flatMap s.zone) ++ s.zone .stack).eraseDups.filterMap fun id => do
    if id == src || !(matchesPublicCombatCard s filter id (includeTokens := true)) then none else
    let live ← s.characteristics id
    let object ← s.obj? id
    let count := object.counterCount kind
    if live.controller == ctrl && count > 0 then some (id, count) else none

/-- Move the indicated counters and report the ones that left the donor. -/
def moveObjectCounters (s : GameState) (donor recipient : ObjId) (kind : CounterKind) (count : Nat) :
    GameState × List Event × List Frame :=
  let spent := updateSingleObject s donor (·.removeCounterVal kind count)
  (updateSingleObject spent recipient (·.addCounterVal kind count), counterRemovalEvents s donor kind count, [])

theorem moveObjectCounters_inv (donor recipient : ObjId) (kind : CounterKind) (count : Nat)
    {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) :
    let next := (moveObjectCounters s donor recipient kind count).1
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧
      next.config = s.config ∧ next.playRollback = s.playRollback := by
  let remove := fun object : Object => object.removeCounterVal kind count
  let add := fun object : Object => object.addCounterVal kind count
  let spent := updateSingleObject s donor remove
  have h1 := updateSingleObject_meta s donor remove
  have h2 := updateSingleObject_meta spent recipient add
  have phys := updateSingleObject_physIds s donor (Object.removeCounterVal_kind · kind count)
  have phys' := updateSingleObject_physIds spent recipient (Object.addCounterVal_kind · kind count)
  exact ⟨updateSingleObject_wf (updateSingleObject_wf hwf donor remove) recipient add,
    updateSingleObject_ownerOk (updateSingleObject_ownerOk hok donor (Object.removeCounterVal_owner · kind count))
      recipient (Object.addCounterVal_owner · kind count), List.Perm.of_eq (phys'.trans phys),
    h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Runechant damage searches by controller because multiple grants cover the same event. -/
def appliesRunechantPreventionDenial (ctrl : PlayerId) (effect : ContinuousEffect) : Bool :=
  effect.op == .nextRunechantDamageUnpreventable && effect.target == .player ctrl &&
    !effect.waitsForNextTurn

/-- Consume every outstanding grant for one positive Runechant damage event. -/
def consumeRunechantPreventionDenials (s : GameState) (ctrl : PlayerId) (amount : Nat) : GameState :=
  { s with activeEffects := if amount == 0 then s.activeEffects
      else s.activeEffects.filter (!appliesRunechantPreventionDenial ctrl ·) }

/-- Face substitutions belonging to a hero's current form, including a copied demi-hero. -/
def isDirectHeroFormEffect (hero : ObjId) (effect : ContinuousEffect) : Bool :=
  effect.target == .obj hero &&
    (match effect.op with
     | .copyFace _ => true
     | .grantOwnedCardHeroClass => effect.source == hero
     | _ => false)

/-- Read the selected demi-hero and give it the same base life as the player's original hero. -/
def demiHeroCopy? (s : GameState) (ctrl : PlayerId) (card : CardId) : Option (ObjId × CardFace) := do
  let hero ← s.heroTargetObject? ctrl
  let base ← s.baseCardDefOf? hero
  let face ← (s.cards.find? card).map (·.front)
  if !face.types.contains .demiHero || (s.copiableObjectFace? hero).any (·.name == face.name) then none
  else some (hero, { face with life := base.front.life, types := insertUnique .hero face.types })

/-- Available Classic Constructed Living Legends, using the configured CC list if supplied. -/
def livingLegendHeroChoices (s : GameState) (known : List String) : List CardDef :=
  let configured := s.config.banList.livingLegendHeroes
  let names := if s.config.format == .classicConstructed && !configured.isEmpty then configured else known
  names.eraseDups.filterMap fun name =>
    s.cards.cards.find? (fun card => card.isAdultHero && card.front.name == name)

/-- A resolving effect can generate an attack without activating its permanent. -/
def generatedArenaAttackPlan? (s : GameState) (ctrl : PlayerId) (src : ObjId) (subtype : Subtype) :
    Option (ObjId × Option AttackTarget) := do
  let info ← s.layerMeta.get? src.n
  let source ← if subtype == .ally then info.allyEntryAttackSource else info.weaponTarget
  let chars ← s.characteristics source
  let canAttack := if subtype == .ally then chars.life.any (· > 0) else chars.types.contains .weapon
  if chars.controller != ctrl || !canAttack || !chars.subtypes.contains subtype then none
  else some (source, info.attackRecipient)

/-- A generated attack proxy begins with the source's current properties and no paid ability. -/
def generatedArenaAttackObject (s : GameState) (ctrl : PlayerId) (source : ObjId) : Object :=
  { kind := .attackProxy source (some (captureLki s source ctrl)), owner := ctrl, controller := ctrl
    timestamp := ⟨s.nextTimestamp⟩ }

/-- Append a generated attack below ordinary layers; it becomes available at the next link. -/
def enqueueGeneratedArenaAttack (s : GameState) (ctrl : PlayerId) (src : ObjId) (subtype : Subtype) : GameState :=
  match generatedArenaAttackPlan? s ctrl src subtype with
  | none => s
  | some (source, recipient) =>
    match addObject s .stack (generatedArenaAttackObject s ctrl source) .bottom with
    | none => s
    | some (queued, layer) =>
      let (info, effects) := consumeNextAttackEffects queued layer {
        controller := ctrl, attackRecipient := recipient, generatedAttack := true, nextAttackEffectsConsumed := true
      } (paidPlay := false)
      { queued with layerMeta := queued.layerMeta.insert layer.n info, activeEffects := effects }

/-- Apply an upkeep filter only to visible matching cards. Ordinary recovery can choose any card. -/
def banishedRecoveryEligible (s : GameState) (reward : BanishedRecoveryReward) (id : ObjId) : Bool :=
  (s.obj? id).any (·.kind.isCard) &&
    match reward with
    | .maintainSource filter => (s.obj? id).any (!·.faceDown) && matchesPublicCombatCard s filter id
    | _ => true

/-- An unpaid maintenance effect destroys its predicate's source. -/
def banishedRecoveryFailure : BanishedRecoveryReward → Option Effect
  | .maintainSource _ => some (.prim (.destroy .self_))
  | _ => none

/-- Permit one exact eligible graveyard object to be played for the rest of this turn. -/
def allowExactGraveyardPlay (s : GameState) (controller : PlayerId) (source : ObjId)
    (card : Option ObjId) (waiveBaseResources : Bool := false) : GameState :=
  let effects := (card.filter (s.faceUpGraveyardContents controller).contains).toList.map fun id =>
    { id := s.nextTimestamp, source, controller, target := .obj id
      op := if waiveBaseResources then .allowGraveyardPlayWaivesBaseResources else .allowGraveyardPlay
      duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ : ContinuousEffect }
  { s with activeEffects := s.activeEffects ++ effects, nextTimestamp := s.nextTimestamp + effects.length }

/-- Record one simultaneous life loss for the heroes that missed a power threshold. -/
def loseLifeForHeroes (s : GameState) : List PlayerId → GameState
  | [] => s
  | player :: rest => loseLifeForHeroes (s.loseLife player 1) rest

theorem loseLifeForHeroes_inv (players : List PlayerId) {s : GameState}
    (hwf : s.WF) (hok : s.OwnerOk) :
    let after := loseLifeForHeroes s players
    after.WF ∧ after.OwnerOk ∧ after.physIds = s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  induction players generalizing s with
  | nil => exact ⟨hwf, hok, rfl, rfl, rfl⟩
  | cons player rest ih =>
    exact ih (GameState.WF.congr hwf rfl rfl rfl rfl) (GameState.OwnerOk.congr hok rfl rfl)

theorem loseLifeForHeroes_ttr (s : GameState) (players : List PlayerId) :
    let after := loseLifeForHeroes s players
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  induction players generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons player rest ih => exact ih (s.loseLife player 1)

/-- Resolve one hero's choice, preserving clockwise order and deferring life loss to the end. -/
def banishHandForPowerStep (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (minimum : Int) (players losses : List PlayerId)
    (selected : Option ObjId) : GameState × List Event × List Frame :=
  match players with
  | [] =>
    let after := checkHeroDefeat (loseLifeForHeroes s losses.reverse)
    (after, losses.reverse.map (fun player => .lifeLost player 1), [])
  | player :: rest =>
    let hand := s.zone (.player player .hand)
    let effect (remaining lose : List PlayerId) (card : Option ObjId) :=
      Effect.prim (.heroGroup (.banishHandForPower minimum (some remaining) lose card))
    let proceed lose := Frame.run ctrl src false env [effect rest lose none]
    match selected with
    | none =>
      match hand with
      | [] => (s, [], [proceed (player :: losses)])
      | [card] => (s, [], [.run ctrl src false env [effect players losses (some card)]])
      | _ =>
        let options := hand.map (fun card => effect players losses (some card))
        (s, [], [.chooseModal ctrl src false env options (some player)])
    | some card =>
      let (after, events) := banishManyObjs s player false (hand.filter (· == card))
      let enough := events.any fun
        | .banished _ id false _ =>
          (after.characteristics id).any (fun chars => chars.power.any (fun power => decide (minimum ≤ power)))
        | _ => false
      (after, events, [proceed (if enough then losses else player :: losses)])

theorem banishHandForPowerStep_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (ctrl : PlayerId) (src : ObjId) (env : List (VarId × Int)) (minimum : Int)
    (players losses : List PlayerId) (selected : Option ObjId) :
    let after := (banishHandForPowerStep s ctrl src env minimum players losses selected).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  cases players with
  | nil =>
    let paid := loseLifeForHeroes s losses.reverse
    obtain ⟨hw, ho, hp, hc, hr⟩ := loseLifeForHeroes_inv losses.reverse hwf hok
    have fields := checkHeroDefeat_config_rollback paid
    exact ⟨checkHeroDefeat_wf hw, checkHeroDefeat_ownerOk ho,
      by
        change (checkHeroDefeat paid).physIds.Perm s.physIds
        rw [checkHeroDefeat_physIds, hp],
      fields.1.trans hc, fields.2.trans hr⟩
  | cons player rest =>
    cases selected with
    | none =>
      unfold banishHandForPowerStep
      dsimp only
      split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some card => exact banishManyObjs_inv player false ((s.zone (.player player .hand)).filter (· == card)) hwf hok

theorem banishHandForPowerStep_ttr (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (minimum : Int) (players losses : List PlayerId) (selected : Option ObjId) :
    let after := (banishHandForPowerStep s ctrl src env minimum players losses selected).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ (after.result = none → s.result = none) := by
  cases players with
  | nil =>
    have paid := loseLifeForHeroes_ttr s losses.reverse
    have defeat := checkHeroDefeat_ttr_core (loseLifeForHeroes s losses.reverse)
    exact ⟨defeat.1.trans paid.1, defeat.2.1.trans paid.2.1, fun h => paid.2.2.symm.trans (defeat.2.2 h)⟩
  | cons player rest =>
    cases selected with
    | none =>
      unfold banishHandForPowerStep
      dsimp only
      split <;> exact ⟨rfl, rfl, id⟩
    | some card =>
      have h := banishManyObjs_ttr player false ((s.zone (.player player .hand)).filter (· == card)) s
      exact ⟨h.1, h.2.1, fun noneResult => h.2.2 ▸ noneResult⟩

/-- Take the current haunt count after paying the animation cost. -/
def animateEquipmentObject (turn : Nat) (counter : CounterKind) (classType : ClassType)
    (resources : Nat) (obj : Object) : Object :=
  let count := Int.ofNat (obj.counterCount counter)
  let face : CardFace := {
    name := "", subtypes := [.ally], supertypes := [.class_ classType], power := some count, life := some count
    keywords := [.phantasm]
    abilities := [.activated .action true { actionPoints := 1, resources } [] none false
      { body := .prim .allyAttack }] }
  { obj with life := some count, animatedAlly := some (turn, face) }

/-- Whether this effect is a Phantasm trigger for the given attack. -/
def isPhantasmForAttack (attack : ObjId) : Effect → Bool
  | .prim (.phantasmOperation (.resolve source _)) => source == attack
  | .prim (.phantasmOperation (.recheckAttack source)) => source == attack
  | _ => false

/-- Stack layers that resolve Phantasm for this attack. -/
def phantasmLayerIds (s : GameState) (attack : ObjId) : List ObjId :=
  (s.zone .stack).filter fun id =>
    ((s.layerMeta.get? id.n).bind (·.triggerEffect)).any (isPhantasmForAttack attack)

/-- Negate stacked and waiting Phantasm triggers for this exact attack. -/
def negatePhantasmLayers (s : GameState) (attack : ObjId) : GameState :=
  let layers := phantasmLayerIds s attack
  let removed := removeNonPhysicalObjects s layers
  { removed with
    layerMeta := layers.foldl (fun entries id => entries.erase id.n) removed.layerMeta
    pendingTriggers := removed.pendingTriggers.filter (fun trigger => !isPhantasmForAttack attack trigger.effect) }

private theorem negatePhantasmLayers_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (attack : ObjId) :
    (negatePhantasmLayers s attack).WF ∧ (negatePhantasmLayers s attack).OwnerOk ∧
    (negatePhantasmLayers s attack).physIds.Perm s.physIds ∧
      (negatePhantasmLayers s attack).config = s.config ∧
      (negatePhantasmLayers s attack).playRollback = s.playRollback := by
  unfold negatePhantasmLayers
  dsimp only
  obtain ⟨hw, ho, hp, hc, hr⟩ := removeNonPhysicalObjects_inv hwf hok _
  exact ⟨GameState.WF.congr hw rfl rfl rfl rfl,
    GameState.OwnerOk.congr ho rfl rfl, hp, hc, hr⟩
/-- Record only the actual reveals, grouped by their original zones. -/
def revealHandAndArsenal (s : GameState) (owner : PlayerId) (filter : CardFilter) :
    List Event × List ObjId × List ObjId :=
  if s.drawRevealSearchProhibited then ([], [], []) else
  let matching (id : ObjId) := (s.revealedObjectFace? id).any (cardFaceMatches filter)
  let visible (zone : ZoneKind) := (s.zone (.player owner zone)).filterMap fun id =>
    (s.cardDefOf? id).map (fun card => (id, card.id))
  let arsenal := visible .arsenal
  let hand := visible .hand
  let reveals := (arsenal ++ hand).map fun (id, card) => Event.revealed owner id card
  (reveals, (arsenal.map Prod.fst).filter matching, (hand.map Prod.fst).filter matching)

/-- Traversal applies to the same exposed face that produced the instruction. -/
def canTraverse (s : GameState) (ctrl : PlayerId) (src : ObjId) (fromBack : Bool)
    (requirement : TraverseRequirement) : Bool :=
  let expected := if fromBack then FaceState.back else .front
  let qualified : Bool := match requirement with
    | .creations card minimum => decide (minimum ≤ s.objectsCreatedThisTurn.count (ctrl, card))
    | .creationOrActivation card => s.objectsCreatedThisTurn.contains (ctrl, card) ||
        s.objectAbilitiesActivatedThisTurn.contains (ctrl, card)
  qualified && (s.locate src).any Zone.isArena && (s.obj? src).any (fun object =>
    !object.faceDown && object.faceState == expected) && (s.baseCardDefOf? src).any (·.back.isSome)

/-- Run a clash and queue any earned delayed reward only after its final result. -/
def executeClash (s : GameState) (ctrl : PlayerId) (src : ObjId) (opposing : PlayerRef)
    (award : ClashAward) (mayBottom : Bool) (comparison : Option ClashComparison) (switchEffect : Option Nat) :
    GameState × List Event × List Frame :=
  let opponent := match opposing with
    | .defendingHero =>
      (s.combat.bind fun chain => chain.links.find? fun (link : ChainLink) =>
        link.targetsHero && (link.attack == some src || link.attackSource == some src)).map ChainLink.defender
    | _ => some (evalPlayerRef s ctrl opposing)
  let outcome := (opponent.map (fun player =>
    clashResolution s ctrl player src award mayBottom comparison switchEffect)).getD
      (s.activeEffects, s.failedClashThisTurn, [], [])
  let (effects, failed, events, frames) := outcome
  let bonuses := (comparison.map (·.revealBonuses)).getD []
  let winner := events.findSome? fun
    | .clashed _ _ player => player
    | _ => none
  let rewards := bonuses.filter (fun boost =>
    winner == some boost.benefited && playerStillAlive s boost.beneficiary)
  let triggers := rewards.zipIdx.map fun (boost, offset) =>
    ({ id := s.nextTimestamp + offset, controller := boost.beneficiary, source := boost.source
       sourceLki := captureLki s boost.source boost.beneficiary
       effect := .prim (.createToken .controller boost.reward 1) } : PendingTrigger)
  ({ s with
      failedClashThisTurn := failed
      activeEffects := effects
      pendingTriggers := s.pendingTriggers ++ triggers
      nextTimestamp := s.nextTimestamp + triggers.length },
    events, frames)

set_option maxHeartbeats 1000000

/-- Whether this shared event carries its own attack instruction. -/
def isPalaceAttackEvent (s : GameState) (id : ObjId) : Bool :=
  s.config.smashPalace && (s.cardDefOf? id).any fun card =>
    card.front.hasType .event && card.front.playEffect.any (·.palaceAttackAllHeroes)

/-- Flip the shared event card as a regular public stack layer under the turn player's control. -/
def revealPalaceEvent (s : GameState) (player : PlayerId) : GameState × List Event :=
  if !s.config.smashPalace then (s, []) else
  match (s.zone .eventDeck).head? with
  | none => (s, [])
  | some top =>
    match moveObj s top .stack .top false with
    | none => (s, [])
    | some (moved, layer) =>
      let ready := updateSingleObject moved layer (fun object => { object with controller := player })
      let publicCard := (ready.cardDefOf? layer).toList.map
        (fun card => Event.madePublic player layer card.id)
      let attack := isPalaceAttackEvent ready layer
      let targets := if attack then (heroEffectOrder ready player).map AttackTarget.hero else []
      let info : LayerInfo := {
        controller := player, attackTargetsExplicit := attack,
        attackRecipient := targets.head?, additionalAttackRecipients := targets.drop 1 }
      let combat := if attack then some ({ step := .layer } : CombatChain) else ready.combat
      ({ ready with combat, layerMeta := ready.layerMeta.insert layer.n info },
        Event.moved top layer .eventDeck .stack :: publicCard)


/-- Flipping a shared event moves a physical card without changing its owner. -/
theorem revealPalaceEvent_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (player : PlayerId) :
    let after := (revealPalaceEvent s player).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  unfold revealPalaceEvent
  dsimp only
  split
  · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  · split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · rename_i top _
      cases moved : moveObj s top .stack .top false with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some result =>
        obtain ⟨board, layer⟩ := result
        let control := fun object : Object => { object with controller := player }
        have wf := updateSingleObject_wf (moveObj_wf hwf moved) layer control
        have owners := updateSingleObject_ownerOk (moveObj_ownerOk hwf hok moved) layer (f := control) (fun _ => rfl)
        have ids := updateSingleObject_physIds board layer (f := control) (fun _ => rfl)
        have fields := updateSingleObject_meta board layer control
        have moveFields := moveObj_config_rollback moved
        exact ⟨GameState.WF.congr wf rfl rfl rfl rfl, GameState.OwnerOk.congr owners rfl rfl,
          by change (updateSingleObject board layer control).physIds.Perm s.physIds
             rw [ids]; exact moveObj_physIds hwf moved,
          fields.1.trans moveFields.1, fields.2.trans moveFields.2⟩

/-- The shared event flip leaves the turn, tournament, and result untouched. -/
theorem revealPalaceEvent_ttr (s : GameState) (player : PlayerId) :
    let after := (revealPalaceEvent s player).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  unfold revealPalaceEvent
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · rename_i top _
      cases moved : moveObj s top .stack .top false with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some result =>
        obtain ⟨board, layer⟩ := result
        obtain ⟨turn, tournament, outcome⟩ := moveObj_ttr_core moved
        obtain ⟨keptTurn, keptTournament, keptOutcome⟩ := updatePalaceController_ttr board layer player
        exact ⟨keptTurn.trans turn, keptTournament.trans tournament, keptOutcome.trans outcome⟩

/-- Recycle the resolving shared event before looking for its replacement on top. -/
def finishPalaceEventShuffle (s : GameState) (player : PlayerId) (source : ObjId) : GameState × List Event :=
  match moveRuleObj s source .eventDeck .bottom true with
  | none => revealPalaceEvent s player
  | some (board, returned) =>
    let flipped := revealPalaceEvent board player
    (flipped.1, ruleMoveEvents s source returned .stack .eventDeck ++ flipped.2)

/-- Recycling and flipping shared events preserves the physical board invariants. -/
theorem finishPalaceEventShuffle_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (player : PlayerId) (source : ObjId) :
    let after := (finishPalaceEventShuffle s player source).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  unfold finishPalaceEventShuffle
  cases moved : moveRuleObj s source .eventDeck .bottom true with
  | none => exact revealPalaceEvent_inv hwf hok player
  | some result =>
    obtain ⟨board, returned⟩ := result
    obtain ⟨wf, owners, ids, config, rollback⟩ :=
      revealPalaceEvent_inv (moveObj_wf hwf moved) (moveObj_ownerOk hwf hok moved) player
    let fields := moveObj_config_rollback moved
    exact ⟨wf, owners, ids.trans (moveObj_physIds hwf moved), config.trans fields.1, rollback.trans fields.2⟩

/-- Recycling and flipping shared events preserves turn and tournament metadata. -/
theorem finishPalaceEventShuffle_ttr (s : GameState) (player : PlayerId) (source : ObjId) :
    let after := (finishPalaceEventShuffle s player source).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  unfold finishPalaceEventShuffle
  cases moved : moveRuleObj s source .eventDeck .bottom true with
  | none => exact revealPalaceEvent_ttr s player
  | some result =>
    obtain ⟨board, returned⟩ := result
    obtain ⟨turn, tournament, outcome⟩ := revealPalaceEvent_ttr board player
    obtain ⟨movedTurn, movedTournament, movedOutcome⟩ := moveObj_ttr_core moved
    exact ⟨turn.trans movedTurn, tournament.trans movedTournament, outcome.trans movedOutcome⟩

/-- Find the open printed slot for a currently resolving shared equipment card. -/
def palaceEquipmentDestination? (s : GameState) (player : PlayerId) (source : ObjId) : Option Zone := do
  if !isPalaceEvent s source || !(s.zone .stack).contains source then none else
    let card ← s.cardDefOf? source
    match card.equipSlot? with
    | some slot =>
      let kind := inventoryEquipmentZoneKind (some slot)
      if equipmentFitsSlot s player source kind then some (.player player kind) else none
    | none =>
      let offHand := (equippedSlotEntries s player).any fun (id, slot) =>
        slot == .weapon && (s.cardDefOf? id).any CardDef.isOffHand
      if card.isOffHand && !offHand && equipmentFitsSlot s player source .weapon then
        some (.player player .weapon) else none

/-- Put the resolving physical event into its chosen open equipment zone. -/
def equipPalaceEvent (s : GameState) (player : PlayerId) (source : ObjId) (destination : Zone) :
    GameState × List Event :=
  match moveRuleObj s source destination .top false with
  | none => (s, [])
  | some (board, installed) =>
    let ready := updateSingleObject board installed (fun object => { object with controller := player })
    (ready, ruleMoveEvents s source installed .stack destination)

/-- A successful event equip changes control while preserving physical and owner invariants. -/
theorem equipPalaceEvent_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (player : PlayerId) (source : ObjId) (destination : Zone) :
    let after := (equipPalaceEvent s player source destination).1
    after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
      after.playRollback = s.playRollback := by
  unfold equipPalaceEvent
  cases moved : moveRuleObj s source destination .top false with
  | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | some result =>
    obtain ⟨board, installed⟩ := result
    let control := fun object : Object => { object with controller := player }
    have wf := updateSingleObject_wf (moveObj_wf hwf moved) installed control
    have owners := updateSingleObject_ownerOk (moveObj_ownerOk hwf hok moved) installed (f := control) (fun _ => rfl)
    have ids := updateSingleObject_physIds board installed (f := control) (fun _ => rfl)
    have fields := updateSingleObject_meta board installed control
    have moveFields := moveObj_config_rollback moved
    exact ⟨wf, owners,
      by change (updateSingleObject board installed control).physIds.Perm s.physIds
         rw [ids]; exact moveObj_physIds hwf moved,
      fields.1.trans moveFields.1, fields.2.trans moveFields.2⟩

/-- Event equipment entry preserves the current turn and tournament state. -/
theorem equipPalaceEvent_ttr (s : GameState) (player : PlayerId) (source : ObjId) (destination : Zone) :
    let after := (equipPalaceEvent s player source destination).1
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  unfold equipPalaceEvent
  cases moved : moveRuleObj s source destination .top false with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some result =>
    obtain ⟨board, installed⟩ := result
    obtain ⟨turn, tournament, outcome⟩ := moveObj_ttr_core moved
    obtain ⟨keptTurn, keptTournament, keptOutcome⟩ := updatePalaceController_ttr board installed player
    exact ⟨keptTurn.trans turn, keptTournament.trans tournament, keptOutcome.trans outcome⟩

/-- Return eligible selected and remaining Aura tokens with nonoverlapping names. -/
def namedAuraDestructionChoices (s : GameState) (player : PlayerId) (selected : List ObjId) :
    List ObjId × List ObjId :=
  let candidates := permanentDestructionChoices s player { types := [.token], subtypes := [.aura] }
  let names (id : ObjId) := ((s.characteristics id).map DerivedChars.allNames).getD []
  let (chosen, used) := selected.foldl (fun (chosen, used) id =>
    let available := names id
    if !candidates.contains id || available.isEmpty || available.any used.contains then (chosen, used)
    else (chosen ++ [id], used ++ available)) ([], [])
  let remaining := candidates.filter fun id =>
    let available := names id
    !available.isEmpty && !available.any used.contains
  (chosen, remaining)

/-- Interpret a private deck-top view and its continuation. -/
def executeDeckTopLook (s : GameState) (ctrl : PlayerId) (src : ObjId) (env : List (VarId × Int))
    (who : PlayerRef) (mode : DeckTopLook) : GameState × List Event × List Frame :=
  let owner := evalPlayerRef s ctrl who
  let deck := Zone.player owner .deck
  let valid := who != .defendingHero || (s.combat.bind CombatChain.activeLink?).any ChainLink.targetsHero
  let top := if valid then (s.zone deck).take 1 else []
  match mode with
  | .chooseColorToGuess =>
    let viewed := (s.zone deck).head?
    let choices := ([.red, .yellow, .blue] : List ColorStrip).map fun color =>
      Effect.prim (.lookAtDeckTop (.seated owner) (.askColorGuess color viewed))
    (s, [], acknowledgePrivateCards ctrl viewed.toList ++ [.chooseModal ctrl src false env choices])
  | .askColorGuess color viewed =>
    let guessing := s.combat.bind fun chain => do
      let link ← chain.activeLink?
      let attack ← link.attack
      if !(s.zone .combatChain).contains attack then none else
      let live := ((link.attackSource.or link.attack).bind s.characteristics).map (·.controller)
      let player := live.getD link.attacker
      if s.lifeOf player > 0 then some player else none
    let choices := guessing.toList.map fun player =>
      let options := [true, false].map fun same =>
        Effect.prim (.lookAtDeckTop (.seated owner) (.checkColorGuess color viewed player same))
      Frame.chooseModal ctrl src false env options (some player)
    (s, [], choices)
  | .checkColorGuess color viewed player same =>
    let card := viewed.filter ((s.zone deck).contains)
    let colorMatches := card.any fun id => (s.characteristics id).any (·.color == some color)
    let follow := if same == colorMatches then [] else
      [Frame.run ctrl src false env [.prim (.discardChoice (.seated player) .any (.const 1))]]
    (s, [], acknowledgePrivateCards player card.toList ++ follow)
  | .reorderThenBanishForContract count attacks =>
    let defender := (s.combat.bind CombatChain.activeLink?).filter ChainLink.targetsHero
    let target := if who == .defendingHero then defender.map (·.defender) else some owner
    let owner := target.getD owner
    let deck := Zone.player owner .deck
    let viewed := if target.isSome then (s.zone deck).take count else []
    let choice : DeckSearchChoice :=
      { destination := deck, reveal := false, mayFail := false, shuffleAfter := false
        exactSelectionCount := some viewed.length, searchesDeck := false, viewedCards := some viewed
        topSelection := some viewed.length, reorderTop := true }
    let look := if viewed.length < 2 then
        let place := if deckTopMovesToBottom s then viewed.map (fun card =>
          Frame.run ctrl src false env [.prim (.putChosenDeckCardOnTop (.seated owner) card)]) else []
        acknowledgePrivateCards ctrl viewed ++ place
      else [.chooseShuffleCards ctrl viewed.length viewed [] false (some choice)]
    let reward : Effect := .grant (.liveAttacks attacks) (.grantKeyword .goAgain) .thisCombatChain
    let previous := s.completedContractsThisTurn.count ctrl
    let follow := Frame.run ctrl src false env [
      .prim (.banishTopDeck (.seated owner) 1 false),
      .ifThen (.completedContractsAbove previous) reward .nop ]
    (s, [], if viewed.isEmpty then [] else look ++ [follow])
  | .buryPrefix viewed (filter, token) =>
    let ids := viewed.filter (s.zone deck).contains
    let (buried, events) := moveManyObjs s ids.reverse (.player owner .graveyard) .top false
    let count := events.countP fun
      | .moved previous _ (.player fromOwner .deck) (.player toOwner .graveyard) =>
        fromOwner == owner && toOwner == owner && (s.objectFace? previous).any (cardFaceMatches filter)
      | _ => false
    let follow := if count == 0 then [] else
      [Frame.run ctrl src false env [.prim (.createToken .controller token count)]]
    (buried, events, follow)
  | .finishPrefixPitch viewed chosen filter reward =>
    let next := [Frame.run ctrl src false env
      [.prim (.lookAtDeckTop (.seated owner) (.buryPrefix viewed reward))]]
    let selected := chosen.filter fun id =>
      viewed.contains id && canPitchCard s owner id .deck && (s.objectFace? id).any (cardFaceMatches filter)
    match selected with
    | none => (s, [], next)
    | some id =>
      match pitchOne s owner id .deck with
      | none => (s, [], next)
      | some (pitched, _, events) => (pitched, events, next)
  | .pitchTop filter reward =>
    match (s.zone deck).head? with
    | none => (s, [], [])
    | some id =>
      match pitchOne s owner id .deck with
      | none => (s, [], [])
      | some (pitched, current, events) =>
        let qualifies := (pitched.objectFace? current).any (cardFaceMatches filter)
        let follow := match reward with
          | .crowd kind => Effect.prim (.crowdRespond (.player (.seated owner)) kind)
          | .token token => .prim (.createToken (.seated owner) token 1)
        (pitched, events, if qualifies then [.run ctrl src false env [follow]] else [])
  | .pitchFromPrefix count filter reward =>
    let viewed := (s.zone deck).take count
    let candidates := viewed.filter fun id =>
      canPitchCard s owner id .deck && (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice := {
      destination := deck, reveal := false, mayFail := true, shuffleAfter := false,
      searchesDeck := false, viewedCards := some viewed,
      pitchDeckPrefix := some { source := src, owner, filter, reward } }
    (s, [], if viewed.isEmpty then [] else [.chooseShuffleCards ctrl 1 candidates [] false (some choice)])
  | .look =>
    (s, [], acknowledgePrivateCards ctrl top)
  | .lookThenMayBottom =>
    let next :=
      let choice : DeckSearchChoice := {
        destination := .player owner .deck, reveal := false, mayFail := true
        shuffleAfter := false, searchesDeck := false, viewedCards := some top
        bottomSelection := some (.viewedTop owner) }
      if top.isEmpty then [] else [.chooseShuffleCards ctrl 1 top [] false (some choice)]
    (s, [], next)
  | .mayLookAndMayBottom =>
    let next :=
      if top.isEmpty then [] else
        [.chooseModal ctrl src false env [
          .prim (.lookAtDeckTop (.seated owner) .mayBottomBlind),
          .prim (.lookAtDeckTop (.seated owner) .lookThenMayBottom) ]]
    (s, [], next)
  | .mayBottomBlind =>
    let next :=
      if top.isEmpty then [] else
        [.chooseMay ctrl src false env (.prim (.putChosenDeckCardsOnBottom (.seated owner) top)) .nop]
    (s, [], next)
  | .mayLoadArrow bonus =>
    let next :=
      let eligible := top.filter fun id => (s.objectFace? id).any (·.hasSubtype .arrow)
      if eligible.isEmpty || !s.hasArsenalSpace ctrl then acknowledgePrivateCards ctrl top
      else
        let choice : DeckSearchChoice := {
          destination := .player ctrl .arsenal, reveal := false, mayFail := true
          shuffleAfter := false, searchesDeck := false, viewedCards := some top
          arsenalEntryBonus := some (src, bonus) }
        [.chooseShuffleCards ctrl 1 eligible [] false (some choice)]
    (s, [], next)

/-- Read the attacker's visible top card with the name declared for this source. -/
def namedAttackerTop? (s : GameState) (src : ObjId) : Option (PlayerId × String × ObjId × CardDef) := do
  let link ← s.combat.bind CombatChain.activeLink?
  let name ← chosenChainCardName s src
  let (id, card) ← revealedDeckTop s link.attacker
  return (link.attacker, name, id, card)

/-- Reveal the attacker's top card and search only after it matches the chosen name. -/
def revealNamedThenSearchAttacker (s : GameState) (ctrl : PlayerId) (src : ObjId) (limit : Nat) :
    GameState × List Event × List Frame :=
  match namedAttackerTop? s src with
  | none => (s, [], [])
  | some (player, name, id, card) =>
    let reveal := Event.revealed player id card.id
    let filter := { CardFilter.any with nameIn := [name] }
    if !(s.revealedObjectFace? id).any (cardFaceMatches filter) then (s, [reveal], []) else
    let (banished, events) := banishManyObjs s ctrl false [id]
    let viewed := ([ZoneKind.hand, .deck, .arsenal].flatMap fun zone => banished.zone (.player player zone))
    let candidates := viewed.filter fun candidate =>
      (banished.revealedObjectFace? candidate).any (cardFaceMatches filter)
    let search : DeckSearchChoice := {
      destination := .player player .banished, reveal := false, mayFail := true
      shuffleDeckOwner := some player, viewedCards := some viewed
      banishingPlayer := some ctrl, banishingSource := some (ctrl, src) }
    let next := if candidates.isEmpty then [.chanceShuffle (.player player .deck)]
      else [.chooseShuffleCards ctrl limit candidates [] false (some search)]
    (banished, reveal :: events, next)

/-- Execute a single atomic `Prim`, returning `(newState, emittedEvents, pushedFrames)`.
Total by design: impossible instructions become no-ops (CR 1.0.1b). -/
def execPrim (s : GameState) (ctrl : PlayerId) (src : ObjId) (env : List (VarId × Int))
    (p : Prim) : GameState × List Event × List Frame :=
  match p with
  | .draw pref n origin =>
    let target := evalPlayerRef s ctrl pref
    let cnt := clampNonNeg (evalNumExpr s ctrl env n (some src))
    finishDrawEffect s ctrl src { recipient := target, count := cnt, origin }
  | .finishDraw request => finishDrawEffect s ctrl src request
  | .drawOnNextAttackActionHit amount =>
    let delayed : DelayedTrigger :=
      { id := s.nextTimestamp, controller := ctrl, source := src
        sourceLki := some (captureLki s src ctrl)
        watch := .nextAttackActionHitThisTurn s.turn
        effect := .prim (.draw .controller (.const amount)) }
    ({ s with
        delayedTriggers := s.delayedTriggers ++ [delayed]
        nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .suppressNextAttackActionHit =>
    let delayed : DelayedTrigger := {
      id := s.nextTimestamp, controller := ctrl, source := src
      sourceLki := some (captureLki s src ctrl)
      watch := .suppressNextAttackActionHitThisTurn s.turn
      effect := .nop }
    ({ s with delayedTriggers := s.delayedTriggers ++ [delayed], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .gainLife pref n =>
    gainLifeStep s ctrl src (evalPlayerRef s ctrl pref) (clampNonNeg (evalNumExpr s ctrl env n (some src)))
  | .lifeGainEffect .installLossReplacement =>
    let effect : ContinuousEffect := {
      id := s.nextTimestamp, source := src, controller := ctrl, target := .player ctrl
      op := .replaceNextLifeGainWithLoss, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
    ({ s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .lifeGainEffect .prohibitThisTurn =>
    let restrictions := (allPlayers s.playerCount).zipIdx.map fun (player, index) =>
      let timestamp := s.nextTimestamp + index
      ({ id := timestamp, source := src, controller := ctrl, target := .player player
         op := .cantGainLife, duration := .thisTurn, timestamp := ⟨timestamp⟩ } : ContinuousEffect)
    ({ s with activeEffects := s.activeEffects ++ restrictions, nextTimestamp := s.nextTimestamp + restrictions.length }, [], [])
  | .lifeGainEffect (.applyLossReplacement id player amount) =>
    let loss := Effect.prim (.loseLife (.seated player) (.const amount))
    let remaining := s.activeEffects.filter fun effect =>
      effect.id != id || effect.op != .replaceNextLifeGainWithLoss
    ({ s with activeEffects := remaining }, [], [.run ctrl src false [] [loss]])
  | .lifeGainEffect (.applyOpposingLossAndTokens source index controller amount token) =>
    let used := insertUnique (source, index) s.triggeredThisTurn
    let effects : List Effect := [
      .prim (.loseLife .controller (.const amount)), .prim (.createToken .controller token amount) ]
    ({ s with triggeredThisTurn := used }, [], [.run controller source false [] effects])
  | .loseLife pref n =>
    let target := evalPlayerRef s ctrl pref
    let amt := clampNonNeg (evalNumExpr s ctrl env n (some src))
    let s1 := checkHeroDefeat (s.loseLife target amt)
    (s1, if amt == 0 then [] else [.lifeLost target amt], [])
  | .lifeLossEffect .bloodDebt =>
    if s.heroHasStaticModifier ctrl .replaceBloodDebtLifeLoss then
      let (exiled, events) := banishManyObjs s ctrl false ((s.zone (.player ctrl .deck)).take 1)
      (exiled, events, [])
    else
      (checkHeroDefeat (s.loseLife ctrl 1), [.lifeLost ctrl 1, .bloodDebtLifeLost ctrl], [])
  | .lifeLossEffect (.forPhasePermanentCount _ threshold snapshot) =>
    let frames := snapshot.toList.map fun (player, count) =>
      let loss := Effect.prim (.loseLife (.seated player) (.const (Int.ofNat count)))
      let destruction := if threshold ≤ count then [Effect.prim (.destroy .self_)] else []
      Frame.run ctrl src false env (loss :: destruction)
    (s, [], frames)
  | .lifeLossEffect (.payLifeForTokens maximum token) =>
    let available := min maximum (s.lifeOf ctrl).toNat
    let options := (List.range available).map fun index =>
      let amount := index + 1
      Effect.seqL [.prim (.loseLife .controller (.const (Int.ofNat amount))), .prim (.createToken .controller token amount)]
    (s, [], if options.isEmpty then [] else [.chooseModal ctrl src false env (.nop :: options)])
  | .lifeLossEffect (.opposingLivingDamageSources amount) =>
    let sources := s.livingSourcesDamagingHeroesThisTurn.filterMap fun (card, target) =>
      if target == ctrl then some card else none
    let allies := sources.filterMap fun card => do
      let (owner, _) ← livingPermanent? s card
      if (s.characteristics card).any (·.subtypes.contains .ally) then some (owner, card) else none
    let losses := (heroEffectOrder s ctrl false).flatMap fun opponent =>
      let hero := if (s.heroTargetObject? opponent).any sources.contains then
        [Effect.prim (.loseLife (.seated opponent) (.const (Int.ofNat amount)))] else []
      hero ++ (allies.filterMap fun (owner, card) =>
        if owner == opponent then some (Effect.prim (.lifeLossEffect (.livingCard card amount))) else none)
    (s, [], if losses.isEmpty then [] else [.run ctrl src false env losses, .gameStateProcess])
  | .lifeLossEffect (.livingCard card amount) =>
    match livingPermanent? s card with
    | some (_, life) => (updateSingleObject s card (settleLivingDamage life amount none),
        [.livingCardLostLife card amount], [])
    | none => (s, [], [])
  | .copyHeroUntilNextTurn target =>
    let face := (evalObjRef src target).bind fun hero =>
      if s.turnOrder.any (fun player => s.isHeroTarget player hero) then s.copiableObjectFace? hero
      else none
    match face with
    | some copied =>
      if !s.isHeroTarget ctrl src then (s, [], []) else
      let copy : ContinuousEffect :=
        { id := s.nextTimestamp, source := src, controller := ctrl, target := .obj src
          op := .copyFace copied, duration := .untilStartOfNextTurn, timestamp := ⟨s.nextTimestamp⟩ }
      let grant := { copy with id := s.nextTimestamp + 1, op := .grantOwnedCardHeroClass }
      let changed := { s with
        activeEffects := s.activeEffects ++ [copy, grant], nextTimestamp := s.nextTimestamp + 2 }
      let life := s.lifeAfterHeroCopy changed ctrl src
      (changed.setLife ctrl life, [], if life == 0 then [.gameStateProcess] else [])
    | none => (s, [], [])
  | .adjustExtremeHeroLife highest delta token =>
    let frames := (uniqueLifeExtreme? s highest).toList.map fun player =>
      let change := if delta < 0 then Prim.loseLife .controller (.const (-delta))
        else .gainLife .controller (.const delta)
      let reward := token.toList.map fun id => Effect.prim (.createToken .controller id 1)
      Frame.run player src false env (.prim change :: reward)
    (s, [], frames)
  | .dealDamage kind pref n preventable =>
    let target := evalPlayerRef s ctrl pref
    let amt := modifiedDamageAmount s src kind (clampNonNeg (evalNumExpr s ctrl env n (some src)))
    match damagePreventionFrame? s target kind amt none (some (ctrl, src)) (preventable := preventable) with
    | some frame => (s, [], [frame])
    | none =>
      let (s1, es) := applyDamageWithPrevention s target kind amt (some (ctrl, src)) (preventable := preventable)
      (s1, es, [])
  | .dealDamageToLiving kind ref n preventable =>
    let amount := modifiedDamageAmount s src kind (clampNonNeg (evalNumExpr s ctrl env n (some src)))
    match (evalObjRef src ref).bind (fun id => (livingPermanent? s id).map (id, ·)) with
    | none => (s, [], [])
    | some (id, controller, life) =>
      if amount == 0 then (s, [], []) else
        executeSingleLivingDamage s ctrl src id kind controller life amount preventable
  | .amp player amount =>
    let controller := evalPlayerRef s ctrl player
    let modifier : ReplacementEffect :=
      { id := s.nextTimestamp, source := src, controller, stage := .standard, action := .ampDamage amount }
    ({ s with activeReplacements := s.activeReplacements ++ [modifier], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .ampAmount player amount =>
    let count := clampNonNeg (evalNumExpr s ctrl env amount (some src))
    let follow := if count == 0 then [] else [.run ctrl src false env [.prim (.amp player count)]]
    (s, [], follow)
  | .arcaneDamageToMany .afterDestroyingDeclaredAuras =>
    let info := s.layerMeta.getD src.n { controller := ctrl }
    match info.heroTarget with
    | none => (s, [], [])
    | some hero =>
      let targets := info.playControlledTargets.filter (zeroCostAuraTargets s hero).contains
      let (after, events) := destroyManyObjsByEffect s ctrl targets
      let destroyed := events.countP fun | .destroyed _ => true | _ => false
      let body := Effect.prim (.dealDamage .arcane (.seated hero) (.const (Int.ofNat destroyed)))
      (after, events, if destroyed == 0 then [] else [.run ctrl src false env [body]])
  | .arcaneDamageToMany (.runechant recipient) =>
    let target := evalPlayerRef s ctrl recipient
    let amount := modifiedDamageAmount s src .arcane 1
    let preventable := !(s.activeEffects.any (appliesRunechantPreventionDenial ctrl))
    let ready := consumeRunechantPreventionDenials s ctrl amount
    match damagePreventionFrame? ready target .arcane amount none (some (ctrl, src)) (preventable := preventable) with
    | some frame => (ready, [], [frame])
    | none =>
      let (damaged, events) := applyDamageWithPrevention ready target .arcane amount (some (ctrl, src))
        (preventable := preventable)
      (damaged, events, [])
  | .arcaneDamageToMany (.fromHero target amount) =>
    let recipient := evalPlayerRef s ctrl target
    let frames := if (s.heroTargetObject? recipient).isSome then
      (s.heroTargetObject? ctrl).toList.map fun hero =>
        Frame.run ctrl hero false env [.prim (.dealDamage .arcane (.seated recipient) (.const (Int.ofNat amount)))]
      else []
    (s, [], frames)
  | .arcaneDamageToMany (.fromHeroToLiving target amount) =>
    let frames := (s.heroTargetObject? ctrl).toList.map fun hero =>
      Frame.run ctrl hero false env [.prim (.dealDamageToLiving .arcane target (.const (Int.ofNat amount)))]
    (s, [], frames)
  | .arcaneDamageToMany (.fromActiveAttackAction source amount) =>
    let frames := (evalObjRef src source).toList.flatMap fun card =>
      (unresolvedActiveLink? s).toList.filterMap fun link =>
        if (s.zone .combatChain).contains card && (link.attack == some card || link.defending.contains card) then
          some (Frame.run ctrl card false env
            [.prim (.dealDamage .arcane (.seated link.defender) (.const (Int.ofNat amount)))])
        else none
    (s, [], frames)
  | .arcaneDamageToMany (.pair first second amount) =>
    let p := evalPlayerRef s ctrl first
    let q := evalPlayerRef s ctrl second
    let damage (base : Nat) := modifiedDamageAmount s src .arcane base
    let remaining := if p == q then [(p, damage (amount + amount))] else
      [(p, damage amount), (q, damage amount)]
    let batch : DamageBatch := { controller := ctrl, source := src, remaining }
    let frames :=
      if amount == 0 then []
      else if p != q && (damageBatchHasSharedReplacement s ctrl src .arcane (damage amount) ||
          (hasDamageReplacement s p .arcane (damage amount) (some ctrl) &&
            hasDamageReplacement s q .arcane (damage amount) (some ctrl))) then
        [.chooseDamageOrder (s.active.getD ctrl) ctrl src remaining]
      else nextDamageBatchFrame s batch
    (s, [], frames)
  | .arcaneDamageToMany (.opponents amount includeController) =>
    (s, [], opposingDamageBatchFrames s ctrl src .arcane amount includeController)
  | .arcaneDamageToMany (.chosenOpponent amount) =>
    let choices := (livingPlayers s).filter (· != ctrl) |>.map fun hero =>
      Effect.prim (.dealDamage .arcane (.seated hero) (.const (Int.ofNat amount)))
    let frames := match choices with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env choices]
    (s, [], frames)
  | .arcaneDamageToMany (.declaredHeroAndAllies amount first) =>
    let plan := mixedArcaneDamagePlan s ctrl src env amount first
    ({ s with activeReplacements := plan.1 }, [], plan.2)
  | .arcaneDamageToMany (.livingObjects amount targets first) =>
    let (replacements, batch, frames) := livingArcaneDamagePlan s ctrl src env amount targets first
    let ready := { s with activeReplacements := replacements }
    if frames.isEmpty && batch.remaining.isEmpty && !batch.livingRemaining.isEmpty then
      let (damaged, events) := applyDamageBatch ready batch
      (damaged, events, [])
    else (ready, [], frames)
  | .revealSelfInArsenal =>
    if s.locate src == some (.player ctrl .arsenal) && (s.obj? src).any (·.faceDown) then
      let exposed := updateSingleObject s src (fun object => { object with faceDown := false })
      let events := (s.cardDefOf? src).toList.map (fun card => .madePublic ctrl src card.id)
      (exposed, events, [])
    else (s, [], [])
  | .gainAP pref n =>
    let target := evalPlayerRef s ctrl pref
    let amt := clampNonNeg (evalNumExpr s ctrl env n (some src))
    if s.active == some target && s.phase == .actionPhase then
      (s.setPool target ((s.poolOf target).addActionPoints amt), [], [])
    else (s, [], [])
  | .recordDieResult value =>
    ({ s with dieResultsThisTurn := (ctrl, value) :: s.dieResultsThisTurn }, [.dieRolled ctrl value], [])
  | .gainResource pref n =>
    let target := evalPlayerRef s ctrl pref
    let amt := clampNonNeg (evalNumExpr s ctrl env n (some src))
    let changed := s.setPool target ((s.poolOf target).addResources amt)
    ({ changed with effectResourceGainedThisTurn := s.effectResourceGainedThisTurn || amt > 0 }, [], [])
  | .gainChi pref n =>
    let target := evalPlayerRef s ctrl pref
    let amt := clampNonNeg (evalNumExpr s ctrl env n (some src))
    (s.setPool target ((s.poolOf target).addChi amt), [], [])
  | .opt pref n =>
    let target := evalPlayerRef s ctrl pref
    (s, [], [.optStep target n])
  | .optValue pref n =>
    let target := evalPlayerRef s ctrl pref
    let count := clampNonNeg (evalNumExpr s ctrl env n (some src))
    (s, [], [.optStep target count])
  | .openBoosters none =>
    let names := (s.cards.cards.filterMap (fun card =>
      if card.front.hasType .action then some card.front.name else none)).eraseDups
    let choices := names.map fun name => Effect.prim (.openBoosters (some name))
    if choices.isEmpty then (s, [], [])
    else (s, [], [.chooseModal ctrl src false env choices])
  | .banishNamedOpposingGraveyardCards none =>
    let choices := (knownCardNames s).map fun name => Effect.prim (.banishNamedOpposingGraveyardCards (some name))
    (s, [], if choices.isEmpty then [] else [.chooseModal ctrl src false env choices])
  | .banishNamedOpposingGraveyardCards (some name) =>
    if !(knownCardNames s).contains name then (s, [], []) else
    let (moved, events) := banishManyObjs s ctrl false (namedOpposingGraveyardCards s ctrl name)
    (moved, .namedCard ctrl name :: events, [])
  | .nameCardForChain none =>
    let choices := (knownCardNames s).map fun name => Effect.prim (.nameCardForChain (some name))
    if choices.isEmpty then (s, [], []) else (s, [], [.chooseModal ctrl src false env choices])
  | .nameCardForChain (some name) =>
    if !(knownCardNames s).contains name then (s, [], []) else
    let effect : ContinuousEffect := {
      id := s.nextTimestamp, source := src, controller := ctrl, target := .obj src,
      op := .chosenCardName name, duration := .thisCombatChain, timestamp := ⟨s.nextTimestamp⟩ }
    let record := if (s.zone .combatChain).contains src then
        { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
      else s
    (record, [.namedCard ctrl name], [])
  | .banishThroughFirstOtherName pref =>
    let player := evalPlayerRef s ctrl pref
    let (after, events) := banishManyObjs s ctrl false (namedBanishPrefix s player src)
    (after, events, [])
  | .modifyCardsByName (.nameMatchingPlaysThisTurn filter) _ =>
    let body := Effect.prim (.modifyCardsByName (.namePlayedCard none true))
    (registerDelayedEffect s ctrl src (.matchingCardThisTurn s.turn filter) body, [], [])
  | .modifyCardsByName modifier none =>
    let formatLegal := match modifier with
      | .namePlayedCard _ required => required
      | _ => false
    let names := knownCardNames s formatLegal
    let other := modifier == .strengthenAttacks
    let sourceName := (s.characteristics src).map (·.name)
    let choices := (names.filter (fun name => !other || sourceName != some name)).map fun name =>
      Effect.prim (.modifyCardsByName modifier (some name))
    (s, [], if choices.isEmpty then [] else [.chooseModal ctrl src false env choices])
  | .modifyCardsByName modifier (some name) =>
    let (target, op, duration) := match modifier with
      | .strengthenAttacks =>
        (EffectTarget.matchingAllCards { nameIn := [name], types := [.action], subtypes := [.attack] },
          EffectOp.addPower 1, Duration.thisCombatChain)
      | .grantIllusionist =>
        (.matchingAllCards { nameIn := [name] }, .addSupertype (.class_ .illusionist), .thisTurn)
      | .nameNextAttackAction => (.nextAttackCard .attackAction, .addNames [name], .thisTurn)
      | .nameSource => (.obj src, .addNames [name], .thisCombatChain)
      | .nameMatchingPlaysThisTurn _ => (.objects [], .addNames [name], .thisTurn)
      | .namePlayedCard object _ =>
        ((object.map EffectTarget.playTrackedCard).getD (.objects []), .addNames [name], .permanent)
      | .concealInBanishment =>
        (.obj src, .chosenCardName name, .whileSourceInArena)
    let granted : ContinuousEffect := {
      id := s.nextTimestamp, source := src, controller := ctrl,
      target, op, duration, timestamp := ⟨s.nextTimestamp⟩ }
    let conceal := if modifier == .concealInBanishment then
        let cards := ((allPlayers s.playerCount).flatMap s.faceUpBanishedContents).filter fun id =>
          (s.characteristics id).any (·.allNames.contains name)
        let instruction : PublicConcealChoice := { scope := .anyBanished, limit := cards.length }
        if cards.isEmpty then [] else [.run ctrl src false env [
          .prim (.concealPublicCards (.finish instruction cards))]]
      else []
    ({ s with activeEffects := s.activeEffects ++ [granted], nextTimestamp := s.nextTimestamp + 1 },
      [.namedCard ctrl name], conceal)
  | .gainNamesFromChain =>
    let choices := (s.zone .combatChain).filterMap fun target => do
      let object ← s.obj? target
      if object.faceDown || !object.kind.isCard then none
      else (s.characteristics target).map fun chars =>
        Effect.grant .self_ (.addNames chars.allNames) .thisCombatChain
    let rest := if choices.isEmpty then [] else [.chooseModal ctrl src false env choices]
    (s, [], rest)
  | .restrictNamedCard none scope =>
    let choices := (knownCardNames s).map fun name => Effect.prim (.restrictNamedCard (some name) scope)
    if choices.isEmpty then (s, [], []) else (s, [], [.chooseModal ctrl src false env choices])
  | .restrictNamedCard (some name) scope =>
    let declared := [Event.namedCard ctrl name]
    let (resolved, duration, expiry) := match scope with
      | .playUntilNextTurn => (scope, Duration.untilStartOfNextTurn, none)
      | .playerThroughNextTurn hero =>
        let affected := evalPlayerRef s ctrl hero
        (.playerThroughNextTurn (.seated affected), .untilEndOfNextTurn, some (affected, s.turn))
      | _ => (scope, .whileSourceInArena, none)
    if duration != .whileSourceInArena || ((activationArenaZones s).flatMap s.zone).contains src then
      let effect : ContinuousEffect :=
        { id := s.nextTimestamp, source := src, controller := ctrl
          target := .obj src, op := .restrictCardName name resolved
          duration, endAfterTurnOf := expiry
          timestamp := ⟨s.nextTimestamp⟩ }
      ({ s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 },
        declared, [])
    else (s, declared, [])
  | .revealDeckTop effect =>
    match effect with
    | .defendMatchingAndDiscard _ _ => (s, [], [])
    | .banishNamedThenSearchAttacker limit => revealNamedThenSearchAttacker s ctrl src limit
    | .takeFirstMatchThenShuffle filter =>
      let selected := banishedPlayFromDeckCards s ctrl filter .revealThroughMatch
      let reveals := revealThroughDeckSelection s ctrl selected
      let (moved, events) := moveManyObjs s selected (.player ctrl .hand) .top false
      (moved, reveals ++ events, [.chanceShuffle (.player ctrl .deck)])
    | .grantAttackKeyword filter keyword =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let activeAttack := (s.combat.bind CombatChain.activeLink?).any (·.attack == some src)
        let matching := (s.revealedObjectFace? id).any (cardFaceMatches filter)
        let reward : List Frame := if activeAttack && matching then
          [.run ctrl src false env [.grant .self_ (.grantKeyword keyword) .thisChainLink]] else []
        (s, [.revealed ctrl id card.id], reward)
    | .grantCombatStats hero filter power defense =>
      let player := evalPlayerRef s ctrl hero
      match revealedDeckTop s player with
      | none => (s, [], [])
      | some (id, card) =>
        let reward := if (s.zone .combatChain).contains src &&
            (s.revealedObjectFace? id).any (cardFaceMatches filter) then
          [Frame.run ctrl src false env [
            .grant .self_ (.addPower (.const power)) .thisTurn,
            .grant .self_ (.addDefense (.const defense)) .thisTurn]]
          else []
        (s, [.revealed player id card.id], reward)
    | .pitchMatching filter =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let revealed := Event.revealed ctrl id card.id
        let eligible := (s.revealedObjectFace? id).any (cardFaceMatches filter) && canPitchCard s ctrl id .deck
        match if eligible then pitchOne s ctrl id .deck else none with
        | none => (s, [revealed], [])
        | some (pitched, _, events) => (pitched, revealed :: events, [])
    | .pitchAndKeepSource color =>
      let fallback := [.run ctrl src false env [.prim (.destroy .self_)]]
      match revealedDeckTop s ctrl with
      | none => (s, [], fallback)
      | some (id, _) =>
        match if canPitchCard s ctrl id .deck then pitchOne s ctrl id .deck else none with
        | none => (s, [], fallback)
        | some (pitched, _, events) =>
          let follow := if ((s.characteristics id).bind (·.color)) == some color then
            [Frame.run ctrl src false env [.prim (.moveCard .self_ .deck .bottom true)]]
            else fallback
          (pitched, events, follow)
    | .compareAttackPower pref bonus attackPower =>
      let player := evalPlayerRef s ctrl pref
      match revealedDeckTop s player with
      | none => (s, [], [])
      | some (id, card) =>
        let power := ((s.characteristics id).bind (·.power)).getD 0
        let effects := if attackPower.any (fun attack => decide (Int.ofNat attack > power)) then
          [Frame.run ctrl src false env [.grant .self_ (.addPower (.const bonus)) .thisChainLink]]
        else []
        (s, [.revealed player id card.id], effects)
    | .grantDefenseOrBottom filter amount =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let effect : Effect := if (s.revealedObjectFace? id).any (cardFaceMatches filter) then
            .grant .self_ (.addDefense (.const amount)) .thisChainLink
          else .prim (.putChosenDeckCardsOnBottom .controller [id])
        (s, [.revealed ctrl id card.id], [.run ctrl src false env [effect]])
    | .keepOrBottom pref keep =>
      let owner := evalPlayerRef s ctrl pref
      match revealedDeckTop s owner with
      | none => (s, [], [])
      | some (id, card) =>
        let follow := if (s.revealedObjectFace? id).any (cardFaceMatches keep) then [] else
          [Frame.run ctrl src false env [.prim (.putChosenDeckCardsOnBottom (.seated owner) [id])]]
        (s, [.revealed owner id card.id], follow)
    | .grantNextAttackKeywordOrBottom filter keyword =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let effects := if (s.revealedObjectFace? id).any (cardFaceMatches filter) then
            keyword.toList.map fun granted => Effect.grant (.nextAttack .any) (.grantKeyword granted) .thisTurn
          else [.prim (.putChosenDeckCardsOnBottom .controller [id])]
        (s, [.revealed ctrl id card.id], [.run ctrl src false env effects])
    | .putInSoulOrBottom filter life =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let effects : List Effect := if (s.revealedObjectFace? id).any (cardFaceMatches filter) then
          [.prim (.moveCard (.declared id) .soul .top false),
           .prim (.gainLife .controller (.const (Int.ofNat life)))]
          else [.prim (.putChosenDeckCardsOnBottom .controller [id])]
        (s, [.revealed ctrl id card.id], [.run ctrl src false env effects])
    | .putMatchInSoul filter mayDecline bonus =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let put := Effect.prim (.moveCard (.declared id) .soul .top false)
        let boost := if bonus == 0 then [] else
          [Effect.grant .self_ (.addPower (.const (Int.ofNat bonus))) .thisChainLink]
        let effects := if !(s.revealedObjectFace? id).any (cardFaceMatches filter) then []
          else if mayDecline then [Effect.may (.seqL (put :: boost)) .nop]
          else put :: boost
        (s, [.revealed ctrl id card.id], [.run ctrl src false env effects])
    | .takeMatchThenCharge filter =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let next := if (s.revealedObjectFace? id).any (cardFaceMatches filter) then
          [Frame.run ctrl src false env [.prim (.moveCard (.declared id) .hand .top false),
            .prim (.putHandCardIntoSoul false { countsAsCharge := true })]]
          else []
        (s, [.revealed ctrl id card.id], next)
    | .damageAndBanish damageMatch amount banishMatch =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let face := s.revealedObjectFace? id
        let damage := if face.any (cardFaceMatches damageMatch) then
            [.prim (.dealArcaneDamageToOpponents amount)] else []
        let banish := if face.any (cardFaceMatches banishMatch) then
            [.may (.prim (.banish (.declared id) false)) .nop] else []
        (s, [.revealed ctrl id card.id], [.run ctrl src false env (damage ++ banish)])
    | .loadArrowAndDestroySource =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let next := if (s.revealedObjectFace? id).any (·.hasSubtype .arrow) then
          let load := if s.hasArsenalSpace ctrl then
            [Effect.prim (.moveCard (.declared id) .arsenal .top false)] else []
          [Frame.run ctrl src false env (load ++ [.prim (.destroy .self_)])]
          else []
        (s, [.revealed ctrl id card.id], next)
    | .damageAttackerOrBottom filter amount =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let effects := if (s.revealedObjectFace? id).any (cardFaceMatches filter) then
          ((s.combat.bind CombatChain.activeLink?).filter (·.defending.contains src)).toList.map fun link =>
            let source := link.attackSource.filter (fun attacker =>
              (s.characteristics attacker).any (·.subtypes.contains .ally))
            match source with
            | some attacker => Effect.prim (.dealDamageToLiving .generic (.declared attacker) (.const amount))
            | none => Effect.prim (.dealDamage .generic (.seated link.attacker) (.const amount))
          else [.prim (.putChosenDeckCardsOnBottom .controller [id])]
        (s, [.revealed ctrl id card.id], [.run ctrl src false env effects])
    | .damageTargetThenShuffle count filter kind target =>
      let n := clampNonNeg (evalNumExpr s ctrl env count (some src))
      let cards := (cardsForReveal s ((s.zone (.player ctrl .deck)).take n)).filterMap fun id =>
        (s.cardDefOf? id).map (id, ·)
      let amount := cards.countP fun (id, _) => (s.revealedObjectFace? id).any (cardFaceMatches filter)
      let damage := if amount == 0 then [] else
        let value := NumExpr.const (Int.ofNat amount)
        match target with
        | .inl living => [Effect.prim (.dealDamageToLiving kind living value)]
        | .inr hero => [.prim (.dealDamage kind (.seated hero) value)]
      let reveals := cards.map fun (id, card) => Event.revealed ctrl id card.id
      (s, reveals, [.run ctrl src false env (damage ++ [.prim (.shuffleZone .controller .deck)])])
    | .rewardCount count filter reward =>
      let cards := (cardsForReveal s ((s.zone (.player ctrl .deck)).take count)).filterMap fun id =>
        (s.cardDefOf? id).map (id, ·)
      let matching := cards.countP fun (id, _) => (s.revealedObjectFace? id).any (cardFaceMatches filter)
      let choices := if matching == 0 then [] else
        match reward with
        | .damageHeroOrAlly owner multiplier =>
          let hero := evalPlayerRef s ctrl owner
          let amount := NumExpr.const (Int.ofNat (matching * multiplier))
          let allies := ((activationArenaZones s).flatMap s.zone).eraseDups.filterMap fun id =>
            if (livingPermanent? s id).any (·.1 == hero) &&
                (s.characteristics id).any (·.subtypes.contains .ally) then
              some (Effect.prim (.dealDamageToLiving .arcane (.declared id) amount))
            else none
          let heroDamage := if (livingPlayers s).contains hero then
              [Effect.prim (.dealDamage .arcane (.seated hero) amount)] else []
          heroDamage ++ allies
        | .weakenEquipment owner => weakenEquipmentChoices s (evalPlayerRef s ctrl owner) matching
      let reveals := cards.map fun (id, card) => Event.revealed ctrl id card.id
      let body := match choices with
        | [] => []
        | [only] => [Frame.run ctrl src false env [only]]
        | _ => [Frame.chooseModal ctrl src false env choices]
      (s, reveals, body)
    | .banishFromHandOnMatch owner filter =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let body := if (s.revealedObjectFace? id).any (cardFaceMatches filter) then
            [.run ctrl src false env [.prim (.inspectAndBanishFromHand owner false)]]
          else []
        (s, [.revealed ctrl id card.id], body)
    | .rewardDamageDealt token =>
      match revealedDeckTop s ctrl with
      | none => (s, [], [])
      | some (id, card) =>
        let effects := if card.front.power.any (fun power => decide (Int.ofNat (s.damageDealtThisTurn ctrl) < power)) then
          [.run ctrl src false env [.prim (.createToken .controller token 1), .prim (.draw .controller (.const 1))]]
          else []
        (s, [.revealed ctrl id card.id], effects)
  | .banishNamedDeckTop pref token none =>
    let choices := (knownCardNames s).map fun name =>
      Effect.prim (.banishNamedDeckTop pref token (some name))
    if choices.isEmpty then (s, [], []) else (s, [], [.chooseModal ctrl src false env choices])
  | .banishNamedDeckTop pref token (some name) =>
    let player := evalPlayerRef s ctrl pref
    let reveals := (revealedDeckTop s player).toList.map fun (id, card) => Event.revealed player id card.id
    let matching := banishMatchingDeckTop s player name
    let (after, banished) := banishManyObjs s ctrl false matching
    let reward : List Frame := if matching.isEmpty then [] else
      [.run ctrl src false env [.prim (.createToken .controller token 1)]]
    (after, .namedCard ctrl name :: reveals ++ banished, reward)
  | .permitBanishedAction ref duration rebanish suppressed =>
    match evalObjRef src ref with
    | some id =>
      if (s.locate id).any (fun | .player _ .banished => true | _ => false) &&
          (s.obj? id).any (fun obj => obj.kind.isCard && !obj.faceDown) then
        let permission : ContinuousEffect :=
          { id := s.nextTimestamp, source := src, controller := ctrl,
            target := .obj id, op := .allowBanishedPlay none, duration,
            endAfterTurnOf := if duration == .untilEndOfNextTurn then some (ctrl, s.turn) else none,
            timestamp := ⟨s.nextTimestamp⟩ }
        let replace := { permission with
          id := s.nextTimestamp + 1, target := .playTrackedCard id, op := .rebanishOnGraveyard
          timestamp := ⟨s.nextTimestamp + 1⟩ }
        let effects := if rebanish then [permission, replace] else [permission]
        let effects := effects ++ suppressed.toList.map fun index =>
          let stamp := s.nextTimestamp + effects.length
          { permission with
            id := stamp
            target := .playTrackedCard id
            op := .suppressPrintedResolutionTrigger index
            timestamp := ⟨stamp⟩ }
        ({ s with activeEffects := s.activeEffects ++ effects, nextTimestamp := s.nextTimestamp + effects.length }, [], [])
      else (s, [], [])
    | none => (s, [], [])
  | .banishCardToPlay ref duration rebanish suppressed =>
    let (after, events) := banishManyObjs s ctrl false (evalObjRef src ref).toList
    let banished := events.findSome? fun
      | .banished _ id false _ => some id
      | _ => none
    let follow := banished.toList.map fun id =>
      Frame.run ctrl src false env [.prim (.permitBanishedAction (.declared id) duration rebanish suppressed)]
    (after, events, follow)
  | .banishedCardEffect (.untilPowerOrDefeat minimum) =>
    let (paid, events, found) := banishUntilPower ctrl minimum (s.lifeOf ctrl).toNat s
    let follow := found.toList.map fun card =>
      Frame.run ctrl src false env [.prim (.moveCard (.declared card) .hand .top false)]
    (checkHeroDefeat paid, events, follow)
  | .banishedCardEffect (.repeatFromEachGraveyard filter power) =>
    let groups := (heroEffectOrder s ctrl).map fun player =>
      (s.zone (.player player .graveyard)).filter (matchesPublicCombatCard s filter ·)
    let reward := Effect.seqL [
      .grant (.paidAttack src) (.addPower (.const power)) .thisChainLink,
      .prim (.banishedCardEffect (.repeatFromEachGraveyard filter power)) ]
    let choose : DeckSearchChoice := {
      destination := .player ctrl .banished, reveal := false, mayFail := true
      shuffleAfter := false, searchesDeck := false
      exclusiveGroups := groups, requiresOneFromEachGroup := true
      banishContinuation := some ⟨ctrl, src, false, env, .any, reward, .nop, none⟩ }
    let frames := if groups.isEmpty || groups.any List.isEmpty then [] else
      [.chooseShuffleCards ctrl groups.length groups.flatten [] false (some choose)]
    (s, [], frames)
  | .flickDagger dagger target offLink outcome =>
    let (next, events, frames) := flickDagger s ctrl (evalObjRef src dagger)
      (daggerFlickRecipient s ctrl target) offLink outcome
    (next, events, frames)
  | .substituteAttack attack payment =>
    let (next, events) := resolveAttackSubstitution s ctrl (evalObjRef src attack) payment
    (next, events, [])
  | .payUsurp rune =>
    let chosen := (usurpChoices s ctrl src).filter (· == rune)
    let (paid, events) := destroyManyObjsByEffect s ctrl chosen
    let destroyed := events.contains (.destroyed rune)
    let info := paid.layerMeta.getD src.n { controller := ctrl }
    let bonus := if destroyed && !cardPowerGainForbidden paid src then 2 else 0
    let updated := { info.addAttackPower bonus true with usurpProcessed := true }
    let after := { paid with
      layerMeta := paid.layerMeta.insert src.n updated
      usurpersThisTurn := if destroyed then insertUnique ctrl paid.usurpersThisTurn else paid.usurpersThisTurn }
    (after, events ++ (if destroyed then [.usurped ctrl src rune] else []), [])
  | .resolveFragment defender =>
    let live := (s.zone .combatChain).contains src
    let combat := s.combat.map fun chain => chain.updateActiveLink fun link =>
      if live && link.attack == some src then { link with powerBonus := link.powerBonus - 2 } else link
    ({ s with combat, attacksFragmentedThisTurn := insertUnique src s.attacksFragmentedThisTurn },
      [.fragmented src ctrl defender], [])
  | .openBoosters (some name) =>
    match s.unopenedBoosters.find? (fun pack => pack.1 == ctrl) with
    | none => (s, [], [])
    | some pack =>
      let contents := pack.2.filter (s.zone (.player ctrl .outside)).contains
      let cards := contents.filterMap fun id => (s.obj? id).bind (·.kind.cardId?)
      let matchingCards := contents.filter fun id => (s.objectFace? id).any (·.name == name)
      let remaining := s.unopenedBoosters.erase pack
      let after :=
        if matchingCards.isEmpty then
          if remaining.any (fun next => next.1 == ctrl) then
            [.chooseMay ctrl src false env (.prim (.openBoosters (some name))) .nop]
          else []
        else
          let moves := matchingCards.map fun id => Effect.prim (.moveCard (.declared id) .hand .top false)
          [.run ctrl src false env moves]
      ({ s with unopenedBoosters := remaining }, [.boosterOpened ctrl cards], after)
  | .retrieveWeapon filter source mayDecline =>
    let candidates := match source with
      | .graveyardAtResourceCost | .graveyardUpTo _ => s.faceUpGraveyardContents ctrl
      | .inventory => s.zone (.player ctrl .inventory)
    let available := emptyWeaponZones s ctrl
    let weapons := candidates.filterMap fun id => do
      let face ← s.objectFace? id
      let hands : Nat := if face.hasSubtype .twoHanded then 2 else 1
      if face.hasType .weapon && cardFaceMatches filter face && hands ≤ available then some (id, hands)
      else none
    let follow := match source with
      | .graveyardUpTo maximum =>
        let count := min maximum (min available weapons.length)
        let choice : DeckSearchChoice := {
          destination := .player ctrl .weapon, weaponEquipCapacity := some (available, weapons)
          reveal := false, mayFail := true, shuffleAfter := false, searchesDeck := false }
        if count == 0 then [] else [.chooseShuffleCards ctrl count (weapons.map Prod.fst) [] false (some choice)]
      | _ =>
        let options := weapons.map fun (id, _) =>
          let equip := Effect.prim (.moveCard (.declared id) .weapon .top false)
          if source == .inventory then equip else .mayPayResources .controller 1 equip
        match options with
        | [] => []
        | [only] => if !mayDecline then [Frame.run ctrl src false env [only]] else
            [.chooseModal ctrl src false env [.nop, only]]
        | _ => [.chooseModal ctrl src false env (if mayDecline || source != .inventory then .nop :: options else options)]
    (s, [], follow)
  | .equipEvo slot =>
    match equipEvo s ctrl src slot with
    | none => (s, [], [])
    | some (equipped, _, events) => (equipped, events, [])
  | .equipFromGraveyard target =>
    match evalObjRef src target with
    | none => (s, [], [])
    | some source =>
      match returningEquipmentZone? s ctrl source with
      | none => (s, [], [])
      | some zone =>
        match moveRuleObj s source zone .top false with
        | none => (s, [], [])
        | some (equipped, id) => (equipped, ruleMoveEvents s source id (.player ctrl .graveyard) zone, [])
  | .equipmentOperation (.face change) => equipmentFaceStep s ctrl src change
  | .equipmentOperation (.preparePermanentDamageAbility filter discount token chosen) =>
    let candidates := permanentDestructionChoices s ctrl filter
    let valid := chosen.filter candidates.contains
    let effects := valid.toList.flatMap fun card =>
      let buff : ContinuousEffect := {
        id := s.nextTimestamp, source := src, controller := ctrl, target := .obj card
        op := .discountActivationFromSource discount, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
      let reward := Ability.triggered .onDealDamageToOpponent false none none {
        body := .prim (.createToken .controller token 1) }
      [buff, { buff with id := buff.id + 1, op := .grantAttackAbility reward, timestamp := ⟨buff.id + 1⟩ }]
    let pick (card : ObjId) := Effect.prim (.equipmentOperation (.preparePermanentDamageAbility
      filter discount token (some card)))
    let choices := if chosen.isSome then [] else match candidates.map pick with
      | [] => []
      | [only] => [Frame.run ctrl src false env [only]]
      | modes => [.chooseModal ctrl src false env modes]
    ({ s with activeEffects := s.activeEffects ++ effects, nextTimestamp := s.nextTimestamp + effects.length },
      [], choices)
  | .equipmentOperation (.resumeTokenEntry creator token count cranked counters reward goAgain copiedFrom declined) =>
    resolveTokenEntry s src creator ctrl token count cranked counters reward goAgain copiedFrom declined
  | .equipmentOperation (.wardForDeclaredX amount) =>
    let effects := amount.toList.flatMap fun ward =>
      [Effect.grant .self_ (.grantKeyword (.ward ward)) .thisTurn, .prim .destroySelfAtEndPhase]
    (s, [], if effects.isEmpty then [] else [.run ctrl src false env effects])
  | .equipmentOperation .destroySourceIfAttackMissed =>
    let after := (s.combat.bind CombatChain.activeLink?).elim s fun link =>
      registerDelayedEffect s ctrl src (.combatLinkResolves link.linkId)
        (.prim (.destroy .self_)) (onlyIfLinkMissed := true)
    ({ s with delayedTriggers := after.delayedTriggers, nextTimestamp := after.nextTimestamp }, [], [])
  | .equipmentOperation (.returnAllyUntilEndAndDiscard selected) =>
    let graveyard := Zone.player ctrl .graveyard
    let arena := Zone.player ctrl .permanent
    let allies := (s.faceUpGraveyardContents ctrl).filter fun id =>
      (s.obj? id).any (·.kind.isCard) && (s.objectFace? id).any (·.hasSubtype .ally)
    match selected with
    | none =>
      let options := allies.map fun ally =>
        Effect.prim (.equipmentOperation (.returnAllyUntilEndAndDiscard (some ally)))
      let choices := if options.isEmpty then [] else [.chooseModal ctrl src false env (.nop :: options)]
      (s, [], choices)
    | some id =>
      if !allies.contains id then (s, [], []) else
      match moveRuleObj s id arena .top false with
      | none => (s, [], [])
      | some (after, returned) =>
        let follow := Effect.onPlayerEndPhase .turnPlayer (.seqL [
          .prim (.destroy (.declared returned)), .prim (.discardHand .controller) ])
        (after, ruleMoveEvents s id returned graveyard arena, [.run ctrl src false env [follow]])
  | .equipmentOperation (.moveModular allowOpponent destination) =>
    moveModularEquipment s ctrl src allowOpponent destination
  | .equipmentOperation (.takeEquippedEquipment player selected) =>
    takeEquippedEquipment s ctrl src player selected
  | .equipmentOperation (.chooseRequiredDefender player selected) =>
    let defender := evalPlayerRef s ctrl player
    let eligible := requiredDefenseEquipmentChoices s defender
    let remaining := eligible.filter (!selected.contains ·)
    let needed := s.declaredCardX src - selected.length
    let nominate := remaining.map fun id =>
      Effect.prim (.equipmentOperation (.chooseRequiredDefender (.seated defender) (selected ++ [id])))
    let finalists := if needed == 0 then selected else selected ++ remaining
    let require := finalists.map fun id => Effect.prim (.equipmentOperation (.requireDefender defender id))
    let next := if 0 < needed && needed < remaining.length then
        [Frame.chooseModal ctrl src false env nominate (some defender)]
      else match require with
        | [] => []
        | [only] => [.run ctrl src false env [only]]
        | _ => [.chooseModal ctrl src false env require]
    (s, [], next)
  | .equipmentOperation (.requireDefender defender id) =>
    let valid := (requiredDefenseEquipmentChoices s defender).contains id
    let changed := if valid then addEquipmentRestriction s ctrl src id (.requireDefenseAgainstController defender) none else s
    (changed, [], [])
  | .equipmentOperation (.equipProto none) =>
    let choices := (s.zone (.player ctrl .inventory)).filter fun id => (protoInventorySlot? s ctrl id).isSome
    let options := choices.map fun id => Effect.prim (.equipmentOperation (.equipProto (some id)))
    let next := match options with
      | [] => []
      | [option] => [Frame.run ctrl src false env [option]]
      | _ => [.chooseModal ctrl src false env options]
    (s, [], next)
  | .equipmentOperation (.equipProto (some id)) =>
    match protoInventorySlot? s ctrl id with
    | none => (s, [], [])
    | some zone =>
      match moveRuleObj s id zone .top (s.equipmentEquipsFaceDown id) with
      | none => (s, [], [])
      | some (equipped, newId) =>
        (equipped, ruleMoveEvents s id newId (.player ctrl .inventory) zone, [])
  | .equipmentOperation (.equipFromInventory remaining none) =>
    let count := remaining.getD (s.declaredCardX src)
    let choices := (inventoryEquipmentChoices s ctrl).map fun option =>
      Effect.prim (.equipmentOperation (.equipFromInventory (some count) (some option)))
    let decide := if count == 0 || choices.isEmpty then [] else [.chooseModal ctrl src false env (choices ++ [.nop])]
    (s, [], decide)
  | .equipmentOperation (.equipFromInventory remaining (some (id, slot))) =>
    let count := remaining.getD (s.declaredCardX src)
    if count == 0 || !(inventoryEquipmentChoices s ctrl).contains (id, slot) then (s, [], []) else
    let zone := Zone.player ctrl (inventoryEquipmentZoneKind slot)
    match moveRuleObj s id zone .top (s.equipmentEquipsFaceDown id) with
    | none => (s, [], [])
    | some (equipped, newId) =>
      let next := if count ≤ 1 then [] else
        [.run ctrl src false env [.prim (.equipmentOperation (.equipFromInventory (some (count - 1)) none))]]
      (equipped, ruleMoveEvents s id newId (.player ctrl .inventory) zone, next)
  | .equipmentOperation .increaseEvoDefense =>
    let effects := (controlledEvoPermanents s ctrl).map fun id =>
      Effect.grant (.obj (.declared id)) (.addDefense (.const 1)) .thisTurn
    (s, [], [Frame.run ctrl src false env effects])
  | .equipmentOperation (.putSourceUnderEvo none) =>
    let options := (controlledEvoPermanents s ctrl).map fun id =>
      Effect.prim (.equipmentOperation (.putSourceUnderEvo (some id)))
    let next := match options with
      | [] => []
      | [option] => [Frame.run ctrl src false env [option]]
      | _ => [.chooseModal ctrl src false env options]
    (s, [], next)
  | .equipmentOperation (.putSourceUnderEvo (some id)) =>
    if s.locate src != some .stack || !(controlledEvoPermanents s ctrl).contains id then (s, [], []) else
    if (s.obj? id).any (·.demiHeroBaseLife.isSome) then
      (s, [], [Frame.run ctrl src false env [.prim (.moveCard .self_ .soul .top false)]])
    else
      match attachTransformationMaterial s src id with
      | none => (s, [], [])
      | some (attached, events) => (attached, events, [])
  | .equipmentOperation (.chooseEvoBreakerMaterials slot selected) =>
    if (eligibleEvoBase? s ctrl slot).isNone then (s, [], []) else
    let candidates := (evoBreakerDrivers s ctrl src).filter (!selected.contains ·)
    let equip := Effect.prim (.equipmentOperation (.equipEvoBreaker slot selected))
    let choose := candidates.map fun id => Effect.prim
      (.equipmentOperation (.chooseEvoBreakerMaterials slot (selected ++ [id])))
    (s, [], [.chooseModal ctrl src false env (equip :: choose ++ [.nop])])
  | .equipmentOperation (.equipEvoBreaker slot selected) =>
    if !decide selected.Nodup || !selected.all (evoBreakerDrivers s ctrl src).contains then (s, [], []) else
    match equipEvo s ctrl src slot with
    | none => (s, [], [])
    | some (equipped, id, baseEvents) =>
      match attachTransformationMaterials id selected equipped with
      | none => (s, [], [])
      | some (attached, events) =>
        let prevention := Effect.prim (.preventDamageOnce .controller (.const (2 * Int.ofNat selected.length)))
        let cardTransformations := selected.filterMap fun material =>
          if (s.obj? material).any (·.kind.isCard) then some (Event.transformedCard material id) else none
        (attached, baseEvents ++ events ++ cardTransformations, [.run ctrl id false env [prevention]])
  | .equipmentOperation (.destroyEvoMaterial reward none) =>
    let materials := (evoSubcards s src).map fun material =>
      Effect.prim (.equipmentOperation (.destroyEvoMaterial reward (some material)))
    (s, [], if materials.isEmpty then [] else [.chooseModal ctrl src false env (.nop :: materials)])
  | .equipmentOperation (.destroyEvoMaterial reward (some (.physical id))) =>
    let valid := (evoSubcards s src).contains (.physical id)
    (s, [], if valid then [.run ctrl src false env [.destroyThen (.declared id) (evoMaterialReward reward)]] else [])
  | .equipmentOperation (.destroyEvoMaterial reward (some (.token index))) =>
    if (evoSubcards s src).contains (.token index) then
      let changed := updateSingleObject s src fun object =>
        { object with tokenMaterials := object.tokenMaterials.eraseIdx index }
      (changed, [], [.run ctrl src false env [evoMaterialReward reward]])
    else (s, [], [])
  | .equipmentOperation (.attachBoostBanishedCard none) => (s, [], [])
  | .equipmentOperation (.attachBoostBanishedCard (some id)) =>
    if s.locate id != some (.player ctrl .banished) || !(s.locate src).any Zone.isArena then (s, [], []) else
    match attachTransformationMaterial s id src with
    | some (after, events) => (after, events, [])
    | none => (s, [], [])
  | .equipmentOperation (.drawWithMatchingSubcards filter minimum) =>
    let next := if minimum ≤ matchingSubcardCount s src filter then
      [Frame.run ctrl src false env [.prim (.draw .controller (.const 1))]] else []
    (s, [], next)
  | .equipmentOperation (.recoverCardAtDepth filter preceding) =>
    let cards := (s.faceUpGraveyardContents ctrl).filter (matchesPublicCombatCard s filter ·)
    let options := cards.map fun id => Effect.prim (.moveCard (.declared id) .deck (.index preceding) true)
    (s, [], if options.isEmpty then [] else [.chooseModal ctrl src false env (.nop :: options)])
  | .equipmentOperation (.formMechropotent none) =>
    let choices := (controlledWeapons s ctrl).filter fun id => (singularityMaterials? s ctrl id).isSome
    let options := choices.map fun weapon => Effect.prim (.equipmentOperation (.formMechropotent (some weapon)))
    let next := match options with
      | [] => []
      | [one] => [.run ctrl src false env [one]]
      | _ => [.chooseModal ctrl src false env options]
    (s, [], next)
  | .equipmentOperation (.formMechropotent (some weapon)) =>
    match formMechropotent s ctrl src weapon with
    | none => (s, [], [])
    | some (after, events) => (after, events, [])
  | .equipmentOperation .reduceNextPhysicalPrevention =>
    let modifier : ReplacementEffect :=
      { id := s.nextTimestamp, source := src, controller := ctrl, stage := .prevention
        action := .reduceNextPhysicalPrevention 1 }
    ({ s with activeReplacements := s.activeReplacements ++ [modifier], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .equipmentOperation (.restoreGraveyardWeapon counter) =>
    let origin := Zone.player ctrl .graveyard
    let destination := Zone.player ctrl .weapon
    let fits := (s.objectFace? src).any fun face =>
      face.hasType .weapon && (if face.hasSubtype .twoHanded then 2 else 1) ≤ emptyWeaponZones s ctrl
    if !(s.zone origin).contains src || !fits then (s, [], []) else
      match moveRuleObj s src destination .top false with
      | none => (s, [], [])
      | some (moved, id) =>
        let equipped := if moved.locate id == some destination then
          updateSingleObject moved id (·.addCounterVal counter 1)
          else moved
        (equipped, ruleMoveEvents s src id origin destination, [])
  | .equipmentOperation (.clearCountersByEquippedCount player equipped targets kind) =>
    let owner := evalPlayerRef s ctrl player
    let candidates := (equipmentItemOrWeaponChoices s).filter fun id =>
      (s.characteristics id).any (·.controller == owner) && matchesPublicCombatCard s targets id (includeTokens := true)
    let limit := min candidates.length (s.countMatchingEquippedCards ctrl equipped)
    let choice : DeckSearchChoice := {
      destination := .player owner .permanent, reveal := false, mayFail := true
      shuffleAfter := false, searchesDeck := false
      counterDistribution := some { source := src, kind, mayRepeat := false, clearAll := true } }
    (s, [], if limit == 0 then [] else [.chooseShuffleCards ctrl limit candidates [] false (some choice)])
  | .equipmentOperation (.createFrostbiteAt placement selected) =>
    placeFrostbiteInExposed s ctrl src placement selected
  | .equipmentOperation (.resumeExposedFrostbite creator slots declined adjusted remaining) =>
    resolveExposedFrostbite s creator src slots declined adjusted remaining
  | .crowdRespond audience response =>
    let players := match audience with
      | .player player => [evalPlayerRef s ctrl player]
      | .heroesWith supertype =>
        (allPlayers s.playerCount).filter fun player =>
          s.lifeOf player > 0 && (s.zone (.player player .hero)).any fun id =>
            (s.characteristics id).any (fun (chars : DerivedChars) => chars.supertypes.contains supertype)
    let responses := players.foldl (fun seen player => insertUnique (player, response) seen)
      s.crowdResponsesThisTurn
    ({ s with crowdResponsesThisTurn := responses }, players.map (fun player => .crowdResponded player response), [])
  | .taxCardPlaysThisTurn amount filter opposingOnly =>
    let players := s.turnOrder.filter fun player => s.lifeOf player > 0 && (!opposingOnly || player != ctrl)
    let taxes := players.zipIdx.map fun (player, index) =>
      { id := s.nextTimestamp + index, source := src, controller := ctrl,
        target := .cardPlaysBy player filter, op := .addCostRes amount, duration := .thisTurn,
        timestamp := ⟨s.nextTimestamp + index⟩ : ContinuousEffect }
    ({ s with activeEffects := s.activeEffects ++ taxes, nextTimestamp := s.nextTimestamp + taxes.length }, [], [])
  | .taxNextDefendingHeroPlay filter amount =>
    let effect : ContinuousEffect := {
      id := s.nextTimestamp, source := src, controller := ctrl
      target := .nextDefendingHeroPlay filter, op := .addCostRes amount
      duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
    ({ s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .discountCardPlaysOnLink filter amount scope =>
    if (s.combat.bind CombatChain.activeLink?).isNone then (s, [], []) else
      let players := match scope with
        | .controllersNext => [ctrl]
        | .everyPlayer => s.turnOrder.filter (fun player => s.lifeOf player > 0)
      let discounts := players.zipIdx.map fun (player, index) =>
        { id := s.nextTimestamp + index, source := src, controller := ctrl,
          target := .cardPlaysBy player filter (scope == .controllersNext),
          op := .subCostRes amount, duration := .thisChainLink,
          timestamp := ⟨s.nextTimestamp + index⟩ : ContinuousEffect }
      ({ s with activeEffects := s.activeEffects ++ discounts,
                nextTimestamp := s.nextTimestamp + discounts.length }, [], [])
  | .taxOpposingPaymentsThisTurn amount =>
    let opponents := (allPlayers s.playerCount).filter (· != ctrl)
    let actions := opponents.map fun player =>
      Frame.run ctrl src false []
        [.grant (.player (.seated player)) (.modifyCost (Int.ofNat amount)) .thisTurn]
    (s, [], actions)
  | .untapHero pref =>
    let player := evalPlayerRef s ctrl pref
    let (ready, events) := untapOne s player (s.zone (.player player .hero)).head?
    (ready, events, [])
  | .untapPermanents pref filter maximum optional =>
    let player := evalPlayerRef s ctrl pref
    if maximum == 0 then (s, [], []) else
      let options := (untapChoices s player filter).map fun id =>
        Effect.prim (.untapSelected player filter id (maximum - 1))
      let choices := match options with
        | [] => []
        | options =>
          if optional then [Frame.chooseModal ctrl src false env (.nop :: options) (some player)]
          else match options with
            | [single] => [.run ctrl src false env [single]]
            | _ => [.chooseModal ctrl src false env options (some player)]
      (s, [], choices)
  | .untapSelected player filter selected remaining =>
    let valid := (untapChoices s player filter).contains selected
    let (next, events) := untapOne s player (if valid then some selected else none)
    let follow := if valid && remaining > 0 then
      [Frame.run ctrl src false env [.prim (.untapPermanents (.seated player) filter remaining true)]]
      else []
    (next, events, follow)
  | .createCard pref card count destination =>
    if !heroCreationForbidden s src && (s.cards.find? card).any CardDef.isDeckCardType then
      let recipient := evalPlayerRef s ctrl pref
      let copies := clampNonNeg (evalNumExpr s ctrl env count (some src))
      let (ready, copies) := adjustEphemeralCreation s ctrl card copies
      let (created, events) := createCards ready ctrl recipient src card destination copies
      (created, events, [])
    else (s, [], [])
  | .transform (.returnActivationBanishedPermanent _) => (s, [], [])
  | .transform (.bindAsEntering filter chosen) =>
    let eligibleSource := (s.locate src).any fun
      | .stack | .player _ .permanent => true
      | _ => false
    if !eligibleSource || (s.obj? src).any (·.boundTo.isSome) then (s, [], []) else
    let candidates := ((activationArenaZones s).flatMap s.zone).filter fun id =>
      id != src && (s.characteristics id).any (fun chars => chars.controller == ctrl) &&
        matchesPublicCombatCard s filter id (includeTokens := true)
    match chosen with
    | some host =>
      if candidates.contains host then
        (updateSingleObject s src (fun object => { object with boundTo := some host }), [], [])
      else (s, [], [])
    | none =>
      let options := candidates.map fun host => Effect.prim (.transform (.bindAsEntering filter (some host)))
      (s, [], match options with
        | [] => []
        | [only] => [.run ctrl src false env [only]]
        | _ => [.chooseModal ctrl src false env options])
  | .transform (.animateEquipmentAsAlly counter classType resources) =>
    if (s.locate src).any Zone.isArena &&
        (s.characteristics src).any (fun chars => chars.types.contains .equipment && chars.controller == ctrl) then
      (updateSingleObject s src (animateEquipmentObject s.turn counter classType resources), [], [])
    else (s, [], [])
  | .transform (.traverse fromBack requirement optional) =>
    if !canTraverse s ctrl src fromBack requirement then (s, [], []) else
    if optional then
      let yes := Effect.prim (.transform (.traverse fromBack requirement false))
      (s, [], [.run ctrl src false env [.may yes .nop]])
    else
      (updateSingleObject s src (fun object => { object with faceState := if fromBack then .front else .back }), [], [])
  | .transform (.installInventoryDemiHero backFace) =>
    match replaceHeroFromInventory s ctrl src backFace with
    | some (installed, events) => (installed, events, [])
    | none => (s, [], [])
  | .transform (.becomeDemiHero card) =>
    let result := (demiHeroCopy? s ctrl card).map fun (hero, face) =>
      let form : ContinuousEffect := {
        id := s.nextTimestamp, source := hero, controller := ctrl, target := .obj hero
        op := .copyFace face, duration := .whileSourceInArena, timestamp := ⟨s.nextTimestamp⟩ }
      (s.activeEffects.filter (!isDirectHeroFormEffect hero ·) ++ [form], [Event.becameDemiHero ctrl hero card])
    ({ s with activeEffects := (result.map Prod.fst).getD s.activeEffects
              nextTimestamp := s.nextTimestamp + if result.isSome then 1 else 0 },
      (result.map Prod.snd).getD [], [])
  | .transform (.becomeLivingLegendHero names chosen) =>
    let heroes := livingLegendHeroChoices s names
    match chosen with
    | none =>
      let modes := heroes.map fun card =>
        Effect.prim (.transform (.becomeLivingLegendHero names (some card.id)))
      (s, [], if modes.isEmpty then [] else [.chooseModal ctrl src false env modes])
    | some card =>
      let copied : Option (ContinuousEffect × Event) := do
        let hero ← s.heroTargetObject? ctrl
        let current ← s.objectFace? hero
        let chosenHero ← heroes.find? (·.id == card)
        let form : ContinuousEffect := {
          id := s.nextTimestamp, source := src, controller := ctrl, target := .obj hero
          op := .copyFace { chosenHero.front with life := current.life }
          duration := .untilStartOfNextTurn, turnStartExpiry := some ctrl
          timestamp := ⟨s.nextTimestamp⟩ }
        some (form, .namedCard ctrl chosenHero.front.name)
      let effects := copied.toList.map Prod.fst
      ({ s with activeEffects := s.activeEffects ++ effects, nextTimestamp := s.nextTimestamp + effects.length },
        copied.toList.map Prod.snd, [])
  | .transform .returnToBaseHero =>
    let effects := (s.heroTargetObject? ctrl).map fun hero => s.activeEffects.filter (!isDirectHeroFormEffect hero ·)
    ({ s with activeEffects := effects.getD s.activeEffects }, [], [])
  | .transform (.copyAttackFace target banishedCard) =>
    let selectedCopy : Option ContinuousEffect := do
      let attack ← evalObjRef src target
      let copied ← banishedCard.bind s.printedObjectFace?
      if !s.isSourceAttacking attack then none else
        some { id := s.nextTimestamp, source := attack, controller := ctrl, target := .obj attack
               op := .copyFace copied, duration := .whileSourceInArena, timestamp := ⟨s.nextTimestamp⟩ }
    let copies := selectedCopy.toList
    ({ s with activeEffects := s.activeEffects ++ copies, nextTimestamp := s.nextTimestamp + copies.length }, [], [])
  | .transform (.copyDefendingFace triggerLayer) =>
    let copies := (triggerLayer.bind (fun lid => (s.layerMeta.get? lid.n).bind (·.capturedDefenderFace))).toList.filterMap
      fun face => if s.isSourceAttacking src then some ({
        id := s.nextTimestamp, source := src, controller := ctrl, target := .obj src
        op := .copyFace face, duration := .whileSourceInArena, timestamp := ⟨s.nextTimestamp⟩ } : ContinuousEffect)
        else none
    ({ s with activeEffects := s.activeEffects ++ copies, nextTimestamp := s.nextTimestamp + copies.length }, [], [])
  | .transform (.copyPermanentAsToken filter selected cranked) =>
    copyPermanentTokenStep s ctrl src env filter selected cranked
  | .transform (.chooseTokens filter result count) =>
    if count == 0 then (s, [], [])
    else if actionCardTokenReduction s src != 0 then
      let collect := .prim (.transform (.collectTokenMaterials filter result count [] false))
      (s, [], [.run ctrl src false env [collect]])
    else
      let candidates := transformationChoices s ctrl filter
      let modes := candidates.map fun id => Effect.prim (.transform (.selectedToken filter result id (count - 1)))
      if modes.isEmpty then (s, [], []) else
        (s, [], [.chooseModal ctrl src false env (.nop :: modes) none])
  | .transform (.collectTokenMaterials filter result limit selected confirmed) =>
    let candidates := (transformationChoices s ctrl filter).filter (!selected.contains ·)
    if confirmed || selected.length ≥ limit || candidates.isEmpty then
      let valid := selected.filter (transformationChoices s ctrl filter).contains
      let kept := valid.take (valid.length - actionCardTokenReduction s src)
      let transformations := kept.map fun id => Effect.prim (.transform (.selectedToken filter result id 0))
      (s, [], if transformations.isEmpty then [] else [.run ctrl src false env transformations])
    else
      let confirm := Effect.prim (.transform (.collectTokenMaterials filter result limit selected true))
      let choices := candidates.map fun id =>
        Effect.prim (.transform (.collectTokenMaterials filter result limit (selected ++ [id]) false))
      (s, [], [.chooseModal ctrl src false env (confirm :: choices)])
  | .transform (.selectedToken filter result id remaining) =>
    match performTokenTransformation s ctrl id filter result with
    | none => (s, [], [])
    | some (changed, _, amount, events) =>
      let created := List.replicate amount (Event.tokenCreated ctrl ctrl result)
      let next := if remaining == 0 then []
        else [Frame.run ctrl src false env [.prim (.transformTokens filter result remaining)]]
      (changed, created ++ events, next)
  | .transform (.targetedToken filter result target power) =>
    match (evalObjRef src target).filter (fun _ => actionCardTokenReduction s src == 0) with
    | none => (s, [], [])
    | some material =>
      match performTokenTransformation s ctrl material filter result with
      | none => (s, [], [])
      | some (transformed, host, count, events) =>
        let reward := Effect.grant (.obj (.declared host)) (.addPower (.const power)) .thisTurn
        (transformed, List.replicate count (.tokenCreated ctrl ctrl result) ++ events,
          [.run ctrl src false env [reward]])
  | .transform (.awaken target) =>
    match (evalObjRef src target).filter (canAwakenFigment s ctrl) with
    | some id => (updateSingleObject s id awakenFigment, [.awakened ctrl id], [])
    | none => (s, [], [])
  | .transform (.construct requirements) =>
    match performConstructTransformation s ctrl src requirements with
    | some (transformed, events) => (transformed, events, [])
    | none =>
      let info := s.layerMeta.getD src.n { controller := ctrl }
      ({ s with layerMeta := s.layerMeta.insert src.n { info with attackGoAgainForbidden := true } }, [], [])
  | .transform (.invocation filter target) =>
    match evalObjRef src target with
    | none => (s, [], [])
    | some material =>
      match performInvocationTransformation s ctrl src material filter with
      | some (entered, events) => (entered, events, [])
      | none => (s, [], [])
  | .copyFirstDestroyedDiseasesThisTurn =>
    (registerDelayedEffect s ctrl src (.firstDiseaseDestructionThisTurn s.turn) .nop, [], [])
  | .createToken pref tokId n counters reward =>
    let target := evalPlayerRef s ctrl pref
    createTokenBatch s src ctrl target tokId n counters reward
  | .equipWeaponTokens token limit =>
    let count := equippedWeaponTokenCount s ctrl token limit - actionCardTokenReduction s src
    let equipped := createTokens s ctrl token count 0 .weapon
    let created := equipped.nextId - s.nextId
    (equipped, List.replicate created (.tokenCreated ctrl ctrl token), [])
  | .finishTokenEntry creator token count cranked counters reward goAgainThreshold recipient =>
    resolveTokenEntry s src creator (recipient.getD ctrl) token count (min count cranked) counters reward goAgainThreshold
  | .declareCardCrank card =>
    let metadata := if let some info := s.layerMeta.get? card.n then
      s.layerMeta.insert card.n { info with crankOnEntry := true } else s.layerMeta
    ({ s with layerMeta := metadata }, [], [])
  | .acquireBanishedItem filter =>
    let candidates := (allPlayers s.playerCount).flatMap fun owner =>
      (s.zone (.player owner .banished)).filter fun id =>
        (s.obj? id).any (!·.faceDown) && (s.objectFace? id).any (cardFaceMatches filter)
    let choices := candidates.map fun id => Effect.prim (.putCrankPermanent id ctrl none)
    (s, [], if choices.isEmpty then [] else [Frame.chooseModal ctrl src false env (.nop :: choices)])
  | .flickerAura filter counter selected =>
    let candidates := (permanentDestructionChoices s ctrl filter).filter fun id =>
      id != src && (s.obj? id).any (fun obj => obj.counterCount counter == 0)
    match selected with
    | none =>
      let choices := candidates.map fun id => Effect.prim (.flickerAura filter counter (some id))
      (s, [], if choices.isEmpty then [] else [.chooseModal ctrl src false env (.nop :: choices)])
    | some id =>
      if !candidates.contains id then (s, [], []) else
      let (banished, events) := banishManyObjs s ctrl false [id]
      let follow := if !(s.obj? id).any (·.kind.isCard) then [] else
        events.filterMap fun
          | .moved old current _ (.player _ .banished) =>
            if old == id then some (Frame.run ctrl src false env [.prim (.putCrankPermanent current ctrl (some counter))])
            else none
          | _ => none
      (banished, events, follow)
  | .putCrankPermanent card recipient extraCounter pay =>
    if pay.isNone && physicalCardCanCrank s card recipient extraCounter then
      let choices := [false, true].map fun accept =>
        Effect.prim (.putCrankPermanent card recipient extraCounter (some accept))
      (s, [], [.chooseModal recipient card false [] choices])
    else
      let destination := Zone.player recipient .permanent
      match s.locate card, moveRuleObj s card destination .top false with
      | some origin, some (moved, id) =>
        let counted := match extraCounter with
          | some kind => updateSingleObject moved id (·.addCounterVal kind 1)
          | none => moved
        let observed := counted.recordHoloAuraEntry destination id (!origin.isArena)
        let (paid, events) := settleCardCrank observed recipient id (pay.getD false)
        (paid, ruleMoveEvents s card id origin destination ++ events,
          if origin.isArena then [] else bindEntrant paid recipient id)
      | _, _ => (s, [], [])
  | .exposeArsenalDefenseReaction selected =>
    let candidates := (allPlayers s.playerCount).flatMap fun player =>
      (s.zone (.player player .arsenal)).filter fun id => (s.obj? id).any (·.faceDown)
    match selected with
    | none =>
      let choices := candidates.map fun id => Effect.prim (.exposeArsenalDefenseReaction (some id))
      (s, [], if choices.isEmpty then [] else [.chooseModal ctrl src false env choices])
    | some id =>
      if !candidates.contains id then (s, [], []) else
      match s.obj? id, s.cardDefOf? id, s.objectFace? id with
      | some object, some card, some face =>
        let exposed := updateSingleObject s id (fun o => { o with faceDown := false })
        let reward : List Effect :=
          if face.hasType .defenseReaction then [
            .prim (.destroy (.declared id)),
            .grant (.nextAttack CardFilter.weaponAttack) (.addPower (.const 1)) .thisTurn ] else []
        (exposed, [.madePublic object.owner id card.id], [.run ctrl src false env reward])
      | _, _, _ => (s, [], [])
  | .lockEquipmentActivations target =>
    match evalObjRef src target with
    | none => (s, [], [])
    | some id =>
      if !(arenaEquipment s).contains id then (s, [], []) else
      match s.characteristics id with
      | none => (s, [], [])
      | some chars =>
        (addEquipmentRestriction s ctrl src id .disableEquipmentActivations (some chars.controller), [], [])
  | .preventEquipmentDefense selected =>
    let candidates := arenaEquipment s
    match selected with
    | none =>
      let choices := candidates.map fun id => Effect.prim (.preventEquipmentDefense (some id))
      (s, [], if choices.isEmpty then [] else [Frame.chooseModal ctrl src false env choices])
    | some id =>
      if candidates.contains id then (addEquipmentRestriction s ctrl src id .preventDefending none, [], [])
      else (s, [], [])
  | .createTokenAmount pref tokId amount goAgainThreshold entryCounter =>
    let target := evalPlayerRef s ctrl pref
    let n := clampNonNeg (evalNumExpr s ctrl env amount (some src))
    let count := (entryCounter.map (fun _ => 1)).getD n
    let counters := entryCounter.toList.map (·, n)
    createTokenBatch s src ctrl target tokId count counters (goAgainThreshold := goAgainThreshold)
  | .chooseTokenRepeatedly tokens count =>
    let remaining := clampNonNeg (evalNumExpr s ctrl env count (some src))
    let choices := tokens.map fun token => Effect.seqL [
      .prim (.createToken .controller token 1),
      .prim (.chooseTokenRepeatedly tokens (.const (Int.ofNat (remaining - 1)))) ]
    let next := if remaining == 0 || choices.isEmpty then [] else [.chooseModal ctrl src false env choices]
    (s, [], next)
  | .createTokenForDefendingCards token =>
    let frames := (s.combat.bind CombatChain.activeLink?).toList.map fun link =>
      let count := (currentDefendingCards s (some link.linkId)).length
      Frame.run ctrl src false [] [.prim (.createToken (.seated link.defender) token count)]
    (s, [], frames)
  | .createTokenForLifeDifference token multiplier =>
    let amounts := (rotateTurnOrderFrom s.turnOrder ctrl).filterMap fun player =>
      if player != ctrl && s.lifeOf player > 0 && s.lifeLessThan ctrl player then
        some ((s.lifeOf player - s.lifeOf ctrl).toNat * multiplier)
      else none
    let options := amounts.eraseDups.map fun amount =>
      Effect.prim (.createToken .controller token amount)
    let frames := match options with
      | [] => []
      | [one] => [.run ctrl src false env [one]]
      | _ => [.chooseModal ctrl src false env options none]
    (s, [], frames)
  | .attackHitReward .destroyHitAlly => (s, [], [])
  | .attackHitReward (.damageAnotherAlly hit) =>
    let damage := hit.toList.flatMap fun (player, previous, amount) =>
      (permanentDestructionChoices s player { subtypes := [.ally] }).filterMap fun id =>
        if previous == some id || (livingPermanent? s id).isNone then none
        else some (Effect.prim (.dealDamageToLiving .generic (.declared id) (.const (Int.ofNat amount))))
    (s, [], if damage.isEmpty then [] else [.chooseModal ctrl src false env (damage ++ [.nop])])
  | .attackHitReward (.damageAllAllies hit first) =>
    match hit with
    | none => (s, [], [])
    | some (victim, amount) =>
      let batch := allyHitDamageBatch s ctrl src victim amount
      if damageBatchHasSharedReplacement s ctrl src batch.kind amount then
        let ordered := (first.bind fun target => batch.livingRemaining.find? (·.1 == target)).toList
        let remaining := ordered ++ batch.livingRemaining.filter (fun entry => !ordered.contains entry)
        let options := remaining.map fun (target, _) =>
          Effect.prim (.attackHitReward (.damageAllAllies hit (some target)))
        let frames := if first.isNone && options.length > 1 then
          [.chooseModal ctrl src false env options s.active]
          else nextDamageBatchFrame s { batch with livingRemaining := remaining }
        (s, [], frames)
      else
        let (damaged, events) := applyDamageBatch s batch
        (damaged, events, [])
  | .attackHitReward (.destroyEquipmentWithDefenseCounter player all) =>
    let owner := evalPlayerRef s ctrl player
    let candidates := (arenaEquipment s).filter fun id =>
      (s.characteristics id).any (·.controller == owner) &&
        (s.obj? id).any (fun obj => 0 < obj.counterCount .minusOneDefense)
    if all then
      let (destroyed, events) := destroyManyObjsByEffect s ctrl candidates
      (destroyed, events, [])
    else
      let choices := candidates.map (fun id => Effect.prim (.destroy (.declared id)))
      let next := match choices with
        | [] => []
        | [only] => [Frame.run ctrl src false env [only]]
        | _ => [Frame.chooseModal ctrl src false env choices]
      (s, [], next)
  | .attackHitReward (.destroySourceAndDefendingEquipment chosen) =>
    let equipped := (currentDefendingCards s).filter fun id =>
      (s.characteristics id).any (·.types.contains .equipment)
    if !(s.locate src).any Zone.isArena then (s, [], []) else
    match chosen with
    | some id =>
      if equipped.contains id then
        let (destroyed, events) := destroyManyObjsByEffect s ctrl [src, id]
        (destroyed, events, [])
      else (s, [], [])
    | none =>
      let choices := equipped.map fun id =>
        Effect.prim (.attackHitReward (.destroySourceAndDefendingEquipment (some id)))
      (s, [], if choices.isEmpty then [] else [.chooseModal ctrl src false env (choices ++ [.nop])])
  | .attackHitReward _ =>
    (s, [], [])
  | .banishTopDeckForEachHero count =>
    let players := (rotateTurnOrderFrom s.turnOrder ctrl).filter fun player => decide (0 < s.lifeOf player)
    let effects := players.map fun player => Effect.prim (.banishTopDeck (.seated player) count false)
    (s, [], [.run ctrl src false [] effects])
  | .banishFromHeroesWithLifeLoss zone banishSourceFaceDown =>
    let origin := if banishSourceFaceDown then ctrl else s.active.getD ctrl
    let players := (rotateTurnOrderFrom s.turnOrder origin).filter s.heroesWithLifeLossThisTurn.contains
    let effects := players.map fun player =>
      if zone == .deck then Effect.prim (.banishTopDeck (.seated player) 1 false)
      else .banishChosen (.seated player) zone false .any .nop .nop
    if !banishSourceFaceDown then (s, [], [.run ctrl src false env effects]) else
      let (paid, events) := banishManyObjs s ctrl true [src]
      let banished := events.any fun | .banished _ _ true _ => true | _ => false
      (paid, events, if banished then [.run ctrl src false env effects] else [])
  | .createTokensForHeroes token recipients =>
    let createFor (players : List PlayerId) : List Frame :=
      [.run ctrl src false [] (players.map fun player => .prim (.createToken (.seated player) token 1))]
    let next := match recipients with
      | .all includeController => createFor (heroEffectOrder s ctrl includeController)
      | .chooseAny =>
        [.run ctrl src false env [.prim (.createTokensForHeroes token (.choosing (heroEffectOrder s ctrl) []))]]
      | .choosing [] selected => createFor selected.reverse
      | .eachCreates players =>
        (players.filter (playerStillAlive s)).map fun player =>
          .run player src false env [.prim (.createToken .controller token 1)]
      | .choosing (hero :: rest) selected =>
        let nextChoice (players : List PlayerId) := Effect.prim (.createTokensForHeroes token (.choosing rest players))
        [.chooseModal ctrl src false env [nextChoice (hero :: selected), nextChoice selected]]
      | .randomForOpponents otherTokens =>
        (heroEffectOrder s ctrl false).map fun player =>
          let outcomes := (token :: otherTokens).map fun choice =>
            Effect.prim (.createToken (.seated player) choice 1)
          Frame.chanceEffect ctrl src false env outcomes
    (s, [], next)
  | .eachHeroCreatesToken token =>
    (s, [], (heroEffectOrder s ctrl).map fun player =>
      .run player src false [] [.prim (.createToken .controller token 1)])
  | .heroGroup (.redirectNextDamageToSource player amount) =>
    let target := evalPlayerRef s ctrl player
    let redirect : ReplacementEffect := {
      id := s.nextTimestamp, source := src, controller := target, stage := .prevention
      action := .redirectDamageToHero ctrl amount }
    let effects := if ctrl == target || !s.isHeroTarget ctrl src then [] else [redirect]
    ({ s with
      activeReplacements := s.activeReplacements ++ effects
      nextTimestamp := s.nextTimestamp + effects.length }, [], [])
  | .heroGroup (.attackWithSearchedCard filter) =>
    let deck := Zone.player ctrl .deck
    let target := (s.layerMeta.get? src.n).bind (·.attackRecipient)
    let frames := target.toList.flatMap fun recipient =>
      if (s.zone deck).isEmpty then [.chanceShuffle deck] else
        let candidates := (s.zone deck).filter fun id =>
          (s.objectFace? id).any (cardFaceMatches filter)
        let choice : DeckSearchChoice := {
          destination := .stack, reveal := false, mayFail := filter != .any,
          attackingDeckCard := some recipient }
        [.chooseShuffleCards ctrl 1 candidates [] false (some choice)]
    (s, [], frames)
  | .heroGroup (.defeatHero player) =>
    let defeated := s.setLife (evalPlayerRef s ctrl player) 0
    (checkHeroDefeat defeated, [], [])
  | .heroGroup (.settleAttackPowerReplacement attack link raw own reduceFirst) =>
    (settleChosenAttackPower s attack link raw own reduceFirst, [], [])
  | .heroGroup (.settleContinuousAttackPowerReplacement attack link gains firstChosen reduceFirst) =>
    let (updated, choices) := resumeContinuousAttackPowerReplacement s attack link gains firstChosen reduceFirst
    (updated, [], choices)
  | .heroGroup (.declarePhysicalDamageThreshold token number confirmed) =>
    let current := number.getD 0
    if confirmed then
      let reward := Effect.prim (.createToken .controller token current)
      let registered := registerDelayedEffect s ctrl src (.nextHeroPhysicalDamageAtLeastThisTurn s.turn current) reward
      ({ s with delayedTriggers := registered.delayedTriggers, nextTimestamp := registered.nextTimestamp }, [], [])
    else
      let declare (value : Nat) (done : Bool) :=
        Effect.prim (.heroGroup (.declarePhysicalDamageThreshold token (some value) done))
      let digits := (List.range 10).map (fun digit => declare (10 * current + digit) false)
      (s, [], [.chooseModal ctrl src false env (declare current true :: digits)])
  | .heroGroup (.secretNumberDeckSearch maximum remaining chosen) =>
    let heroes := remaining.getD (heroEffectOrder s ctrl)
    let outcome : List Event × List Frame := match heroes with
      | player :: later =>
        let options := (List.range maximum).map fun index =>
          Effect.prim (.heroGroup (.secretNumberDeckSearch maximum (some later) ((player, index + 1) :: chosen)))
        ([], if options.isEmpty then [] else [.chooseModal ctrl src false env options (some player)])
      | [] =>
        let choices := chosen.reverse
        let top := choices.foldl (fun highest (_, number) => max highest number) 0
        let winners := choices.filter (fun (_, number) => number == top)
        let reward := match winners with
          | [(player, number)] =>
            [Frame.run ctrl src false env [
              .prim (.loseLife (.seated player) (.const (Int.ofNat number))),
              .prim (.searchDeck (.seated player) .any (some 1) .hand true none
                (maxCost := some (.const (Int.ofNat number))))]]
          | _ => []
        (choices.map (fun (player, number) => Event.revealedNumber player number), reward)
    (s, outcome.1, outcome.2)
  | .heroGroup (.banishHandForPower minimum remaining losses selected) =>
    banishHandForPowerStep s ctrl src env minimum (remaining.getD (heroEffectOrder s ctrl)) losses selected
  | .heroGroup (.controlledDaggersHitHero target) =>
    let recipient := evalPlayerRef s ctrl target
    let daggers := ((activationArenaZones s).flatMap s.zone).filter (fun id => controlsDagger s ctrl id false)
    let frames : List Frame := match daggers with
      | [] => []
      | [_] => [.run ctrl src false env (orderedDaggerFlickEffects recipient daggers)]
      | _ =>
        let choice : DeckSearchChoice := {
          destination := .player ctrl .weapon, reveal := false, mayFail := false,
          shuffleAfter := false, searchesDeck := false, exactSelectionCount := some daggers.length,
          flickDaggerOrder := some (src, recipient) }
        [.chooseShuffleCards ctrl daggers.length daggers [] false (some choice)]
    (s, [], frames)
  | .heroGroup (.draw includeController) =>
    (s, [], (heroEffectOrder s ctrl includeController).map fun player => effectDrawFrame ctrl src player 1)
  | .heroGroup .discardOnNextOpposingDraw =>
    let reward := Effect.prim (.discardChoice (.ownerOfSlot 0) .any (.const 1))
    let watched := if s.phase == .actionPhase then
      registerDelayedEffect s ctrl src (.nextOpposingActionPhaseDraw s.turn) reward
    else s
    (watched, [], [])
  | .heroGroup .chooseActionCategoryNextTurn =>
    let players := heroEffectOrder s ctrl false ++ (heroEffectOrder s ctrl).filter (· == ctrl)
    let choices (player : PlayerId) := [ActionCategoryAllowance.attackAndWeaponOnly, .nonAttackAndNonWeaponOnly].map
      fun category => Effect.grant (.player (.seated player)) (.allowActionCategory category) .untilEndOfNextTurn
    (s, [], players.map fun player => .chooseModal player src false [] (choices player))
  | .heroGroup (.chooseClashRevealBonus amount reward) =>
    let options := (heroEffectOrder s ctrl false).map fun player =>
      Effect.grant (.player (.seated player)) (.nextClashRevealBonus amount reward) .thisTurn
    let frames := match options with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env options]
    (s, [], frames)
  | .heroGroup (.lookAndOrderPalaceDeck count) =>
    let viewed := (s.zone .eventDeck).take count
    let choice : DeckSearchChoice :=
      { destination := .eventDeck, reveal := false, mayFail := false, shuffleAfter := false
        searchesDeck := false, viewedCards := some viewed, topSelection := some viewed.length, reorderTop := true }
    (s, [], if viewed.isEmpty then [] else [.chooseShuffleCards ctrl viewed.length viewed [] false (some choice)])
  | .heroGroup (.reorderPalaceDeck order) =>
    (s.reorder .eventDeck (deckPrefixOrder (s.zone .eventDeck) order), [], [])
  | .heroGroup (.shuffleAndFlipPalaceEvent shuffled) =>
    if shuffled then
      let flipped := finishPalaceEventShuffle s ctrl src
      (flipped.1, flipped.2, [])
    else (s, [], [.chanceShuffle .eventDeck,
      .run ctrl src false env [.prim (.heroGroup (.shuffleAndFlipPalaceEvent true))]])
  | .heroGroup (.equipPalaceEvent accepted) =>
    match palaceEquipmentDestination? s ctrl src with
    | none => (s, [], [])
    | some destination =>
      if accepted then
        let equipped := equipPalaceEvent s ctrl src destination
        (equipped.1, equipped.2, [])
      else
        let equip := Effect.prim (.heroGroup (.equipPalaceEvent true))
        (s, [], [.chooseMay ctrl src false env equip .nop])
  | .heroGroup (.raiseNextDamageTo minimum) =>
    let replacement : ReplacementEffect := {
      id := s.nextTimestamp, source := src, controller := ctrl, stage := .standard
      action := .raiseSmallDamage minimum }
    ({ s with activeReplacements := s.activeReplacements ++ [replacement], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .heroGroup .clashWithEachOpposingHero =>
    let clashes := (heroEffectOrder s ctrl false).map fun player =>
      Effect.prim (.clash (.seated player) .noAward)
    (s, [], [.run ctrl src false env clashes])
  | .heroGroup .scheduleExtraTurn =>
    let turn : ContinuousEffect :=
      { id := s.nextTimestamp, source := src, controller := ctrl, target := .player ctrl
        duration := .permanent, op := .scheduledExtraTurn, timestamp := ⟨s.nextTimestamp⟩ }
    ({ s with activeEffects := s.activeEffects ++ [turn], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .heroGroup .discardAtHigherLife =>
    let players := (heroEffectOrder s ctrl false).filter (fun player => s.lifeOf ctrl < s.lifeOf player)
    let discards := players.map (fun player => Effect.prim (.discardChoice (.seated player) .any (.const 1)))
    (s, [], if discards.isEmpty then [] else [.run ctrl src false env discards])
  | .heroGroup (.chooseOpponentDrawAndPower power) =>
    let choices := (heroEffectOrder s ctrl false).map fun opponent =>
      Effect.seqL [.prim (.draw (.seated opponent) (.const 1)),
        .grant (.attacksByPlayerTargetingHero (.seated opponent) .controller)
          (.addPower (.const power)) .untilStartOfNextTurn]
    let pending := match choices with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env choices]
    (s, [], pending)
  | .heroGroup (.exchangeHeldForDraw none) =>
    let players := heroEffectOrder s ctrl
    let exchanges := players.map fun player =>
      Effect.prim (.heroGroup (.exchangeHeldForDraw (some player)))
    (s, [], if exchanges.isEmpty then [] else [.run ctrl src false env exchanges])
  | .heroGroup (.exchangeHeldForDraw (some player)) =>
    let candidates := s.zone (.player player .hand) ++ s.zone (.player player .arsenal)
    let offer : DeckSearchChoice := {
      destination := .player player .deck, reveal := false, mayFail := true,
      shuffleAfter := false, searchesDeck := false
      bottomSelection := some (.moveUpToBottom candidates.length)
      drawForBottomedHeldCards := true, drawSource := some (ctrl, src) }
    (s, [], if candidates.isEmpty then [] else
      [.chooseShuffleCards player candidates.length candidates [] false (some offer)])
  | .heroGroup (.gainLife includeController) =>
    let effects := (heroEffectOrder s ctrl includeController).map fun player =>
      Effect.prim (.gainLife (.seated player) (.const 1))
    (s, [], [.run ctrl src false [] effects])
  | .bottomGraveyardCardForEachOtherHero filter =>
    let effects := (heroEffectOrder s ctrl false).map fun player =>
      Effect.prim (.putGraveyardCardOnDeck (.seated player) filter true false)
    (s, [], [.run ctrl src false [] effects])
  | .createTokenForChosenOpponent token shared =>
    let opponents := (rotateTurnOrderFrom s.turnOrder ctrl).filter fun player =>
      player != ctrl && decide (0 < s.lifeOf player)
    let choices := opponents.map fun recipient =>
      let opposing := Effect.prim (.createToken (.seated recipient) token 1)
      if shared then .prim (.createTokensForHeroes token (.eachCreates [ctrl, recipient])) else opposing
    let pending := match choices with
      | [] => []
      | [choice] => [.run ctrl src false env [choice]]
      | _ => [.chooseModal ctrl src false env choices]
    (s, [], pending)
  | .chooseTokenToCreate pref tokens =>
    let recipient := evalPlayerRef s ctrl pref
    let options := tokens.map fun token => Effect.prim (.createToken .controller token 1)
    (s, [], if options.isEmpty then [] else [.chooseModal recipient src false [] options])
  | .chooseOpposingTokens tokens createUnchosen =>
    let opponents := (rotateTurnOrderFrom s.turnOrder ctrl).filter fun player =>
      player != ctrl && decide (0 < s.lifeOf player)
    if tokens.isEmpty || opponents.isEmpty then (s, [], []) else
      (s, [], [.run ctrl src false env [.prim (.chooseOpposingTokensStep tokens createUnchosen opponents [])]])
  | .chooseOpposingTokensStep tokens createUnchosen waiting awards =>
    match waiting with
    | [] =>
      let effects := awards.map fun (recipient, token) => Effect.prim (.createToken (.seated recipient) token 1)
      (s, [], [.run ctrl src false env effects])
    | chooser :: rest =>
      let effects := tokens.map fun picked =>
        let awarded := if createUnchosen then tokens.erase picked else [picked]
        let choices := awards ++ awarded.map (chooser, ·)
        Effect.prim (.chooseOpposingTokensStep tokens createUnchosen rest choices)
      (s, [], [.chooseModal ctrl src false env effects (some chooser)])
  | .clash opposing award mayBottom comparison switchEffect =>
    executeClash s ctrl src opposing award mayBottom comparison switchEffect
  | .destroySelfAtEndPhase =>
    let delayed : DelayedTrigger := {
      id := s.nextTimestamp, controller := ctrl, source := src
      sourceLki := some (captureLki s src ctrl), watch := .phase .endPhase, effect := .prim (.destroy .self_) }
    ({ s with delayedTriggers := s.delayedTriggers ++ [delayed], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .offerArcaneDamageIncrease layer cost amount =>
    let active := layer.filter (s.zone .stack).contains
    let payment := active.toList.map fun card =>
      let paid := Effect.seqL [.prim (.increasePlayedArcaneDamage card amount), .prim .destroySelfAtEndPhase]
      Frame.run ctrl src false env [.mayPayResources .controller cost paid]
    (s, [], payment)
  | .increasePlayedArcaneDamage card amount =>
    let bonus : ContinuousEffect := {
      id := s.nextTimestamp, source := src, controller := ctrl, target := .obj card
      op := .replaceArcaneDamageFromSource amount, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
    ({ s with activeEffects := s.activeEffects ++ [bonus], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .scalePlayedAttackBasePower layer numerator denominator =>
    let effects := (layer.filter (s.zone .stack).contains).toList.map fun card =>
      { id := s.nextTimestamp, source := src, controller := ctrl, target := .playTrackedCard card
        op := .scaleBasePower numerator denominator, duration := .thisTurn
        timestamp := ⟨s.nextTimestamp⟩ : ContinuousEffect }
    ({ s with activeEffects := s.activeEffects ++ effects, nextTimestamp := s.nextTimestamp + effects.length }, [], [])
  | .choosePermanentsToDestroy filter limit selected reward onePerName sharpenReward =>
    let remaining := (evalNumExpr s ctrl env limit).toNat
    let eligible := destructionCandidates s filter
    let alreadyNamed := selected.filterMap (fun id => (s.characteristics id).map (·.name))
    let unselected := eligible.filter fun id =>
      !selected.contains id && !(onePerName && (s.characteristics id).any (fun chars => alreadyNamed.contains chars.name))
    if remaining == 0 || unselected.isEmpty then
      let chosen := selected.filter eligible.contains
      let (after, events) := destroyManyObjsByEffect s ctrl chosen
      let destroyed := chosen.countP fun id => events.contains (.destroyed id)
      let create := reward.filter (fun _ => 0 < destroyed) |>.toList.map fun token =>
        Frame.run ctrl src false env [.prim (.createToken .controller token destroyed)]
      let sharpenEach := sharpenReward.toList.map fun target =>
        Frame.run ctrl src false env (List.replicate destroyed (.prim (.sharpen target)))
      (after, events, create ++ sharpenEach)
    else
      let choose (left : Nat) (cards : List ObjId) :=
        Effect.prim (.choosePermanentsToDestroy filter (.const (Int.ofNat left)) cards reward onePerName sharpenReward)
      let finish := choose 0 selected
      let choices := unselected.map fun id => choose (remaining - 1) (selected ++ [id])
      (s, [], [.chooseModal ctrl src false env (finish :: choices)])
  | .cure scope award =>
    (s, [], [cureSelectionFrame s ctrl src scope award []])
  | .selectCure award selected =>
    (s, [], [cureSelectionFrame s ctrl src .distinctOpposing award selected])
  | .finishCure scope award selected =>
    let ids := selectedCureCards s ctrl scope selected
    let (after, destroyed) := destroyManyObjsByEffect s ctrl ids
    let cured := curedEvents s after ids
    let followUp := match award with
      | .life amount => Effect.prim (.gainLife .controller (.const amount))
      | .tokensPerDisease token amount => .prim (.createToken .controller token (amount * cured.length))
    let extra := if cured.isEmpty then [] else [.run ctrl src false [] [followUp]]
    (after, destroyed ++ cured, extra)
  | .addCounterToControlledPermanent filter kind amount includeStack optional owner every maximum =>
    let player := evalPlayerRef s ctrl owner
    let candidates := controlledCounterTargets s player filter includeStack
    let options := candidates.map fun id => Effect.prim (.addCounter (.declared id) kind (.const amount))
    let choices := if options.isEmpty || maximum == 0 then []
      else if every then [.run ctrl src false env options]
      else if maximum == 1 then [.chooseModal ctrl src false env (if optional then .nop :: options else options)]
      else
        let distribution : CounterDistribution := { source := src, kind, amount, mayRepeat := false }
        let choice : DeckSearchChoice := {
          destination := .player ctrl .permanent, reveal := false, mayFail := optional,
          shuffleAfter := false, searchesDeck := false, counterDistribution := some distribution }
        [.chooseShuffleCards ctrl (min maximum candidates.length) candidates [] false (some choice)]
    (s, [], choices)
  | .galvanize reward =>
    let targets := galvanizeTargets s ctrl
    if targets.isEmpty then (s, [], [])
    else
      let options := targets.map fun target => Effect.prim (.finishGalvanize reward target)
      (s, [], [.chooseModal ctrl src false env (.nop :: options)])
  | .finishGalvanize reward chosen =>
    let eligible := (galvanizeTargets s ctrl).filter (· == chosen)
    let (after, events) := destroyManyObjsByEffect s ctrl eligible
    let destroyed := eligible.contains chosen && !(after.locate chosen).any Zone.isArena
    let defending := (after.combat.bind CombatChain.activeLink?).any (·.defending.contains src)
    let defense (bonus : Int) : List Effect :=
      if defending then [.grant .self_ (.addDefense (.const bonus)) .thisChainLink] else []
    let effects : List Effect := match reward with
      | .defense bonus => defense bonus
      | .token card => [.prim (.createToken .controller card 1)]
      | .defenseAndGold bonus gold repeats =>
        let destroyedCog := (s.characteristics chosen).any (·.name == "Golden Cog")
        let gold := if destroyedCog then [Effect.prim (.createToken .controller gold 1)] else []
        let again := if destroyedCog && repeats then [Effect.prim (.galvanize reward)] else []
        defense bonus ++ gold ++ again
    let followUp := if destroyed then [Frame.run ctrl src false env effects] else []
    (after, events, followUp)
  | .treasureIsland instruction =>
    let (island, follow) := resolveTreasureIsland s ctrl src env instruction
    ({ s with treasureIsland := island }, [], follow)
  | .resolveDecay =>
    match livingPermanent? s src with
    | none => (s, [], [])
    | some (_, life) => (updateSingleObject s src (·.addDecayCounter life), [], [])
  | .permanentControl instruction =>
    match preparePermanentControl s ctrl src env instruction with
    | .proceed frames => (s, [], frames)
    | .changeStack giving receiving id =>
      let transferred := updateSingleObject s id fun object => { object with controller := receiving }
      let layer := transferred.layerMeta.getD id.n { controller := giving }
      let layers := transferred.layerMeta.insert id.n { layer with controller := receiving }
      ({ transferred with layerMeta := layers }, [.changedControl id giving receiving], [])
    | .change giving receiving id stealing success failure =>
      let destination := permanentControlDestination s receiving id instruction
      match moveObj s id destination with
      | none => (s, [], failure)
      | some (moved, current) =>
        let transferred := updateSingleObject moved current (fun object => { object with controller := receiving })
        let gold : CardFilter := { CardFilter.gold with types := [.token] }
        let history := if stealing && (transferablePermanents s giving gold).contains id then
            insertUnique receiving transferred.stoleGoldThisTurn
          else transferred.stoleGoldThisTurn
        let scheduled := match instruction with
          | .takeAuraTokenUntilEnd _ _ =>
            registerDelayedEffect transferred ctrl src .finishTurnControl
              (.prim (.permanentControl (.returnBorrowedPermanent giving receiving current)))
          | .stealUntilActionPhaseEnd _ _ _ _ =>
            let equipped := s.locate id == some (Zone.player giving ZoneKind.weapon)
            registerDelayedEffect transferred ctrl src .finishActionPhaseControl
              (.prim (.permanentControl (.returnAfterActionPhase giving receiving current equipped)))
          | .returnBorrowedPermanent _ _ _ | .returnAfterActionPhase _ _ _ _ => transferred
          | _ => { transferred with delayedTriggers := transferred.delayedTriggers.filter fun trigger =>
              match trigger.watch, trigger.effect with
              | .finishTurnControl, .prim (.permanentControl (.returnBorrowedPermanent _ _ target))
              | .finishActionPhaseControl, .prim (.permanentControl (.returnAfterActionPhase _ _ target _)) =>
                target != current
              | _, _ => true }
        let equipped :=
          if stealing && destination == Zone.player receiving .weapon then
            [Event.moved id current (Zone.player giving .weapon) destination]
          else []
        ({ transferred with
          stoleGoldThisTurn := history
          delayedTriggers := scheduled.delayedTriggers
          nextTimestamp := scheduled.nextTimestamp }, .changedControl current giving receiving :: equipped, success)
  | .destroy oref =>
    match evalObjRef src oref with
    | none => (s, [], [])
    | some oid =>
      let (destroyed, events) := destroyManyObjsByEffect s ctrl [oid]
      (destroyed, events, [])
  | .banish oref fd =>
    match evalObjRef src oref with
    | none => (s, [], [])
    | some oid =>
      match banishOne s oid fd (some ctrl) with
      | some (s1, _, es) => (s1, es, [])
      | none => (s, [], [])
  | .moveCard oref dstRef dpos fd =>
    match evalObjRef src oref with
    | none => (s, [], [])
    | some oid =>
      match s.locate oid, s.obj? oid with
      | some srcZ, some o =>
        match zoneOfRef o.owner dstRef with
        | none => (s, [], [])
        | some dstZ =>
          let pos := dpos.toPos
          match applyRuleMove s oid srcZ dstZ pos fd with
          | some (s1, _, events) =>
            let layerMeta := if srcZ == .stack && dstZ != .stack && oid != src then
              s1.layerMeta.erase oid.n else s1.layerMeta
            ({ s1 with layerMeta }, events, [])
          | none => (s, [], [])
      | _, _ => (s, [], [])
  | .markHero player =>
    (markPlayer s (evalPlayerRef s ctrl player), [], [])
  | .transcendSelf =>
    match transcendCard s src with
    | some (after, _, events) =>
      ({ after with transcendedThisTurn := insertUnique ctrl after.transcendedThisTurn }, events ++ [.transcended ctrl], [])
    | none => (s, [], [])
  | .putHandOnDeck pref dpos =>
    let target := evalPlayerRef s ctrl pref
    if (s.zone (.player target .hand)).isEmpty then
      (s, [], [])
    else
      (s, [], [.chooseHandToDeck target dpos])
  | .putCardIntoSoul card includeHand observed =>
    let source := ((evalObjRef src card).filter fun id => (s.obj? id).any fun object =>
      !object.faceDown && observed.all (· == object.concealments)).toList
    let cards := if includeHand then source ++ s.zone (.player ctrl .hand) else source
    let (moved, events) := moveManyObjs s cards (.player ctrl .soul) .bottom false
    (moved, events, [])
  | .putHandOnTop pref count =>
    let player := evalPlayerRef s ctrl pref
    let hand := s.zone (.player player .hand)
    let amount := min hand.length (clampNonNeg (evalNumExpr s ctrl env count (some src)))
    let choice : DeckSearchChoice :=
      { destination := .player player .deck, reveal := false, mayFail := false,
        shuffleAfter := false, searchesDeck := false, topSelection := some amount }
    (s, [], if amount == 0 then [] else [.chooseShuffleCards player amount hand [] false (some choice)])
  | .loadEmptyArsenals =>
    let loaded := loadEmptyArsenals s (allPlayers s.playerCount)
    (loaded.1, loaded.2, [])
  | .heaveToArsenal surge count =>
    let hand := Zone.player ctrl .hand
    let arsenal := Zone.player ctrl .arsenal
    if !(s.zone hand).contains src || !s.hasArsenalSpace ctrl then (s, [], []) else
    match moveObj s src arsenal .top false with
    | none => (s, [], [])
    | some (loaded, id) =>
      (loaded, [.moved src id hand arsenal], [.run ctrl id false env [.prim (.createToken .controller surge count)]])
  | .cycleArsenal pref subtype keyword selected =>
    let player := evalPlayerRef s ctrl pref
    let arsenal := Zone.player player .arsenal
    let deck := Zone.player player .deck
    let options := s.zone arsenal
    let chosen := selected.or (if options.length == 1 then options.head? else none)
    match chosen.filter options.contains with
    | none =>
      if selected.isSome || options.length < 2 then (s, [], []) else
        let choice : DeckSearchChoice :=
          { destination := deck, reveal := false, mayFail := false, shuffleAfter := false
            searchesDeck := false, topSelection := some 1, cycleArsenal := some (src, subtype, keyword) }
        (s, [], [.chooseShuffleCards player 1 options [] false (some choice)])
    | some stored =>
      match moveObj s stored deck .bottom false with
      | none => (s, [], [])
      | some (cycled, bottom) =>
        let events := [Event.moved stored bottom arsenal deck]
        if !cycled.hasArsenalSpace player then (cycled, events, []) else
        match cycled.zone deck with
        | [] => (cycled, events, [])
        | top :: _ =>
          match moveObj cycled top arsenal .top false with
          | none => (cycled, events, [])
          | some (loaded, loadedId) =>
            let granted :=
              if (loaded.characteristics loadedId).any (fun chars => chars.subtypes.contains subtype) then
                let effect : ContinuousEffect :=
                  { id := loaded.nextTimestamp, source := src, controller := player
                    target := .playTrackedCard loadedId, op := .grantKeyword keyword
                    timestamp := ⟨loaded.nextTimestamp⟩ }
                { loaded with activeEffects := loaded.activeEffects ++ [effect]
                              nextTimestamp := loaded.nextTimestamp + 1 }
              else loaded
            (granted, events ++ [.moved top loadedId deck arsenal], [])
  | .privateCardMove (.revealHandAndArsenal player filter) =>
    let owner := evalPlayerRef s ctrl player
    let reveals := revealHandAndArsenal s owner filter
    let destroyed := destroyManyObjs s reveals.2.1
    let discarded := discardManyObjs destroyed.1 owner reveals.2.2
    (discarded.1, reveals.1 ++ destroyed.2 ++ discarded.2, [])
  | .privateCardMove (.cycleOtherHeroes token) =>
    let previous := s.objectsCreatedThisTurn.count (ctrl, token)
    let order := (heroEffectOrder s (s.active.getD ctrl)).filter (· != ctrl)
    let offers := order.map fun player => Effect.prim (.privateCardMove (.offerHandCycle player token))
    let draw := Effect.prim (.draw .controller (.const 1))
    let fallback := Effect.ifThen (.objectCreationsAbove token previous) .nop draw
    (s, [], [.run ctrl src false env (offers ++ [fallback])])
  | .privateCardMove (.offerHandCycle player token) =>
    let hand := s.zone (.player player .hand)
    let choice : DeckSearchChoice :=
      { destination := .player player .deck, reveal := false, mayFail := true, moveFaceDown := true
        shuffleAfter := false, searchesDeck := false, bottomSelection := some (.moveToBottom 1)
        drawOnSelection := 1, drawSource := some (ctrl, src), tokenOnSelection := some (ctrl, src, ctrl, token) }
    (s, [], if hand.isEmpty || !(livingPlayers s).contains player then [] else
      [.chooseShuffleCards player 1 hand [] false (some choice)])
  | .privateCardMove (.offerDrawForToken player token) =>
    let chooser := evalPlayerRef s ctrl player
    let previous := s.drewCardThisTurn.length
    let yes := Effect.seqL [
      .prim (.draw (.seated chooser) (.const 1)),
      .prim (.createTokenAmount .controller token (.drawsSince previous)) ]
    (s, [], [.chooseModal ctrl src false env [.nop, yes] (some chooser)])
  | .privateCardMove (.inspectForDefender inspection) =>
    let link := s.combat.bind CombatChain.activeLink?
    let next := match link.filter (fun attack => attack.targetsHero && attack.attacker == ctrl) with
      | none => []
      | some attack =>
        let owner := attack.defender
        let (zone, cards, filter, draw) := match inspection with
          | .hand filter => (ZoneKind.hand, s.zone (.player owner .hand), filter, 1)
          | .deckTop count _ => (.deck, (s.zone (.player owner .deck)).take count, CardFilter.any, 0)
        let choices := cards.filter fun id => (s.objectFace? id).any (cardFaceMatches filter)
        let options : DeckSearchChoice := {
          destination := .combatChain, reveal := false, mayFail := false
          shuffleAfter := false, searchesDeck := false, viewedCards := some cards
          defendingSource := some zone, defendingPlayer := some owner, defenderInspection := some (src, inspection)
          drawOnSelection := draw, drawSource := some (ctrl, src) }
        if choices.isEmpty then acknowledgePrivateCards ctrl cards
        else [.chooseShuffleCards ctrl 1 choices [] false (some options)]
    (s, [], next)
  | .privateCardMove (.chooseBanishNameFromHand player count) =>
    let owner := evalPlayerRef s ctrl player
    let hand := s.zone (.player owner .hand)
    let selection : DeckSearchChoice := {
      destination := .player owner .banished, reveal := false, mayFail := false
      shuffleAfter := false, searchesDeck := false, viewedCards := some hand
      banishNameChoice := some (src, owner, count) }
    let next := if hand.isEmpty then
      [.run ctrl src false env [.prim (.privateCardMove (.searchForChosenBanishNames owner count []))]]
      else [.chooseShuffleCards ctrl 1 hand [] false (some selection)]
    (s, [], next)
  | .privateCardMove (.searchForChosenBanishNames owner count names) =>
    let deck := Zone.player owner .deck
    let visible := s.zone (.player owner .hand) ++ s.zone deck ++ s.faceUpGraveyardContents owner
    let copies := visible.filter fun id =>
      (s.characteristics id).any (fun chars => chars.allNames.any names.contains)
    let selection : DeckSearchChoice := {
      destination := .player owner .banished, reveal := false, mayFail := true
      shuffleDeckOwner := some owner, searchesDeck := false, viewedCards := some visible
      banishingPlayer := some ctrl, banishingSource := some (ctrl, src) }
    let next := if copies.isEmpty then acknowledgePrivateCards ctrl visible ++ [.chanceShuffle deck]
      else [.chooseShuffleCards ctrl (min count copies.length) copies [] false (some selection)]
    (s, [], next)
  | .privateCardMove (.banishForRandomArsenal filter count) =>
    let origin := s.faceUpGraveyardContents ctrl
    let candidates := origin.filter (matchesPublicCombatCard s filter)
    let choice : DeckSearchChoice := {
      destination := .player ctrl .banished
      reveal := false
      mayFail := true
      shuffleAfter := false
      searchesDeck := false
      moveFaceDown := true
      banishingSource := some (ctrl, src)
      banishingPlayer := some ctrl
      randomArsenalAfterBanish := some (src, count) }
    let next := if count == 0 || candidates.length < count then []
      else [.chooseShuffleCards ctrl count candidates [] false (some choice)]
    (s, [], next)
  | .privateCardMove (.arsenalRandomBanishment cards) =>
    let chosen := (s.zone (.player ctrl .banished)).find? fun id =>
      cards.contains id && (s.obj? id).any (·.faceDown)
    let next := if !s.hasArsenalSpace ctrl then [] else chosen.toList.map fun id =>
      Frame.run ctrl src false env [.prim (.moveCard (.declared id) .arsenal .top true)]
    (s, [], next)
  | .privateCardMove (.revealRandomHandsByColor color remaining discards selected) =>
    let outcome := randomHandColorStep s ctrl src env color remaining discards selected
    (s, outcome.1, outcome.2)
  | .privateCardMove (.revealInventoryToHand filter) =>
    let candidates := (s.zone (.player ctrl .inventory)).filter fun id =>
      (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice := {
      destination := .player ctrl .hand, reveal := true, mayFail := true
      shuffleAfter := false, searchesDeck := false }
    (s, [], if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 1 candidates [] false (some choice)])
  | .privateCardMove mode =>
    let arsenal := s.zone (.player ctrl .arsenal)
    let candidates := match mode with
      | .cycleHand => s.zone (.player ctrl .hand)
      | .cycleHandOrArsenal => s.zone (.player ctrl .hand) ++ arsenal
      | .cycleOtherHeroes _ | .offerHandCycle _ _ | .offerDrawForToken _ _ | .inspectForDefender _
      | .chooseBanishNameFromHand _ _ | .searchForChosenBanishNames _ _ _
      | .banishForRandomArsenal _ _ | .arsenalRandomBanishment _ | .revealRandomHandsByColor ..
      | .revealHandAndArsenal _ _ | .revealInventoryToHand _ => []
      | .cycleArsenal | .cycleArsenalMandatory | .recoverArsenal => arsenal
    let recover := mode == .recoverArsenal
    let destination := if recover then ZoneKind.hand else .deck
    let choice : DeckSearchChoice :=
      { destination := .player ctrl destination, reveal := false,
        mayFail := !recover && mode != .cycleHand && mode != .cycleArsenalMandatory,
        shuffleAfter := false, searchesDeck := false, drawOnSelection := if recover then 0 else 1
        drawSource := if mode == .cycleArsenalMandatory then some (ctrl, src) else none
        bottomSelection := if recover then none else some (.moveToBottom 1) }
    let frames : List Frame := if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 1 candidates [] false (some choice)]
    (s, [], frames)
  | .randomHandMove pref count destination sampled =>
    match destination with
    | .guessNamedCard token stage =>
      let owner := evalPlayerRef s ctrl pref
      let hand := s.zone (.player owner .hand)
      let proceed (remaining : Nat) (next : NamedHandReveal) :=
        Effect.prim (.randomHandMove (.seated owner) remaining (.guessNamedCard token next))
      let run (effects : List Effect) := Frame.run ctrl src false env effects
      match stage with
      | .look =>
        (s, [], acknowledgePrivateCards ctrl hand ++ [run [proceed count .chooseName]])
      | .chooseName =>
        let choices := (knownCardNames s).map fun name => proceed count (.declareName name)
        (s, [], if choices.isEmpty then [] else [.chooseModal ctrl src false env choices])
      | .declareName name =>
        (s, [.namedCard ctrl name], [run [proceed count (.sample name)]])
      | .sample name =>
        let outcomes := if count == 0 then [] else hand.map fun id => proceed count (.reveal name id)
        let frames := match outcomes with
          | [] => []
          | [only] => [run [only]]
          | _ => [Frame.chanceEffect ctrl src false env outcomes]
        (s, [], frames)
      | .reveal name card =>
        let revealed := if (cardsForReveal s hand).contains card then s.cardDefOf? card else none
        let events := revealed.toList.map fun defn => Event.revealed ctrl card defn.id
        let matched := revealed.isSome && (s.revealedObjectFace? card).any (fun face =>
          cardFaceMatches { nameIn := [name] } face)
        let reward := if matched then [Effect.prim (.createToken .controller token 1)] else []
        let follow := if count > 1 then [proceed (count - 1) (.sample name)] else []
        (s, events, [run (reward ++ follow)])
    | .deckBottom | .banishAndDraw =>
      let recipient := if destination == .banishAndDraw && pref == .defendingHero then
        ((s.combat.bind CombatChain.activeLink?).filter ChainLink.targetsHero).map ChainLink.defender
        else some (evalPlayerRef s ctrl pref)
      let frames := recipient.toList.flatMap fun player =>
        let hand := Zone.player player .hand
        let cards := s.zone hand
        if count == 0 then []
        else if !sampled && count < cards.length then
          [.chanceShuffle hand, .run ctrl src false env
            [.prim (.randomHandMove (.seated player) count destination true)]]
        else
          let chosen := cards.take count
          if destination == .deckBottom then
            if chosen.isEmpty then [] else
              let choice : DeckSearchChoice :=
                { destination := .player player .deck, reveal := false, mayFail := false,
                  searchesDeck := false, bottomSelection := some (.moveToBottom chosen.length) }
              [.chooseShuffleCards player chosen.length chosen [] false (some choice)]
          else
            let banish := chosen.map fun id => Effect.prim (.banish (.declared id) false)
            [.run ctrl src false env (banish ++ [.prim (.draw (.seated player) (.const 1))])]
      (s, [], frames)
  | .putSelectedCardOnDeckBottom pref (.permanent filter) =>
    let player := evalPlayerRef s ctrl pref
    let options := (permanentDestructionChoices s player filter).map fun id =>
      Effect.prim (.moveCard (.declared id) .deck .bottom false)
    let follow := match options with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env options (some player)]
    (s, [], follow)
  | .putSelectedCardOnDeckBottom pref (.arsenalForDrawAndToken token) =>
    let target := evalPlayerRef s ctrl pref
    let cards := s.zone (.player target .arsenal)
    let choice : DeckSearchChoice :=
      { destination := .player target .deck, reveal := false, mayFail := false,
        shuffleAfter := false, searchesDeck := false, moveFaceDown := true,
        bottomSelection := some (.moveToBottom 1),
        drawOnSelection := 1, drawRecipient := some target, drawSource := some (ctrl, src),
        tokenOnSelection := some (target, src, target, token) }
    (s, [], if cards.isEmpty then [] else [.chooseShuffleCards target 1 cards [] false (some choice)])
  | .putSelectedCardOnDeckBottom pref (.arsenal ownerChooses) =>
    let target := evalPlayerRef s ctrl pref
    let chooser := if ownerChooses then target else ctrl
    match s.zone (.player target .arsenal) with
    | [] => (s, [], [])
    | [aid] =>
      match moveObj s aid (.player target .deck) .bottom false with
      | some (s1, aid') => (s1, [.moved aid aid' (.player target .arsenal) (.player target .deck)], [])
      | none => (s, [], [])
    | first :: second :: rest =>
      let choice : DeckSearchChoice :=
        { destination := .player target .deck, reveal := false, mayFail := false,
          shuffleAfter := false, searchesDeck := false,
          viewedCards := if target == chooser then none else some [],
          bottomSelection := some (.moveToBottom 1) }
      (s, [], [.chooseShuffleCards chooser 1 (first :: second :: rest) [] false (some choice)])
  | .wager reference prize opponent =>
    match wagerAttack? s src reference opponent with
    | none => (s, [], [])
    | some (chain, link, attack) =>
      let wager : PendingWager :=
        { attack, controller := ctrl, opposing := opponent.getD link.defender
          source := src, sourceLki := captureLki s src ctrl, prize
          recipientSpecific := opponent.isSome }
      let controller := ((link.attackSource.or link.attack).bind s.characteristics).map
        (·.controller) |>.getD link.attacker
      let (gains, keywords, remaining) := s.activeEffects.foldr
        (fun effect (gains, keywords, effects) =>
          match effect.target, effect.op with
          | .player player, .nextWagerPower amount anyAttack keyword =>
            if (anyAttack || player == controller) && !effect.waitsForNextTurn then
              let own := effect.isOwnOrReaction attack
              let forbidden := attackPowerGainForbidden s link || (own && attackOwnOrReactionPowerForbidden s link)
              let gains := if amount == 0 || forbidden then gains else (Int.ofNat amount, own) :: gains
              (gains, keyword.toList ++ keywords, effects)
            else (gains, keywords, effect :: effects)
          | _, _ => (gains, keywords, effect :: effects)) ([], [], [])
      let registered := chain.updateActiveLink fun current =>
        { current with
          pendingWagers := current.pendingWagers ++ [wager]
          wageredAttacks := insertUnique attack current.wageredAttacks
          grantedKeywords := keywords.reverse.foldl (fun current keyword => insertUnique keyword current) current.grantedKeywords }
      let frames := if gains.isEmpty then [] else
        [.run ctrl src false env [pendingWagerPowerEffects s attack link gains]]
      ({ s with combat := some registered, activeEffects := remaining }, [.wagered ctrl attack], frames)
  | .awardWager attack winner other prize attackWinner =>
    let cheating := s.activeEffects.find? fun effect =>
      effect.target == .player other && effect.op == .replaceNextLostWagerForDiscard &&
        !effect.waitsForNextTurn
    if let some replacement := cheating then
      let after := { s with activeEffects := s.activeEffects.filter (·.id != replacement.id) }
      let unchanged := Effect.prim (.awardWager attack winner other prize attackWinner)
      let reversed := Effect.prim (.awardWager attack other winner prize
        (if attackWinner.isSome then none else some other))
      let discard := Effect.prim (.discardChoice (.seated other) .any (.const 1))
      let options := [unchanged, .seqL [discard, reversed]]
      let next := if (s.zone (.player other .hand)).isEmpty then .run ctrl src false env [unchanged]
        else .chooseModal ctrl src false env options (some other)
      (after, [], [next])
    else if s.turnOrder.contains winner && s.lifeOf winner > 0 then
      let first := attackWinner.filter (fun _ => !s.attacksWithWagerWinThisTurn.contains attack)
      let history := if first.isSome then attack :: s.attacksWithWagerWinThisTurn else s.attacksWithWagerWinThisTurn
      let events := Event.wagerWon winner attack :: first.toList.map (fun player => .attackWonFirstWager player attack)
      let chooser := match prize with
        | .tokens _ | .destroyOwnArsenal | .equipFromGraveyard => winner
        | _ => ctrl
      ({ s with attacksWithWagerWinThisTurn := history }, events,
        [.run chooser src false [] [wagerPrizeEffect s src ctrl winner other prize]])
    else (s, [], [])
  | .sharpenControlled filter =>
    let effects := (permanentDestructionChoices s ctrl filter).map fun id =>
      Effect.prim (.sharpen (.declared id))
    (s, [], if effects.isEmpty then [] else [.run ctrl src false env effects])
  | .sharpen target =>
    match sharpenTarget s src target with
    | none => (s, [], [])
    | some id =>
      let subtypes := ((s.characteristics id).map (·.subtypes)).getD []
      let (used, remaining) := s.activeEffects.partition (extraSharpenMatches ctrl subtypes)
      let count := 1 + used.length
      let sharpened := updateSingleObject s id (·.addCounterVal .plusOnePower count)
      let cleanup := Effect.prim (.removeAllCounters (.declared id) (some .plusOnePower))
      let scheduled := registerDelayedEffect sharpened ctrl src (.phase .endPhase) cleanup count
      let record : Sharpening := { player := ctrl, target := id, wasSword := subtypes.contains .sword }
      ({ scheduled with
        activeEffects := remaining
        sharpenedThisTurn := List.replicate count record ++ s.sharpenedThisTurn },
        List.replicate count (.sharpened ctrl id), [])
  | .addCounter oref k n =>
    match evalObjRef src oref with
    | none => (s, [], [])
    | some oid =>
      let amt := clampNonNeg (evalNumExpr s ctrl env n (some src))
      (updateSingleObject s oid (fun o => o.addCounterVal k amt), [], [])
  | .addCounterToAttackWeapon kind count =>
    let weapon := (s.combat.bind CombatChain.activeLink?).filter (declaredAttackStillMatches s src) |>.bind (·.attackSource)
    let next := weapon.map fun id => Frame.run ctrl src false env [
      .prim (.addCounter (.declared id) kind (.const count)) ]
    (s, [], next.toList)
  | .removeWeaponCounter ref kind tokenAndDraw optional onPayment =>
    let next : Option Frame := do
      let id ← evalObjRef src ref
      let weapon ← s.obj? id
      if !(s.locate id).any Zone.isArena || weapon.faceDown ||
          !(s.characteristics id).any (·.types.contains .weapon) || weapon.counterCount kind == 0 then none else
      let remaining := tokenAndDraw.toList.flatMap fun token => [
        Effect.prim (.createToken .controller token 1), Effect.prim (.draw .controller (.const 1)) ]
      let paid := onPayment.toList.map fun (player, reward) =>
        match reward with
        | .destroyArsenalCard => Effect.prim (.destroyOneArsenal player)
        | .destroyAura => .destroyPermanentChoice .controller { subtypes := [.aura] } false .nop .nop (some player)
        | .discardCard => .prim (.discardChoice player .any (.const 1))
        | .loseLife amount => .prim (.loseLife player (.const (Int.ofNat amount)))
        | .markHero => .prim (.markHero player)
      let effects := if optional then
          [Effect.may (.prim (.removeWeaponCounter (.declared id) kind tokenAndDraw false onPayment)) .nop]
        else Effect.prim (.removeCounter (.declared id) kind (.const 1)) :: remaining ++ paid
      some (.run ctrl src false env effects)
    (s, [], next.toList)
  | .distributeWeaponCounters kind maximum =>
    let candidates := controlledWeapons s ctrl
    let choice : DeckSearchChoice :=
      { destination := .player ctrl .weapon, reveal := false, mayFail := true
        shuffleAfter := false, searchesDeck := false, counterDistribution := some { source := src, kind } }
    (s, [], if candidates.isEmpty || maximum == 0 then []
      else [.chooseShuffleCards ctrl maximum candidates [] false (some choice)])
  | .clearWeaponCounters kind true subtype =>
    (registerDelayedEffect s ctrl src (.playerEndPhase ctrl)
      (.prim (.clearWeaponCounters kind false subtype)), [], [])
  | .clearWeaponCounters kind false subtype =>
    let weapons := (controlledWeapons s ctrl).filter fun id =>
      subtype.all fun required => (s.characteristics id).any (·.subtypes.contains required)
    let effects := weapons.map fun id => Effect.prim (.removeAllCounters (.declared id) (some kind))
    (s, [], if effects.isEmpty then [] else [.run ctrl src false env effects])
  | .moveCounterToEnteringPermanent kind target accepted =>
    match target with
    | none => (s, [], [])
    | some id =>
      let allowed := id != src && (s.locate id).any Zone.isArena && (s.locate src).any Zone.isArena &&
        (s.obj? src).any (fun object => 0 < object.counterCount kind)
      if !allowed then (s, [], [])
      else if accepted then
        moveObjectCounters s src id kind 1
      else
        let move := Effect.prim (.moveCounterToEnteringPermanent kind target true)
        (s, [], [.chooseModal ctrl src false env [move, .nop]])
  | .instructCounters kind (.gather filter) =>
    let limits := counterGatherChoices s ctrl src kind filter
    let maximum := (limits.map Prod.snd).sum
    let choice : DeckSearchChoice := {
      destination := .player ctrl .permanent, reveal := false, mayFail := true, shuffleAfter := false
      searchesDeck := false, counterDistribution := some { source := src, kind, transfer := some (filter, limits) } }
    (s, [], if limits.isEmpty || !(s.locate src).any Zone.isArena then []
      else [.chooseShuffleCards ctrl maximum (limits.map Prod.fst) [] false (some choice)])
  | .instructCounters kind (.addToDeclared filter) =>
    let legal := controlledCounterTargets s ctrl filter true
    let declared := ((s.layerMeta.get? src.n).map (·.playControlledTargets)).getD []
    let effects := (declared.filter legal.contains).map fun id => Effect.prim (.addCounter (.declared id) kind .xValue)
    (s, [], if effects.isEmpty then [] else [.run ctrl src false env effects])
  | .instructCounters kind (.gatherFrom filter donor requested) =>
    let capacity := ((counterGatherChoices s ctrl src kind filter).lookup donor).getD 0
    let actual := min requested capacity
    if actual == 0 || !(s.locate src).any Zone.isArena then (s, [], [])
    else moveObjectCounters s donor src kind actual
  | .removeCounter oref k n =>
    match evalObjRef src oref with
    | none => (s, [], [])
    | some oid =>
      let amount := clampNonNeg (evalNumExpr s ctrl env n (some src))
      (updateSingleObject s oid (fun o => o.removeCounterVal k amount), counterRemovalEvents s oid k amount, [])
  | .chooseSteamCounterRemoval player =>
    let target := evalPlayerRef s ctrl player
    let candidates := (equipmentItemOrWeaponChoices s).filter fun id =>
      (s.characteristics id).any (·.controller == target)
    let options := candidates.map fun id => Effect.prim (.removeAllCounters (.declared id) (some .steam))
    let pending := match options with
      | [] => []
      | [only] => [Frame.run ctrl src false env [only]]
      | _ => [Frame.chooseModal ctrl src false env options]
    (s, [], pending)
  | .clearCountersWithReward ref kind reward =>
    let next : Option (List Effect) := do
      let id ← evalObjRef src ref
      let object ← s.obj? id
      let count := object.counterCount kind
      let clear := Effect.prim (.removeAllCounters (.declared id) (some kind))
      match reward with
      | .damageController =>
        let controller ← (s.characteristics id).map (·.controller)
        let damage := Effect.prim (.dealDamage .generic (.seated controller) (.const 2))
        some (if 2 ≤ count then [clear, damage] else [clear])
      | .tokens token =>
        some (if count == 0 then [] else [clear, .prim (.createToken .controller token count)])
    (s, [], next.toList.map (Frame.run ctrl src false env))
  | .choosePermanentCounterRemoval player kind filter maximum optional count equippedOnly reward =>
    let amount := evalNumExpr s ctrl env count (some src)
    let target := evalPlayerRef s ctrl player
    let candidates := if equippedOnly then
        (s.equippedCardIds target).filter (matchesPublicCombatCard s filter ·)
      else destructionCandidates s filter
    let eligible := candidates.filter fun id =>
      (s.characteristics id).any (fun card =>
        card.controller == target && maximum.all (fun cap => card.baseDefense.any (fun base => base ≤ cap))) &&
      (s.obj? id).any (fun object => 0 < object.counterCount kind)
    let awarded : Option Effect := reward.map fun
      | .resources count => .prim (.gainResource .controller (.const count))
      | .defenseThisLink count => .ifThen .sourceDefending
          (.grant .self_ (.addDefense (.const count)) .thisChainLink) .nop
    let options := if amount ≤ 0 then [] else eligible.map fun id =>
      let pay := Effect.prim (.removeCounter (.declared id) kind (.const amount))
      (awarded.map fun follow => .seqL [pay, follow]).getD pay
    (s, [], if options.isEmpty then [] else
      [.chooseModal ctrl src false env (if optional then options ++ [.nop] else options)])
  | .removeAllCounters oref k =>
    match evalObjRef src oref with
    | none => (s, [], [])
    | some oid =>
      let events := ((s.obj? oid).map fun obj =>
        (k.map (· :: []) |>.getD obj.counterKinds).flatMap fun kind =>
          counterRemovalEvents s oid kind (obj.counterCount kind)).getD []
      (updateSingleObject s oid (fun o => o.clearCounters k), events, [])
  | .discardRandom pref n =>
    let target := evalPlayerRef s ctrl pref
    let cnt := clampNonNeg (evalNumExpr s ctrl env n (some src))
    let hand := Zone.player target .hand
    if 0 < cnt ∧ cnt < (s.zone hand).length then
      (s, [], [.chanceShuffle hand, .run target src false [] [.prim (.discardHandPrefix cnt true)]])
    else
      let (s1, es) := discardManyObjs s target ((s.zone hand).take cnt)
      (s1, markRandomDiscards es, [])
  | .discardHandPrefix cnt atRandom =>
    let (s1, es) := discardManyObjs s ctrl ((s.zone (.player ctrl .hand)).take cnt)
    (s1, if atRandom then markRandomDiscards es else es, [])
  | .watchRandomDiscardsForReveal filter =>
    (registerDelayedEffect s ctrl src (.randomDiscardForRevealThisTurn s.turn filter) .nop, [], [])
  | .banishDiscardedThenRevealForDraw discarded filter =>
    let choices := (s.zone (.player ctrl .graveyard)).filter (· == discarded)
    let (banished, events) := banishManyObjs s ctrl false choices
    let didBanish := events.any fun
      | .banished .. => true
      | _ => false
    let revealed := if didBanish then (revealedDeckTop banished ctrl).toList else []
    let reveals := revealed.map fun (id, card) => Event.revealed ctrl id card.id
    let draw := if revealed.any (fun (_, card) => cardFaceMatches filter card.front.withFaceUpTalents) then
      [effectDrawFrame ctrl src ctrl 1] else []
    (banished, events ++ reveals, draw)
  | .discardHand pref drawFewer =>
    let player := evalPlayerRef s ctrl pref
    let (discarded, events) := discardManyObjs s player (s.zone (.player player .hand))
    let count := events.countP fun
      | .discarded _ _ => true
      | _ => false
    let next := drawFewer.toList.map fun fewer => effectDrawFrame ctrl src player (count - fewer)
    (discarded, events, next)
  | .deckTopToGraveyard pref count loseLife =>
    let player := evalPlayerRef s ctrl pref
    let top := (s.zone (.player player .deck)).take count
    let (moved, events) := moveManyObjs s top (.player player .graveyard) .top false
    let name := if loseLife then (top.head?.bind s.objectFace?).map (·.name) else none
    let next := name.toList.map fun name => Frame.run ctrl src false env [
      .prim (.loseLife (.seated player) (.zoneCountPlus (.seated player) .graveyard { nameIn := [name] } 0)) ]
    (moved, events, next)
  | .discardChoice pref f n =>
    let target := evalPlayerRef s ctrl pref
    let cnt := clampNonNeg (evalNumExpr s ctrl env n (some src))
    let matching := (s.zone (.player target .hand)).filter fun id =>
      match s.objectFace? id with
      | some face => cardFaceMatches f face
      | none => false
    if 0 < cnt && cnt < matching.length then
      (s, [], [.chooseDiscard target cnt matching []])
    else
      let (s1, es) := discardManyObjs s target (matching.take cnt)
      (s1, es, [])
  | .concealCloakedEquipment count =>
    let limit := clampNonNeg (evalNumExpr s ctrl env count (some src))
    let choice : PublicConcealChoice := { scope := .equippedCloaked .controller, limit }
    (s, [], [publicConcealFrame s ctrl src env choice []])
  | .concealPublicCards (.payUpTo choice amount) =>
    let frames := match amount with
      | none =>
        let payable := min choice.limit (potentialResourceEnergy s ctrl)
        if payable == 0 then [] else
          let options := (List.range payable).map fun index =>
            Effect.prim (.concealPublicCards (.payUpTo choice (some (index + 1))))
          [.chooseModal ctrl src false env (.nop :: options)]
      | some amount =>
        let whenPaid := Effect.prim (.concealPublicCards (.choose { choice with limit := amount, optional := false }))
        [.payEffectResources {
          payer := ctrl, controller := ctrl, source := src, fromArsenal := false
          env, amount, otherwise := .nop, whenPaid }]
    (s, [], frames)
  | .concealPublicCards (.choose choice selected) =>
    (s, [], [publicConcealFrame s ctrl src env choice selected])
  | .banishedCardEffect (.pitchOrBanishHand filter count stage) =>
    let proceed (next : PitchOrBanishHandStage) := Effect.prim (.banishedCardEffect (.pitchOrBanishHand filter count next))
    let run (next : PitchOrBanishHandStage) := Frame.run ctrl src false env [proceed next]
    match stage with
    | .offer =>
      let choices := handPitchEffectChoices s ctrl filter
      let next := if choices.length < count then run .banish
        else Frame.chooseModal ctrl src false env [proceed .select, proceed .banish]
      (s, [], [next])
    | .select selected =>
      let choices := (handPitchEffectChoices s ctrl filter).filter (!selected.contains ·)
      let options := choices.map fun id => proceed (.select (selected ++ [id]))
      let next := if selected.length == count then [run (.pitch selected)] else match options with
        | [] => [run .banish]
        | [only] => [.run ctrl src false env [only]]
        | _ => [.chooseModal ctrl src false env options]
      (s, [], next)
    | .pitch [] => (s, [], [])
    | .pitch (id :: remaining) =>
      match pitchOne s ctrl id with
      | some (pitched, _, events) => (pitched, events, [run (.pitch remaining)])
      | none => (s, [], [run (.pitch remaining)])
    | .banish =>
      let (banished, events) := banishManyObjs s ctrl false (s.zone (.player ctrl .hand))
      (banished, events, [])
  | .banishedCardEffect (.returnTappedWithCounter counter card pay) =>
    returnBanishedTapped s src counter card pay
  | .banishedCardEffect (.resetItems (.select selected)) =>
    let candidates := resetItemCandidates s ctrl |>.filter (!selected.contains ·)
    let maximum := s.declaredCardX src
    let finish := Effect.prim (.banishedCardEffect (.resetItems (.banish selected)))
    let choices := candidates.map fun id =>
      Effect.prim (.banishedCardEffect (.resetItems (.select (selected ++ [id]))))
    let next := if maximum ≤ selected.length then [Frame.run ctrl src false env [finish]]
      else match choices with
        | [] => [Frame.run ctrl src false env [finish]]
        | [only] => [Frame.run ctrl src false env [only]]
        | _ => [.chooseModal ctrl src false env choices]
    (s, [], next)
  | .banishedCardEffect (.resetItems (.banish selected)) =>
    let (banished, events) := banishManyObjs s ctrl false selected
    let cards := events.filterMap fun
      | .banished _ id false _ => if (banished.obj? id).any (·.kind.isCard) then some id else none
      | _ => none
    let next := if cards.isEmpty then [] else
      [Frame.run ctrl src false env [.prim (.banishedCardEffect (.resetItems (.returnCards cards)))]]
    (banished, events, next)
  | .banishedCardEffect (.resetItems (.returnCards remaining)) =>
    let choices := remaining.filterMap fun id => do
      let card ← s.obj? id
      if s.locate id != some (.player card.owner .banished) || !card.kind.isCard then none else
      some (Effect.seqL [
        .prim (.putCrankPermanent id card.owner none),
        .prim (.banishedCardEffect (.resetItems (.returnCards (remaining.erase id)))) ])
    let next := match choices with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env choices]
    (s, [], next)
  | .banishedCardEffect .randomDefenderFromEachLink =>
    let links := ((s.combat.map (·.links)).getD []).reverse
    let effects := links.map fun link => Effect.prim (.banishedCardEffect (.randomDefenderFromLink link.linkId))
    (s, [], [.run ctrl src false env effects])
  | .banishedCardEffect (.randomDefenderFromLink link selected) =>
    let candidates := currentDefendingCards s (some link)
    let cards := selected.toList.filter candidates.contains
    let (moved, events) := banishManyObjs s ctrl false cards
    let remove (entry : ChainLink) := if entry.linkId != link then entry else
      cards.foldl (fun current id =>
        if moved.locate id == some .combatChain then current
        else current.removeDefender id ((s.objectFace? id).any (·.hasType .action))) entry
    let combat := moved.combat.map fun chain => { chain with links := chain.links.map remove }
    let next : List Frame := if selected.isSome then [] else
      let outcomes := candidates.map fun id =>
        Effect.prim (.banishedCardEffect (.randomDefenderFromLink link (some id)))
      match outcomes with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chanceEffect ctrl src false env outcomes]
    ({ moved with combat }, events, next)
  | .banishedCardEffect (.untilAuraLeaves target maximumCost) =>
    let targets := (evalObjRef src target).toList.filter fun id =>
      (s.locate src).any Zone.isArena && (temporaryBanishAuraChoices s ctrl maximumCost).contains id
    let (moved, events) := banishManyObjs s ctrl false targets
    let effect := events.findSome? fun
      | .banished _ id _ _ =>
        if (moved.obj? id).any (·.kind.isCard) then some ({
          id := moved.nextTimestamp, source := src, controller := ctrl, target := .obj id,
          op := .returnBanishedWhenSourceLeaves, duration := .permanent, timestamp := ⟨moved.nextTimestamp⟩
        } : ContinuousEffect) else none
      | _ => none
    ({ moved with
      activeEffects := effect.toList ++ moved.activeEffects
      nextTimestamp := moved.nextTimestamp + effect.toList.length }, events, [])
  | .banishedCardEffect (.chooseExactAttackBonus power banished) =>
    let choices := banished.toList.flatMap fun id =>
      [BanishedCardBonus.power (Int.ofNat power), .goAgain].map fun bonus =>
        Effect.prim (.banishedCardEffect (.grant .attackAction bonus (some id)))
    (s, [], if choices.isEmpty then [] else [.chooseModal ctrl src false env choices])
  | .banishedCardEffect (.grant filter bonus chosen) =>
    let candidates := matchingBanishedCards s ctrl filter
    let changes : List ContinuousEffect := match chosen with
      | some id =>
        if candidates.contains id then
          let op := match bonus with
            | .power amount => EffectOp.addPower amount
            | .goAgain => .grantKeyword .goAgain
          [{ id := s.nextTimestamp, source := src, controller := ctrl, target := .playTrackedCard id,
             op, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }]
        else []
      | none => []
    let choices := candidates.map fun id => Effect.prim (.banishedCardEffect (.grant filter bonus (some id)))
    let next := if chosen.isSome then [] else
      match choices with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env choices]
    ({ s with activeEffects := s.activeEffects ++ changes, nextTimestamp := s.nextTimestamp + changes.length },
      [], next)
  | .banishedCardEffect (.borrowFromOpponent filter chosen) =>
    let opponents := heroEffectOrder s ctrl false
    match chosen with
    | some hero =>
      if !opponents.contains hero then (s, [], []) else
      (s, [], [.run ctrl src false env [
        .prim (.lookDeckToBanish (.seated hero) 1 filter true),
        .prim (.banishedCardEffect (.allowZonePlay hero filter)) ]])
    | none =>
      let choices := opponents.map fun hero =>
        Effect.prim (.banishedCardEffect (.borrowFromOpponent filter (some hero)))
      let frames := match choices with
        | [] => []
        | [only] => [.run ctrl src false env [only]]
        | _ => [.chooseModal ctrl src false env choices]
      (s, [], frames)
  | .banishedCardEffect (.banishPitchedCard card) =>
    let queued := (card.filter (s.zone (.player ctrl .pitch)).contains).toList.map fun id =>
      Frame.run ctrl src false env [.prim (.banish (.declared id) false)]
    (s, [], queued)
  | .banishedCardEffect (.bottomWithSource filter) =>
    let bottom (object : ObjRef) := Effect.prim (.moveCard object .deck .bottom true)
    let source := if (s.obj? src).any (·.owner == ctrl) && s.locate src == some .stack then
        [bottom .self_] else []
    let matching := (s.faceUpBanishedContents ctrl).filter (matchesPublicCombatCard s filter ·)
    let options := matching.flatMap fun card =>
      let other := bottom (.declared card)
      if source.isEmpty then [other]
      else [.seqL (source ++ [other]), .seqL (other :: source)]
    let continuation := match options with
      | [] => if source.isEmpty then [] else [.run ctrl src false env source]
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env options]
    (s, [], continuation)
  | .banishedCardEffect (.declarePlayPermission provider) =>
    let updated := s.layerMeta.modify src.n (fun info => { info with banishedPlayGroup := provider })
    ({ s with layerMeta := updated }, [], [])
  | .banishedCardEffect (.allowZonePlay owner filter) =>
    let effect : ContinuousEffect := {
      id := s.nextTimestamp, source := src, controller := ctrl, target := .player ctrl
      op := .waiveBanishedZoneResources owner filter, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
    ({ s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .banishedCardEffect (.allowCostCardsNextActionPhase filter) =>
    let paid := (s.layerMeta.get? src.n).map fun info => info.effectCostBanishedIds.zip info.effectCostBanished
    let allowed := (paid.getD []).filterMap fun (id, face) =>
      if (s.faceUpBanishedContents ctrl).contains id && cardFaceMatches filter face then some id else none
    let effects := allowed.zipIdx.map fun (id, index) =>
      { id := s.nextTimestamp + index, controller := ctrl, source := src
        target := .obj id, op := .allowBanishedPlayInActionPhase
        duration := .untilEndOfNextTurn, endAfterTurnOf := some (ctrl, s.turn), waitsForNextTurn := true
        timestamp := ⟨s.nextTimestamp + index⟩ : ContinuousEffect }
    ({ s with activeEffects := s.activeEffects ++ effects, nextTimestamp := s.nextTimestamp + effects.length }, [], [])
  | .banishedCardEffect (.revealAttackForPowerLoss missing) =>
    let selected := banishedPlayFromDeckCards s ctrl .attackAction .revealThroughMatch
    let reveals := revealThroughDeckSelection s ctrl selected
    let (banished, moves) := banishManyObjs s ctrl false selected
    let amount := (moves.findSome? fun
      | .banished _ card false _ => some (((banished.characteristics card).bind (·.power)).getD 0)
      | _ => none).getD missing
    let penalty := Effect.grant .self_ (.addPower (.const (-amount))) .thisChainLink
    (banished, reveals ++ moves, [.run ctrl src false env [penalty], .chanceShuffle (.player ctrl .deck)])
  | .banishedCardEffect (.banishDeckCardFaceDownForPlay filter) =>
    let deck := Zone.player ctrl .deck
    let candidates := s.zone deck
    let frames := if candidates.isEmpty then [.chanceShuffle deck] else
      let choice : DeckSearchChoice := {
        destination := .player ctrl .banished, reveal := false, mayFail := false
        moveFaceDown := true, playableDuration := some .untilStartOfNextTurn, faceDownPlayableFilter := some filter }
      [.chooseShuffleCards ctrl 1 candidates [] false (some choice)]
    (s, [], frames)
  | .banishedCardEffect (.searchDeckForSameName duration names) =>
    let deck := Zone.player ctrl .deck
    let required := names.getD []
    let candidates := (s.zone deck).filter fun id =>
      (s.characteristics id).any fun card =>
        let available := card.allNames.map CardFace.nameWords
        !required.isEmpty && required.all (fun name => available.contains (CardFace.nameWords name))
    let choice : DeckSearchChoice := {
      destination := .player ctrl .banished, reveal := false, mayFail := true
      playableDuration := some duration, banishingPlayer := some ctrl }
    let next := if candidates.isEmpty then [.chanceShuffle deck]
      else [.chooseShuffleCards ctrl 1 candidates [] false (some choice)]
    (s, [], next)
  | .banishedCardEffect (.matchDeckTopInHand pref) =>
    let owner := evalPlayerRef s ctrl pref
    let (after, events) := banishManyObjs s ctrl false ((s.zone (.player owner .deck)).take 1)
    let color := events.findSome? fun
      | .banished _ card false _ => (after.objectFace? card).bind (·.color)
      | _ => none
    let follow := match color with
      | some color => Prim.inspectAndBanishFromHand (.seated owner) false { color := some color }
      | none => Prim.lookAtHand (.seated owner)
    (after, events, [.run ctrl src false env [.prim follow]])
  | .recoverBanished pref optional reward =>
    let player := evalPlayerRef s ctrl pref
    let cards := (s.zone (.player player .banished)).filter (banishedRecoveryEligible s reward)
    let moves := cards.map fun id => Effect.prim (.recoverSelectedBanished player id reward)
    let failure := banishedRecoveryFailure reward
    let decline := failure.getD .nop
    let frames := match moves with
      | [] => failure.toList.map fun effect => .run ctrl src false env [effect]
      | [only] =>
        if optional then [.chooseModal ctrl src false env [decline, only] (some player)]
        else [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env (if optional then decline :: moves else moves) (some player)]
    (s, [], frames)
  | .recoverSelectedBanished player id reward =>
    let away := Zone.player player .banished
    let graveyard := Zone.player player .graveyard
    let failure := (banishedRecoveryFailure reward).toList
    let failed := if failure.isEmpty then [] else [.run ctrl src false env failure]
    if s.locate id == some away && banishedRecoveryEligible s reward id then
      match applyRuleMove s id away graveyard .top false with
      | none => (s, [], failed)
      | some (after, moved, events) =>
        let arrived := after.locate moved == some graveyard
        let followUp : List Effect :=
          if !arrived then failure
          else if (after.objectFace? moved).any (·.hasSubtype .zombie) then
            match reward with
            | .none | .maintainSource _ => []
            | .life amount => [.prim (.gainLife .controller (.const amount))]
            | .power amount => [.grant (.nextAttack .any) (.addPower (.const amount)) .thisTurn]
            | .goAgain => [.grant (.nextAttack .any) (.grantKeyword .goAgain) .thisTurn]
          else []
        let frames := if followUp.isEmpty then [] else [.run ctrl src false env followUp]
        (after, events, frames)
    else (s, [], failed)
  | .concealPublicCards (.finish choice selected) =>
    let eligible := selectedPublicConceal s ctrl choice selected
    let rewards := choice.reward.toList.flatMap fun (filter, token) =>
      let count := eligible.countP fun id => (s.objectFace? id).any (cardFaceMatches filter)
      if count == 0 then [] else [.run ctrl src false env [.prim (.createToken .controller token count)]]
    let power := Int.ofNat eligible.length * choice.powerPerCard
    let empower := if power == 0 then [] else
      [.run ctrl src false env [.grant (.paidAttack src) (.addPower (.const power)) .thisChainLink]]
    let cards := if eligible.isEmpty then [] else choice.createdCardReward.toList.map fun card =>
      Frame.run ctrl src false env [.prim (.createCard .controller card (.const eligible.length) .banished)]
    let energize := choice.actionPointsAndDrawAt.toList.flatMap fun threshold =>
      if eligible.isEmpty then [] else
        [.run ctrl src false env
          (.prim (.gainAP .controller (.const (Int.ofNat eligible.length))) ::
            (if threshold ≤ eligible.length then [.prim (.draw .controller (.const 1))] else []))]
    (concealCards s eligible, [], rewards ++ cards ++ empower ++ energize)
  | .banishedCardEffect (.destroyIntimidated pref) =>
    let player := evalPlayerRef s ctrl pref
    let candidates := s.delayedTriggers.filterMap fun trigger =>
      if trigger.watch == .intimidationReturn s.turn && s.locate trigger.source == some (.player player .banished) &&
          (s.obj? trigger.source).any (·.owner == player) then some trigger.source else none
    let choices := candidates.eraseDups.map fun id => Effect.prim (.destroy (.declared id))
    (s, [], match choices with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env choices])
  | .banishedCardEffect (.moveIntimidatedToGraveyard pref) =>
    let player := evalPlayerRef s ctrl pref
    let zone := Zone.player player .banished
    let candidates := s.delayedTriggers.filterMap fun trigger =>
      if trigger.watch == .intimidationReturn s.turn && s.locate trigger.source == some zone &&
          (s.obj? trigger.source).any (·.faceDown) then some trigger.source else none
    let choice : DeckSearchChoice := {
      destination := .player player .graveyard, reveal := false, mayFail := false,
      shuffleAfter := false, searchesDeck := false, viewedCards := some [] }
    (s, [], if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 1 candidates [] false (some choice)])
  | .banishedCardEffect (.concealAll pref) =>
    let target := evalPlayerRef s ctrl pref
    (concealCards s (s.zone (.player target .banished)), [], [])
  | .banishedCardEffect (.concealAllAndExchangeLife pref) =>
    let target := evalPlayerRef s ctrl pref
    let ids := s.faceUpBanishedContents target
    let amount := NumExpr.const (Int.ofNat ids.length)
    let exchange := if ids.isEmpty then [] else [Frame.run ctrl src false env [
      .prim (.loseLife (.seated target) amount), .prim (.gainLife .controller amount)]]
    (concealCards s ids, [], exchange)
  | .concealSourceInGraveyard =>
    (concealCards s (wateryGraveObject s ctrl src), [], [])
  | .tapCards (.heroSkipNextEndPhaseUntap pref) =>
    let player := evalPlayerRef s ctrl pref
    match (s.zone (.player player .hero)).head? with
    | none => (s, [], [])
    | some hero =>
      let (tapped, events) := changeTapStates s [hero] true
      let previous := if s.active == some player && s.phase != .endPhase then s.turn - 1 else s.turn
      let skip : ContinuousEffect := {
        id := tapped.nextTimestamp, source := src, controller := ctrl
        target := .obj hero, op := .skipHeroEndPhaseUntap
        duration := .untilEndOfNextTurn, endAfterTurnOf := some (player, previous)
        timestamp := ⟨tapped.nextTimestamp⟩ }
      ({ tapped with
        activeEffects := tapped.activeEffects ++ [skip]
        nextTimestamp := tapped.nextTimestamp + 1 }, events, [])
  | .tapCards (.heroOrPermanent pref filter selected) =>
    let player := evalPlayerRef s ctrl pref
    let candidates := heroAndMatchingPermanents s player filter
    match selected with
    | none =>
      let choices := candidates.map fun id => Effect.prim (.tapHeroOrPermanent (.seated player) filter (some id))
      match choices with
      | [] => (s, [], [])
      | [only] => (s, [], [.run ctrl src false env [only]])
      | _ => (s, [], [.chooseModal ctrl src false env choices])
    | some id =>
      if candidates.contains id && (s.obj? id).any (!·.tapped) then
        (tapObject s id, [.tapped player id], [])
      else (s, [], [])
  | .tapCards (.selected target tapped) =>
    let (after, events) := changeTapStates s (evalObjRef src target).toList tapped
    (after, events, [])
  | .tapCards (.untapThenDestroyAtEnd target) =>
    let ids := (evalObjRef src target).toList
    let (exposed, events) := changeTapStates s ids false
    let later := ids.map fun id =>
      Frame.run ctrl src false env [.onPlayerEndPhase .turnPlayer (.prim (.destroy (.declared id)))]
    (exposed, events, later)
  | .tapCards (.supportEnteringAlly resources ally) =>
    let frames := if !evalCondition s ctrl src false .sourceCanTap then [] else
      ally.toList.map fun target =>
        let subject := ObjRef.declared target
        let reward := Effect.seqL [
          .prim (.tapCards (.selected .self_ true)),
          .grant (.nextAttackFromPermanent subject) (.grantKeyword .goAgain) .thisTurn,
          .onPlayerEndPhase .turnPlayer (.prim (.destroy subject)) ]
        Frame.run ctrl src false env [.mayPayResources .controller resources reward]
    (s, [], frames)
  | .tapCards (.controlledPermanents player filter tapped) =>
    let (after, events) := changeTapStates s (permanentDestructionChoices s (evalPlayerRef s ctrl player) filter) tapped
    (after, events, [])
  | .tapCards (.heroesAndAllies player) =>
    let (after, events) := changeTapStates s (heroesAndAlliesForTap s (player.map (evalPlayerRef s ctrl))) true
    (after, events, [])
  | .destroyControlledRunechants counter =>
    let (s1, events) := destroyManyObjsByEffect s ctrl (controlledRunechants s ctrl)
    let actual := events.countP fun | .destroyed _ => true | _ => false
    let reward := if actual == 0 then [] else counter.toList.map fun kind =>
      Frame.run ctrl src false env [.prim (.addCounter .self_ kind (.const (Int.ofNat actual)))]
    (s1, events, reward)
  | .putTopIntoArsenal =>
    let top := (s.zone (.player ctrl .deck)).take (if s.hasArsenalSpace ctrl then 1 else 0)
    let (s1, events) := moveManyObjs s top (.player ctrl .arsenal) .top true
    (s1, events, [])
  | .destroyAllArsenals =>
    let cards := (allPlayers s.playerCount).flatMap fun p => s.zone (.player p .arsenal)
    let (s1, events) := destroyManyObjsByEffect s ctrl cards
    (s1, events, [])
  | .destroyRandomArenaItem =>
    let items := destructionCandidates s { subtypes := [.item] }
    let outcomes := items.map fun id => Effect.prim (.destroy (.declared id))
    let pending := match outcomes with
      | [] => []
      | [only] => [Frame.run ctrl src false env [only]]
      | _ => [Frame.chanceEffect ctrl src false env outcomes]
    (s, [], pending)
  | .destroyItemsForDamage pref selected confirmed =>
    let candidates := (destructionCandidates s { subtypes := [.item] }).filter (· != src)
    let chosen := (selected.filter candidates.contains).eraseDups.take 2
    let remaining := candidates.filter (!chosen.contains ·)
    if confirmed || chosen.length == 2 || remaining.isEmpty then
      let (destroyed, events) := destroyManyObjsByEffect s ctrl (src :: chosen)
      let damage := events.countP fun | .destroyed _ => true | _ => false
      let follow := if damage == 0 then [] else [
        Frame.run ctrl src false env [.prim (.dealDamage .generic pref (.const (Int.ofNat damage)))]]
      (destroyed, events, follow)
    else
      let done := Effect.prim (.destroyItemsForDamage pref chosen true)
      let options := remaining.map fun id => Effect.prim (.destroyItemsForDamage pref (chosen ++ [id]))
      (s, [], [.chooseModal ctrl src false env (done :: options)])
  | .destroyCards player (.replaceFromHand target filter) =>
    let replace := (evalObjRef src target).toList.map fun id =>
      let cost := ((s.characteristics id).bind (·.cost)).map (·.resources) |>.getD 0
      let reward := Effect.prim (.putHandPermanent player filter none (some (.const (Int.ofNat cost))))
      Frame.run ctrl src false env [.destroyThen (.declared id) reward]
    (s, [], replace)
  | .destroyCards player (.repeatAuraDestruction limit repeatCost) =>
    let maximum := clampNonNeg (evalNumExpr s ctrl env limit (some src))
    let aura : CardFilter := { subtypes := [.aura], maxCost := some maximum }
    let available := (allPlayers s.playerCount).flatMap (fun owner => permanentDestructionChoices s owner aura)
    let again := Effect.prim (.destroyCards player (.repeatAuraDestruction limit repeatCost))
    let payToRepeat := Effect.destroyPermanentChoice player repeatCost true again .nop
    let choices := available.map (fun id => Effect.seqL [.prim (.destroy (.declared id)), payToRepeat])
    let frames := match choices with
      | [] => [.run ctrl src false env [payToRepeat]]
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env choices]
    (s, [], frames)
  | .destroyCards _ (.chooseCostBoundedAuraAndTokens limit selected) =>
    let maximum := (evalNumExpr s ctrl env limit (some src)).toNat
    let aura : CardFilter := { subtypes := [.aura] }
    let candidates := (destructionCandidates s aura).eraseDups
    let isToken (id : ObjId) := (s.characteristics id).any (·.types.contains .token)
    let hasCard := selected.any (!isToken ·)
    let tokenSlots := selected.countP isToken < maximum
    let options := candidates.filter fun id =>
      !selected.contains id && (if isToken id then tokenSlots else
        !hasCard && (s.characteristics id).any (fun chars =>
          chars.baseCost.any (fun cost => cost.resources ≤ maximum)))
    let finish := Effect.prim (.choosePermanentsToDestroy aura (.const 0) selected none)
    let choices := options.map fun id =>
      Effect.prim (.destroyCards .controller (.chooseCostBoundedAuraAndTokens (.const maximum) (selected ++ [id])))
    (s, [], if choices.isEmpty then [.run ctrl src false env [finish]]
      else [.chooseModal ctrl src false env (finish :: choices)])
  | .destroyCards pref .frozenArsenalOrPermanent =>
    let target := evalPlayerRef s ctrl pref
    let frozen := s.frozenArsenalCards target ++ (permanentDestructionChoices s target .any).filter s.isFrozen
    let effects := frozen.map fun id => Effect.prim (.destroy (.declared id))
    (s, [], if effects.isEmpty then [] else [.chooseModal ctrl src false env (.nop :: effects)])
  | .destroyCards pref (.ownedAuraForHit dealt) =>
    let owner := evalPlayerRef s ctrl pref
    let candidates := (((installedArenaZones s).flatMap s.zone) ++ installedAurasOnChain s).eraseDups
    let choices := dealt.toList.flatMap fun limit =>
      candidates.filterMap fun id =>
        if (s.obj? id).any (fun obj => obj.owner == owner && obj.kind.isCard && !obj.faceDown) &&
            (s.characteristics id).any (fun face =>
              face.subtypes.contains .aura && face.baseCost.any (fun cost => cost.resources ≤ limit)) then
          some (.prim (.destroy (.declared id)))
        else none
    (s, [], match choices with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env choices])
  | .destroyCards target (.namedAuraTokensForAttack count selected) =>
    let player := evalPlayerRef s ctrl target
    let (chosen, remaining) := namedAuraDestructionChoices s player selected
    if count ≤ chosen.length || remaining.isEmpty then
      let (after, events) := destroyManyObjsByEffect s ctrl (chosen.take count)
      let destroyed := (chosen.take count).countP (fun id => events.contains (.destroyed id))
      let powered := Effect.grant (.paidAttack src) (.addPower (.const (Int.ofNat destroyed))) .thisChainLink
      (after, events, if destroyed == 0 then [] else [.run ctrl src false env [powered]])
    else
      let choices := remaining.map fun id =>
        Effect.prim (.destroyCards (.seated player) (.namedAuraTokensForAttack count (chosen ++ [id])))
      (s, [], [.chooseModal ctrl src false env choices])
  | .destroyCards _ (.onePermanent filter) =>
    let choices := (destructionCandidates s filter).eraseDups.map fun id =>
      Effect.prim (.destroy (.declared id))
    (s, [], match choices with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env choices])
  | .destroyCards _ (.destroyAuraOfHeroClass class_ selected) =>
    let choices := classAuraDestructionChoices s class_
    match selected with
    | none =>
      let options := choices.map fun id =>
        Effect.prim (.destroyCards .controller (.destroyAuraOfHeroClass class_ (some id)))
      (s, [], if choices.isEmpty then [] else [.chooseModal ctrl src false env (.nop :: options)])
    | some id =>
      let (destroyed, events) := destroyManyObjsByEffect s ctrl (choices.filter (· == id))
      (destroyed, events, [])
  | .destroyCards pref (.banDestroyedAuraNames selected) =>
    let target := evalPlayerRef s ctrl pref
    let tokens := permanentDestructionChoices s target { types := [.token], subtypes := [.aura] }
    match selected with
    | none =>
      let choices := tokens.map fun id => Effect.prim (.destroyCards (.seated target) (.banDestroyedAuraNames (some id)))
      let frames := match choices with
        | [] => []
        | [only] => [.run ctrl src false env [only]]
        | _ => [.chooseModal ctrl src false env choices]
      (s, [], frames)
    | some id =>
      let (destroyed, events) := destroyManyObjsByEffect s ctrl (tokens.filter (· == id))
      let names := if events.contains (.destroyed id) then
        ((s.characteristics id).map DerivedChars.allNames |>.getD []).filter (!·.isEmpty)
        else []
      let added : List ContinuousEffect :=
        if names.isEmpty then [] else [{
          id := destroyed.nextTimestamp, source := src, controller := ctrl
          target := .player target, op := .cantCreateAurasWithNames names
          duration := .untilEndOfNextTurn, endAfterTurnOf := some (target, s.turn)
          timestamp := ⟨destroyed.nextTimestamp⟩ }]
      ({ destroyed with
          activeEffects := destroyed.activeEffects ++ added
          nextTimestamp := destroyed.nextTimestamp + added.length }, events, [])
  | .destroyCards pref (.weakenEquipment amount filter equippedOnly) =>
    let effects := weakenEquipmentChoices s (evalPlayerRef s ctrl pref) amount filter equippedOnly
    let frames := match effects with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env effects]
    (s, [], frames)
  | .destroyCards _ (.eachHeroChooses filter) =>
    let heroes := heroEffectOrder s (s.active.getD ctrl)
    let choices := heroes.map fun hero =>
      Effect.destroyPermanentChoice (.seated hero) filter false .nop .nop
    (s, [], [.run ctrl src false env choices])
  | .destroyCards _ (.eachHeroDestroys filter count) =>
    let limit := clampNonNeg (evalNumExpr s ctrl env count (some src))
    let heroes := heroEffectOrder s ctrl
    let follow := Effect.prim (.destroyCards .controller (.collectPermanents filter false heroes [] limit))
    (s, [], if limit == 0 then [] else [.run ctrl src false env [follow]])
  | .destroyCards _ (.chooseHeroes filter controllerChooses selected) =>
    let heroes := heroEffectOrder s (s.active.getD ctrl)
    let remaining := heroes.filter (!selected.contains ·)
    let finish := Effect.prim (.destroyCards .controller
      (.collectPermanents filter controllerChooses (heroes.filter selected.contains) []))
    let options := remaining.map fun hero =>
      Effect.prim (.destroyCards .controller (.chooseHeroes filter controllerChooses (hero :: selected)))
    (s, [], if options.isEmpty then [.run ctrl src false env [finish]]
      else [.chooseModal ctrl src false env (finish :: options)])
  | .destroyCards _ (.collectPermanents filter controllerChooses remaining selected perHero chosenHere) =>
    let resume (heroes : List PlayerId) (cards : List ObjId) (chosen : Nat) :=
      Effect.prim (.destroyCards .controller (.collectPermanents filter controllerChooses heroes cards perHero chosen))
    let frames := match remaining with
      | [] =>
        [.run ctrl src false env [.prim (.choosePermanentsToDestroy filter (.const 0) selected none)]]
      | hero :: rest =>
        let options := (destructionCandidates s filter).filterMap fun id =>
          if !selected.contains id && (s.characteristics id).any (·.controller == hero) then
            let picked := selected ++ [id]
            if chosenHere + 1 < perHero then some (resume remaining picked (chosenHere + 1))
            else some (resume rest picked 0)
          else none
        if options.isEmpty || perHero ≤ chosenHere then [.run ctrl src false env [resume rest selected 0]]
        else
          let chooser := if controllerChooses then ctrl else hero
          [.chooseModal ctrl src false env options (some chooser)]
    (s, [], frames)
  | .destroyCards _ .declaredAuraTokens =>
    let (after, events) := destroyManyObjsByEffect s ctrl (declaredAuraTokenTargets s src)
    (after, events, [])
  | .destroyCards _ .defendingCard =>
    let candidates := (s.combat.toList.flatMap (·.links)).flatMap (·.defending)
    let choices := (candidates.eraseDups.filter (s.zone .combatChain).contains).map fun id =>
      Effect.prim (.destroy (.declared id))
    let next := match choices with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env choices]
    (s, [], next)
  | .destroyCards pref selection =>
    let target := evalPlayerRef s ctrl pref
    let candidates := cardDestructionChoices s target selection
    let (s1, events) := destroyManyObjsByEffect s ctrl candidates
    let link : Option ChainLink := match selection with
      | .permanentsForAttack _ _ _ id =>
        id.bind fun key => s1.combat.bind fun chain => chain.links.find? (·.linkId == key)
      | _ => none
    let scheduled := match selection, link with
      | .permanentsForAttack _ _ (some defeated) _, some current =>
        registerDelayedEffect s1 ctrl src (.combatLinkResolves current.linkId)
          (.prim (.heroGroup (.defeatHero (.seated (evalPlayerRef s ctrl defeated))))) (onlyIfLinkMissed := true)
      | _, _ => s1
    let reward := match selection with
      | .permanentsForAttack _ amount _ _ =>
        let power := amount * events.countP (fun | .destroyed _ => true | _ => false)
        ((link.bind (·.attack)).filter (fun _ => power > 0)).toList.map fun attack =>
          .run ctrl src false env [.grant (.paidAttack attack) (.addPower (.const (Int.ofNat power))) .thisChainLink]
      | .arsenal (some token) =>
        let count := events.countP fun | .destroyed _ => true | _ => false
        if count == 0 then [] else [.run ctrl src false env [.prim (.createToken .controller token count)]]
      | .allyAtCost _ token =>
        (candidates.head?.bind s.characteristics).toList.flatMap fun ally =>
          let cost := (ally.cost.map (·.resources)).getD 0
          if cost == 0 then [] else
            [.run ally.controller src false env [.prim (.createToken .controller token cost)]]
      | _ => []
    ({ s1 with delayedTriggers := scheduled.delayedTriggers, nextTimestamp := scheduled.nextTimestamp }, events, reward)
  | .arsenalEffect (.bottomEachArsenal token) =>
    let effects := (heroEffectOrder s (s.active.getD ctrl)).flatMap fun player =>
      Effect.prim (.putHeldCardsOnDeckBottom (.seated player)) ::
        token.toList.map (fun card => .prim (.createToken (.seated player) card 1))
    (s, [], [.run ctrl src false env effects])
  | .arsenalEffect .eachHeroLoadsHand =>
    let order := heroEffectOrder s (s.active.getD ctrl)
    let loads := order.map fun player => Effect.prim (.putRequiredHandArsenal (.seated player) .any none true)
    (s, [], [.run ctrl src false env loads])
  | .arsenalEffect (.loadForEachHero instruction remaining loaded) =>
    let order := remaining.getD (heroEffectOrder s (if instruction == .shuffledDeckTop then ctrl else s.active.getD ctrl))
    let afterShuffles := Effect.prim (.arsenalEffect (.loadForEachHero instruction (some order) loaded))
    let frames := if instruction == .shuffledDeckTop && remaining.isNone then
      order.map (fun player => .chanceShuffle (.player player .deck)) ++ [.run ctrl src false env [afterShuffles]]
    else
      let available := order.dropWhile fun player => (groupArsenalLoadChoices s player instruction).2.isEmpty
      match available with
      | [] =>
        let effects := match instruction with
          | .deckTop (some minimum) =>
            if minimum ≤ loaded.length then [.grant .self_ (.grantKeyword .goAgain) .thisChainLink] else []
          | .shuffledDeckTop => []
          | .attackFromGraveyard | .deckTop none =>
            loaded.reverse.map fun player => Effect.prim (.discardChoice (.seated player) .any (.const 1))
        [Frame.run ctrl src false env effects]
      | player :: rest =>
        let choices := (groupArsenalLoadChoices s player instruction).2.map fun id =>
          Effect.prim (.arsenalEffect (.loadSelectedForHero instruction player id rest loaded))
        match choices with
        | [only] => [Frame.run ctrl src false env [only]]
        | _ => [Frame.chooseModal ctrl src false env choices (some player)]
    (s, [], frames)
  | .arsenalEffect (.loadSelectedForHero instruction player card remaining loaded) =>
    let (source, eligible) := groupArsenalLoadChoices s player instruction
    let resume (loaded : List PlayerId) :=
      Frame.run ctrl src false env [.prim (.arsenalEffect (.loadForEachHero instruction (some remaining) loaded))]
    let destination := Zone.player player .arsenal
    if !eligible.contains card then (s, [], [resume loaded]) else
    match moveObj s card destination .top true with
    | none => (s, [], [resume loaded])
    | some (after, id) =>
      let shown := match instruction with
        | .attackFromGraveyard => (s.cardDefOf? card).toList.map fun face => Event.madePublic player card face.id
        | .deckTop _ | .shuffledDeckTop => []
      (after, shown ++ [.moved card id source destination], [resume (player :: loaded)])
  | .arsenalEffect (.banishToLoadNextTurn filter bonus) =>
    let candidates := (s.zone (.player ctrl .hand)).filter fun id =>
      (s.objectFace? id).any (cardFaceMatches filter)
    let selection : DeckSearchChoice := {
      destination := .player ctrl .banished, reveal := false, mayFail := true,
      shuffleAfter := false, searchesDeck := false, banishingPlayer := some ctrl,
      banishingSource := some (ctrl, src), delayedArsenalEntry := some (src, bonus) }
    (s, [], if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 1 candidates [] false (some selection)])
  | .arsenalEffect (.scheduleBanishmentLoad card bonus) =>
    match s.obj? card with
    | some object =>
      let delayed := registerDelayedEffect s ctrl src (.nextPlayerStartPhase ctrl s.turn)
        (.prim (.arsenalEffect (.loadFromBanishment card object.concealments bonus)))
      (delayed, [], [])
    | none => (s, [], [])
  | .arsenalEffect (.loadFromBanishment card concealments bonus) =>
    let origin := Zone.player ctrl .banished
    let destination := Zone.player ctrl .arsenal
    if s.locate card == some origin && s.hasArsenalSpace ctrl &&
        (s.obj? card).any (fun object => !object.faceDown && object.concealments == concealments) then
      match moveObj s card destination .top false with
      | none => (s, [], [])
      | some (moved, id) =>
        let modifiers := arsenalEntryBonuses moved ctrl src id bonus moved.nextTimestamp
        ({ moved with
            activeEffects := moved.activeEffects ++ modifiers
            nextTimestamp := moved.nextTimestamp + modifiers.length }, [.moved card id origin destination], [])
    else (s, [], [])
  | .arsenalEffect (.revealAllForColorToken color token count) =>
    let arsenal := (allPlayers s.playerCount).flatMap (fun player => s.zone (.player player .arsenal))
    let hidden := arsenal.filter fun id => (s.obj? id).any (·.faceDown)
    let exposed := turnCardsFaceUp s hidden
    let events := hidden.filterMap fun id => do
      let object ← s.obj? id
      let card ← s.cardDefOf? id
      return .madePublic object.owner id card.id
    let hasMatchingColor := arsenal.any fun id =>
      (exposed.obj? id).any (!·.faceDown) && (exposed.characteristics id).any (·.hasColor color)
    let next := if hasMatchingColor then
      [.run ctrl src false env [.prim (.createToken .controller token count)]] else []
    (exposed, events, next)
  | .arsenalEffect .turnFaceUp =>
    let eligible (id : ObjId) :=
      (s.obj? id).any (·.faceDown) && (s.objectFace? id).any (·.hasSubtype .arrow)
    let turn (id : ObjId) := Effect.seqL [
      .prim (.chooseArsenalToTurnFaceUp .controller true (some id)),
      .prim (.arsenalEffect (.addAim (some id))) ]
    (s, [], arsenalCardChoice s ctrl ctrl src env turn eligible true)
  | .arsenalEffect .loadHandFaceDown =>
    (s, [], handArsenalFrames s ctrl src .any false false none true)
  | .arsenalEffect (.loadHandFaceUp filter bonus) =>
    (s, [], handArsenalFrames s ctrl src filter false false (some bonus))
  | .arsenalEffect .loadFromHandOrDeck =>
    let top := (s.zone (.player ctrl .deck)).take 1
    let arrows := (s.zone (.player ctrl .hand) ++ top).filter
      (fun id => (s.objectFace? id).any (·.hasSubtype .arrow))
    let choice : DeckSearchChoice := {
      destination := .player ctrl .arsenal, reveal := false, mayFail := true,
      shuffleAfter := false, searchesDeck := false, viewedCards := some top }
    let next := if s.hasArsenalSpace ctrl && !arrows.isEmpty then
      [Frame.chooseShuffleCards ctrl 1 arrows [] false (some choice)]
      else acknowledgePrivateCards ctrl top
    (s, [], next)
  | .arsenalEffect (.paidFaceUpGoAgain card) =>
    let selected := card.filter (s.zone (.player ctrl .arsenal)).contains
    let modifiers := selected.toList.map fun id =>
      ({ id := s.nextTimestamp, source := src, controller := ctrl, target := .playTrackedCard id
         op := .grantKeyword .goAgain, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ } : ContinuousEffect)
    ({ s with activeEffects := s.activeEffects ++ modifiers, nextTimestamp := s.nextTimestamp + modifiers.length }, [], [])
  | .arsenalEffect (.addAim arrow) =>
    let next := arrow.toList.filterMap fun id =>
      if s.locate id == some (.player ctrl .arsenal) &&
          matchesPublicArsenalFilter s { subtypes := [.arrow] } id then
        some (Frame.run ctrl src false env [.prim (.addCounter (.declared id) .aim (.const 1))])
      else none
    (s, [], next)
  | .arsenalEffect .loadDeckTopFaceUp =>
    let top := (s.zone (.player ctrl .deck)).head?
    let next := if s.hasArsenalSpace ctrl then top.toList.map (fun id =>
      Frame.run ctrl src false env [.prim (.moveCard (.declared id) .arsenal .top false)]) else []
    (s, [], next)
  | .arsenalEffect (.bottomFaceUpForDefense amount) =>
    let cards := (s.zone (.player ctrl .arsenal)).filter fun id => (s.obj? id).any (!·.faceDown)
    let selection : DeckSearchChoice := {
      destination := .player ctrl .deck, reveal := false, mayFail := false,
      shuffleAfter := false, searchesDeck := false, moveFaceDown := true,
      bottomSelection := some (.moveToBottom 1), drawOnSelection := 1,
      drawSource := some (ctrl, src),
      arsenalBottomReward := some (src, .grant .self_ (.addDefense (.const amount)) .thisTurn) }
    (s, [], if cards.isEmpty then [] else [.chooseShuffleCards ctrl 1 cards [] false (some selection)])
  | .arsenalEffect (.bottomForCombatStats power defense) =>
    let cards := s.zone (.player ctrl .arsenal)
    let reward := Effect.seqL [
      .grant .self_ (.addPower (.const power)) .thisCombatChain,
      .grant .self_ (.addDefense (.const defense)) .thisCombatChain ]
    let selection : DeckSearchChoice := {
      destination := .player ctrl .deck, reveal := false, mayFail := true,
      shuffleAfter := false, searchesDeck := false, moveFaceDown := true,
      bottomSelection := some (.moveToBottom 1), arsenalBottomReward := some (src, reward) }
    (s, [], if cards.isEmpty then [] else [.chooseShuffleCards ctrl 1 cards [] false (some selection)])
  | .arsenalEffect .bottomOneCard =>
    let bottom (id : ObjId) := Effect.prim (.moveCard (.declared id) .deck .bottom true)
    (s, [], arsenalCardChoice s ctrl ctrl src env bottom)
  | .arsenalEffect (.banishWithDeckTop who choice) =>
    let owner := evalPlayerRef s ctrl who
    let arsenal := s.zone (.player owner .arsenal)
    match choice with
    | none =>
      let effect (selection : Option ObjId) :=
        Effect.prim (.arsenalEffect (.banishWithDeckTop (.seated owner) (some selection)))
      let next := if arsenal.isEmpty then [Frame.run ctrl src false env [effect none]] else
        [.chooseModal ctrl src false env (effect none :: arsenal.map (effect ∘ some))]
      (s, [], next)
    | some selection =>
      let decks := (s.zone (.player owner .deck)).take 1
      let ids := decks ++ (selection.filter arsenal.contains).toList
      let (board, events) := banishManyObjs s ctrl false ids
      (board, events, [])
  | .arsenalEffect (.banishUntilLinkMisses player none) =>
    let owner := evalPlayerRef s ctrl player
    let select (card : ObjId) := Effect.prim (.arsenalEffect (.banishUntilLinkMisses (.seated owner) (some card)))
    (s, [], arsenalCardChoice s ctrl owner src env select)
  | .arsenalEffect (.banishUntilLinkMisses player (some selected)) =>
    let owner := evalPlayerRef s ctrl player
    let origin := Zone.player owner .arsenal
    let link := (s.combat.bind CombatChain.activeLink?).filter fun link => link.attack == some src
    match s.obj? selected with
    | some object =>
      if !(s.zone origin).contains selected then (s, [], []) else
        let destination := Zone.player object.owner .banished
        match moveObj s selected destination .top false with
        | none => (s, [], [])
        | some (moved, id) =>
          let concealments := ((moved.obj? id).map (·.concealments)).getD 0
          let effect := Effect.prim (.arsenalEffect (.returnFaceUpBanishment id concealments))
          let delayed := link.elim moved fun current =>
            registerDelayedEffect moved ctrl src (.combatLinkResolves current.linkId) effect (onlyIfLinkMissed := true)
          (delayed, [.moved selected id origin destination, .banished object.owner id false (some ctrl)], [])
    | none => (s, [], [])
  | .arsenalEffect (.returnFaceUpBanishment card concealments) =>
    match s.obj? card with
    | none => (s, [], [])
    | some object =>
      let origin := Zone.player object.owner .banished
      let destination := Zone.player object.owner .hand
      if object.faceDown || object.concealments != concealments || !(s.zone origin).contains card then
        (s, [], [])
      else
        match moveRuleObj s card destination .top false with
        | none => (s, [], [])
        | some (moved, id) => (moved, ruleMoveEvents s card id origin destination, [])
  | .destroyOneArsenal pref filter token =>
    let destroy (id : ObjId) := match token with
      | none => Effect.prim (.destroy (.declared id))
      | some card => Effect.destroyThen (.declared id) (.prim (.createToken .controller card 1))
    let next := arsenalCardChoice s ctrl (evalPlayerRef s ctrl pref) src env destroy
      (fun id => filter.all (fun f => matchesPublicArsenalFilter s f id))
    (s, [], next)
  | .banishOneArsenal pref filter =>
    let next := arsenalCardChoice s ctrl (evalPlayerRef s ctrl pref) src env
      (fun id => .prim (.banish (.declared id) false)) (fun id => filter.all (fun f => matchesPublicArsenalFilter s f id))
    (s, [], next)
  | .chooseArsenalToTurnFaceUp pref mayDecline selected filter counter permitInstant bonus =>
    let target := evalPlayerRef s ctrl pref
    let eligible (id : ObjId) :=
      (s.obj? id).any (·.faceDown) &&
        filter.all (fun required => (s.revealedObjectFace? id).any (cardFaceMatches required))
    match selected with
    | none =>
      let next := arsenalCardChoice s ctrl target src env
        (fun id => .prim (.chooseArsenalToTurnFaceUp pref mayDecline (some id) filter counter permitInstant bonus)) eligible mayDecline
      (s, [], next)
    | some id =>
      if s.locate id != some (.player target .arsenal) || !eligible id then (s, [], []) else
      match s.cardDefOf? id with
      | none => (s, [], [])
      | some card =>
        let exposed := updateSingleObject s id (fun obj => { obj with faceDown := false })
        let counters : List Effect := counter.toList.map fun kind =>
          .prim (.addCounter (.declared id) kind (.const 1))
        let timing : List Effect := if permitInstant then
          [.grant (.obj (.declared id)) (.nextCardAsInstant .any) .thisTurn] else []
        let follow := if (counters ++ timing).isEmpty then [] else
          [Frame.run ctrl src false env (counters ++ timing)]
        let modifiers := bonus.toList.flatMap fun (required, bonuses) =>
          if !matchesPublicArsenalFilter exposed required id then [] else
          bonuses.foldl (fun granted extra =>
            granted ++ arsenalEntryBonuses exposed ctrl src id extra (exposed.nextTimestamp + granted.length)) []
        ({ exposed with
            activeEffects := exposed.activeEffects ++ modifiers
            nextTimestamp := exposed.nextTimestamp + modifiers.length },
          [.madePublic target id card.id], follow)
  | .banishArsenal pref =>
    let target := evalPlayerRef s ctrl pref
    let (after, events) := banishManyObjs s ctrl false (s.zone (.player target .arsenal))
    (after, events, [])
  | .returnArsenalToHand pref =>
    let player := evalPlayerRef s ctrl pref
    let (moved, events) := moveManyObjs s (s.zone (.player player .arsenal)) (.player player .hand) .top false
    (moved, events, [])
  | .payCounterMaintenance (.destroyControlled counter filter selected) =>
    let required := effectSourceCounterCount s src counter
    if required == 0 || !(s.locate src).any Zone.isArena then (s, [], []) else
    let choices := permanentDestructionChoices s ctrl filter
    let reserved := (selected.filter choices.contains).eraseDups
    let decline := Effect.prim (.destroy .self_)
    if choices.length < required then (s, [], [.run ctrl src false env [decline]])
    else if reserved.length < required then
      let options := (choices.filter (!reserved.contains ·)).map fun id =>
        Effect.prim (.payCounterMaintenance (.destroyControlled counter filter (reserved ++ [id])))
      (s, [], [.chooseModal ctrl src false env (decline :: options)])
    else
      let (destroyed, events) := destroyManyObjsByEffect s ctrl (reserved.take required)
      let spent := events.countP fun | .destroyed _ => true | _ => false
      (destroyed, events, if spent < required then [.run ctrl src false env [decline]] else [])
  | .payCounterMaintenance rule =>
    let (counter, origin, destination, filter, bottom) : CounterKind × ZoneKind × ZoneKind × CardFilter × Bool := match rule with
      | .channel tag => (.named "flow", ZoneKind.pitch, ZoneKind.deck, { supertypes := [tag] : CardFilter }, true)
      | .graveyard counter filter => (counter, .graveyard, .banished, filter, false)
      | .destroyControlled counter filter _ => (counter, .permanent, .permanent, filter, false)
    let remaining := effectSourceCounterCount s src counter
    let sourceZone := Zone.player ctrl origin
    let candidates := (s.zone sourceZone).filter fun id =>
      (s.obj? id).any (!·.faceDown) && (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice :=
      { destination := .player ctrl destination, reveal := false, mayFail := true, shuffleAfter := false,
        searchesDeck := false, bottomSelection := if bottom then some (.moveToBottom remaining) else none,
        maintenancePayment := some (src, remaining, sourceZone),
        banishingPlayer := if destination == .banished then some ctrl else none }
    let frames : List Frame := if remaining == 0 then []
      else if remaining ≤ candidates.length then
        [.chooseShuffleCards ctrl remaining candidates [] false (some choice)]
      else [.run ctrl src false env [.prim (.destroy .self_)]]
    (s, [], frames)
  | .intimidate pref =>
    let target := evalPlayerRef s ctrl pref
    let hand := Zone.player target .hand
    if 1 < (s.zone hand).length then
      (s, [], [.chanceShuffle hand, .run ctrl src false [] [.prim (.intimidateHandFront target)]])
    else intimidateHandFront s ctrl target
  | .intimidateHandFront target => intimidateHandFront s ctrl target
  | .chooseDefendingCardMove (.returnToHand includePriorLinks weaponSubtype onlyWeaponAttacks) filter =>
    let links := (defendingReturnLinks s includePriorLinks).filter fun link =>
      (!onlyWeaponAttacks || link.attackLki.types.contains .weapon) &&
        weaponSubtype.all (linkUsesControlledWeaponSubtype s link ctrl)
    let mandatory := onlyWeaponAttacks || weaponSubtype.isSome
    let eligible (id : ObjId) :=
      if mandatory then matchesPublicCombatCard s filter id (includeTokens := true)
      else (s.objectFace? id).any (cardFaceMatches filter)
    let cards := (links.flatMap fun link =>
      link.defending.filterMap fun id =>
        if s.locate id == some .combatChain && eligible id then some (id, link.linkId) else none)
      |>.eraseDupsBy (fun first second => first.1 == second.1)
    let choices := cards.map fun (id, link) =>
      Effect.prim (.returnChosenDefendingCard id includePriorLinks (some link))
    let options := if mandatory then choices else .nop :: choices
    let frames := if choices.isEmpty then [] else [Frame.chooseModal ctrl src false env options]
    (s, [], frames)
  | .chooseDefendingCardMove (.joinFrom source) filter =>
    let origin := if source == .hand then ZoneKind.hand else .arsenal
    let candidates := (s.zone (.player ctrl origin)).filter fun id =>
      (s.obj? id).any (·.kind.isCard) && (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice :=
      { destination := .combatChain, defendingSource := some origin, reveal := false
        mayFail := true, shuffleAfter := false, searchesDeck := false }
    let validLink := (source == .hand || source == .arsenal) &&
      s.combat.any (fun chain => chain.step == .reaction &&
        chain.activeLink?.any (fun link => link.targetsHero && link.defender == ctrl))
    (s, [], if validLink && !candidates.isEmpty then [.chooseShuffleCards ctrl 1 candidates [] false (some choice)] else [])
  | .chooseDefendingCardMove .banishFromHandThenJoin filter =>
    let candidates := (s.zone (.player ctrl .hand)).filter fun id =>
      (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice := {
      destination := .player ctrl .banished, reveal := false, mayFail := true, shuffleAfter := false
      searchesDeck := false, banishingPlayer := some ctrl, defendAfterBanishment := some src }
    let next := if candidates.isEmpty then [] else
      [.chooseShuffleCards ctrl candidates.length candidates [] false (some choice)]
    (s, [], next)
  | .chooseDefendingCardMove (.joinBanishedCards _) _ => (s, [], [])
  | .chooseDefendingCardMove .banishActive filter =>
    let candidates := ((s.combat.bind CombatChain.activeLink?).toList.flatMap fun link =>
      currentDefendingCards s (some link.linkId)).filter fun id =>
        matchesPublicCombatCard s filter id (includeTokens := true)
    (s, [], banishDefendingCardFrame ctrl src candidates false)
  | .chooseDefendingCardMove (.banishBelowChainLinks _ resolved) _ =>
    (s, [], banishDefendingCardFrame ctrl src (resolved.getD []) true)
  | .chooseDefendingCardMove (.returnAtLinkResolution picked confirmed) filter =>
    let active := s.combat.filter fun chain =>
      chain.step != .layer && chain.step != .resolution && chain.step != .close
    match active.bind CombatChain.activeLink? with
    | none => (s, [], [])
    | some link =>
      let attacking := link.attack.toList.filter (s.zone .combatChain).contains
      let candidates := (attacking ++ currentDefendingCards s (some link.linkId))
        |>.filter (matchesPublicCombatCard s filter ·) |>.eraseDups
      let selected := (picked.filter candidates.contains).eraseDups
      let remaining := candidates.filter (!selected.contains ·)
      if confirmed || selected.length >= 2 || remaining.isEmpty then
        if selected.isEmpty then (s, [], []) else
          let body := Effect.seqL (selected.map fun id => .prim (.moveCard (.declared id) .hand .top false))
          (registerDelayedEffect s ctrl src (.combatLinkResolves link.linkId) body, [], [])
      else
        let choose (ids : List ObjId) (done : Bool) :=
          Effect.prim (.chooseDefendingCardMove (.returnAtLinkResolution ids done) filter)
        let choices := choose selected true :: remaining.map (fun id => choose (selected ++ [id]) false)
        (s, [], [.chooseModal ctrl src false env choices])
  | .returnChosenDefendingCard id includePriorLinks exactLink =>
    match (defendingReturnLinks s includePriorLinks exactLink).find? (·.defending.contains id) with
    | none => (s, [], [])
    | some link =>
      if link.defending.contains id && s.locate id == some .combatChain then
        match s.obj? id with
        | none => (s, [], [])
        | some o =>
          let isAction := (s.objectFace? id).any (·.hasType .action)
          match moveObj s id (.player o.owner .hand) .top false with
          | none => (s, [], [])
          | some (s1, id') =>
            let cc' := s1.combat.map fun cc =>
              { cc with links := cc.links.map fun entry =>
                if entry.linkId == link.linkId then entry.removeDefender id isAction else entry }
            ({ s1 with combat := cc' }, [.moved id id' .combatChain (.player o.owner .hand)], [])
      else (s, [], [])
  | .searchDeck pref f maxCount dstRef reveal playable shuffleAfter exactCost maxCost topCount repetitions =>
    let frames :=
      if let some repetitions := repetitions then
        let count := (evalNumExpr s ctrl env repetitions (some src)).toNat
        let search := Effect.prim (.searchDeck pref f maxCount dstRef reveal playable shuffleAfter exactCost maxCost topCount)
        if count == 0 then [] else [.run ctrl src false env (List.replicate count search)]
      else
        let target := evalPlayerRef s ctrl pref
        let price := exactCost.map (fun expr => clampNonNeg (evalNumExpr s ctrl env expr (some src)))
        let filter := match maxCost with
          | none => f
          | some bound =>
            let cap := clampNonNeg (evalNumExpr s ctrl env bound (some src))
            { f with maxCost := some (min (f.maxCost.getD cap) cap) }
        match zoneOfRef target dstRef with
        | none => []
        | some dstZ =>
          let deck := s.zone (.player target .deck)
          let viewed := topCount.map fun expr => deck.take (clampNonNeg (evalNumExpr s ctrl env expr (some src)))
          let matching := (viewed.getD deck).filter fun id =>
            match s.objectFace? id with
            | some face => cardFaceMatches filter face && price.all (fun n => face.cost.any (·.resources == n))
            | none => false
          let limit := min (maxCount.getD matching.length) matching.length
          let choice : DeckSearchChoice :=
            { destination := dstZ
              reveal := reveal
              mayFail := filter != CardFilter.any || price.isSome || viewed.isSome
              shuffleAfter := shuffleAfter
              playableDuration := playable
              viewedCards := viewed
              searchesDeck := viewed.isNone
              shuffleDeckOwner := if ctrl == target then none else some target
              banishingPlayer := if dstRef == .banished then some ctrl else none }
          if maxCount == some 0 || (viewed.getD deck).isEmpty then
            if shuffleAfter then [.chanceShuffle (.player target .deck)] else []
          else [.chooseShuffleCards ctrl limit matching [] false (some choice)]
    (s, [], frames)
  | .revealTopAndRecoverSameColorItem =>
    let top := revealedDeckTop s ctrl
    let revealed := top.toList.map fun (id, definition) => Event.revealed ctrl id definition.id
    let next : Option Frame := do
      let (id, _) ← top
      let color ← (s.characteristics id).bind (·.color)
      let filter : CardFilter := { subtypes := [.item], supertypes := [.class_ .mechanologist], color := some color }
      let candidates := (s.zone (.player ctrl .banished)).filter (matchesPublicCombatCard s filter ·)
      if candidates.isEmpty then none else
        let destination : Zone := .player ctrl .deck
        let choice : DeckSearchChoice :=
          { destination, reveal := false, mayFail := false, shuffleAfter := false, searchesDeck := false }
        some (.chooseShuffleCards ctrl 1 candidates [] false (some choice))
    (s, revealed, next.toList)
  | .searchDeckToTop pref filter bound strict reveal =>
    let player := evalPlayerRef s ctrl pref
    let deck := Zone.player player .deck
    let cap := bound.map fun maximum =>
      let numeric := evalNumExpr s ctrl env maximum (some src)
      if strict then numeric - 1 else Int.ofNat (clampNonNeg numeric)
    let candidates := (s.zone deck).filter fun id =>
      (s.objectFace? id).any fun face =>
        cardFaceMatches filter face &&
          cap.all (fun maximum => face.cost.any fun cost => Int.ofNat cost.resources ≤ maximum)
    let choice : DeckSearchChoice :=
      { destination := deck, reveal, mayFail := filter != .any || bound.isSome, putOnTopAfterShuffle := true }
    (s, [], if (s.zone deck).isEmpty then [.chanceShuffle deck]
      else [.chooseShuffleCards player 1 candidates [] false (some choice)])
  | .putFromAnyGraveyardOnBottom filter mayDecline reward limit =>
    let cards := (allPlayers s.playerCount).flatMap fun player => s.zone (.player player .graveyard)
    let bound := limit.map (evalNumExpr s ctrl env · (some src))
    let candidates := cards.filter fun id =>
      matchesPublicCombatCard s filter id &&
        bound.all fun maximum => ((s.characteristics id).bind (·.baseCost)).any fun cost =>
          Int.ofNat cost.resources < maximum
    let next :=
      if candidates.isEmpty then []
      else if mayDecline || reward.isSome then
        let selection : DeckSearchChoice := {
          destination := .player ctrl .deck, reveal := false, mayFail := mayDecline,
          moveFaceDown := true, bottomSelection := some (.moveToBottom 1),
          tokenOnSelection := reward.map (ctrl, src, ctrl, ·), shuffleAfter := false, searchesDeck := false }
        [.chooseShuffleCards ctrl 1 candidates [] false (some selection)]
      else
        match candidates with
        | [id] => [.run ctrl src false env [.prim (.moveCard (.declared id) .deck .bottom true)]]
        | _ => [.chooseModal ctrl src false env
            (candidates.map fun id => .prim (.moveCard (.declared id) .deck .bottom true))]
    (s, [], next)
  | .putBanishedCardOnDeckTop pref filter =>
    let player := evalPlayerRef s ctrl pref
    let candidates := (s.faceUpBanishedContents player).filter fun id =>
      (s.obj? id).any (·.kind.isCard) && (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice :=
      { destination := .player player .deck, reveal := false, mayFail := true,
        shuffleAfter := false, searchesDeck := false, moveFaceDown := true }
    (s, [], if candidates.isEmpty then [] else
      [.chooseShuffleCards player 1 candidates [] false (some choice)])
  | .putGraveyardCardOnDeck pref filter putOnBottom mayDecline bonus maxCostExclusive reveal =>
    let player := evalPlayerRef s ctrl pref
    let candidates := (s.faceUpGraveyardContents player).filter fun id =>
      match maxCostExclusive with
      | none => (s.objectFace? id).any (cardFaceMatches filter)
      | some .sourceAttackPower => false
      | some (.resolvedPower power) =>
        matchesPublicCombatCard s filter id &&
          (s.characteristics id).any (fun chars => chars.baseCost.any (fun cost => decide (cost.resources < power)))
    let choice : DeckSearchChoice :=
      { destination := .player player .deck, reveal, mayFail := mayDecline,
        shuffleAfter := false, searchesDeck := false,
        bottomSelection := if putOnBottom then some (.moveToBottom 1) else none
        graveyardRecoveryPower := bonus.map (fun amount => (src, amount)) }
    (s, [], if candidates.isEmpty then [] else
      [.chooseShuffleCards player 1 candidates [] false (some choice)])
  | .recoverGraveyardCard filter mayDecline keywordOnRecovery maxCostExclusive =>
    let maximum := maxCostExclusive.map (fun cap => evalNumExpr s ctrl env cap (some src))
    let candidates := (s.zone (.player ctrl .graveyard)).filter fun id =>
      matchesPublicCombatCard s filter id && maximum.all fun cap =>
        (s.objectFace? id).any fun face => face.cost.any (fun base => decide (Int.ofNat base.resources < cap))
    let choice : DeckSearchChoice := {
      destination := .player ctrl .hand, reveal := false, mayFail := mayDecline,
      shuffleAfter := false, searchesDeck := false,
      keywordOnHandMove := keywordOnRecovery.map (src, ·) }
    (s, [], if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 1 candidates [] false (some choice)])
  | .freezeHero target .heroUntilOwnTurn =>
    let player := evalPlayerRef s ctrl target
    (freezeObjects s ctrl src (s.heroTargetObject? player).toList (some player), [], [])
  | .freezeHero target .heroAndEquipment =>
    let player := evalPlayerRef s ctrl target
    let permanents := (allPlayers s.playerCount).flatMap fun owner => s.zone (.player owner .permanent)
    let candidates := s.equippedCardIds player ++ permanents ++ s.zone .combatChain
    let armor := candidates.filter fun id =>
      (s.obj? id).any (!·.faceDown) && (s.characteristics id).any fun live =>
        live.types.contains .equipment && live.controller == player
    let ids := (s.heroTargetObject? player).toList ++ armor
    (freezeObjects s ctrl src ids.eraseDups, [], [])
  | .freezeHero _ (.equipmentItemsAndAllies remaining selected) =>
    let groups := remaining.getD ((heroEffectOrder s ctrl).flatMap fun hero =>
      [(hero, { types := [.equipment] }), (hero, { subtypes := [.item] }), (hero, { subtypes := [.ally] })])
    let next := match groups with
      | [] =>
        [Frame.run ctrl src false env [.prim (.freezeHero .controller (.selectedEquipmentItemsAndAllies selected))]]
      | (hero, filter) :: rest =>
        let eligible := (freezablePermanents s).filter fun id =>
          !selected.contains id &&
            (s.characteristics id).any (·.controller == hero) && matchesPublicCombatCard s filter id false true
        let continueWith (ids : List ObjId) :=
          Effect.prim (.freezeHero .controller (.equipmentItemsAndAllies (some rest) ids))
        let options := (eligible.map (fun id => continueWith (id :: selected))) ++ [continueWith selected]
        if eligible.isEmpty then [.run ctrl src false env options]
        else [.chooseModal ctrl src false env options]
    (s, [], next)
  | .freezeHero _ (.selectedEquipmentItemsAndAllies selected) =>
    let eligible := freezablePermanents s
    (freezeObjects s ctrl src ((selected.filter eligible.contains).reverse.eraseDups), [], [])
  | .freezeChosenCard _ .declaredAllies _ =>
    let announced := ((s.layerMeta.get? src.n).map (·.playLivingTargets)).getD []
    let legal := announced.filter fun id =>
      (livingPermanent? s id).isSome && (s.characteristics id).any (·.subtypes.contains .ally)
    (freezeObjects s ctrl src legal, [], [])
  | .freezeChosenCard target choices mayDecline =>
    let candidates := freezeCandidates s (evalPlayerRef s ctrl target) choices
    let choices := candidates.map fun id => Effect.prim (.freezeChosenObject id)
    let options := choices ++ (if mayDecline then [.nop] else [])
    let next := match options with
      | [] => []
      | [choice] => [.run ctrl src false env [choice]]
      | _ => [.chooseModal ctrl src false env options]
    (s, [], next)
  | .freezeObject ref whileSourceInArena unfreeze =>
    let targets := (evalObjRef src ref).toList.filter fun id =>
      if whileSourceInArena then
        ((activationArenaZones s).flatMap s.zone).contains src && (freezablePermanents s).contains id
      else
        (s.locate id).any fun zone =>
          zone.isArena || (match zone with | .player _ .arsenal => true | _ => false)
    let changed := if unfreeze then
      unfreezeObject s ctrl targets.head?
    else freezeObjects s ctrl src targets none whileSourceInArena
    (changed, [], [])
  | .destroyFrozenArsenal pref =>
    let player := evalPlayerRef s ctrl pref
    let targets := s.frozenArsenalCards player
    let options := targets.map fun id => Effect.prim (.destroy (.declared id))
    let next := match options with
      | [] => []
      | [only] => [.run ctrl src false env [only]]
      | _ => [.chooseModal ctrl src false env options]
    (s, [], next)
  | .destroyFrozenAlly ref =>
    let (destroyed, events) := destroyManyObjsByEffect s ctrl (frozenAllyTargets s src ref)
    (destroyed, events, [])
  | .chooseHeroToFreeze =>
    let options := (heroEffectOrder s ctrl).map fun player => Effect.seqL [
      .prim (.freezeChosenCard (.seated player) .arsenal true),
      .prim (.freezeChosenCard (.seated player) .ally true)]
    (s, [], if options.isEmpty then [] else [.chooseModal ctrl src false env options])
  | .putDeclaredGraveyardOnDeckTop filter =>
    let graveyard := s.zone (.player ctrl .graveyard)
    let declared := ((s.layerMeta.get? src.n).map (·.playGraveyardTargets)).getD []
    let eligible := declared.filter fun id => graveyard.contains id && matchesPublicCombatCard s filter id
    let frames := match eligible with
      | [] => []
      | [only] => [.run ctrl src false env [.prim (.moveCard (.declared only) .deck .top false)]]
      | _ =>
        let choice : DeckSearchChoice :=
          { destination := .player ctrl .deck, reveal := false, mayFail := false, shuffleAfter := false
            searchesDeck := false, topSelection := some eligible.length }
        [.chooseShuffleCards ctrl eligible.length eligible [] false (some choice)]
    (s, [], frames)
  | .putChosenDeckCardOnTop pref id =>
    let deck := Zone.player (evalPlayerRef s ctrl pref) .deck
    if deck.Valid s.playerCount then
      (s.reorder deck (optDeckOrder (s.zone deck) 0 id (!deckTopMovesToBottom s)), [], [])
    else (s, [], [])
  | .lookAtDeckTop who mode => executeDeckTopLook s ctrl src env who mode
  | .lookAtHand pref includeArsenal =>
    let player := evalPlayerRef s ctrl pref
    let hand := s.zone (.player player .hand)
    let arsenal := if includeArsenal then s.zone (.player player .arsenal) else []
    (s, [], acknowledgePrivateCards ctrl (hand ++ arsenal))
  | .lookAtPrivateEquipmentOrArsenal pref =>
    let owner := evalPlayerRef s ctrl pref
    let zones : List ZoneKind := [.arsenal, .head, .chest, .arms, .legs]
    let candidates := (zones.flatMap fun zone => s.zone (.player owner zone)).filter
      (fun id => (s.obj? id).any (·.faceDown))
    let options : DeckSearchChoice := {
      destination := .player ctrl .deck, reveal := false, mayFail := true,
      shuffleAfter := false, searchesDeck := false, viewedCards := some [], inspectSelected := true }
    (s, [], if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 1 candidates [] false (some options)])
  | .inspectAndBanishFromHand pref throughNextTurn filter =>
    let owner := evalPlayerRef s ctrl pref
    let hand := s.zone (.player owner .hand)
    let eligible := hand.filter fun id => (s.objectFace? id).any (cardFaceMatches filter)
    let options : DeckSearchChoice := {
      destination := .player owner .banished, reveal := false, mayFail := false,
      shuffleAfter := false, searchesDeck := false, viewedCards := some hand,
      playableDuration := if throughNextTurn then some .untilEndOfNextTurn else none,
      banishingPlayer := some ctrl, banishingSource := some (ctrl, src) }
    (s, [], if eligible.isEmpty then acknowledgePrivateCards ctrl hand
      else [.chooseShuffleCards ctrl 1 eligible [] false (some options)])
  | .inspectAndDiscardFromHand pref filter drawForChooser =>
    let owner := evalPlayerRef s ctrl pref
    let hand := s.zone (.player owner .hand)
    let eligible := hand.filter fun id => (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice := {
      destination := .player owner .graveyard, reveal := false, mayFail := false,
      shuffleAfter := false, searchesDeck := false, viewedCards := some hand,
      discardSelection := some (owner, drawForChooser) }
    let next := if eligible.isEmpty then acknowledgePrivateCards ctrl hand
      else [.chooseShuffleCards ctrl 1 eligible [] false (some choice)]
    (s, [], next)
  | .inspectAndBottomHandCard pref filter reward =>
    let owner := evalPlayerRef s ctrl pref
    let hand := s.zone (.player owner .hand)
    let candidates := hand.filter fun id => (s.objectFace? id).any (cardFaceMatches filter)
    let token : Option CardId := match reward with
      | .draw => none
      | .revealForToken card => some card
    let choice : DeckSearchChoice :=
      { destination := .player owner .deck, reveal := token.isSome, mayFail := token.isSome && owner == ctrl,
        shuffleAfter := false, searchesDeck := false, moveFaceDown := true,
        viewedCards := some hand, bottomSelection := some (.moveToBottom 1),
        drawOnSelection := if token.isNone then 1 else 0, drawRecipient := some owner,
        tokenOnSelection := token.map (ctrl, src, owner, ·) }
    let frames := if candidates.isEmpty then
        if token.isNone && hand.isEmpty then [effectDrawFrame ctrl src owner 1] else acknowledgePrivateCards ctrl hand
      else [Frame.chooseShuffleCards ctrl 1 candidates [] false (some choice)]
    (s, [], frames)
  | .putHandCardIntoSoul optional reward eligible =>
    let hand := (s.zone (.player ctrl .hand)).filter (matchesPublicCombatCard s eligible ·)
    let choice : DeckSearchChoice :=
      { destination := .player ctrl .soul, reveal := false, mayFail := optional,
        shuffleAfter := false, searchesDeck := false, soulEntryReward := some (src, reward) }
    (s, [], if hand.isEmpty then [] else [.chooseShuffleCards ctrl 1 hand [] false (some choice)])
  | .discardInspectedCard owner card drawForChooser rewardToken =>
    let candidates := ((s.zone (.player owner .hand)).filter (· == card)).take 1
    let (next, events) := discardManyObjs s owner candidates
    let discarded := events.any fun
      | .discarded _ _ => true
      | _ => false
    let rewards := if discarded then
      (if drawForChooser then [effectDrawFrame ctrl src ctrl 1] else []) ++
        rewardToken.toList.map (fun token =>
          Frame.run ctrl src false env [.prim (.createToken .controller token 1)])
      else []
    (next, events, rewards)
  | .revealHandSubset pref count allOffTurn followUp =>
    let player := evalPlayerRef s ctrl pref
    let hand := s.zone (.player player .hand)
    let optionalFilter := match followUp with
      | .optionalTokenFromMatchingCard filter _ | .optionalArcaneFromMatchingCard filter _ => some filter
      | _ => none
    let minimumPower := match followUp with
      | .discardUnlessPowerAbove damage => some (Int.ofNat (damage + 1))
      | _ => none
    let attackFilter := match followUp with
      | .attackRewards filter _ => some filter
      | _ => none
    let talents := match followUp with
      | .talentCoverageAttackBonus requirements _ _ _ => requirements
      | _ => []
    let optional := optionalFilter.isSome || minimumPower.isSome || attackFilter.isSome || !talents.isEmpty
    let candidates := hand.filter fun id =>
      (talents.isEmpty || talents.any (revealsTalent s id)) &&
      optionalFilter.all (fun filter => (s.objectFace? id).any (cardFaceMatches filter)) &&
        attackFilter.all (fun filter => (s.characteristics id).any fun chars =>
          (EffectTarget.matchingAllCards filter).matches chars id) &&
        minimumPower.all (fun minimum =>
          (s.characteristics id).any (fun card => card.power.any (fun power => minimum ≤ power)))
    let (count, followUp) := match followUp with
      | .attackRewards _ _ | .copyRevealedAttack => (candidates.length, followUp)
      | .defendActionAfterBoost =>
        let paidBoosts := s.boostsOnChain.count ctrl
        (paidBoosts, HandRevealFollowUp.defendRevealedAction paidBoosts)
      | .defendActionBelowEquippedCount filter =>
        let equipped := s.countMatchingEquippedCards ctrl filter
        (equipped, HandRevealFollowUp.defendRevealedAction (equipped - 1))
      | _ => (count, followUp)
    let quantity := if s.drawRevealSearchProhibited || !revealCardsCoverTalents s candidates talents then 0
      else if allOffTurn && s.active.any (· != ctrl) then candidates.length
      else min count candidates.length
    let inspect := match followUp with
      | .discardMatchingAfterCannon _ _ => s.cannonActivatedThisTurn.contains ctrl
      | _ => false
    let selection : DeckSearchChoice := {
      destination := .player player .hand, reveal := false, mayFail := optional,
      shuffleAfter := false, searchesDeck := false,
      viewedCards := if inspect then some hand else none
      revealHandChoice := some ⟨quantity, player, ctrl, src, followUp⟩
      requiredRevealGroups := talents.map fun talent => candidates.filter (fun id => revealsTalent s id talent) }
    let next : List Frame := if quantity == 0 then
        if minimumPower.isSome && !hand.isEmpty then
          [.run ctrl src false env [.prim (.discardChoice (.seated player) .any (.const 1))]] else []
      else if quantity == hand.length && !inspect && !optional && followUp != .defendActionOrDiscard then
        [.run ctrl src false env [.prim (.finishHandReveal player hand followUp)]]
      else [.chooseShuffleCards (if inspect then ctrl else player) quantity candidates [] false (some selection)]
    (s, [], next)
  | .finishHandReveal owner chosen followUp =>
    let hand := s.zone (.player owner .hand)
    let selected := (cardsForReveal s chosen).filter hand.contains
    let reveal := match followUp with
      | .talentCoverageAttackBonus talents _ _ _ => revealCardsCoverTalents s selected talents
      | _ => true
    let cards : List (ObjId × CardDef) := if reveal then selected.filterMap (fun id => (s.cardDefOf? id).map (id, ·)) else []
    let events := cards.map fun (id, card) => Event.revealed owner id card.id
    let next : List Frame := match followUp with
      | .bottomAndRedraw =>
        let selection : DeckSearchChoice := {
          destination := .player owner .deck, reveal := false, mayFail := true,
          shuffleAfter := false, searchesDeck := false, moveFaceDown := true,
          viewedCards := some (cards.map Prod.fst), bottomSelection := some (.moveToBottom 1),
          drawOnSelection := 1, drawRecipient := some owner, drawSource := some (ctrl, src) }
        if cards.isEmpty then [] else [.chooseShuffleCards ctrl 1 (cards.map Prod.fst) [] false (some selection)]
      | .attackOrNonAttack =>
        match cards.head? with
        | some (_, card) =>
          if card.front.hasType .action then
            if card.front.hasSubtype .attack then
              [.run ctrl src false env [.grant .self_ (.grantKeyword .goAgain) .thisChainLink]]
            else [effectDrawFrame ctrl src ctrl 1]
          else []
        | none => []
      | .optionalTokenFromMatchingCard filter token =>
        if cards.any (fun (_, card) => cardFaceMatches filter card.front.withFaceUpTalents) then
          [.run ctrl src false env [.prim (.createToken .controller token 1)]]
        else []
      | .optionalArcaneFromMatchingCard filter recipient =>
        if cards.any (fun (_, card) => cardFaceMatches filter card.front.withFaceUpTalents) then
          [.run ctrl src false env [.prim (.dealDamage .arcane recipient (.const 1))]]
        else []
      | .talentCoverageAttackBonus _ filter power keywords =>
        if cards.isEmpty then [] else
        let scope := ModScope.nextAttack filter
        let reward : List Effect := Effect.grant scope (.addPower (.const power)) .thisTurn ::
          keywords.map (fun keyword => .grant scope (.grantKeyword keyword) .thisTurn)
        [.run ctrl src false env reward]
      | .attackRewards filter power =>
        let count : Nat := cards.countP fun (id, _) =>
          (s.characteristics id).any fun chars => (EffectTarget.matchingAllCards filter).matches chars id
        let effects := (if count ≥ 1 then [Effect.grant .self_ (.grantKeyword .goAgain) .thisChainLink] else []) ++
          (if count ≥ 2 then [.grant .self_ (.addPower (.const power)) .thisChainLink] else []) ++
          (if count ≥ 3 then [.prim (.draw .controller (.const 1))] else [])
        if effects.isEmpty then [] else [.run ctrl src false env effects]
      | .discardUnlessPowerAbove _ =>
        if cards.isEmpty then
          [.run ctrl src false env [.prim (.discardChoice (.seated owner) .any (.const 1))]]
        else []
      | .discardMatchingAfterCannon filter token =>
        (cards.head?.filter fun (_, card) => cardFaceMatches filter card.front.withFaceUpTalents).toList.map fun (id, _) =>
          Frame.run ctrl src false env [.prim (.discardInspectedCard owner id false (some token))]
      | .defendRevealedAction maximum =>
        let eligible := (cards.map Prod.fst).filter fun id =>
          (s.characteristics id).any fun live =>
            live.types.contains .action && live.defense.any fun defense =>
              decide (defense ≤ Int.ofNat maximum)
        let selection : DeckSearchChoice := {
          destination := .combatChain, defendingSource := some .hand, defendingPlayer := some owner
          reveal := false, mayFail := false, shuffleAfter := false, searchesDeck := false
          viewedCards := some (cards.map Prod.fst), topSelection := some 1 }
        if eligible.isEmpty then [] else [.chooseShuffleCards ctrl 1 eligible [] false (some selection)]
      | .copyRevealedAttack =>
        let eligible := (cards.map Prod.fst).filter fun id =>
          (s.printedObjectFace? id).any (cardFaceMatches .attackAction)
        let selection : DeckSearchChoice := {
          destination := .player owner .hand, reveal := false, mayFail := true,
          shuffleAfter := false, searchesDeck := false, viewedCards := some (cards.map Prod.fst),
          revealHandChoice := some ⟨1, owner, ctrl, src, .copyChosenAttack⟩ }
        if eligible.isEmpty then [] else [.chooseShuffleCards ctrl 1 eligible [] false (some selection)]
      | .defendActionAfterBoost | .defendActionBelowEquippedCount _
      | .defendActionOrDiscard | .copyChosenAttack => []
    let copyFace := if followUp == .copyChosenAttack && s.isSourceAttacking src then
      (cards.head?.bind fun (id, _) => s.printedObjectFace? id).filter (cardFaceMatches .attackAction)
      else none
    let copies : List ContinuousEffect := copyFace.toList.map fun face => {
      id := s.nextTimestamp
      source := src
      controller := ctrl
      target := .obj src
      op := .copyFace face
      duration := .whileSourceInArena
      timestamp := ⟨s.nextTimestamp⟩ }
    ({ s with activeEffects := s.activeEffects ++ copies, nextTimestamp := s.nextTimestamp + copies.length },
      if followUp == .copyChosenAttack then [] else events, next)
  | .revealHand pref =>
    (s, handRevealEvents s (evalPlayerRef s ctrl pref), [])
  | .revealOpposingHands =>
    (s, (heroEffectOrder s ctrl false).flatMap (handRevealEvents s), [])
  | .revealHandThenMove pref criterion destination =>
    let owner := evalPlayerRef s ctrl pref
    let revealed := handRevealEvents s owner
    let cards := revealed.filterMap fun
      | .revealed _ id _ => some id
      | _ => none
    let candidates := cards.filter fun id => (s.revealedObjectFace? id).any (cardFaceMatches criterion)
    let zone := match destination with
      | .topOfDeck => ZoneKind.deck
      | .banished => ZoneKind.banished
    let selection : DeckSearchChoice :=
      { destination := .player owner zone, reveal := false, mayFail := false
        searchesDeck := false, shuffleAfter := false, viewedCards := some cards
        moveFaceDown := zone == .deck, banishingPlayer := some ctrl }
    let next := if candidates.isEmpty then [] else
      [.chooseShuffleCards ctrl 1 candidates [] false (some selection)]
    (s, revealed, next)
  | .revealAndDiscardHand pref filter redraw =>
    let owner := evalPlayerRef s ctrl pref
    let hand := cardsForReveal s (s.zone (.player owner .hand))
    let revealed := hand.filterMap fun id =>
      (s.cardDefOf? id).map (fun card => Event.revealed owner id card.id)
    let candidates := hand.filter fun id => (s.revealedObjectFace? id).any (cardFaceMatches filter)
    let (next, events) := discardManyObjs s owner candidates
    let count := events.countP fun
      | .discarded _ _ => true
      | _ => false
    let reward : List Frame :=
      if count == 0 then []
      else if redraw then [effectDrawFrame ctrl src owner count]
      else [.run ctrl src false env [.prim (.loseLife (.seated owner) (.const (Int.ofNat count)))]]
    (next, revealed ++ events, reward)
  | .lookDeckToArsenal pref count filter =>
    let player := evalPlayerRef s ctrl pref
    let arsenal := Zone.player player .arsenal
    let viewed := (s.zone (.player player .deck)).take count
    if !(s.zone arsenal).isEmpty || viewed.isEmpty then (s, [], [])
    else
      let candidates := viewed.filter fun id => (s.objectFace? id).any (cardFaceMatches filter)
      let choice : DeckSearchChoice :=
        { destination := arsenal, reveal := false, mayFail := true,
          shuffleAfter := false, searchesDeck := false, bottomSelection := some (.lookedAt viewed) }
      (s, [], [.chooseShuffleCards player 1 candidates [] false (some choice)])
  | .lookDeckToTopAndBottom pref count =>
    let player := evalPlayerRef s ctrl pref
    let deck := Zone.player player .deck
    let viewed := (s.zone deck).take count
    let choice : DeckSearchChoice :=
      { destination := deck, reveal := false, mayFail := false, shuffleAfter := false,
        searchesDeck := false, putOnTopAfterShuffle := true, bottomSelection := some (.lookedAt viewed) }
    (s, [], if viewed.isEmpty then [] else [.chooseShuffleCards player 1 viewed [] false (some choice)])
  | .lookTopToBanishedAsInstant pref filter discountFromDamage =>
    let discount := if discountFromDamage then s.arcaneDamageFrom src else 0
    let player := evalPlayerRef s ctrl pref
    let viewed := (s.zone (.player player .deck)).take 1
    let candidates := viewed.filter fun id =>
      (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice :=
      { destination := .player player .banished, reveal := false, mayFail := true,
        shuffleAfter := false, playableDuration := some .thisTurn, playAsInstant := true,
        resourceDiscount := discount, viewedCards := some viewed, searchesDeck := false }
    (s, [], if viewed.isEmpty || (discountFromDamage && discount == 0) then [] else
      [.chooseShuffleCards player candidates.length candidates [] false (some choice)])
  | .lookDeckToBanish ownerRef count eligible mayDecline permission =>
    let owner := evalPlayerRef s ctrl ownerRef
    let viewed := (s.zone (.player owner .deck)).take count
    let candidates := viewed.filter fun id => (s.objectFace? id).any (cardFaceMatches eligible)
    let choice : DeckSearchChoice :=
      { destination := .player owner .banished, reveal := false, mayFail := mayDecline || candidates.isEmpty,
        shuffleAfter := false, playableDuration := permission.map (·.duration),
        playableFilter := (permission.map (·.filter)).getD .any,
        playAsInstant := permission.any (·.asInstant), banishingPlayer := some ctrl,
        viewedCards := some viewed, searchesDeck := false }
    (s, [], if viewed.isEmpty then [] else
      [.chooseShuffleCards ctrl (min 1 candidates.length) candidates [] false (some choice)])
  | .banishSameNameFromDeckTop ownerRef count =>
    let owner := evalPlayerRef s ctrl ownerRef
    let viewed := (s.zone (.player owner .deck)).take count
    let names (id : ObjId) := ((s.objectFace? id).map CardFace.names).getD []
    let groups := viewed.map fun reference =>
      let referenceNames := names reference
      viewed.filter fun id =>
        let candidateNames := names id
        referenceNames.all candidateNames.contains && candidateNames.all referenceNames.contains
    let choice : DeckSearchChoice :=
      { destination := .player owner .banished, reveal := false, mayFail := false,
        shuffleAfter := false, searchesDeck := false, banishingPlayer := some ctrl,
        viewedCards := some viewed, sameNameDeck := some (owner, groups) }
    (s, [], if viewed.isEmpty then [] else
      [.chooseShuffleCards ctrl viewed.length viewed [] false (some choice)])
  | .banishHandToPlayAsInstant pref filter cap =>
    let player := evalPlayerRef s ctrl pref
    let limit := clampNonNeg (evalNumExpr s ctrl env cap (some src))
    let filter := { filter with maxCost := some (min limit (filter.maxCost.getD limit)) }
    let candidates := (s.zone (.player player .hand)).filter fun id =>
      (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice :=
      { destination := .player player .banished, reveal := false, mayFail := true,
        shuffleAfter := false, playableDuration := some .thisTurn, playAsInstant := true,
        searchesDeck := false }
    (s, [], if candidates.isEmpty then [] else
      [.chooseShuffleCards player 1 candidates [] false (some choice)])
  | .banishHandAttackForPlay limit bonus =>
    let maximum := evalNumExpr s ctrl env limit (some src)
    let filter := { CardFilter.attackAction with maxCost := some (maximum.toNat - 1) }
    let candidates := if maximum ≤ 0 then [] else
      (s.zone (.player ctrl .hand)).filter fun id => (s.objectFace? id).any (cardFaceMatches filter)
    let discount := match bonus with | .resourceDiscount amount => amount | _ => 0
    let choice : DeckSearchChoice := {
      destination := .player ctrl .banished, reveal := false, mayFail := true,
      shuffleAfter := false, searchesDeck := false, playableDuration := some .thisTurn,
      banishingPlayer := some ctrl, resourceDiscount := discount, banishedAttackBonus := some (src, bonus) }
    (s, [], if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 1 candidates [] false (some choice)])
  | .revealTopAttackForPlay limit =>
    let maximum := evalNumExpr s ctrl env limit (some src)
    let revealed := (revealedDeckTop s ctrl).toList.map fun (id, card) => Event.revealed ctrl id card.id
    let (banished, events) := banishManyObjs s ctrl false (topAttackBelowCost s ctrl maximum)
    let moved := events.filterMap fun
      | .banished _ id false _ => some id
      | _ => none
    let permissions := moved.zipIdx.map fun (id, index) =>
      let timestamp := banished.nextTimestamp + index
      ({ id := timestamp, source := src, controller := ctrl, target := .obj id,
         op := .allowBanishedPlay none, duration := .thisTurn, timestamp := ⟨timestamp⟩ } : ContinuousEffect)
    let withPermission := { banished with
      activeEffects := banished.activeEffects ++ permissions
      nextTimestamp := banished.nextTimestamp + permissions.length }
    (withPermission, revealed ++ events, [])
  | .prepareGraveyardPlay instruction =>
    match instruction with
    | .oneMatching filter =>
      let permission : ContinuousEffect :=
        { id := s.nextTimestamp, source := src, controller := ctrl, target := .player ctrl
          op := .allowOneMatchingGraveyardPlay filter, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
      ({ s with activeEffects := s.activeEffects ++ [permission], nextTimestamp := s.nextTimestamp + 1 }, [], [])
    | .allowDiscardedInstant card => (allowExactGraveyardPlay s ctrl src card, [], [])
    | .allowTarget card => (allowExactGraveyardPlay s ctrl src (evalObjRef src card), [], [])
    | .optionallyPlayWithoutBaseResources filter selected =>
      let cards := (s.faceUpGraveyardContents ctrl).filter (matchesPublicCombatCard s filter ·)
      match selected with
      | some _ => (allowExactGraveyardPlay s ctrl src (selected.filter cards.contains) true, [], [])
      | none =>
        let modes := cards.map fun id =>
          Effect.prim (.prepareGraveyardPlay (.optionallyPlayWithoutBaseResources filter (some id)))
        (s, [], if modes.isEmpty then [] else [.chooseModal ctrl src false env (.nop :: modes)])
    | .asInstant filter =>
      let candidates := (s.zone (.player ctrl .graveyard)).filter (matchesPublicCombatCard s filter ·)
      let choice : DeckSearchChoice :=
        { destination := .player ctrl .banished, reveal := false, mayFail := true, shuffleAfter := false
          playableDuration := some .thisTurn, playAsInstant := true, searchesDeck := false
          banishingPlayer := some ctrl, rebanishOnGraveyard := true }
      (s, [], if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 1 candidates [] false (some choice)])
    | .choose owner filter duration =>
      let player := evalPlayerRef s ctrl owner
      let cards := (s.faceUpGraveyardContents player).filter (matchesPublicCombatCard s filter ·)
      let options := cards.map fun id => Effect.prim (.banishCardToPlay (.declared id) duration)
      let next := match options with
        | [] => []
        | [one] => [.run ctrl src false env [one]]
        | _ => [.chooseModal ctrl src false env options]
      (s, [], next)
  | .banishHandThenDraw pref filter drawCount =>
    let player := evalPlayerRef s ctrl pref
    let candidates := (s.zone (.player player .hand)).filter fun id =>
      (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice :=
      { destination := .player player .banished, reveal := false, mayFail := true
        shuffleAfter := false, searchesDeck := false, drawOnSelection := drawCount }
    (s, [], if candidates.isEmpty then [] else
      [.chooseShuffleCards player 1 candidates [] false (some choice)])
  | .cycleHandOnDeckBottom printedMaximum liveMaximum =>
    let maximum := liveMaximum.elim printedMaximum (fun limit => clampNonNeg (evalNumExpr s ctrl env limit (some src)))
    let hand := s.zone (.player ctrl .hand)
    let choice : DeckSearchChoice :=
      { destination := .player ctrl .deck, reveal := false, mayFail := true,
        shuffleAfter := false, searchesDeck := false, moveFaceDown := true,
        bottomSelection := some (.moveUpToBottom maximum), drawSource := some (ctrl, src) }
    (s, [], if hand.isEmpty || maximum == 0 then [] else
      [.chooseShuffleCards ctrl (min maximum hand.length) hand [] true (some choice)])
  | .putChosenDeckCardsOnBottom pref ids =>
    let deck := Zone.player (evalPlayerRef s ctrl pref) .deck
    if deck.Valid s.playerCount then
      (s.reorder deck (deckBottomOrder (s.zone deck) ids), [], [])
    else (s, [], [])
  | .eachHeroMovesHeldCard destination fromArsenal =>
    let batch : HeldCardBatch := {
      controller := ctrl, source := src, fromArsenal, destination
      remaining := rotateTurnOrderFrom s.turnOrder ctrl }
    (s, [], heldCardBatchFrames s batch)
  | .moveChosenHeldCards cards .bottomDeck =>
    let (moved, events) := moveManyObjs s cards (.player ctrl .deck) .bottom true
    (moved, events, [])
  | .moveChosenHeldCards cards (.bottomDeckThenDraw token) =>
    let (moved, events) := moveManyObjs s cards (.player ctrl .deck) .bottom true
    let draw := events.filterMap fun
      | .moved _ _ (.player owner .arsenal) (.player _ .deck) => some (effectDrawFrame ctrl src owner 1)
      | _ => none
    let reward := Effect.prim (.createTokenAmount .controller token (.drawsSince moved.drewCardThisTurn.length))
    (moved, events, draw ++ [.run ctrl src false env [reward]])
  | .moveChosenHeldCards cards .banish =>
    let (moved, events) := banishChosenByOwners s cards
    (moved, events, [])
  | .putHeldCardsOnDeckBottom pref includeHand limit =>
    let player := evalPlayerRef s ctrl pref
    let hand := if includeHand then s.zone (.player player .hand) else []
    let cards := hand ++ s.zone (.player player .arsenal)
    let count := min cards.length (limit.getD cards.length)
    let choice : DeckSearchChoice :=
      { destination := .player player .deck, reveal := false, mayFail := false
        shuffleAfter := false, searchesDeck := false, bottomSelection := some (.moveToBottom count) }
    (s, [], if count == 0 then [] else [.chooseShuffleCards player count cards [] false (some choice)])
  | .createDistinctTokenCopies sourceController targetController subtype =>
    let source := evalPlayerRef s ctrl sourceController
    let target := evalPlayerRef s ctrl targetController
    let tokens := ((activationArenaZones s).flatMap s.zone).filterMap fun id => do
      let obj ← s.obj? id
      let .token tokenId := obj.kind | none
      let chars ← s.characteristics id
      if !obj.faceDown && chars.controller == source && chars.subtypes.contains subtype then
        some (chars.name, tokenId)
      else none
    let distinct := tokens.eraseDupsBy (fun first second => first.1 == second.1)
    let copies := distinct.map fun (_, id) => Effect.prim (.createToken (.seated target) id 1)
    (s, [], if copies.isEmpty then [] else [.run ctrl src false [] copies])
  | .revealTopToHandIf pref filter attackBonus =>
    let player := evalPlayerRef s ctrl pref
    let revealed := (revealedDeckTop s player).toList.map fun (id, card) => Event.revealed player id card.id
    let result := moveManyObjs s (matchingRevealedDeckTop s player filter) (.player player .hand) .top false
    let bonus := if result.2.isEmpty then [] else attackBonus.toList.map fun (power, keyword) =>
      Frame.run ctrl src false [] [.grant .self_ (.addPower (.const power)) .thisChainLink,
        .grant .self_ (.grantKeyword keyword) .thisChainLink]
    (result.1, revealed ++ result.2, bonus)
  | .revealTopToArenaIf pref filter =>
    let player := evalPlayerRef s ctrl pref
    let revealed := (revealedDeckTop s player).toList.map fun (id, card) => Event.revealed player id card.id
    let cards := matchingRevealedDeckTop s player filter
    match cards.find? (physicalCardCanCrank s · player) with
    | some card => (s, revealed, [.run ctrl src false env [.prim (.putCrankPermanent card player none)]])
    | none =>
      let (placed, events) := moveManyObjs s cards (.player player .permanent) .top false
      (placed, revealed ++ events, [])
  | .orderDeckTop pref count =>
    let player := evalPlayerRef s ctrl pref
    let deck := Zone.player player .deck
    let viewed := (s.zone deck).take count
    let choice : DeckSearchChoice :=
      { destination := deck, reveal := false, mayFail := false, shuffleAfter := false,
        searchesDeck := false, topSelection := some viewed.length, reorderTop := true }
    (s, [], match viewed with
      | [] => []
      | [only] =>
        if deckTopMovesToBottom s then
          [.run ctrl src false env [.prim (.putChosenDeckCardOnTop (.seated player) only)]]
        else []
      | _ => [.chooseShuffleCards player viewed.length viewed [] false (some choice)])
  | .reorderDeckPrefix pref order =>
    let deck := Zone.player (evalPlayerRef s ctrl pref) .deck
    if deck.Valid s.playerCount then
      (s.reorder deck (deckPrefixOrder (s.zone deck) order (deckTopMovesToBottom s)), [], [])
    else (s, [], [])
  | .banishTopForInstantIf pref filter =>
    let player := evalPlayerRef s ctrl pref
    let banished := banishManyObjs s ctrl false ((s.zone (.player player .deck)).take 1)
    let granted := grantInstantBanishPermission banished.1 player src filter banished.2
    (granted, banished.2, [])
  | .revealTopPairToHand pref first second =>
    let player := evalPlayerRef s ctrl pref
    let top := cardsForReveal s ((s.zone (.player player .deck)).take 2)
    let revealed := top.filterMap fun id =>
      (s.cardDefOf? id).map (fun card => Event.revealed player id card.id)
    let (moved, events) :=
      moveManyObjs s (matchingRevealedPair s first second top) (.player player .hand) .top false
    (moved, revealed ++ events, [])
  | .revealActionPairsForArcane target offset =>
    let top := cardsForReveal s ((s.zone (.player ctrl .deck)).take (s.declaredCardX src + offset))
    let revealed := top.filterMap fun id =>
      (s.cardDefOf? id).map (fun card => Event.revealed ctrl id card.id)
    let matchesCard (filter : CardFilter) (id : ObjId) := (s.revealedObjectFace? id).any (cardFaceMatches filter)
    let attacks := top.filter (matchesCard .attackAction)
    let nonAttacks := top.countP (matchesCard { types := [.action], excludeSubtypes := [.attack] })
    let maximum := min attacks.length nonAttacks
    let choice : DeckSearchChoice :=
      { destination := .player ctrl .hand, reveal := false, mayFail := true,
        shuffleAfter := false, searchesDeck := false, viewedCards := some top,
        arcaneDamageOnHandSelection := some (src, evalPlayerRef s ctrl target) }
    (s, revealed, if maximum == 0 then [] else [.chooseShuffleCards ctrl maximum attacks [] false (some choice)])
  | .reload pref =>
    let player := evalPlayerRef s ctrl pref
    (s, [], if (s.zone (.player player .arsenal)).isEmpty && !(s.zone (.player player .hand)).isEmpty
      then [.chooseArsenal player] else [])
  | .putHandArsenal pref filter drawAfter powerBonus =>
    (s, [], handArsenalFrames s (evalPlayerRef s ctrl pref) src filter false drawAfter (powerBonus.map .power))
  | .loadArrowWithBonus keyword =>
    let arsenal := Zone.player ctrl .arsenal
    let arrows := (s.zone (.player ctrl .hand)).filter (fun id => (s.objectFace? id).any (·.hasSubtype .arrow))
    let choice : DeckSearchChoice :=
      { destination := arsenal, reveal := false, mayFail := true, shuffleAfter := false
        searchesDeck := false, loadedArrowKeyword := some keyword }
    (s, [], if !s.hasArsenalSpace ctrl || arrows.isEmpty then [] else
      [.chooseShuffleCards ctrl 1 arrows [] false (some choice)])
  | .putRequiredHandArsenal pref filter powerBonus faceDown =>
    (s, [], handArsenalFrames s (evalPlayerRef s ctrl pref) src filter true false (powerBonus.map .power) faceDown)
  | .putHandPermanent pref filter entryCounter maximumCost =>
    let target := evalPlayerRef s ctrl pref
    let hand := s.zone (.player target .hand)
    let cap := maximumCost.map (fun expr => evalNumExpr s ctrl env expr (some src))
    let matching := hand.filter fun id => (s.objectFace? id).any fun face =>
      cardFaceMatches filter face &&
        cap.all (fun maximum => face.cost.any (fun cost => Int.ofNat cost.resources ≤ maximum))
    let choice : DeckSearchChoice :=
      { destination := .player target .permanent, reveal := false, mayFail := true,
        shuffleAfter := false, searchesDeck := false, entryCounter }
    (s, [], if hand.isEmpty then [] else [.chooseShuffleCards target 1 matching [] false (some choice)])
  | .putPublicPermanents pref filter limit includeGraveyard =>
    let player := evalPlayerRef s ctrl pref
    let graveyard := if includeGraveyard then s.faceUpGraveyardContents player else []
    let available := graveyard ++ s.faceUpBanishedContents player
    let matching := available.filter fun id =>
      (s.obj? id).any (fun obj => obj.kind.isCard && !obj.faceDown) &&
        (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice :=
      { destination := .player player .permanent, reveal := false, mayFail := true,
        shuffleAfter := false, searchesDeck := false }
    let count := min limit matching.length
    (s, [], if count == 0 then [] else [.chooseShuffleCards player count matching [] false (some choice)])
  | .installBanishedEventCard card =>
    let cards := banishedEventCard s ctrl card
    match cards.find? (physicalCardCanCrank s · ctrl) with
    | some item => (s, [], [.run ctrl src false env [.prim (.putCrankPermanent item ctrl none)]])
    | none =>
      let (moved, events) := moveManyObjs s cards (.player ctrl .permanent) .top false
      (moved, events, [])
  | .shuffleZone pref ref prefixLength =>
    let shuffle : Option Frame := (zoneOfRef (evalPlayerRef s ctrl pref) ref).bind fun zone =>
      match prefixLength with
      | none => some (.chanceShuffle zone)
      | some count =>
        if 1 < min count (s.zone zone).length then some (.chanceShufflePrefix zone count) else none
    (s, [], shuffle.toList)
  | .shuffleZoneIntoDeck pref srcRef f maxCount drawSame distinctNames =>
    let target := evalPlayerRef s ctrl pref
    match zoneOfRef target srcRef with
    | none => (s, [], [])
    | some srcZ =>
      let matching := (s.zone srcZ).filter fun id =>
        match s.objectFace? id with
        | some face => cardFaceMatches f face
        | none => false
      let limit := min (maxCount.getD matching.length) matching.length
      let deck := Zone.player target .deck
      let choice : Option DeckSearchChoice := if distinctNames then
        let named := matching.filterMap fun id => (s.objectFace? id).map (fun face => (id, face.name))
        let names := (named.map Prod.snd).eraseDups
        let groups := names.map fun name =>
          named.filterMap fun (id, n) => if n == name then some id else none
        some {
          destination := deck, reveal := false, mayFail := true, shuffleAfter := true
          moveFaceDown := true, searchesDeck := false, exclusiveGroups := groups }
        else none
      let follow := if limit == 0 then [.chanceShuffle deck]
        else [.chooseShuffleCards target limit matching [] drawSame choice]
      (s, [], follow)
  | .shufflePublicCards (.selectedFrom source maximum optional) filter =>
    let eligible := ((zoneOfRef ctrl source).map s.zone).getD [] |>.filter fun id =>
      (s.obj? id).any (!·.faceDown) && (s.objectFace? id).any (cardFaceMatches filter)
    let limit := min maximum eligible.length
    let choice : DeckSearchChoice :=
      { destination := .player ctrl .deck, reveal := false, mayFail := optional,
        searchesDeck := false, moveFaceDown := true, exactSelectionCount := some limit,
        requireMoveForShuffle := optional }
    (s, [], if limit == 0 then [] else [.chooseShuffleCards ctrl limit eligible [] false (some choice)])
  | .shufflePublicCards .allControlledPermanents filter =>
    let candidates := controlledPermanentsMatching s ctrl filter
    let (moved, events) := moveManyObjs s candidates (.player ctrl .deck) .top true
    let arrivals := deckArrivals events
    let decks := (arrivals.map Prod.snd).eraseDups
    (removeNonPhysicalObjects moved (arrivals.map Prod.fst), events, decks.map Frame.chanceShuffle)
  | .shufflePublicCards (.sampleGraveyard remaining selected gainLifePerReturn) filter =>
    let candidates := graveyardSampleCandidates s ctrl selected
    if 0 < remaining && remaining < candidates.length then
      let outcomes := candidates.map fun id => Effect.prim
        (.shufflePublicCards (.sampleGraveyard (remaining - 1) (id :: selected) gainLifePerReturn) filter)
      (s, [], [.chanceEffect ctrl src false env outcomes])
    else
      let graveyard := Zone.player ctrl .graveyard
      let deck := Zone.player ctrl .deck
      let sampled := selected.reverse ++ candidates.take remaining
      let matching := sampled.filter fun id => s.locate id == some graveyard && matchesPublicCombatCard s filter id
      let (moved, events) := moveManyObjs s matching deck .top true
      let shuffled := (deckArrivals events).filter (·.2 == deck)
      let afterShuffle := if gainLifePerReturn then
        [.run ctrl src false env [.prim (.gainLife .controller (.const shuffled.length))]] else []
      (moved, events, if shuffled.isEmpty then [] else .chanceShuffle deck :: afterShuffle)
  | .revealTopToArsenalIf pref f withAim =>
    let target := evalPlayerRef s ctrl pref
    let deck := Zone.player target .deck
    let arsenal := Zone.player target .arsenal
    match cardsForReveal s (s.zone deck) with
    | [] => (s, [], [])
    | topId :: _ =>
      let revealed := ((s.cardDefOf? topId).map fun card => Event.revealed target topId card.id).toList
      if (s.revealedObjectFace? topId).any (cardFaceMatches f) && s.hasArsenalSpace target then
        match moveObj s topId arsenal .top (!withAim) with
        | some (s1, id') =>
          let loaded := if withAim then updateSingleObject s1 id' (·.addCounterVal .aim 1) else s1
          (loaded, revealed ++ [.moved topId id' deck arsenal], [])
        | none => (s, revealed, [])
      else
        (s, revealed, [])
  | .shieldDamageFromChosenSource recipient amount offerLife selected kind _ =>
    let player := evalPlayerRef s ctrl recipient
    let sources := publicDamageSources s
    match selected with
    | none =>
      let choice : DeckSearchChoice :=
        { destination := .stack, reveal := false, mayFail := false, shuffleAfter := false,
          searchesDeck := false, sourceShield := some (src, player, amount, offerLife, kind) }
      (s, [], if sources.isEmpty then [] else [.chooseShuffleCards ctrl 1 sources [] false (some choice)])
    | some source =>
      if !sources.contains source || amount == 0 then (s, [], []) else
      let protection : ReplacementEffect :=
        { id := s.nextTimestamp, source := src, controller := player, stage := .prevention,
          action := .shieldPrevent amount kind, onlyDamageSource := some source }
      let low := s.turnOrder.all fun other =>
        other == player || decide (s.lifeOf other ≤ 0) || s.lifeLessThan player other
      let choices : List Effect := [.prim (.gainLife (.seated player) (.const 1)), .nop]
      let next := if offerLife && low then [.chooseModal ctrl src false env choices (some player)] else []
      ({ s with activeReplacements := s.activeReplacements ++ [protection], nextTimestamp := s.nextTimestamp + 1 },
        [], next)
  | .preventDamageOnce _ n onlyKind token filter true living =>
    let heroes := s.turnOrder.filter (fun player => s.lifeOf player > 0)
    let choices := heroes.map fun player =>
      Effect.prim (.preventDamageOnce (.seated player) n onlyKind
        (if player == ctrl then none else token) filter (additionalLivingRecipients := living))
    (s, [], if choices.isEmpty then [] else [.chooseModal ctrl src false env choices])
  | .preventNextDamage pref n _ onlyKind token _ | .preventDamageOnce pref n onlyKind token _ false _ =>
    let target := evalPlayerRef s ctrl pref
    let amt := clampNonNeg (evalNumExpr s ctrl env n (some src))
    if amt = 0 then
      (s, [], [])
    else
      let re : ReplacementEffect :=
        { id := s.nextTimestamp
          source := src
          controller := target
          stage := .prevention
          action := match p with
            | .preventNextDamage .. => .shieldPrevent amt onlyKind
            | _ => .fixedPrevent amt onlyKind
          shieldMaximumPerEvent := match p with
            | .preventNextDamage _ _ _ _ _ maximum => maximum
            | _ => none
          rewardToken := token.map fun card => (ctrl, card)
          rewardFromActionCard := token.isSome && effectFromActionCard s src s.pending
          onlyMatchingDamageSource := match p with
            | .preventDamageOnce _ _ _ _ filter _ _ => filter
            | _ => none
          additionalLivingRecipients := match p with
            | .preventDamageOnce _ _ _ _ _ _ living => living
            | _ => none
          optional := false }
      ({ s with
          activeReplacements := s.activeReplacements ++ [re]
          nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .preventDamageAtMost pref maximum =>
    let target := evalPlayerRef s ctrl pref
    let re : ReplacementEffect := {
      id := s.nextTimestamp, source := src, controller := target, stage := .prevention
      action := .boundedPrevent maximum }
    ({ s with activeReplacements := s.activeReplacements ++ [re], nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .phantasmOperation (.resolve id _) | .phantasmOperation (.recheckAttack id) =>
    let (after, events) := destroyByPhantasm s id
    (after, events, [])
  | .phantasmOperation (.negate ref) =>
    ((evalObjRef src ref).map (negatePhantasmLayers s) |>.getD s, [], [])
  | .closeCombatChain =>
    (s, [], [.combatStep .close src])
  | .preventAllDamageOnce pref filter fromAlly =>
    let target := evalPlayerRef s ctrl pref
    let ally := fromAlly.bind (evalObjRef src)
    let shield : ReplacementEffect :=
      { id := s.nextTimestamp, source := src, controller := target, stage := .prevention,
        action := (ally.map .preventAllFromAlly).getD .fixedPreventAll, optional := false,
        onlyMatchingDamageSource := filter, onlyDamageSource := ally }
    ({ s with
      activeReplacements := s.activeReplacements ++ [shield]
      nextTimestamp := s.nextTimestamp + 1 }, [], [])
  | .loseLifeForActionPlays pref amount =>
    let target := evalPlayerRef s ctrl pref
    let reward := Effect.prim (.loseLife (.seated target) (.const (Int.ofNat amount)))
    (registerDelayedEffect s ctrl src (.actionCardThroughNextTurn target s.turn) reward, [], [])
  | .tokenForAbilityActivations pref token =>
    let target := evalPlayerRef s ctrl pref
    let reward := Effect.prim (.createToken (.seated target) token 1)
    (registerDelayedEffect s ctrl src (.activatedAbilityThroughNextTurn target s.turn) reward, [], [])
  | .charge pref =>
    let target := evalPlayerRef s ctrl pref
    match s.zone (.player target .hand) with
    | [] => (s, [], [])
    | cid :: _ =>
      let destination := soulEntryDestination s cid target
      match moveObj s cid destination .bottom false with
      | none => (s, [], [])
      | some (s1, id') =>
        let ch' := target :: s1.chargedThisTurn
        ({ s1 with chargedThisTurn := ch' }, [.moved cid id' (.player target .hand) destination, .charged target id'], [])
  | .banishFromSoul pref n =>
    let target := evalPlayerRef s ctrl pref
    let picked := (s.zone (.player target .soul)).take n
    let (s1, es) := banishManyObjs s target false picked
    (s1, es, [])
  | .banishSoulAndLoseLife pref =>
    let target := evalPlayerRef s ctrl pref
    let (moved, events) := banishManyObjs s target false (s.zone (.player target .soul))
    let amount := events.countP fun | .banished _ _ _ _ => true | _ => false
    let next := if amount == 0 then [] else
      [.run ctrl src false env [.prim (.loseLife (.seated target) (.const (Int.ofNat amount)))]]
    (moved, events, next)
  | .banishChosenSoulCard pref mayDecline =>
    let owner := evalPlayerRef s ctrl pref
    let cards := s.zone (.player owner .soul)
    let choice : DeckSearchChoice := {
      destination := .player owner .banished
      reveal := false
      mayFail := mayDecline
      shuffleAfter := false
      searchesDeck := false
      banishingPlayer := some ctrl }
    (s, [], if cards.isEmpty then [] else [.chooseShuffleCards ctrl 1 cards [] false (some choice)])
  | .banishChosenGraveyardCard amount filters =>
    let cards := (allPlayers s.playerCount).flatMap fun player =>
      (s.zone (.player player .graveyard)).filter fun id =>
        filters.any (matchesPublicCombatCard s · id)
    let count := min (evalNumExpr s ctrl env amount (some src)).toNat cards.length
    let choice : DeckSearchChoice := {
      destination := .player ctrl .banished
      reveal := false
      mayFail := false
      shuffleAfter := false
      searchesDeck := false
      banishingPlayer := some ctrl }
    (s, [], if count == 0 then [] else [.chooseShuffleCards ctrl count cards [] false (some choice)])
  | .banishGraveyardActionsForArcane amount owner =>
    let opponents := s.turnOrder.filter fun player => player != ctrl && 0 < s.lifeOf player &&
      !(s.zone (.player player .graveyard)).isEmpty
    let selection (player : PlayerId) :=
      let candidates := (s.zone (.player player .graveyard)).filter fun id => (s.obj? id).any (!·.faceDown)
      let choice : DeckSearchChoice := {
        destination := .player player .banished, reveal := false, mayFail := true,
        shuffleAfter := false, searchesDeck := false, banishingPlayer := some ctrl,
        banishedActionPairDamage := if amount == 0 then none else some (src, amount) }
      if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 2 candidates [] false (some choice)]
    let frames : List Frame := match owner, opponents with
      | some player, _ => if opponents.contains player then selection player else []
      | none, [] => []
      | none, [player] => selection player
      | none, _ => [.chooseModal ctrl src false env (opponents.map fun player =>
          .prim (.banishGraveyardActionsForArcane amount (some player)))]
    (s, [], frames)
  | .prepareBanishedAttackAgainstTalent filter talent power =>
    let zone := Zone.player ctrl .banished
    let candidates := (s.zone zone).filter fun id =>
      (s.obj? id).any (!·.faceDown) && (s.objectFace? id).any (cardFaceMatches filter)
    let choice : DeckSearchChoice := {
      destination := zone, reveal := false, mayFail := false, shuffleAfter := false,
      searchesDeck := false, banishedAttackPower := some (src, talent, power) }
    (s, [], if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 1 candidates [] false (some choice)])
  | .banishAttackAndDefendingCards link =>
    let (after, events) := banishManyObjs s ctrl false (attackAndDefendingCards s src link)
    (after, events, [])
  | .banishAllDefendingCards filter link playable =>
    let defenders := (currentDefendingCards s link).filter fun id =>
      filter.all fun valid => matchesPublicCombatCard s valid id
    let (after, events) := banishManyObjs s ctrl false defenders
    (if playable then grantBanishedCardWaivers after ctrl src events else after, events, [])
  | .destroyHitLinkDefenders link =>
    let ids := link.toList.flatMap (fun id => currentDefendingCards s (some id))
    let (after, events) := destroyManyObjsByEffect s ctrl ids
    (after, events, [])
  | .banishTopAndLinkDefender hero link selected =>
    let candidates := link.toList.flatMap (fun id => currentDefendingCards s (some id))
    match hero with
    | none => (s, [], [])
    | some player =>
      if selected.isNone && candidates.length > 1 then
        let choices := candidates.map fun id => Effect.prim (.banishTopAndLinkDefender hero link (some id))
        (s, [], [.chooseModal ctrl src false env choices])
      else
        let defender := selected.filter candidates.contains |>.or (candidates.head?)
        let ids := (s.zone (.player player .deck)).take 1 ++ defender.toList
        let (after, events) := banishManyObjs s ctrl false ids
        (after, events, [])
  | .banishTopForAttackPower losePitch =>
    let (after, events) := banishManyObjs s ctrl false ((s.zone (.player ctrl .deck)).take 1)
    let id := events.findSome? fun
      | .banished _ banished false _ => some banished
      | _ => none
    let power := if losePitch then
      ((id.bind after.objectFace?).bind (·.pitch)).map (fun pitch => -(Int.ofNat pitch))
    else (id.bind after.characteristics).bind (·.basePower)
    let reward := power.toList.map fun amount =>
      Frame.run ctrl src false env [.grant .self_ (.addPower (.const amount)) .thisChainLink]
    (after, events, reward)
  | .banishTopWithPlayPermission filter duration source =>
    let cards := banishedPlayFromDeckCards s ctrl filter source
    let revealUntilMatch := source == .revealThroughMatch
    let deck := Zone.player ctrl .deck
    let (banished, events) := banishManyObjs s ctrl false cards
    let reveals := if revealUntilMatch then revealThroughDeckSelection s ctrl cards else []
    let played := events.filterMap fun
      | .banished _ id false _ =>
        if (banished.objectFace? id).any (cardFaceMatches filter) then some id else none
      | _ => none
    let permissions := played.zipIdx.map fun (id, index) =>
      let timestamp := banished.nextTimestamp + index
      { id := timestamp, source := src, controller := ctrl, target := .obj id
        op := .allowBanishedPlay none, duration
        endAfterTurnOf := if duration == .untilEndOfNextTurn then some (ctrl, s.turn) else none
        timestamp := ⟨timestamp⟩ : ContinuousEffect }
    let allowed := { banished with
      activeEffects := banished.activeEffects ++ permissions,
      nextTimestamp := banished.nextTimestamp + permissions.length }
    (allowed, reveals ++ events, if revealUntilMatch then [.chanceShuffle deck] else [])
  | .shuffleOwnedCardsOnChain filter =>
    let deck := Zone.player ctrl .deck
    let (moved, events) := moveManyObjs s (ownedCombatCardsMatching s ctrl filter) deck .top true
    (moved, events, [.chanceShuffle deck])
  | .putPitchOnTop =>
    let deck := Zone.player ctrl .deck
    let (moved, events) := moveManyObjs s (s.zone (.player ctrl .pitch)) deck .top true
    let count := events.countP fun
      | .moved _ _ _ dst => dst == deck
      | _ => false
    let order := if count < 2 then [] else [.run ctrl src false env [.prim (.orderDeckTop .controller count)]]
    (moved, events, order)
  | .shuffleHandThenDrawFewer player reduction =>
    let target := evalPlayerRef s ctrl player
    let deck := Zone.player target .deck
    let (moved, events) := moveManyObjs s (s.zone (.player target .hand)) deck .top true
    let count := events.countP fun
      | .moved _ _ _ dst => dst == deck
      | _ => false
    (moved, events, [.chanceShuffle deck, effectDrawFrame ctrl src target (count - reduction)])
  | .shuffleHandAndArsenalThenDraw =>
    let deck := Zone.player ctrl .deck
    let held := s.zone (.player ctrl .hand) ++ s.zone (.player ctrl .arsenal)
    let (moved, events) := moveManyObjs s held deck .top true
    let count := events.countP fun
      | .moved _ _ _ dst => dst == deck
      | _ => false
    (moved, events, [.chanceShuffle deck, effectDrawFrame ctrl src ctrl count])
  | .banishTopDeck pref n fd =>
    let target := evalPlayerRef s ctrl pref
    let picked := (s.zone (.player target .deck)).take n
    let (s1, es) := banishManyObjs s ctrl fd picked
    (s1, es, [])
  | .banishFromGraveyard pref f n =>
    let target := evalPlayerRef s ctrl pref
    let matching := (s.faceUpGraveyardContents target).filter fun id =>
      match s.objectFace? id with
      | some face => cardFaceMatches f face
      | none => false
    let (s1, es) := banishManyObjs s target false (matching.take n)
    (s1, es, [])
  | .arenaAttack subtype => (enqueueGeneratedArenaAttack s ctrl src subtype, [], [])
  | .weaponAttack => (s, [], [])

set_option maxHeartbeats 2200000 in
/-- **L4** (bundled preservation for `execPrim`): every primitive preserves `WF`, `OwnerOk`,
`physIds` (I1), `config`, and `playRollback`. -/
theorem execPrim_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (ctrl : PlayerId)
    (src : ObjId) (env : List (VarId × Int)) (p : Prim) :
    (execPrim s ctrl src env p).1.WF ∧
    (execPrim s ctrl src env p).1.OwnerOk ∧
    (execPrim s ctrl src env p).1.physIds.Perm s.physIds ∧
    (execPrim s ctrl src env p).1.config = s.config ∧
    (execPrim s ctrl src env p).1.playRollback = s.playRollback := by
  cases p with
  | flickDagger dagger target offLink outcome =>
    exact flickDagger_inv hwf hok ctrl (evalObjRef src dagger) (daggerFlickRecipient s ctrl target) offLink outcome
  | substituteAttack attack payment =>
    exact resolveAttackSubstitution_inv hwf hok ctrl (evalObjRef src attack) payment
  | banishNamedOpposingGraveyardCards name =>
    cases name with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some name =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · exact banishManyObjs_inv ctrl false (namedOpposingGraveyardCards s ctrl name) hwf hok
  | nameCardForChain name =>
    unfold execPrim; cases name <;> dsimp only
    · split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
          GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | banishThroughFirstOtherName pref =>
    exact banishManyObjs_inv ctrl false (namedBanishPrefix s (evalPlayerRef s ctrl pref) src) hwf hok
  | modifyCardsByName modifier name =>
    cases modifier <;> cases name <;>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
  | gainNamesFromChain => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | restrictNamedCard name scope =>
    cases name with
    | none =>
      unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some _ =>
      cases scope <;> (unfold execPrim; dsimp only; split <;>
        exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
          GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩)
  | drawOnNextAttackActionHit _ | suppressNextAttackActionHit | watchRandomDiscardsForReveal _ =>
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
      GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | crowdRespond _ _ =>
    unfold execPrim
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
      GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | copyHeroUntilNextTurn _ =>
    unfold execPrim
    try dsimp only
    split
    · split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | draw pref n origin =>
    exact finishDrawEffect_inv ctrl src _ hwf hok
  | finishDraw request =>
    exact finishDrawEffect_inv ctrl src request hwf hok
  | attackHitReward reward =>
    cases reward with
    | damageAllAllies hit first =>
      cases hit with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some details =>
        rcases details with ⟨victim, amount⟩
        unfold execPrim
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · exact applyDamageBatch_inv (allyHitDamageBatch s ctrl src victim amount) hwf hok
    | destroyEquipmentWithDefenseCounter _ all =>
      cases all with
      | false => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | true => exact destroyManyObjsByEffect_inv ctrl _ hwf hok
    | destroySourceAndDefendingEquipment chosen =>
      cases chosen with
      | none =>
        unfold execPrim
        try dsimp only
        split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · split
          · exact destroyManyObjsByEffect_inv ctrl [src, id] hwf hok
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | heroGroup effect =>
    cases effect with
    | discardOnNextOpposingDraw =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
    | declarePhysicalDamageThreshold _ _ _ =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    | settleAttackPowerReplacement _ _ _ _ _
    | settleContinuousAttackPowerReplacement _ _ _ _ _ =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    | defeatHero player =>
      let defeated := s.setLife (evalPlayerRef s ctrl player) 0
      have hw : defeated.WF := GameState.WF.congr hwf rfl rfl rfl rfl
      have ho : defeated.OwnerOk := GameState.OwnerOk.congr hok rfl rfl
      have fields := checkHeroDefeat_config_rollback defeated
      exact ⟨checkHeroDefeat_wf hw, checkHeroDefeat_ownerOk ho,
        by
          change (checkHeroDefeat defeated).physIds.Perm s.physIds
          rw [checkHeroDefeat_physIds]
          exact List.Perm.refl _, fields.1, fields.2⟩
    | banishHandForPower minimum remaining losses selected =>
      exact banishHandForPowerStep_inv hwf hok ctrl src env minimum
        (remaining.getD (heroEffectOrder s ctrl)) losses selected
    | redirectNextDamageToSource _ _ =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    | scheduleExtraTurn =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    | raiseNextDamageTo _ =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    | reorderPalaceDeck order =>
      let valid := Zone.valid_eventDeck s.playerCount
      have perm := deckPrefixOrder_perm (s.zone .eventDeck) order
      exact ⟨GameState.wf_reorder hwf valid perm, GameState.ownerOk_reorder hok perm,
        GameState.physIds_reorder valid perm, rfl, rfl⟩
    | shuffleAndFlipPalaceEvent shuffled =>
      cases shuffled
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · exact finishPalaceEventShuffle_inv hwf hok ctrl src
    | equipPalaceEvent accepted =>
      unfold execPrim
      cases palaceEquipmentDestination? s ctrl src with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some destination =>
        cases accepted
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · exact equipPalaceEvent_inv hwf hok ctrl src destination
    | exchangeHeldForDraw recipient => cases recipient <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | banishFromHeroesWithLifeLoss _ banishSourceFaceDown =>
    cases banishSourceFaceDown
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact banishManyObjs_inv ctrl true [src] hwf hok
  | phantasmOperation operation =>
    cases operation with
    | resolve id _ | recheckAttack id => exact destroyByPhantasm_inv hwf hok id
    | negate ref =>
      cases h : evalObjRef src ref with
      | none =>
        unfold execPrim
        try dsimp only
        simp only [h]
        exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id =>
        unfold execPrim
        try dsimp only
        simp only [h]
        exact negatePhantasmLayers_inv hwf hok id
  | arenaAttack subtype =>
    unfold execPrim enqueueGeneratedArenaAttack
    try dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · rename_i queued layer hAdded
        have hw := addObject_wf hwf hAdded
        have ho := addObject_ownerOk hwf hok hAdded
        have hp := addObject_physIds hwf (by rfl) hAdded
        have fields := addObject_transformationFields hAdded
        exact ⟨GameState.WF.congr hw rfl rfl rfl rfl, GameState.OwnerOk.congr ho rfl rfl,
          hp, fields.1, fields.2.1⟩
  | opt _ _ | optValue _ _ | weaponAttack | closeCombatChain
  | adjustExtremeHeroLife _ _ _ | offerArcaneDamageIncrease _ _ _ | createTokenForDefendingCards _
  | eachHeroCreatesToken _ | chooseTokenRepeatedly _ _
  | ampAmount _ _ | chooseTokenToCreate _ _ | retrieveWeapon _ _ _
  | bottomGraveyardCardForEachOtherHero _ | createTokenForLifeDifference _ _
  | clash _ _ _ _ _ =>
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
      List.Perm.refl _, rfl, rfl⟩
  | banishTopDeckForEachHero _ | createTokensForHeroes _ _ | createTokenForChosenOpponent _ _ | cure _ _ | selectCure _ _ =>
    exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | destroySelfAtEndPhase | increasePlayedArcaneDamage _ _ | scalePlayedAttackBasePower _ _ _ =>
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
      GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | choosePermanentsToDestroy filter _ selected _ _ _ =>
    unfold execPrim
    try dsimp only
    split
    · exact destroyManyObjsByEffect_inv ctrl (selected.filter (destructionCandidates s filter).contains) hwf hok
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | chooseOpposingTokens _ _ | chooseOpposingTokensStep _ _ _ _ =>
    unfold execPrim
    try dsimp only
    split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | banishNamedDeckTop pref _ chosen =>
    cases chosen with
    | none =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some name =>
      exact banishManyObjs_inv ctrl false (banishMatchingDeckTop s (evalPlayerRef s ctrl pref) name) hwf hok
  | revealDeckTop effect =>
    cases effect with
    | defendMatchingAndDiscard _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | banishNamedThenSearchAttacker _ =>
      unfold execPrim revealNamedThenSearchAttacker
      try dsimp only
      cases visible : namedAttackerTop? s src with
      | none => simp only [visible]; exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some selection =>
        obtain ⟨player, name, cardId, card⟩ := selection
        simp only [visible]
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · exact banishManyObjs_inv ctrl false [cardId] hwf hok
    | takeFirstMatchThenShuffle filter =>
      exact moveManyObjs_inv (.player ctrl .hand) .top false
        (banishedPlayFromDeckCards s ctrl filter .revealThroughMatch) hwf hok
    | pitchMatching filter =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · rename_i id card he
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i pitched newId events hPitch
          split at hPitch
          · exact ⟨pitchOne_wf hwf hPitch, pitchOne_ownerOk hwf hok hPitch,
              pitchOne_physIds hwf hPitch, pitchOne_config_rollback hPitch⟩
          · cases hPitch
    | pitchAndKeepSource color =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i pitched newId events hPitch
          split at hPitch
          · exact ⟨pitchOne_wf hwf hPitch, pitchOne_ownerOk hwf hok hPitch,
              pitchOne_physIds hwf hPitch, pitchOne_config_rollback hPitch⟩
          · cases hPitch
    | grantAttackKeyword _ _ | grantCombatStats _ _ _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | grantDefenseOrBottom _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | compareAttackPower _ _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | grantNextAttackKeywordOrBottom _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | keepOrBottom _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | putInSoulOrBottom _ _ | putMatchInSoul _ _ _ | takeMatchThenCharge _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | damageAndBanish _ _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | rewardCount _ _ _ | damageTargetThenShuffle _ _ _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | rewardDamageDealt _ | loadArrowAndDestroySource | damageAttackerOrBottom _ _ | banishFromHandOnMatch _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | permitBanishedAction _ _ _ _ =>
    unfold execPrim
    try dsimp only
    split
    · split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | payUsurp rune =>
    unfold execPrim
    try dsimp only
    have hp := destroyManyObjsByEffect_inv ctrl ((usurpChoices s ctrl src).filter (· == rune)) hwf hok
    unfold destroyManyObjsByEffect at hp
    generalize destroyManyObjs s (((usurpChoices s ctrl src).filter (· == rune)).filter
      (fun id => !protectedFromOpposingDestruction s ctrl id)) = payment at hp ⊢
    obtain ⟨paid, events⟩ := payment
    exact ⟨GameState.WF.congr hp.1 rfl rfl rfl rfl,
      GameState.OwnerOk.congr hp.2.1 rfl rfl, hp.2.2⟩
  | resolveFragment _ =>
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
      GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | addCounterToControlledPermanent _ _ _ _ _ _ _ _ | revealTopAndRecoverSameColorItem =>
    exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | galvanize _ =>
    unfold execPrim
    try dsimp only
    split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | finishGalvanize _ chosen =>
    exact destroyManyObjsByEffect_inv ctrl ((galvanizeTargets s ctrl).filter (· == chosen)) hwf hok
  | finishCure scope _ selected =>
    exact destroyManyObjsByEffect_inv ctrl (selectedCureCards s ctrl scope selected) hwf hok
  | openBoosters name =>
    cases name <;> unfold execPrim <;> dsimp only <;> split <;>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
             GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | gainAP _ _ =>
    unfold execPrim
    try dsimp only
    split <;>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | lifeGainEffect instruction =>
    cases instruction with
    | gain pref n =>
      change let next := (gainLifeStep s ctrl src (evalPlayerRef s ctrl pref)
        (clampNonNeg (evalNumExpr s ctrl env n (some src)))).1
        next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧
          next.config = s.config ∧ next.playRollback = s.playRollback
      unfold gainLifeStep
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
          GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
    | installLossReplacement | prohibitThisTurn | applyLossReplacement _ _ _ | applyOpposingLossAndTokens _ _ _ _ _ =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | amp _ _ | gainResource _ _ | gainChi _ _ | recordDieResult _ =>
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
           GameState.OwnerOk.congr hok rfl rfl,
           List.Perm.refl _, rfl, rfl⟩
  | lifeLossEffect instruction =>
    cases instruction with
    | opposingLivingDamageSources _ | payLifeForTokens _ _ | forPhasePermanentCount _ _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | bloodDebt =>
      unfold execPrim
      try dsimp only
      split
      · exact banishManyObjs_inv ctrl false ((s.zone (.player ctrl .deck)).take 1) hwf hok
      · let lost := s.loseLife ctrl 1
        have hw : lost.WF := GameState.WF.congr hwf rfl rfl rfl rfl
        have ho : lost.OwnerOk := GameState.OwnerOk.congr hok rfl rfl
        have fields := checkHeroDefeat_config_rollback lost
        exact ⟨checkHeroDefeat_wf hw, checkHeroDefeat_ownerOk ho,
          by rw [checkHeroDefeat_physIds]; exact List.Perm.refl _, fields.1, fields.2⟩
    | livingCard card amount =>
      unfold execPrim
      try dsimp only
      cases found : livingPermanent? s card with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some result =>
        obtain ⟨_, life⟩ := result
        dsimp only [found]
        let reduce := settleLivingDamage life amount none
        have fields := updateSingleObject_meta s card reduce
        have phys := updateSingleObject_physIds s card (f := reduce) (by intro object; simp [reduce])
        exact ⟨updateSingleObject_wf hwf card reduce,
          updateSingleObject_ownerOk hok card (f := reduce) (by intro object; simp [reduce]),
          by change (updateSingleObject s card reduce).physIds.Perm s.physIds; rw [phys],
          fields.1, fields.2⟩
  | loseLife pref n =>
    unfold execPrim; dsimp only
    let s1 := s.loseLife (evalPlayerRef s ctrl pref)
      (clampNonNeg (evalNumExpr s ctrl env n (some src)))
    have hwf1 : s1.WF := GameState.WF.congr hwf rfl rfl rfl rfl
    have hok1 : s1.OwnerOk := GameState.OwnerOk.congr hok rfl rfl
    have hm := checkHeroDefeat_config_rollback s1
    exact ⟨checkHeroDefeat_wf hwf1, checkHeroDefeat_ownerOk hok1,
           by rw [checkHeroDefeat_physIds]; exact List.Perm.refl _, hm.1, hm.2⟩
  | dealDamage kind pref n preventable =>
    unfold execPrim
    try dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact applyDamageWithPrevention_inv hwf hok (evalPlayerRef s ctrl pref) kind
        (modifiedDamageAmount s src kind (clampNonNeg (evalNumExpr s ctrl env n (some src))))
        (some (ctrl, src)) preventable
  | arcaneDamageToMany instruction =>
    cases instruction with
    | fromHero | fromHeroToLiving | fromActiveAttackAction | pair => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | afterDestroyingDeclaredAuras =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · exact destroyManyObjsByEffect_inv ctrl _ hwf hok
    | runechant target =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
          List.Perm.refl _, rfl, rfl⟩
      · let amount := modifiedDamageAmount s src .arcane 1
        let ready := consumeRunechantPreventionDenials s ctrl amount
        have hw : ready.WF := GameState.WF.congr hwf rfl rfl rfl rfl
        have ho : ready.OwnerOk := GameState.OwnerOk.congr hok rfl rfl
        exact applyDamageWithPrevention_inv hw ho (evalPlayerRef s ctrl target) .arcane amount
          (some (ctrl, src)) (!(s.activeEffects.any (appliesRunechantPreventionDenial ctrl)))
    | opponents | chosenOpponent => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | declaredHeroAndAllies =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    | livingObjects amount targets first =>
      unfold execPrim
      try dsimp only
      split
      · exact applyDamageBatch_inv _ (GameState.WF.congr hwf rfl rfl rfl rfl)
          (GameState.OwnerOk.congr hok rfl rfl)
      · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
          List.Perm.refl _, rfl, rfl⟩
  | dealDamageToLiving kind ref n preventable =>
    unfold execPrim
    try dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · unfold executeSingleLivingDamage
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · exact commitLivingDamage_inv hwf hok _ _ _ _ _ _ _
  | equipEvo slot =>
    unfold execPrim
    try dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · rename_i equipped id events he
      exact equipEvo_inv hwf hok he
  | equipFromGraveyard target =>
    unfold execPrim
    try dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · rename_i source _
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · rename_i zone _
        cases hmove : moveRuleObj s source zone .top false with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some _ =>
          have fields := moveObj_config_rollback hmove
          exact ⟨moveObj_wf hwf hmove, moveObj_ownerOk hwf hok hmove,
            moveObj_physIds hwf hmove, fields.1, fields.2⟩
  | equipmentOperation operation =>
    cases operation with
    | resumeTokenEntry creator token count cranked counters reward goAgain copiedFrom declined =>
      exact resolveTokenEntry_inv hwf hok src creator ctrl token count cranked counters reward goAgain copiedFrom declined
    | resumeExposedFrostbite creator slots declined adjusted remaining =>
      exact resolveExposedFrostbite_inv creator src slots hwf hok declined adjusted remaining
    | returnAllyUntilEndAndDiscard selected =>
      cases selected with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · cases hmove : moveRuleObj s id (.player ctrl .permanent) .top false with
          | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          | some _ =>
            have fields := moveObj_config_rollback hmove
            exact ⟨moveObj_wf hwf hmove, moveObj_ownerOk hwf hok hmove,
              moveObj_physIds hwf hmove, fields.1, fields.2⟩
    | destroySourceIfAttackMissed =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    | chooseRequiredDefender _ _ | clearCountersByEquippedCount _ _ _ _ =>
      exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | requireDefender _ _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
          GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | increaseEvoDefense =>
      exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | drawWithMatchingSubcards _ _ | wardForDeclaredX _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | preparePermanentDamageAbility _ _ _ _ | reduceNextPhysicalPrevention =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    | restoreGraveyardWeapon counter =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i moved id hmove
          have hw := moveObj_wf hwf hmove
          have ho := moveObj_ownerOk hwf hok hmove
          have identity := moveObj_physIds hwf hmove
          have fields := moveObj_config_rollback hmove
          split
          · let add (object : Object) := object.addCounterVal counter 1
            have updated := updateSingleObject_meta moved id add
            have same := updateSingleObject_physIds moved id (f := add) (fun o => o.addCounterVal_kind counter 1)
            exact ⟨updateSingleObject_wf hw id add,
              updateSingleObject_ownerOk ho id (f := add) (fun o => o.addCounterVal_owner counter 1),
              (List.Perm.of_eq same).trans identity, updated.1.trans fields.1, updated.2.trans fields.2⟩
          · exact ⟨hw, ho, identity, fields.1, fields.2⟩
    | recoverCardAtDepth _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | formMechropotent weapon =>
      cases weapon with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some picked =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i after events transformed
          exact formMechropotent_inv hwf hok transformed
    | attachBoostBanishedCard card =>
      cases card with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some material =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · split
          · rename_i after events attached
            exact attachTransformationMaterial_inv hwf hok attached
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | chooseEvoBreakerMaterials _ _ =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | equipEvoBreaker slot materials =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i equipped host baseEvents hequip
          split
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · rename_i attached events hattach
            obtain ⟨hw₁, ho₁, hp₁, hc₁, hr₁⟩ := equipEvo_inv hwf hok hequip
            obtain ⟨hw₂, ho₂, hp₂, hc₂, hr₂⟩ := attachTransformationMaterials_inv host materials hw₁ ho₁ hattach
            exact ⟨hw₂, ho₂, hp₂.trans hp₁, hc₂.trans hc₁, hr₂.trans hr₁⟩
    | destroyEvoMaterial reward selected =>
      cases selected with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some material =>
        cases material with
        | physical _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | token index =>
          unfold execPrim
          try dsimp only
          split
          · let remove (object : Object) : Object := { object with tokenMaterials := object.tokenMaterials.eraseIdx index }
            have fields := updateSingleObject_meta s src remove
            have phys := updateSingleObject_physIds s src (f := remove) (fun _ => rfl)
            exact ⟨updateSingleObject_wf hwf src remove,
              updateSingleObject_ownerOk hok src (f := remove) (fun _ => rfl),
              List.Perm.of_eq phys, fields.1, fields.2⟩
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | equipProto selected =>
      cases selected with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i zone _
          cases hmove : moveRuleObj s id zone .top (s.equipmentEquipsFaceDown id) with
          | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          | some _ =>
            have fields := moveObj_config_rollback hmove
            exact ⟨moveObj_wf hwf hmove, moveObj_ownerOk hwf hok hmove,
              moveObj_physIds hwf hmove, fields.1, fields.2⟩
    | equipFromInventory remaining selected =>
      cases selected with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some option =>
        obtain ⟨id, slot⟩ := option
        unfold execPrim
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · cases hmove : moveRuleObj s id (.player ctrl (inventoryEquipmentZoneKind slot)) .top (s.equipmentEquipsFaceDown id) with
          | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          | some _ =>
            have fields := moveObj_config_rollback hmove
            exact ⟨moveObj_wf hwf hmove, moveObj_ownerOk hwf hok hmove,
              moveObj_physIds hwf hmove, fields.1, fields.2⟩
    | putSourceUnderEvo host =>
      cases host with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · split
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · split
            · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
            · rename_i after events attached
              exact attachTransformationMaterial_inv hwf hok attached
    | createFrostbiteAt placement selected =>
      exact resolveExposedFrostbite_inv ctrl src _ hwf hok
    | takeEquippedEquipment player selected =>
      cases selected with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id =>
        unfold execPrim takeEquippedEquipment
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · split
          · exact equipExistingEquipment_inv _ _ _ _ hwf hok
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | moveModular allowOpponent destination =>
      cases destination with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some selected =>
        obtain ⟨player, slot⟩ := selected
        dsimp only [execPrim, moveModularEquipment]
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · split
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · split
            · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
            · rename_i moved id events hm
              obtain ⟨hw, ho, hp, hc, hr⟩ := applyRuleMove_inv hwf hok hm
              let change := installEquipmentObject player (s.equipmentEquipsFaceDown src)
              have fields := updateSingleObject_meta moved id change
              have phys : (updateSingleObject moved id change).physIds.Perm s.physIds := by
                rw [updateSingleObject_physIds moved id (f := change) (fun _ => rfl)]
                exact hp
              exact ⟨updateSingleObject_wf hw id change,
                updateSingleObject_ownerOk ho id (f := change) (fun _ => rfl), phys,
                fields.1.trans hc, fields.2.trans hr⟩
    | face action =>
      cases action with
      | announceOptionalEquippedTrigger index =>
        unfold execPrim equipmentFaceStep
        try dsimp only
        split
        · split
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
              GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | turnSourceFaceUp =>
        unfold execPrim equipmentFaceStep
        try dsimp only
        split
        · split
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · let expose := fun obj : Object => { obj with faceDown := false }
            have hm := updateSingleObject_meta s src expose
            have hp := updateSingleObject_physIds s src (f := expose) (fun _ => rfl)
            exact ⟨updateSingleObject_wf hwf src expose,
              updateSingleObject_ownerOk hok src (f := expose) (fun _ => rfl),
              by change (updateSingleObject s src expose).physIds.Perm s.physIds; rw [hp], hm.1, hm.2⟩
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | turnTargetFaceUpWithWardReward target token count =>
        unfold execPrim equipmentFaceStep turnTargetEquipmentFaceUp
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i id _
          split
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · split
            · let expose := fun obj : Object => { obj with faceDown := false }
              have hm := updateSingleObject_meta s id expose
              have hp := updateSingleObject_physIds s id (f := expose) (fun _ => rfl)
              exact ⟨updateSingleObject_wf hwf id expose,
                updateSingleObject_ownerOk hok id (f := expose) (fun _ => rfl),
                by change (updateSingleObject s id expose).physIds.Perm s.physIds; rw [hp], hm.1, hm.2⟩
            · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | untapHero pref =>
    let player := evalPlayerRef s ctrl pref
    exact untapOne_inv hwf hok player (s.zone (.player player .hero)).head?
  | untapPermanents pref filter maximum optional =>
    unfold execPrim
    try dsimp only
    split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | untapSelected player filter selected remaining =>
    exact untapOne_inv hwf hok player (if (untapChoices s player filter).contains selected then some selected else none)
  | createCard pref card count destination =>
    unfold execPrim
    try dsimp only
    split
    · let n := clampNonNeg (evalNumExpr s ctrl env count (some src))
      let adjusted := adjustEphemeralCreation s ctrl card n
      obtain ⟨hc, hz, ho, hid, hp, hr, _, _, _⟩ := adjustEphemeralCreation_fields s ctrl card n
      have board := GameState.WF.congr hwf hc ho hz hid
      have owners := GameState.OwnerOk.congr hok ho hz
      obtain ⟨hw, hok', physical, sameCfg, rollback⟩ :=
        createCards_inv ctrl (evalPlayerRef s ctrl pref) src card destination adjusted.2 board owners
      exact ⟨hw, hok', hp ▸ physical, sameCfg.trans hc, rollback.trans hr⟩
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | copyFirstDestroyedDiseasesThisTurn =>
    unfold execPrim
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
      GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | transform effect =>
    cases effect with
    | bindAsEntering filter chosen =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · cases chosen with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some host =>
          try dsimp only
          split
          · let attach := fun object : Object => { object with boundTo := some host }
            have fields := updateSingleObject_meta s src attach
            have physical := updateSingleObject_physIds s src (f := attach) (fun _ => rfl)
            exact ⟨updateSingleObject_wf hwf src attach,
              updateSingleObject_ownerOk hok src (f := attach) (fun _ => rfl),
              by change (updateSingleObject s src attach).physIds.Perm s.physIds; rw [physical],
              fields.1, fields.2⟩
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | traverse fromBack _ _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · let flip := fun object : Object => { object with faceState := if fromBack then .front else .back }
          have fields := updateSingleObject_meta s src flip
          have physical := updateSingleObject_physIds s src (f := flip) (fun _ => rfl)
          exact ⟨updateSingleObject_wf hwf src flip,
            updateSingleObject_ownerOk hok src (f := flip) (fun _ => rfl),
            by change (updateSingleObject s src flip).physIds.Perm s.physIds; rw [physical],
            fields.1, fields.2⟩
    | becomeLivingLegendHero _ chosen =>
      cases chosen with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some _ =>
        exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
          List.Perm.refl _, rfl, rfl⟩
    | animateEquipmentAsAlly counter classType resources =>
      unfold execPrim
      try dsimp only
      split
      · let animate := animateEquipmentObject s.turn counter classType resources
        have fields := updateSingleObject_meta s src animate
        exact ⟨updateSingleObject_wf hwf src animate,
          updateSingleObject_ownerOk hok src (fun _ => rfl),
          by
            change (updateSingleObject s src animate).physIds.Perm s.physIds
            rw [updateSingleObject_physIds s src (f := animate) (fun _ => rfl)], fields.1, fields.2⟩
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | installInventoryDemiHero backFace =>
      unfold execPrim
      try dsimp only
      cases formed : replaceHeroFromInventory s ctrl src backFace with
      | none =>
        exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some result =>
        obtain ⟨installed, events⟩ := result
        exact replaceHeroFromInventory_inv hwf hok formed
    | copyAttackFace _ _ | copyDefendingFace _ | becomeDemiHero _ | returnToBaseHero | returnActivationBanishedPermanent _ =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
    | copyPermanentAsToken filter selected cranked =>
      unfold execPrim copyPermanentTokenStep
      try dsimp only
      cases selected with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some target =>
        cases chosen : tokenCopyFace? s ctrl filter target with
        | none =>
          simp only [chosen]
          exact ⟨hwf, hok, List.Perm.refl _, True.intro, True.intro⟩
        | some result =>
          obtain ⟨token, face⟩ := result
          simp only [chosen]
          split
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · split
            · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
            · split
              · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
              · let count := tokenCreationCount s ctrl token 1 (some ctrl) (some face) - actionCardTokenReduction s src
                exact resolveTokenEntry_inv hwf hok src ctrl ctrl token count (min count (cranked.getD 0))
                  [] none none (copiedFrom := some target)
    | chooseTokens _ _ _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | collectTokenMaterials _ _ _ _ _ =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | selectedToken filter result id remaining =>
      unfold execPrim
      try dsimp only
      cases chosen : performTokenTransformation s ctrl id filter result with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some outcome =>
        obtain ⟨state, top, count, events⟩ := outcome
        exact performTokenTransformation_inv hwf hok chosen
    | targetedToken filter result target _ =>
      unfold execPrim
      try dsimp only
      cases (evalObjRef src target).filter (fun _ => actionCardTokenReduction s src == 0) with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some material =>
        try dsimp only
        cases chosen : performTokenTransformation s ctrl material filter result with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some outcome =>
          obtain ⟨state, host, count, events⟩ := outcome
          exact performTokenTransformation_inv hwf hok chosen
    | awaken target =>
      unfold execPrim
      try dsimp only
      cases (evalObjRef src target).filter (canAwakenFigment s ctrl) with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id =>
        have hm := updateSingleObject_meta s id awakenFigment
        exact ⟨updateSingleObject_wf hwf id _, updateSingleObject_ownerOk hok id (fun _ => rfl),
          by
            change (updateSingleObject s id awakenFigment).physIds.Perm s.physIds
            rw [updateSingleObject_physIds s id (f := awakenFigment) (fun _ => rfl)], hm.1, hm.2⟩
    | construct requirements =>
      unfold execPrim
      try dsimp only
      cases h : performConstructTransformation s ctrl src requirements with
      | none =>
        exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
          List.Perm.refl _, rfl, rfl⟩
      | some outcome =>
        rcases outcome with ⟨transformed, events⟩
        exact performConstructTransformation_inv hwf hok h
    | invocation filter target =>
      unfold execPrim
      try dsimp only
      cases evalObjRef src target with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some material =>
        try dsimp only
        cases chosen : performInvocationTransformation s ctrl src material filter with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some outcome =>
          obtain ⟨state, events⟩ := outcome
          exact performInvocationTransformation_inv hwf hok chosen
  | createToken pref token requested counters reward =>
    let recipient := evalPlayerRef s ctrl pref
    let count := sourceTokenCreationCount s src recipient ctrl token requested - actionCardTokenReduction s src
    unfold execPrim createTokenBatch
    try dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · split
      · exact resolveTokenEntry_inv hwf hok src ctrl recipient token count 0 counters reward none
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | createTokenAmount pref token amount goAgain entryCounter =>
    let recipient := evalPlayerRef s ctrl pref
    let amount := clampNonNeg (evalNumExpr s ctrl env amount (some src))
    let requested := (entryCounter.map (fun _ => 1)).getD amount
    let counters := entryCounter.toList.map (·, amount)
    let count := sourceTokenCreationCount s src recipient ctrl token requested - actionCardTokenReduction s src
    unfold execPrim createTokenBatch
    try dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · split
      · exact resolveTokenEntry_inv hwf hok src ctrl recipient token count 0 counters none goAgain
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | privateCardMove mode =>
    cases mode with
    | revealHandAndArsenal player filter =>
      let owner := evalPlayerRef s ctrl player
      let ids := revealHandAndArsenal s owner filter
      obtain ⟨hw, ho, hp, hc, hr⟩ := destroyManyObjs_inv ids.2.1 hwf hok
      obtain ⟨hw', ho', hp', hc', hr'⟩ := discardManyObjs_inv owner ids.2.2 hw ho
      exact ⟨hw', ho', hp'.trans hp, hc'.trans hc, hr'.trans hr⟩
    | _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | equipWeaponTokens token limit =>
    let count := equippedWeaponTokenCount s ctrl token limit - actionCardTokenReduction s src
    have hm := createTokens_meta ctrl token count s 0 .weapon
    exact ⟨createTokens_wf _ _ _ hwf 0 .weapon, createTokens_ownerOk _ _ _ hwf hok 0 .weapon,
      createTokens_physIds _ _ _ hwf 0 .weapon, hm.1, hm.2⟩
  | declareCardCrank _ =>
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
      List.Perm.refl _, rfl, rfl⟩
  | acquireBanishedItem _ =>
    exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | flickerAura _ _ selected =>
    cases selected with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some id =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · exact banishManyObjs_inv ctrl false [id] hwf hok
  | lockEquipmentActivations target =>
    unfold execPrim
    try dsimp only
    split <;> try exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    split <;> try exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | preventEquipmentDefense selected =>
    cases selected with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some id =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | putCrankPermanent card recipient extra pay =>
    unfold execPrim; dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · cases location : s.locate card with
      | none =>
        cases moveRuleObj s card (.player recipient .permanent) .top false <;>
          exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some origin =>
        cases hm : moveRuleObj s card (.player recipient .permanent) .top false with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some pair =>
          obtain ⟨moved, id⟩ := pair
          let counted := match extra with
            | some kind => updateSingleObject moved id (·.addCounterVal kind 1)
            | none => moved
          have moveMeta := moveObj_config_rollback hm
          have countPreserves : counted.WF ∧ counted.OwnerOk ∧ counted.physIds.Perm moved.physIds ∧
              counted.config = moved.config ∧ counted.playRollback = moved.playRollback := by
            cases extra with
            | none => exact ⟨moveObj_wf hwf hm, moveObj_ownerOk hwf hok hm, List.Perm.refl _, rfl, rfl⟩
            | some kind =>
              let applyCounter := fun object : Object => object.addCounterVal kind 1
              have hmeta := updateSingleObject_meta moved id applyCounter
              exact ⟨updateSingleObject_wf (moveObj_wf hwf hm) id applyCounter,
                updateSingleObject_ownerOk (moveObj_ownerOk hwf hok hm) id (Object.addCounterVal_owner · kind 1),
                by rw [updateSingleObject_physIds moved id (Object.addCounterVal_kind · kind 1)],
                hmeta.1, hmeta.2⟩
          obtain ⟨cw, co, cp, cc, cr⟩ := countPreserves
          let observed := counted.recordHoloAuraEntry (.player recipient .permanent) id (!origin.isArena)
          have hw : observed.WF := GameState.WF.congr cw rfl rfl rfl rfl
          have ho : observed.OwnerOk := GameState.OwnerOk.congr co rfl rfl
          obtain ⟨w, o, p, c, r⟩ := settleCardCrank_inv hw ho recipient id (pay.getD false)
          exact ⟨w, o, p.trans (cp.trans (moveObj_physIds hwf hm)), c.trans (cc.trans moveMeta.1),
            r.trans (cr.trans moveMeta.2)⟩
  | chooseArsenalToTurnFaceUp _ _ selected _ _ _ _ | exposeArsenalDefenseReaction selected =>
    cases selected with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some id =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        all_goals first
          | exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          | let expose (o : Object) := { o with faceDown := false }
            have hm := updateSingleObject_meta s id expose
            have hw := updateSingleObject_wf hwf id expose
            have ho := updateSingleObject_ownerOk hok id (f := expose) (fun _ => rfl)
            exact ⟨GameState.WF.congr hw rfl rfl rfl rfl, GameState.OwnerOk.congr ho rfl rfl,
              by
                change (updateSingleObject s id expose).physIds.Perm s.physIds
                rw [updateSingleObject_physIds s id (f := expose) (fun _ => rfl)],
              hm.1, hm.2⟩
  | finishTokenEntry creator token count cranked counters reward goAgain recipient =>
    exact resolveTokenEntry_inv hwf hok src creator (recipient.getD ctrl) token count (min count cranked) counters reward goAgain
  | treasureIsland _ =>
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
      List.Perm.refl _, rfl, rfl⟩
  | resolveDecay =>
    unfold execPrim
    try dsimp only
    cases livingPermanent? s src with
    | none =>
      exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some living =>
      rcases living with ⟨_, life⟩
      let age (obj : Object) := obj.addDecayCounter life
      have hp := updateSingleObject_physIds s src (f := age) (fun _ => rfl)
      have unchanged := updateSingleObject_meta s src age
      have preserved : (updateSingleObject s src age).physIds.Perm s.physIds := by rw [hp]
      exact ⟨updateSingleObject_wf hwf src age, updateSingleObject_ownerOk hok src (fun _ => rfl),
        preserved, unchanged.1, unchanged.2⟩
  | revealSelfInArsenal =>
    unfold execPrim
    try dsimp only
    split
    · let expose (o : Object) := { o with faceDown := false }
      have h := updateSingleObject_meta s src expose
      refine ⟨updateSingleObject_wf hwf src expose,
        updateSingleObject_ownerOk hok src (f := expose) (fun _ => rfl), ?_, h.1, h.2⟩
      rw [updateSingleObject_physIds s src (f := expose) (fun _ => rfl)]
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | permanentControl instruction =>
    unfold execPrim
    try dsimp only
    cases preparePermanentControl s ctrl src env instruction with
    | proceed => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | changeStack _ receiving target =>
      let transfer := fun object : Object => { object with controller := receiving }
      have fields := updateSingleObject_meta s target transfer
      have unchanged := updateSingleObject_physIds s target (f := transfer) (fun _ => rfl)
      exact ⟨(updateSingleObject_wf hwf target transfer).congr rfl rfl rfl rfl,
        (updateSingleObject_ownerOk hok target (f := transfer) (fun _ => rfl)).congr rfl rfl,
        List.Perm.of_eq unchanged, fields.1, fields.2⟩
    | change giving receiving target stealing success failure =>
      try dsimp only
      cases hm : moveObj s target (permanentControlDestination s receiving target instruction) with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some outcome =>
        obtain ⟨moved, current⟩ := outcome
        try dsimp only
        let transfer := fun object : Object => { object with controller := receiving }
        have fields := moveObj_config_rollback hm
        have unchanged := updateSingleObject_meta moved current transfer
        have wf := updateSingleObject_wf (moveObj_wf hwf hm) current transfer
        have owner := updateSingleObject_ownerOk (moveObj_ownerOk hwf hok hm) current (f := transfer) (fun _ => rfl)
        refine ⟨wf.congr rfl rfl rfl rfl, owner.congr rfl rfl,
          ?_, unchanged.1.trans fields.1, unchanged.2.trans fields.2⟩
        have preserved := moveObj_physIds hwf hm
        change (updateSingleObject moved current transfer).physIds.Perm s.physIds
        rw [updateSingleObject_physIds moved current (f := transfer) (fun _ => rfl)]
        exact preserved
  | freezeChosenCard _ choices _ =>
    cases choices <;> exact
      ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
  | destroyFrozenAlly ref => exact destroyManyObjsByEffect_inv ctrl (frozenAllyTargets s src ref) hwf hok
  | destroy oref =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some oid => exact destroyManyObjsByEffect_inv ctrl [oid] hwf hok
  | banish oref fd =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some oid =>
      try dsimp only
      cases hb : banishOne s oid fd (some ctrl) with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some res =>
        obtain ⟨s1, id1, es1⟩ := res
        try dsimp only
        have hmeta : s1.config = s.config ∧ s1.playRollback = s.playRollback := by
          unfold banishOne at hb
          split at hb
          · rename_i src0 o0 _ _
            dsimp only at hb
            cases hm : moveObj s oid (Zone.player o0.owner .banished) .top fd with
            | none => rw [hm] at hb; cases hb
            | some rm =>
              obtain ⟨sm, idm⟩ := rm
              rw [hm] at hb; simp only [Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl, rfl⟩ := hb
              exact moveObj_config_rollback hm
          · cases hb
        exact ⟨banishOne_wf hwf hb, banishOne_ownerOk hwf hok hb,
               banishOne_physIds hwf hb, hmeta.1, hmeta.2⟩
  | moveCard oref dstRef dpos fd =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some oid =>
      try dsimp only
      split
      · rename_i srcZ o _ _
        cases zoneOfRef o.owner dstRef with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some dstZ =>
          try dsimp only
          split
          · rename_i s1 oid' events hm
            obtain ⟨w, o, phys, config, rollback⟩ := applyRuleMove_inv hwf hok hm
            exact ⟨GameState.WF.congr w rfl rfl rfl rfl, GameState.OwnerOk.congr o rfl rfl,
              phys, config, rollback⟩
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | markHero player =>
    unfold execPrim markPlayer
    try dsimp only
    split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
      GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | transcendSelf =>
    cases h : transcendCard s src with
    | none =>
      unfold execPrim
      try dsimp only
      rw [h]
      exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some result =>
      obtain ⟨after, id, events⟩ := result
      have hi := transcendCard_inv hwf hok h
      unfold execPrim
      try dsimp only
      rw [h]
      exact ⟨GameState.WF.congr hi.1 rfl rfl rfl rfl,
        GameState.OwnerOk.congr hi.2.1 rfl rfl, hi.2.2.1, hi.2.2.2⟩
  | putHandOnDeck _ _ =>
    unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | putCardIntoSoul _ _ _ => exact moveManyObjs_inv _ _ _ _ hwf hok
  | loadEmptyArsenals => exact loadEmptyArsenals_inv (allPlayers s.playerCount) hwf hok
  | heaveToArsenal _ _ =>
    unfold execPrim
    try dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · cases hm : moveObj s src (.player ctrl .arsenal) .top false with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some _ =>
        have hmeta := moveObj_config_rollback hm
        exact ⟨moveObj_wf hwf hm, moveObj_ownerOk hwf hok hm, moveObj_physIds hwf hm, hmeta.1, hmeta.2⟩
  | cycleArsenal pref subtype _ _ =>
    unfold execPrim
    try dsimp only
    let player := evalPlayerRef s ctrl pref
    split
    · split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · rename_i stored _
      cases hc : moveObj s stored (.player player .deck) .bottom false with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some moved =>
        obtain ⟨cycled, bottom⟩ := moved
        try dsimp only
        have hwfc := moveObj_wf hwf hc
        have hokc := moveObj_ownerOk hwf hok hc
        have hpc := moveObj_physIds hwf hc
        have hmc := moveObj_config_rollback hc
        split
        · exact ⟨hwfc, hokc, hpc, hmc.1, hmc.2⟩
        cases cycled.zone (.player player .deck) with
        | nil => exact ⟨hwfc, hokc, hpc, hmc.1, hmc.2⟩
        | cons top _ =>
          try dsimp only
          cases hl : moveObj cycled top (.player player .arsenal) .top false with
          | none => exact ⟨hwfc, hokc, hpc, hmc.1, hmc.2⟩
          | some loadedCard =>
            obtain ⟨loaded, loadedId⟩ := loadedCard
            try dsimp only
            have hwfl := moveObj_wf hwfc hl
            have hokl := moveObj_ownerOk hwfc hokc hl
            have hpl := (moveObj_physIds hwfc hl).trans hpc
            have hml := moveObj_config_rollback hl
            split
            · exact ⟨GameState.WF.congr hwfl rfl rfl rfl rfl, GameState.OwnerOk.congr hokl rfl rfl,
                hpl, hml.1.trans hmc.1, hml.2.trans hmc.2⟩
            · exact ⟨hwfl, hokl, hpl, hml.1.trans hmc.1, hml.2.trans hmc.2⟩
  | putSelectedCardOnDeckBottom pref selection =>
    cases selection with
    | permanent _ | arsenalForDrawAndToken _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | arsenal _ =>
      unfold execPrim; dsimp only
      cases s.zone (.player (evalPlayerRef s ctrl pref) .arsenal) with
      | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | cons aid tail =>
        cases tail with
        | cons _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | nil =>
          try dsimp only
          cases hm : moveObj s aid (.player (evalPlayerRef s ctrl pref) .deck) .bottom false with
          | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          | some _ =>
            have hmeta := moveObj_config_rollback hm
            exact ⟨moveObj_wf hwf hm, moveObj_ownerOk hwf hok hm,
                   moveObj_physIds hwf hm, hmeta.1, hmeta.2⟩
  | wager reference _ opponent =>
    unfold execPrim; dsimp only
    cases wagerAttack? s src reference opponent with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some result =>
      obtain ⟨_, _, _⟩ := result
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
  | awardWager _ _ _ _ _ =>
    unfold execPrim; dsimp only
    split
    · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
    · split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
  | sharpenControlled _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | distributeWeaponCounters _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | clearWeaponCounters _ delayed _ =>
    cases delayed
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
  | sharpen target =>
    unfold execPrim; dsimp only
    cases sharpenTarget s src target with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some id =>
      let subtypes := ((s.characteristics id).map (·.subtypes)).getD []
      let count := 1 + (s.activeEffects.partition (extraSharpenMatches ctrl subtypes)).1.length
      let add := fun obj : Object => obj.addCounterVal .plusOnePower count
      have hm := updateSingleObject_meta s id add
      exact ⟨GameState.WF.congr (updateSingleObject_wf hwf id add) rfl rfl rfl rfl,
        GameState.OwnerOk.congr
          (updateSingleObject_ownerOk hok id (fun obj => Object.addCounterVal_owner obj .plusOnePower count)) rfl rfl,
        by
          change (updateSingleObject s id add).physIds.Perm s.physIds
          rw [updateSingleObject_physIds s id (fun obj => Object.addCounterVal_kind obj .plusOnePower count)],
        hm.1, hm.2⟩
  | addCounter oref k n =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some oid =>
      have hm := updateSingleObject_meta s oid (fun o => o.addCounterVal k (clampNonNeg (evalNumExpr s ctrl env n (some src))))
      exact ⟨updateSingleObject_wf hwf oid _,
             updateSingleObject_ownerOk hok oid (fun o => Object.addCounterVal_owner o k _),
             by rw [updateSingleObject_physIds s oid (fun o => Object.addCounterVal_kind o k _)],
             hm.1, hm.2⟩
  | instructCounters kind operation =>
    cases operation with
    | fromSource target accepted =>
      cases target with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · cases accepted
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · exact moveObjectCounters_inv src id kind 1 hwf hok
    | gather _ | addToDeclared _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | gatherFrom filter donor count =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · exact moveObjectCounters_inv donor src kind _ hwf hok
  | removeCounter oref k n =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some oid =>
      let amount := clampNonNeg (evalNumExpr s ctrl env n (some src))
      have hm := updateSingleObject_meta s oid (fun o => o.removeCounterVal k amount)
      exact ⟨updateSingleObject_wf hwf oid _,
        updateSingleObject_ownerOk hok oid (fun o => Object.removeCounterVal_owner o k _),
        by rw [updateSingleObject_physIds s oid (fun o => Object.removeCounterVal_kind o k _)],
        hm.1, hm.2⟩
  | removeAllCounters oref k =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some oid =>
      have hm := updateSingleObject_meta s oid (fun o => o.clearCounters k)
      exact ⟨updateSingleObject_wf hwf oid _,
             updateSingleObject_ownerOk hok oid (fun o => Object.clearCounters_owner o k),
             by rw [updateSingleObject_physIds s oid (fun o => Object.clearCounters_kind o k)],
             hm.1, hm.2⟩
  | discardRandom pref n =>
    unfold execPrim; dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact discardManyObjs_inv (evalPlayerRef s ctrl pref) _ hwf hok
  | discardInspectedCard owner _ _ _ =>
    exact discardManyObjs_inv owner _ hwf hok
  | revealAndDiscardHand pref _ _ =>
    exact discardManyObjs_inv (evalPlayerRef s ctrl pref) _ hwf hok
  | discardHandPrefix _ _ =>
    exact discardManyObjs_inv ctrl _ hwf hok
  | banishDiscardedThenRevealForDraw discarded _ =>
    exact banishManyObjs_inv ctrl false ((s.zone (.player ctrl .graveyard)).filter (· == discarded)) hwf hok
  | freezeHero _ scope =>
    cases scope <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
      List.Perm.refl _, rfl, rfl⟩
  | freezeObject _ _ unfreeze =>
    cases unfreeze <;>
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
      List.Perm.refl _, rfl, rfl⟩
  | revealTopAttackForPlay limit =>
    obtain ⟨hwf', hok', hphys, hcfg, hrb⟩ := banishManyObjs_inv ctrl false
      (topAttackBelowCost s ctrl (evalNumExpr s ctrl env limit (some src))) hwf hok
    exact ⟨GameState.WF.congr hwf' rfl rfl rfl rfl,
      GameState.OwnerOk.congr hok' rfl rfl, hphys, hcfg, hrb⟩
  | discardHand pref _ =>
    exact discardManyObjs_inv (evalPlayerRef s ctrl pref) _ hwf hok
  | deckTopToGraveyard pref count _ =>
    let player := evalPlayerRef s ctrl pref
    exact moveManyObjs_inv (.player player .graveyard) .top false ((s.zone (.player player .deck)).take count) hwf hok
  | discardChoice pref f n =>
    unfold execPrim; dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact discardManyObjs_inv (evalPlayerRef s ctrl pref) _ hwf hok
  | banishedCardEffect instruction =>
    cases instruction with
    | banishDeckCardFaceDownForPlay _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | returnTappedWithCounter counter card pay => exact returnBanishedTapped_inv hwf hok src counter card pay
    | borrowFromOpponent _ _ =>
      unfold execPrim
      try dsimp only
      split <;> try split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | matchDeckTopInHand pref =>
      exact banishManyObjs_inv ctrl false ((s.zone (.player (evalPlayerRef s ctrl pref) .deck)).take 1) hwf hok
    | revealAttackForPowerLoss _ =>
      exact banishManyObjs_inv ctrl false (banishedPlayFromDeckCards s ctrl .attackAction .revealThroughMatch) hwf hok
    | pitchOrBanishHand _ _ stage =>
      cases stage with
      | offer | select _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | banish => exact banishManyObjs_inv ctrl false (s.zone (.player ctrl .hand)) hwf hok
      | pitch remaining =>
        cases remaining with
        | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | cons id rest =>
          cases hp : pitchOne s ctrl id with
          | none =>
            unfold execPrim
            try dsimp only
            simpa only [hp] using
              (show s.WF ∧ s.OwnerOk ∧ s.physIds.Perm s.physIds ∧ s.config = s.config ∧
                  s.playRollback = s.playRollback from ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩)
          | some pitched =>
            obtain ⟨after, moved, events⟩ := pitched
            have fields := pitchOne_config_rollback hp
            unfold execPrim
            try dsimp only
            simpa only [hp] using
              (show after.WF ∧ after.OwnerOk ∧ after.physIds.Perm s.physIds ∧ after.config = s.config ∧
                  after.playRollback = s.playRollback from
                ⟨pitchOne_wf hwf hp, pitchOne_ownerOk hwf hok hp, pitchOne_physIds hwf hp, fields.1, fields.2⟩)
    | resetItems stage =>
      cases stage with
      | select _ | returnCards _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | banish selected => exact banishManyObjs_inv ctrl false selected hwf hok
    | randomDefenderFromEachLink =>
      exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | randomDefenderFromLink link selected =>
      obtain ⟨hw, ho, hp, hc, hr⟩ := banishManyObjs_inv ctrl false
        (selected.toList.filter (currentDefendingCards s (some link)).contains) hwf hok
      exact ⟨GameState.WF.congr hw rfl rfl rfl rfl, GameState.OwnerOk.congr ho rfl rfl, hp, hc, hr⟩
    | untilAuraLeaves target maximumCost =>
      obtain ⟨hw, ho, hp, hc, hr⟩ := banishManyObjs_inv ctrl false
        ((evalObjRef src target).toList.filter fun id =>
          (s.locate src).any Zone.isArena && (temporaryBanishAuraChoices s ctrl maximumCost).contains id) hwf hok
      exact ⟨GameState.WF.congr hw rfl rfl rfl rfl, GameState.OwnerOk.congr ho rfl rfl, hp, hc, hr⟩
    | searchDeckForSameName _ _ | chooseExactAttackBonus _ _ | moveIntimidatedToGraveyard _ | destroyIntimidated _ | repeatFromEachGraveyard _ _ | bottomWithSource _ | banishPitchedCard _ =>
      exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | grant _ _ _ | allowZonePlay _ _ | allowCostCardsNextActionPhase _ | declarePlayPermission _ => exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
    | concealAll pref =>
      let ids := s.zone (.player (evalPlayerRef s ctrl pref) .banished)
      obtain ⟨hw, ho, hp, hc, hr⟩ := concealCards_inv ids hwf hok
      have hperm : (concealCards s ids).physIds.Perm s.physIds := by rw [hp]
      exact ⟨hw, ho, hperm, hc, hr⟩
    | concealAllAndExchangeLife pref =>
      let ids := s.faceUpBanishedContents (evalPlayerRef s ctrl pref)
      obtain ⟨hw, ho, hp, hc, hr⟩ := concealCards_inv ids hwf hok
      have hperm : (concealCards s ids).physIds.Perm s.physIds := by rw [hp]
      exact ⟨hw, ho, hperm, hc, hr⟩
    | untilPowerOrDefeat minimum =>
      let paid := (banishUntilPower ctrl minimum (s.lifeOf ctrl).toNat s).1
      obtain ⟨hw, ho, hp, hc, hr⟩ := banishUntilPower_inv ctrl minimum (s.lifeOf ctrl).toNat hwf hok
      have metadata := checkHeroDefeat_config_rollback paid
      exact ⟨checkHeroDefeat_wf hw, checkHeroDefeat_ownerOk ho,
        by
          change (checkHeroDefeat paid).physIds.Perm s.physIds
          rw [checkHeroDefeat_physIds]
          exact hp,
        metadata.1.trans hc, metadata.2.trans hr⟩
  | concealCloakedEquipment _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | concealPublicCards instruction =>
    cases instruction with
    | choose _ _ | payUpTo _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | finish choice selected =>
      let ids := selectedPublicConceal s ctrl choice selected
      obtain ⟨hw, ho, hp, hc, hr⟩ := concealCards_inv ids hwf hok
      have hperm : (concealCards s ids).physIds.Perm s.physIds := by rw [hp]
      exact ⟨hw, ho, hperm, hc, hr⟩
  | recoverBanished _ _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | recoverSelectedBanished player oid reward =>
    unfold execPrim
    try dsimp only
    split
    · split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · rename_i moved newId events hm
        exact applyRuleMove_inv hwf hok hm
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | concealSourceInGraveyard =>
    obtain ⟨hw, ho, hp, hc, hr⟩ := concealCards_inv (wateryGraveObject s ctrl src) hwf hok
    have hperm : (concealCards s (wateryGraveObject s ctrl src)).physIds.Perm s.physIds := by rw [hp]
    exact ⟨hw, ho, hperm, hc, hr⟩
  | tapCards instruction =>
    cases instruction with
    | heroSkipNextEndPhaseUntap player =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · rename_i hero _
        obtain ⟨hw, ho, hp, hc, hr⟩ := changeTapStates_inv hwf hok [hero] true
        exact ⟨GameState.WF.congr hw rfl rfl rfl rfl, GameState.OwnerOk.congr ho rfl rfl, hp, hc, hr⟩
    | selected target tapped =>
      exact changeTapStates_inv hwf hok (evalObjRef src target).toList tapped
    | untapThenDestroyAtEnd target =>
      exact changeTapStates_inv hwf hok (evalObjRef src target).toList false
    | supportEnteringAlly _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | controlledPermanents player filter tapped =>
      exact changeTapStates_inv hwf hok (permanentDestructionChoices s (evalPlayerRef s ctrl player) filter) tapped
    | heroesAndAllies player =>
      exact changeTapStates_inv hwf hok (heroesAndAlliesForTap s (player.map (evalPlayerRef s ctrl))) true
    | heroOrPermanent _ _ selected =>
      cases selected with
      | none =>
        unfold execPrim
        try dsimp only
        split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id =>
        unfold execPrim
        try dsimp only
        split
        · obtain ⟨hw, ho, hp, hc, hr⟩ := tapObject_inv hwf hok id
          exact ⟨hw, ho, by rw [hp], hc, hr⟩
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | destroyControlledRunechants _ =>
    exact destroyManyObjsByEffect_inv ctrl (controlledRunechants s ctrl) hwf hok
  | putTopIntoArsenal =>
    exact moveManyObjs_inv (.player ctrl .arsenal) .top true _ hwf hok
  | destroyAllArsenals =>
    exact destroyManyObjsByEffect_inv ctrl ((allPlayers s.playerCount).flatMap fun p => s.zone (.player p .arsenal)) hwf hok
  | destroyRandomArenaItem => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | destroyItemsForDamage pref selected confirmed =>
    unfold execPrim
    try dsimp only
    split
    · exact destroyManyObjsByEffect_inv ctrl _ hwf hok
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | destroyCards pref selection =>
    cases selection with
    | frozenArsenalOrPermanent | weakenEquipment _ _ _ | eachHeroChooses _ | eachHeroDestroys _ _
    | chooseHeroes _ _ _ | collectPermanents _ _ _ _ _ _ | repeatAuraDestruction _ _
    | chooseCostBoundedAuraAndTokens _ _ | ownedAuraForHit _ | replaceFromHand _ _ | onePermanent _ | defendingCard =>
      exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | destroyAuraOfHeroClass class_ selected =>
      cases selected with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id => exact destroyManyObjsByEffect_inv ctrl ((classAuraDestructionChoices s class_).filter (· == id)) hwf hok
    | banDestroyedAuraNames selected =>
      cases selected with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some id =>
        let tokens := permanentDestructionChoices s (evalPlayerRef s ctrl pref) { types := [.token], subtypes := [.aura] }
        obtain ⟨hw, ho, hp, hc, hr⟩ := destroyManyObjsByEffect_inv ctrl (tokens.filter (· == id)) hwf hok
        exact ⟨GameState.WF.congr hw rfl rfl rfl rfl, GameState.OwnerOk.congr ho rfl rfl, hp, hc, hr⟩
    | namedAuraTokensForAttack count selected =>
      let choices := namedAuraDestructionChoices s (evalPlayerRef s ctrl pref) selected
      simp only [execPrim]
      split
      · exact destroyManyObjsByEffect_inv ctrl (choices.1.take count) hwf hok
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | permanentsForAttack filter _ _ _ =>
      obtain ⟨hw, ho, hp, hc, hr⟩ :=
        destroyManyObjsByEffect_inv ctrl (permanentDestructionChoices s (evalPlayerRef s ctrl pref) filter) hwf hok
      exact ⟨GameState.WF.congr hw rfl rfl rfl rfl, GameState.OwnerOk.congr ho rfl rfl, hp, hc, hr⟩
    | declaredAuraTokens => exact destroyManyObjsByEffect_inv ctrl (declaredAuraTokenTargets s src) hwf hok
    | _ => exact destroyManyObjsByEffect_inv ctrl (cardDestructionChoices s (evalPlayerRef s ctrl pref) _) hwf hok
  | banishArsenal pref =>
    exact banishManyObjs_inv ctrl false (s.zone (.player (evalPlayerRef s ctrl pref) .arsenal)) hwf hok
  | returnArsenalToHand pref =>
    let player := evalPlayerRef s ctrl pref
    exact moveManyObjs_inv (.player player .hand) .top false (s.zone (.player player .arsenal)) hwf hok
  | payCounterMaintenance rule =>
    cases rule with
    | destroyControlled counter filter selected =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · split
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · exact destroyManyObjsByEffect_inv ctrl _ hwf hok
    | _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | intimidate pref =>
    unfold execPrim; dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact intimidateHandFront_inv ctrl (evalPlayerRef s ctrl pref) hwf hok
  | intimidateHandFront target => exact intimidateHandFront_inv ctrl target hwf hok
  | chooseDefendingCardMove movement _ =>
    cases movement with
    | returnToHand _ _ _ | joinFrom _ | banishActive | banishBelowChainLinks _ _
    | banishFromHandThenJoin | joinBanishedCards _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | returnAtLinkResolution _ _ =>
      unfold execPrim
      try dsimp only
      repeat' first
        | exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
            List.Perm.refl _, rfl, rfl⟩
        | split
  | returnChosenDefendingCard id includePriorLinks exactLink =>
    unfold execPrim; dsimp only
    cases (defendingReturnLinks s includePriorLinks exactLink).find? (·.defending.contains id) with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some link =>
      try dsimp only
      split
      · cases s.obj? id with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some o =>
          try dsimp only
          cases hm : moveObj s id (.player o.owner .hand) .top false with
          | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          | some res =>
            obtain ⟨s1, id'⟩ := res
            try dsimp only
            have hmeta := moveObj_config_rollback hm
            have hp := moveObj_physIds hwf hm
            exact ⟨GameState.WF.congr (moveObj_wf hwf hm) rfl rfl rfl rfl,
                   GameState.OwnerOk.congr (moveObj_ownerOk hwf hok hm) rfl rfl,
                   hp, hmeta.1, hmeta.2⟩
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | searchDeck => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | putHandArsenal _ _ _ _ | putRequiredHandArsenal _ _ _ _ | loadArrowWithBonus _ =>
    exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | searchDeckToTop _ _ _ _ _ | reload _ | lookTopToBanishedAsInstant _ _ _
  | lookDeckToBanish _ _ _ _ _ | banishSameNameFromDeckTop _ _ =>
    exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | arsenalEffect effect =>
    cases effect with
    | paidFaceUpGoAgain _ =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
    | revealAllForColorToken _ _ _ => exact turnCardsFaceUp_inv hwf hok _
    | loadSelectedForHero instruction player card _ _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i moved id hmove
          exact ⟨moveObj_wf hwf hmove, moveObj_ownerOk hwf hok hmove,
            moveObj_physIds hwf hmove, moveObj_config_rollback hmove⟩
    | scheduleBanishmentLoad card _ =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
    | loadFromBanishment card concealments bonus =>
      unfold execPrim
      try dsimp only
      split
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i moved id hmove
          have fields := moveObj_config_rollback hmove
          have ids := moveObj_physIds hwf hmove
          exact ⟨GameState.WF.congr (moveObj_wf hwf hmove) rfl rfl rfl rfl,
            GameState.OwnerOk.congr (moveObj_ownerOk hwf hok hmove) rfl rfl, ids, fields.1, fields.2⟩
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | banishWithDeckTop who choice =>
      cases choice with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some selection =>
        let owner := evalPlayerRef s ctrl who
        let ids := (s.zone (.player owner .deck)).take 1 ++
          (selection.filter (s.zone (.player owner .arsenal)).contains).toList
        exact banishManyObjs_inv ctrl false ids hwf hok
    | banishUntilLinkMisses _ selected =>
      cases selected with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some card =>
        unfold execPrim
        try dsimp only
        split
        · split
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · split
            · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
            · rename_i moved id hmove
              have fields := moveObj_config_rollback hmove
              have ids := moveObj_physIds hwf hmove
              cases (s.combat.bind CombatChain.activeLink?).filter (fun link => link.attack == some src) <;>
                exact ⟨GameState.WF.congr (moveObj_wf hwf hmove) rfl rfl rfl rfl,
                  GameState.OwnerOk.congr (moveObj_ownerOk hwf hok hmove) rfl rfl,
                  ids, fields.1, fields.2⟩
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | returnFaceUpBanishment _ _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · split
          · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
          · rename_i moved id hmove
            exact ⟨moveObj_wf hwf hmove, moveObj_ownerOk hwf hok hmove,
              moveObj_physIds hwf hmove, moveObj_config_rollback hmove⟩
    | _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | lookAtDeckTop who mode =>
    cases mode with
    | pitchTop filter reward =>
      unfold execPrim executeDeckTopLook
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i pitched current events hPitch
          exact ⟨pitchOne_wf hwf hPitch, pitchOne_ownerOk hwf hok hPitch,
            pitchOne_physIds hwf hPitch, pitchOne_config_rollback hPitch⟩
    | finishPrefixPitch viewed chosen filter reward =>
      unfold execPrim executeDeckTopLook
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · split
        · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        · rename_i pitched current events hPitch
          exact ⟨pitchOne_wf hwf hPitch, pitchOne_ownerOk hwf hok hPitch,
            pitchOne_physIds hwf hPitch, pitchOne_config_rollback hPitch⟩
    | buryPrefix viewed reward =>
      let owner := evalPlayerRef s ctrl who
      cases reward
      exact moveManyObjs_inv (.player owner .graveyard) .top false
        (viewed.filter (s.zone (.player owner .deck)).contains).reverse hwf hok
    | _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | prepareGraveyardPlay instruction =>
    cases instruction with
    | optionallyPlayWithoutBaseResources _ selected =>
      cases selected <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
    | _ =>
      exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
        List.Perm.refl _, rfl, rfl⟩
  | lookAtHand _ _ | lookAtPrivateEquipmentOrArsenal _ | inspectAndBanishFromHand _ _ _
  | inspectAndDiscardFromHand _ _ _ | inspectAndBottomHandCard _ _ _ | putHandCardIntoSoul _ _ _
  | revealActionPairsForArcane _ _ | revealHand _ | revealOpposingHands | revealHandThenMove _ _ _
  | revealHandSubset _ _ _ _ | finishHandReveal _ _ _
  | lookDeckToTopAndBottom _ _ | banishHandToPlayAsInstant _ _ _ | banishHandThenDraw _ _ _
  | putBanishedCardOnDeckTop _ _
  | putGraveyardCardOnDeck _ _ _ _ _ _ _ | recoverGraveyardCard _ _ _ _ | banishHandAttackForPlay _ _
  | putFromAnyGraveyardOnBottom _ _ _ _
  | chooseHeroToFreeze | destroyFrozenArsenal _
  | banishOneArsenal _ _ | destroyOneArsenal _ _ _
  | putDeclaredGraveyardOnDeckTop _ | putHeldCardsOnDeckBottom _ _ _ | eachHeroMovesHeldCard _ _
  | addCounterToAttackWeapon _ _ | removeWeaponCounter _ _ _ _ _
  | taxCardPlaysThisTurn _ _ _ | taxNextDefendingHeroPlay _ _ =>
    unfold execPrim
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
      GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | discountCardPlaysOnLink _ _ _ =>
    unfold execPrim
    try dsimp only
    split <;> exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
      GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | createDistinctTokenCopies _ _ _ | cycleHandOnDeckBottom _ _ | taxOpposingPaymentsThisTurn _
  | putHandOnTop _ _ | orderDeckTop _ _ =>
    exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | preventAllDamageOnce _ _ _ | loseLifeForActionPlays _ _ | tokenForAbilityActivations _ _ =>
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
      GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | randomHandMove _ _ destination _ =>
    cases destination with
    | guessNamedCard _ stage => cases stage <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | lookDeckToArsenal _ _ _ =>
    unfold execPrim; dsimp only; split <;> exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | revealTopToHandIf pref filter _ =>
    let player := evalPlayerRef s ctrl pref
    exact moveManyObjs_inv (.player player .hand) .top false (matchingRevealedDeckTop s player filter) hwf hok
  | revealTopToArenaIf pref filter =>
    let player := evalPlayerRef s ctrl pref
    unfold execPrim; dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact moveManyObjs_inv (.player player .permanent) .top false (matchingRevealedDeckTop s player filter) hwf hok
  | reorderDeckPrefix pref order =>
    unfold execPrim; dsimp only
    split
    · rename_i valid
      have perm := deckPrefixOrder_perm (s.zone (.player (evalPlayerRef s ctrl pref) .deck)) order
        (deckTopMovesToBottom s)
      exact ⟨GameState.wf_reorder hwf valid perm, GameState.ownerOk_reorder hok perm,
        GameState.physIds_reorder valid perm, rfl, rfl⟩
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | banishTopForInstantIf pref filter =>
    let player := evalPlayerRef s ctrl pref
    let ids := (s.zone (.player player .deck)).take 1
    let after := banishManyObjs s ctrl false ids
    obtain ⟨hw, ho, hp, hc, hr⟩ := banishManyObjs_inv ctrl false ids hwf hok
    change (grantInstantBanishPermission after.1 player src filter after.2).WF ∧
      (grantInstantBanishPermission after.1 player src filter after.2).OwnerOk ∧
      (grantInstantBanishPermission after.1 player src filter after.2).physIds.Perm s.physIds ∧
      (grantInstantBanishPermission after.1 player src filter after.2).config = s.config ∧
      (grantInstantBanishPermission after.1 player src filter after.2).playRollback = s.playRollback
    unfold grantInstantBanishPermission
    try dsimp only
    split <;> exact ⟨GameState.WF.congr hw rfl rfl rfl rfl,
      GameState.OwnerOk.congr ho rfl rfl, hp, hc, hr⟩
  | revealTopPairToHand pref first second =>
    let player := evalPlayerRef s ctrl pref
    let ids := matchingRevealedPair s first second (cardsForReveal s ((s.zone (.player player .deck)).take 2))
    exact moveManyObjs_inv (.player player .hand) .top false ids hwf hok
  | putChosenDeckCardsOnBottom pref ids =>
    unfold execPrim; dsimp only
    split
    · rename_i valid
      have perm := deckBottomOrder_perm (s.zone (.player (evalPlayerRef s ctrl pref) .deck)) ids
      exact ⟨GameState.wf_reorder hwf valid perm, GameState.ownerOk_reorder hok perm,
        GameState.physIds_reorder valid perm, rfl, rfl⟩
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | putChosenDeckCardOnTop pref id =>
    unfold execPrim; dsimp only
    split
    · rename_i valid
      have perm := optDeckOrder_perm (s.zone (.player (evalPlayerRef s ctrl pref) .deck)) 0 id
        (!deckTopMovesToBottom s)
      exact ⟨GameState.wf_reorder hwf valid perm, GameState.ownerOk_reorder hok perm,
        GameState.physIds_reorder valid perm, rfl, rfl⟩
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | putHandPermanent _ _ _ _ | putPublicPermanents _ _ _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | installBanishedEventCard card =>
    unfold execPrim; dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact moveManyObjs_inv (.player ctrl .permanent) .top false (banishedEventCard s ctrl card) hwf hok
  | shuffleZone _ _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | shufflePublicCards scope filter =>
    cases scope with
    | selectedFrom _ _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | allControlledPermanents =>
      obtain ⟨hw, ho, hp, hc, hr⟩ :=
        moveManyObjs_inv (.player ctrl .deck) .top true (controlledPermanentsMatching s ctrl filter) hwf hok
      obtain ⟨hw', ho', hp', hc', hr'⟩ := removeNonPhysicalObjects_inv hw ho _
      exact ⟨hw', ho', hp'.trans hp, hc'.trans hc, hr'.trans hr⟩
    | sampleGraveyard remaining selected _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · let candidates := graveyardSampleCandidates s ctrl selected
        let matching := (selected.reverse ++ candidates.take remaining).filter fun id =>
          s.locate id == some (.player ctrl .graveyard) && matchesPublicCombatCard s filter id
        exact moveManyObjs_inv (.player ctrl .deck) .top true matching hwf hok
  | shuffleZoneIntoDeck pref srcRef f maxCount drawSame distinctNames =>
    unfold execPrim; dsimp only
    cases zoneOfRef (evalPlayerRef s ctrl pref) srcRef with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | revealTopToArsenalIf pref _ withAim =>
    unfold execPrim; dsimp only
    cases cardsForReveal s (s.zone (.player (evalPlayerRef s ctrl pref) .deck)) with
    | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | cons topId _ =>
      try dsimp only
      split
      · cases hm : moveObj s topId (.player (evalPlayerRef s ctrl pref) .arsenal) .top (!withAim) with
        | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
        | some res =>
          obtain ⟨s1, id'⟩ := res
          try dsimp only
          have hmeta := moveObj_config_rollback hm
          have movedWF := moveObj_wf hwf hm
          have movedOwner := moveObj_ownerOk hwf hok hm
          have movedPhys := moveObj_physIds hwf hm
          split
          · let aim : Object → Object := (·.addCounterVal .aim 1)
            have hload := updateSingleObject_meta s1 id' aim
            exact ⟨updateSingleObject_wf movedWF id' aim,
              updateSingleObject_ownerOk movedOwner (f := aim) id'
                (fun o => Object.addCounterVal_owner o .aim 1),
              by rw [updateSingleObject_physIds s1 id' (f := aim) (fun o => Object.addCounterVal_kind o .aim 1)]
                 exact movedPhys,
              hload.1.trans hmeta.1, hload.2.trans hmeta.2⟩
          · exact ⟨movedWF, movedOwner, movedPhys, hmeta.1, hmeta.2⟩
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | shieldDamageFromChosenSource _ _ _ choice _ _ =>
    cases choice <;> unfold execPrim <;> dsimp only
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl,
          List.Perm.refl _, rfl, rfl⟩
  | preventDamageAtMost _ _ =>
    exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl, GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | preventNextDamage _ _ _ _ _ _ =>
    unfold execPrim; dsimp only
    split
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
  | preventDamageOnce _ _ _ _ _ chooseHero _ =>
    cases chooseHero <;> unfold execPrim <;> dsimp only
    · split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · exact ⟨GameState.WF.congr hwf rfl rfl rfl rfl,
          GameState.OwnerOk.congr hok rfl rfl, List.Perm.refl _, rfl, rfl⟩
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | charge pref =>
    unfold execPrim; dsimp only
    cases s.zone (.player (evalPlayerRef s ctrl pref) .hand) with
    | nil => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | cons cid _ =>
      try dsimp only
      cases hm : moveObj s cid (soulEntryDestination s cid (evalPlayerRef s ctrl pref)) .bottom false with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some res =>
        obtain ⟨s1, id'⟩ := res
        try dsimp only
        have hmeta := moveObj_config_rollback hm
        have hp := moveObj_physIds hwf hm
        exact ⟨GameState.WF.congr (moveObj_wf hwf hm) rfl rfl rfl rfl,
               GameState.OwnerOk.congr (moveObj_ownerOk hwf hok hm) rfl rfl,
               hp, hmeta.1, hmeta.2⟩
  | banishFromSoul pref n =>
    exact banishManyObjs_inv (evalPlayerRef s ctrl pref) false _ hwf hok
  | banishSoulAndLoseLife pref =>
    exact banishManyObjs_inv (evalPlayerRef s ctrl pref) false _ hwf hok
  | banishChosenSoulCard _ _ | banishChosenGraveyardCard _ _ | banishGraveyardActionsForArcane _ _
  | prepareBanishedAttackAgainstTalent _ _ _ => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | banishCardToPlay ref _ _ _ =>
    exact banishManyObjs_inv ctrl false (evalObjRef src ref).toList hwf hok
  | banishAttackAndDefendingCards _ | banishTopForAttackPower _ =>
    exact banishManyObjs_inv ctrl false _ hwf hok
  | banishAllDefendingCards filter link playable =>
    let defenders := (currentDefendingCards s link).filter fun id =>
      filter.all fun valid => matchesPublicCombatCard s valid id
    obtain ⟨hWf, hOwner, hIds, hConfig, hRollback⟩ := banishManyObjs_inv ctrl false defenders hwf hok
    cases playable
    · exact ⟨hWf, hOwner, hIds, hConfig, hRollback⟩
    · exact ⟨GameState.WF.congr hWf rfl rfl rfl rfl,
        GameState.OwnerOk.congr hOwner rfl rfl, hIds, hConfig, hRollback⟩
  | destroyHitLinkDefenders link =>
    exact destroyManyObjsByEffect_inv ctrl (link.toList.flatMap (fun id => currentDefendingCards s (some id))) hwf hok
  | banishTopAndLinkDefender hero link selected =>
    cases hero with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some player =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      · exact banishManyObjs_inv ctrl false _ hwf hok
  | banishTopWithPlayPermission filter _ source =>
    let ids := banishedPlayFromDeckCards s ctrl filter source
    obtain ⟨hw, ho, hp, hc, hr⟩ := banishManyObjs_inv ctrl false ids hwf hok
    exact ⟨GameState.WF.congr hw rfl rfl rfl rfl,
      GameState.OwnerOk.congr ho rfl rfl, hp, hc, hr⟩
  | chooseSteamCounterRemoval _ | choosePermanentCounterRemoval _ _ _ _ _ _ _ _ | clearCountersWithReward _ _ _ =>
    exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | shuffleHandThenDrawFewer player _ =>
    let target := evalPlayerRef s ctrl player
    exact moveManyObjs_inv (.player target .deck) .top true (s.zone (.player target .hand)) hwf hok
  | shuffleOwnedCardsOnChain _ | putPitchOnTop | shuffleHandAndArsenalThenDraw =>
    exact moveManyObjs_inv (.player ctrl .deck) .top true _ hwf hok
  | moveChosenHeldCards cards destination =>
    cases destination with
    | bottomDeck | bottomDeckThenDraw _ => exact moveManyObjs_inv (.player ctrl .deck) .bottom true cards hwf hok
    | banish => exact banishChosenByOwners_inv cards hwf hok
  | banishTopDeck _ _ fd =>
    exact banishManyObjs_inv ctrl fd _ hwf hok
  | banishFromGraveyard pref f n =>
    exact banishManyObjs_inv (evalPlayerRef s ctrl pref) false _ hwf hok

/-- **L4** (`WF` preservation for `execPrim`): any primitive preserves `WF`. -/
theorem execPrim_wf {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (p : Prim) :
    (execPrim s ctrl src env p).1.WF :=
  (execPrim_inv hwf hok ctrl src env p).1

/-- **L4** (`OwnerOk` preservation for `execPrim`): any primitive preserves `OwnerOk`. -/
theorem execPrim_ownerOk {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (ctrl : PlayerId)
    (src : ObjId) (env : List (VarId × Int)) (p : Prim) :
    (execPrim s ctrl src env p).1.OwnerOk :=
  (execPrim_inv hwf hok ctrl src env p).2.1

/-- **L4** (I1 `physIds` preservation for `execPrim`): any primitive preserves physical cards. -/
theorem execPrim_physIds {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (ctrl : PlayerId)
    (src : ObjId) (env : List (VarId × Int)) (p : Prim) :
    (execPrim s ctrl src env p).1.physIds.Perm s.physIds :=
  (execPrim_inv hwf hok ctrl src env p).2.2.1

/-- `execPrim` preserves `config` and `playRollback`. -/
theorem execPrim_meta {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (ctrl : PlayerId)
    (src : ObjId) (env : List (VarId × Int)) (p : Prim) :
    (execPrim s ctrl src env p).1.config = s.config ∧
    (execPrim s ctrl src env p).1.playRollback = s.playRollback :=
  ⟨(execPrim_inv hwf hok ctrl src env p).2.2.2.1, (execPrim_inv hwf hok ctrl src env p).2.2.2.2⟩

private theorem updateTransformationObject_ttr (s : GameState) (id : ObjId) (f : Object → Object) :
    let s' := updateSingleObject s id f
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  dsimp only
  unfold updateSingleObject
  cases s.objects[id.n]? <;> exact ⟨rfl, rfl, rfl⟩

private theorem putSoulTokenMaterials_ttr (player : PlayerId) (tokens : List CardId) (s : GameState) :
    let after := putSoulTokenMaterials player tokens s
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  induction tokens generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons token tokens ih =>
    have before := createTokens_ttr player token 1 s (zone := .soul)
    obtain ⟨ht, hm, hr⟩ := ih (createTokens s player token 1 (zone := .soul))
    exact ⟨ht.trans before.1, hm.trans before.2.1, hr.trans before.2.2⟩

private theorem formMechropotent_ttr {s after : GameState} {player : PlayerId} {source weapon : ObjId}
    {events : List Event} (h : formMechropotent s player source weapon = some (after, events)) :
    after.turn = s.turn ∧ after.tournament = s.tournament ∧ after.result = s.result := by
  unfold formMechropotent at h
  split at h
  · cases h
  · rename_i materials _
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i entered host move
        have state := congrArg Prod.fst (Option.some.inj h)
        dsimp only at state
        subst after
        let physical := materials ++ singularitySubcards s materials
        have gathered := moveManyObjs_ttr (.player player .soul) .top false physical s
        have moved := moveObj_ttr_core move
        let install := installDemiHero player (s.lifeOf player)
        have installed := updateTransformationObject_ttr entered host install
        let tokens := materials.flatMap fun id => ((s.obj? id).map (·.tokenMaterials)).getD []
        have placed := putSoulTokenMaterials_ttr player tokens (updateSingleObject entered host install)
        exact ⟨placed.1.trans (installed.1.trans (moved.1.trans gathered.1)),
          placed.2.1.trans (installed.2.1.trans (moved.2.1.trans gathered.2.1)),
          placed.2.2.trans (installed.2.2.trans (moved.2.2.trans gathered.2.2))⟩

private theorem attachTransformationMaterial_ttr {s s' : GameState} {material host : ObjId}
    {events : List Event} {keepTokens : Bool}
    (h : attachTransformationMaterial s material host keepTokens = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold attachTransformationMaterial at h
  split at h
  · rename_i object origin hObject hOrigin
    dsimp only at h
    split at h
    · split at h
      · cases h
      · rename_i moved subcard movement
        have hs := congrArg Prod.fst (Option.some.inj h)
        dsimp only at hs
        subst s'
        have ⟨ht, hm, hr⟩ := moveObj_ttr_core movement
        have ⟨ht', hm', hr'⟩ := rehostSubcards_ttr moved (evoSubcardIds moved material subcard) host
        exact ⟨ht'.trans ht, hm'.trans hm, hr'.trans hr⟩
    · let retain := retainTransformationTokens object
      let installed := updateSingleObject s host retain
      have ⟨ht, hm, hr⟩ := updateTransformationObject_ttr s host retain
      split at h
      · have hs := congrArg Prod.fst (Option.some.inj h)
        dsimp only at hs
        subst s'
        let children := (physicalSubcards installed).filter fun id =>
          (installed.obj? id).any (·.subCardOf == some material)
        let rehosted := rehostSubcards installed children host
        have ⟨ht', hm', hr'⟩ := rehostSubcards_ttr installed children host
        have removed : (removeNonPhysObj rehosted material).turn = rehosted.turn ∧
            (removeNonPhysObj rehosted material).tournament = rehosted.tournament ∧
            (removeNonPhysObj rehosted material).result = rehosted.result := by
          unfold removeNonPhysObj
          split <;> first | exact ⟨rfl, rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl, rfl⟩)
        exact ⟨removed.1.trans (ht'.trans ht), removed.2.1.trans (hm'.trans hm),
          removed.2.2.trans (hr'.trans hr)⟩
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i moved subcard hmove
            have hs := congrArg Prod.fst (Option.some.inj h)
            dsimp only at hs
            subst s'
            have ⟨ht₁, hm₁, hr₁⟩ := moveObj_ttr_core hmove
            have ⟨ht₂, hm₂, hr₂⟩ := rehostSubcards_ttr moved (evoSubcardIds moved material subcard) host
            exact ⟨ht₂.trans (ht₁.trans ht), hm₂.trans (hm₁.trans hm), hr₂.trans (hr₁.trans hr)⟩
  · cases h

private theorem attachTransformationMaterials_ttr (host : ObjId) (materials : List ObjId)
    {s s' : GameState} {events : List Event} {keepTokens : Bool}
    (h : attachTransformationMaterials host materials s keepTokens = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  induction materials generalizing s s' events with
  | nil =>
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | cons material materials ih =>
    simp only [attachTransformationMaterials] at h
    obtain ⟨⟨attached, first⟩, hfirst, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨finished, rest⟩, hrest, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ht₁, hm₁, hr₁⟩ := attachTransformationMaterial_ttr hfirst
    obtain ⟨ht₂, hm₂, hr₂⟩ := ih hrest
    exact ⟨ht₂.trans ht₁, hm₂.trans hm₁, hr₂.trans hr₁⟩

private theorem performConstructTransformation_ttr {s s' : GameState} {player : PlayerId} {layer : ObjId}
    {requirements : List (CardFilter × Nat)} {events : List Event}
    (run : performConstructTransformation s player layer requirements = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold performConstructTransformation at run
  obtain ⟨_card, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨info, _, run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  split at run
  · cases run
  · obtain ⟨⟨entered, host⟩, movement, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨attached, transformed⟩, materials, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj run)
    obtain ⟨ht, hc, hr⟩ := moveObj_ttr_core movement
    obtain ⟨ht', hc', hr'⟩ := attachTransformationMaterials_ttr host info.playControlledTargets materials
    exact ⟨ht'.trans ht, hc'.trans hc, hr'.trans hr⟩

private theorem performTokenTransformation_ttr {s s' : GameState} {player : PlayerId} {id newId : ObjId}
    {filter : CardFilter} {result : CardId} {count : Nat} {events : List Event}
    (h : performTokenTransformation s player id filter result = some (s', newId, count, events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold performTokenTransformation at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i added host hadd
      split at h
      · cases h
      · rename_i attached es ha
        have hs := congrArg Prod.fst (Option.some.inj h)
        dsimp only at hs
        subst s'
        let total := tokenCreationCount s player result 1 (some player)
        have ⟨ht₁, hm₁, hr₁⟩ := (addObject_transformationFields hadd).2.2
        have ⟨ht₂, hm₂, hr₂⟩ := attachTransformationMaterial_ttr ha
        have ⟨ht₃, hm₃, hr₃⟩ := createTokens_ttr player result (total - 1) attached
        exact ⟨ht₃.trans (ht₂.trans ht₁), hm₃.trans (hm₂.trans hm₁), hr₃.trans (hr₂.trans hr₁)⟩

private theorem performInvocationTransformation_ttr {s s' : GameState} {player : PlayerId}
    {invocation material : ObjId} {filter : CardFilter} {events : List Event}
    (h : performInvocationTransformation s player invocation material filter = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  unfold performInvocationTransformation at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · rename_i entered host hmove
        split at h
        · cases h
        · rename_i attached es ha
          have hs := congrArg Prod.fst (Option.some.inj h)
          dsimp only at hs
          subst s'
          have ⟨ht, hm, hr⟩ := moveObj_ttr_core hmove
          have ⟨ht', hm', hr'⟩ := attachTransformationMaterial_ttr ha
          exact ⟨ht'.trans ht, hm'.trans hm, hr'.trans hr⟩

set_option maxHeartbeats 1600000 in
/-- `execPrim` preserves `turn` and `tournament`, and never clears a set `result`. -/
theorem execPrim_ttr_core (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (p : Prim) :
    (execPrim s ctrl src env p).1.turn = s.turn ∧
    (execPrim s ctrl src env p).1.tournament = s.tournament ∧
    ((execPrim s ctrl src env p).1.result = none → s.result = none) := by
  cases p with
  | flickDagger dagger target offLink outcome =>
    exact flickDagger_ttr s ctrl (evalObjRef src dagger) (daggerFlickRecipient s ctrl target) offLink outcome
  | substituteAttack attack payment =>
    obtain ⟨turn, tournament, result⟩ :=
      resolveAttackSubstitution_ttr s ctrl (evalObjRef src attack) payment
    exact ⟨turn, tournament, fun h => result.symm.trans h⟩
  | banishNamedOpposingGraveyardCards name =>
    cases name with
    | none => exact ⟨rfl, rfl, id⟩
    | some name =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · obtain ⟨turn, tournament, result⟩ := banishManyObjs_ttr ctrl false (namedOpposingGraveyardCards s ctrl name) s
        exact ⟨turn, tournament, fun hr => result ▸ hr⟩
  | nameCardForChain name =>
    unfold execPrim; cases name <;> dsimp only
    · split <;> exact ⟨rfl, rfl, id⟩
    · split
      · exact ⟨rfl, rfl, id⟩
      · split <;> exact ⟨rfl, rfl, id⟩
  | banishThroughFirstOtherName pref =>
    have h := banishManyObjs_ttr ctrl false (namedBanishPrefix s (evalPlayerRef s ctrl pref) src) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | modifyCardsByName modifier name =>
    cases modifier <;> cases name <;> exact ⟨rfl, rfl, id⟩
  | gainNamesFromChain => exact ⟨rfl, rfl, id⟩
  | restrictNamedCard name scope =>
    cases name with
    | none => unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
    | some _ => cases scope <;> (unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩)
  | recordDieResult _ => exact ⟨rfl, rfl, id⟩
  | gainAP _ _ =>
    unfold execPrim
    try dsimp only
    split <;> exact ⟨rfl, rfl, id⟩
  | copyHeroUntilNextTurn _ =>
    unfold execPrim
    try dsimp only
    split
    · split <;> exact ⟨rfl, rfl, id⟩
    · exact ⟨rfl, rfl, id⟩
  | draw pref n origin =>
    have h := finishDrawEffect_ttr s ctrl src
      { recipient := evalPlayerRef s ctrl pref, count := clampNonNeg (evalNumExpr s ctrl env n (some src)), origin }
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | finishDraw request =>
    have h := finishDrawEffect_ttr s ctrl src request
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | attackHitReward reward =>
    cases reward with
    | damageAllAllies hit first =>
      cases hit with
      | none => exact ⟨rfl, rfl, id⟩
      | some details =>
        rcases details with ⟨victim, amount⟩
        unfold execPrim
        try dsimp only
        split
        · exact ⟨rfl, rfl, id⟩
        · obtain ⟨ht, hm, hr⟩ := applyDamageBatch_ttr (allyHitDamageBatch s ctrl src victim amount) s
          exact ⟨ht, hm, fun empty => hr.symm.trans empty⟩
    | destroyEquipmentWithDefenseCounter _ all =>
      cases all with
      | false => exact ⟨rfl, rfl, id⟩
      | true =>
        obtain ⟨ht, hm, hr⟩ := destroyManyObjsByEffect_ttr ctrl _ s
        exact ⟨ht, hm, fun h => hr.symm.trans h⟩
    | destroySourceAndDefendingEquipment chosen =>
      cases chosen with
      | none =>
        unfold execPrim
        try dsimp only
        split <;> exact ⟨rfl, rfl, fun h => h⟩
      | some id =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨rfl, rfl, fun h => h⟩
        · split
          · obtain ⟨ht, hm, hr⟩ := destroyManyObjsByEffect_ttr ctrl [src, id] s
            exact ⟨ht, hm, fun h => hr.symm.trans h⟩
          · exact ⟨rfl, rfl, fun h => h⟩
    | _ => exact ⟨rfl, rfl, fun h => h⟩
  | heroGroup effect =>
    cases effect with
    | discardOnNextOpposingDraw | declarePhysicalDamageThreshold _ _ _ =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨rfl, rfl, id⟩
    | defeatHero player => exact checkHeroDefeat_ttr_core (s.setLife (evalPlayerRef s ctrl player) 0)
    | banishHandForPower minimum remaining losses selected =>
      exact banishHandForPowerStep_ttr s ctrl src env minimum
        (remaining.getD (heroEffectOrder s ctrl)) losses selected
    | shuffleAndFlipPalaceEvent shuffled =>
      cases shuffled
      · exact ⟨rfl, rfl, id⟩
      · obtain ⟨turn, tournament, outcome⟩ := finishPalaceEventShuffle_ttr s ctrl src
        exact ⟨turn, tournament, fun result => outcome ▸ result⟩
    | equipPalaceEvent accepted =>
      unfold execPrim
      cases palaceEquipmentDestination? s ctrl src with
      | none => exact ⟨rfl, rfl, id⟩
      | some destination =>
        cases accepted
        · exact ⟨rfl, rfl, id⟩
        · obtain ⟨turn, tournament, outcome⟩ := equipPalaceEvent_ttr s ctrl src destination
          exact ⟨turn, tournament, fun result => outcome ▸ result⟩
    | exchangeHeldForDraw recipient => cases recipient <;> exact ⟨rfl, rfl, id⟩
    | _ => exact ⟨rfl, rfl, id⟩
  | banishFromHeroesWithLifeLoss _ banishSourceFaceDown =>
    cases banishSourceFaceDown
    · exact ⟨rfl, rfl, id⟩
    · have h := banishManyObjs_ttr ctrl true [src] s
      exact ⟨h.1, h.2.1, fun result => h.2.2 ▸ result⟩
  | phantasmOperation operation =>
    cases operation with
    | resolve id _ | recheckAttack id =>
      obtain ⟨ht, hc, hr⟩ := destroyByPhantasm_ttr s id
      exact ⟨ht, hc, fun h => hr.symm.trans h⟩
    | negate ref =>
      cases h : evalObjRef src ref with
      | none =>
        unfold execPrim
        try dsimp only
        simp only [h]
        exact ⟨rfl, rfl, id⟩
      | some attack =>
        unfold execPrim
        try dsimp only
        simp only [h, Option.map, Option.getD]
        unfold negatePhantasmLayers
        try dsimp only
        have fields := removeNonPhysicalObjects_ttr s (phantasmLayerIds s attack)
        exact ⟨fields.1, fields.2.1, fun h => fields.2.2.symm.trans h⟩
  | arenaAttack subtype =>
    unfold execPrim enqueueGeneratedArenaAttack
    try dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · split
      · exact ⟨rfl, rfl, id⟩
      · rename_i queued layer hAdded
        have fields := (addObject_transformationFields hAdded).2.2
        exact ⟨fields.1, fields.2.1, fun result => fields.2.2 ▸ result⟩
  | crowdRespond _ _ | drawOnNextAttackActionHit _ | suppressNextAttackActionHit | watchRandomDiscardsForReveal _
  | opt _ _ | optValue _ _ | weaponAttack
  | adjustExtremeHeroLife _ _ _ | offerArcaneDamageIncrease _ _ _ | increasePlayedArcaneDamage _ _ | scalePlayedAttackBasePower _ _ _
  | eachHeroCreatesToken _ | chooseTokenRepeatedly _ _
  | chooseTokenToCreate _ _ | retrieveWeapon _ _ _ | bottomGraveyardCardForEachOtherHero _ | createTokenForLifeDifference _ _
  | closeCombatChain | banishTopDeckForEachHero _ | createTokensForHeroes _ _
  | createTokenForChosenOpponent _ _ | createTokenForDefendingCards _ | gainResource _ _ | gainChi _ _ | cure _ _ | selectCure _ _ | destroySelfAtEndPhase | clash _ _ _ _ _ =>
    exact ⟨rfl, rfl, id⟩
  | lifeGainEffect instruction =>
    cases instruction with
    | gain =>
      unfold execPrim gainLifeStep
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split <;> exact ⟨rfl, rfl, id⟩
    | installLossReplacement | prohibitThisTurn | applyLossReplacement _ _ _ | applyOpposingLossAndTokens _ _ _ _ _ => exact ⟨rfl, rfl, id⟩
  | choosePermanentsToDestroy filter _ selected _ _ _ =>
    unfold execPrim
    try dsimp only
    split
    · obtain ⟨ht, hm, hr⟩ := destroyManyObjsByEffect_ttr ctrl (selected.filter (destructionCandidates s filter).contains) s
      exact ⟨ht, hm, fun h => hr.symm.trans h⟩
    · exact ⟨rfl, rfl, id⟩
  | chooseOpposingTokens _ _ | chooseOpposingTokensStep _ _ _ _ =>
    unfold execPrim
    try dsimp only
    split <;> exact ⟨rfl, rfl, id⟩
  | banishNamedDeckTop pref _ chosen =>
    cases chosen with
    | none =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨rfl, rfl, id⟩
    | some name =>
      have h := banishManyObjs_ttr ctrl false (banishMatchingDeckTop s (evalPlayerRef s ctrl pref) name) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | revealDeckTop effect =>
    cases effect with
    | defendMatchingAndDiscard _ _ => exact ⟨rfl, rfl, id⟩
    | banishNamedThenSearchAttacker _ =>
      unfold execPrim revealNamedThenSearchAttacker
      try dsimp only
      cases visible : namedAttackerTop? s src with
      | none => simp only [visible]; exact ⟨rfl, rfl, id⟩
      | some selection =>
        obtain ⟨player, name, cardId, card⟩ := selection
        simp only [visible]
        split
        · exact ⟨rfl, rfl, id⟩
        · have h := banishManyObjs_ttr ctrl false [cardId] s
          exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
    | takeFirstMatchThenShuffle filter =>
      have moved := moveManyObjs_ttr (.player ctrl .hand) .top false
        (banishedPlayFromDeckCards s ctrl filter .revealThroughMatch) s
      exact ⟨moved.1, moved.2.1, fun hr => moved.2.2.symm.trans hr⟩
    | pitchMatching filter =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · rename_i pitched newId events hPitch
          split at hPitch
          · have h := pitchOne_ttr hPitch
            exact ⟨h.1, h.2.1, fun result => h.2.2 ▸ result⟩
          · cases hPitch
    | pitchAndKeepSource color =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · rename_i pitched newId events hPitch
          split at hPitch
          · have h := pitchOne_ttr hPitch
            exact ⟨h.1, h.2.1, fun result => h.2.2 ▸ result⟩
          · cases hPitch
    | grantAttackKeyword _ _ | grantCombatStats _ _ _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
    | grantDefenseOrBottom _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
    | compareAttackPower _ _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
    | grantNextAttackKeywordOrBottom _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
    | keepOrBottom _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
    | putInSoulOrBottom _ _ | putMatchInSoul _ _ _ | takeMatchThenCharge _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
    | damageAndBanish _ _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
    | rewardCount _ _ _ | damageTargetThenShuffle _ _ _ _ => exact ⟨rfl, rfl, id⟩
    | rewardDamageDealt _ | loadArrowAndDestroySource | damageAttackerOrBottom _ _ | banishFromHandOnMatch _ _ =>
      unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
  | permitBanishedAction _ _ _ _ =>
    unfold execPrim
    try dsimp only
    split
    · split <;> exact ⟨rfl, rfl, id⟩
    · exact ⟨rfl, rfl, id⟩
  | payUsurp rune =>
    have h := destroyManyObjsByEffect_ttr ctrl ((usurpChoices s ctrl src).filter (· == rune)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | resolveFragment _ =>
    exact ⟨rfl, rfl, id⟩
  | addCounterToControlledPermanent _ _ _ _ _ _ _ _ | revealTopAndRecoverSameColorItem =>
    exact ⟨rfl, rfl, id⟩
  | galvanize _ =>
    unfold execPrim
    try dsimp only
    split <;> exact ⟨rfl, rfl, id⟩
  | finishGalvanize _ chosen =>
    have h := destroyManyObjsByEffect_ttr ctrl ((galvanizeTargets s ctrl).filter (· == chosen)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | finishCure scope _ selected =>
    have h := destroyManyObjsByEffect_ttr ctrl (selectedCureCards s ctrl scope selected) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | openBoosters name =>
    cases name <;> unfold execPrim <;> dsimp only <;> split <;> exact ⟨rfl, rfl, id⟩
  | lifeLossEffect instruction =>
    cases instruction with
    | opposingLivingDamageSources _ | payLifeForTokens _ _ | forPhasePermanentCount _ _ _ => exact ⟨rfl, rfl, id⟩
    | bloodDebt =>
      unfold execPrim
      try dsimp only
      split
      · obtain ⟨ht, htn, hr⟩ := banishManyObjs_ttr ctrl false ((s.zone (.player ctrl .deck)).take 1) s
        exact ⟨ht, htn, fun hn => hr.symm.trans hn⟩
      · exact checkHeroDefeat_ttr_core _
    | livingCard card amount =>
      unfold execPrim
      try dsimp only
      cases found : livingPermanent? s card with
      | none => exact ⟨rfl, rfl, id⟩
      | some result =>
        obtain ⟨_, life⟩ := result
        dsimp only [found]
        unfold updateSingleObject
        split <;> exact ⟨rfl, rfl, id⟩
  | loseLife _ _ =>
    exact checkHeroDefeat_ttr_core _
  | dealDamage kind pref n preventable =>
    unfold execPrim
    try dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · exact applyDamageWithPrevention_ttr s (evalPlayerRef s ctrl pref) kind
        (modifiedDamageAmount s src kind (clampNonNeg (evalNumExpr s ctrl env n (some src))))
        (some (ctrl, src)) preventable
  | amp _ _ | ampAmount _ _ => exact ⟨rfl, rfl, id⟩
  | arcaneDamageToMany instruction =>
    cases instruction with
    | afterDestroyingDeclaredAuras =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · obtain ⟨ht, htn, hr⟩ := destroyManyObjsByEffect_ttr ctrl _ s
        exact ⟨ht, htn, fun h => hr.symm.trans h⟩
    | runechant target =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · exact applyDamageWithPrevention_ttr _ (evalPlayerRef s ctrl target) .arcane
          (modifiedDamageAmount s src .arcane 1) (some (ctrl, src)) _
    | livingObjects _ _ _ =>
      unfold execPrim
      try dsimp only
      split
      · obtain ⟨ht, hm, hr⟩ := applyDamageBatch_ttr _ _
        exact ⟨ht, hm, fun h => hr.symm.trans h⟩
      · exact ⟨rfl, rfl, id⟩
    | _ => exact ⟨rfl, rfl, id⟩
  | revealSelfInArsenal =>
    unfold execPrim
    try dsimp only
    split
    · unfold updateSingleObject
      split <;> exact ⟨rfl, rfl, id⟩
    · exact ⟨rfl, rfl, id⟩
  | dealDamageToLiving _ _ _ _ =>
    unfold execPrim
    try dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · split
      · exact ⟨rfl, rfl, id⟩
      · unfold executeSingleLivingDamage
        split
        · exact ⟨rfl, rfl, id⟩
        · obtain ⟨ht, htn, hr⟩ := commitLivingDamage_ttr _ _ _ _ _ _ _ _
          exact ⟨ht, htn, fun empty => hr.symm.trans empty⟩
  | equipEvo slot =>
    unfold execPrim
    try dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · rename_i equipped id events he
      have h := equipEvo_ttr he
      exact ⟨h.1, h.2.1, fun result => h.2.2 ▸ result⟩
  | equipFromGraveyard target =>
    unfold execPrim
    try dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · rename_i source _
      split
      · exact ⟨rfl, rfl, id⟩
      · rename_i zone _
        cases hmove : moveRuleObj s source zone .top false with
        | none => exact ⟨rfl, rfl, id⟩
        | some _ =>
          have fields := moveObj_ttr_core hmove
          exact ⟨fields.1, fields.2.1, fun hr => fields.2.2 ▸ hr⟩
  | equipmentOperation operation =>
    cases operation with
    | resumeTokenEntry creator token count cranked counters reward goAgain copiedFrom declined =>
      exact resolveTokenEntry_ttr s src creator ctrl token count cranked counters reward goAgain copiedFrom declined
    | resumeExposedFrostbite creator slots declined adjusted remaining =>
      have fields := resolveExposedFrostbite_ttr creator src s slots declined adjusted remaining
      exact ⟨fields.1, fields.2.1, fun result => fields.2.2 ▸ result⟩
    | returnAllyUntilEndAndDiscard selected =>
      cases selected with
      | none => exact ⟨rfl, rfl, fun result => result⟩
      | some id =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨rfl, rfl, fun result => result⟩
        · cases hmove : moveRuleObj s id (.player ctrl .permanent) .top false with
          | none => exact ⟨rfl, rfl, fun result => result⟩
          | some _ =>
            have fields := moveObj_ttr_core hmove
            exact ⟨fields.1, fields.2.1, fun result => fields.2.2 ▸ result⟩
    | chooseRequiredDefender _ _ | clearCountersByEquippedCount _ _ _ _ | destroySourceIfAttackMissed =>
      exact ⟨rfl, rfl, id⟩
    | requireDefender _ _ =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨rfl, rfl, id⟩
    | increaseEvoDefense => exact ⟨rfl, rfl, id⟩
    | drawWithMatchingSubcards _ _ | preparePermanentDamageAbility _ _ _ _ | reduceNextPhysicalPrevention
    | wardForDeclaredX _ => exact ⟨rfl, rfl, id⟩
    | restoreGraveyardWeapon counter =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · rename_i moved id hmove
          have fields := moveObj_ttr_core hmove
          split
          · have changeFields := updateTransformationObject_ttr moved id (·.addCounterVal counter 1)
            exact ⟨changeFields.1.trans fields.1, changeFields.2.1.trans fields.2.1,
              fun h => (changeFields.2.2.trans fields.2.2) ▸ h⟩
          · exact ⟨fields.1, fields.2.1, fun h => fields.2.2 ▸ h⟩
    | recoverCardAtDepth _ _ => exact ⟨rfl, rfl, id⟩
    | formMechropotent weapon =>
      cases weapon with
      | none => exact ⟨rfl, rfl, id⟩
      | some picked =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨rfl, rfl, id⟩
        · rename_i after events transformed
          have fields := formMechropotent_ttr transformed
          exact ⟨fields.1, fields.2.1, fun hr => fields.2.2 ▸ hr⟩
    | attachBoostBanishedCard card =>
      cases card with
      | none => exact ⟨rfl, rfl, id⟩
      | some material =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨rfl, rfl, id⟩
        · split
          · rename_i after events attached
            have fields := attachTransformationMaterial_ttr attached
            exact ⟨fields.1, fields.2.1, fun hr => fields.2.2 ▸ hr⟩
          · exact ⟨rfl, rfl, id⟩
    | chooseEvoBreakerMaterials _ _ =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨rfl, rfl, id⟩
    | equipEvoBreaker slot materials =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · rename_i equipped host baseEvents hequip
          split
          · exact ⟨rfl, rfl, id⟩
          · rename_i attached events hattach
            obtain ⟨ht₁, hm₁, hr₁⟩ := equipEvo_ttr hequip
            obtain ⟨ht₂, hm₂, hr₂⟩ := attachTransformationMaterials_ttr host materials hattach
            exact ⟨ht₂.trans ht₁, hm₂.trans hm₁, fun hr => (hr₂.trans hr₁) ▸ hr⟩
    | destroyEvoMaterial reward selected =>
      cases selected with
      | none => exact ⟨rfl, rfl, id⟩
      | some material =>
        cases material with
        | physical _ => exact ⟨rfl, rfl, id⟩
        | token index =>
          unfold execPrim
          try dsimp only
          split
          · let remove (object : Object) : Object := { object with tokenMaterials := object.tokenMaterials.eraseIdx index }
            obtain ⟨ht, hm, hr⟩ := updateTransformationObject_ttr s src remove
            exact ⟨ht, hm, fun result => hr ▸ result⟩
          · exact ⟨rfl, rfl, id⟩
    | equipProto selected =>
      cases selected with
      | none => exact ⟨rfl, rfl, id⟩
      | some id =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨rfl, rfl, fun h => h⟩
        · rename_i zone _
          cases hmove : moveRuleObj s id zone .top (s.equipmentEquipsFaceDown id) with
          | none => exact ⟨rfl, rfl, fun h => h⟩
          | some _ =>
            have fields := moveObj_ttr_core hmove
            exact ⟨fields.1, fields.2.1, fun hr => fields.2.2 ▸ hr⟩
    | equipFromInventory remaining selected =>
      cases selected with
      | none => exact ⟨rfl, rfl, fun h => h⟩
      | some option =>
        obtain ⟨id, slot⟩ := option
        unfold execPrim
        try dsimp only
        split
        · exact ⟨rfl, rfl, fun h => h⟩
        · cases hmove : moveRuleObj s id (.player ctrl (inventoryEquipmentZoneKind slot)) .top (s.equipmentEquipsFaceDown id) with
          | none => exact ⟨rfl, rfl, fun h => h⟩
          | some _ =>
            have fields := moveObj_ttr_core hmove
            exact ⟨fields.1, fields.2.1, fun hr => fields.2.2 ▸ hr⟩
    | putSourceUnderEvo host =>
      cases host with
      | none => exact ⟨rfl, rfl, id⟩
      | some id =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨rfl, rfl, fun h => h⟩
        · split
          · exact ⟨rfl, rfl, fun h => h⟩
          · split
            · exact ⟨rfl, rfl, fun h => h⟩
            · rename_i after events attached
              have fields := attachTransformationMaterial_ttr attached
              exact ⟨fields.1, fields.2.1, fun hr => fields.2.2 ▸ hr⟩
    | createFrostbiteAt placement selected =>
      let choices := exposedFrostbiteChoices s ctrl placement
      have fields := resolveExposedFrostbite_ttr ctrl src s (selectedExposedFrostbiteZones choices placement selected)
      exact ⟨fields.1, fields.2.1, fun result => fields.2.2 ▸ result⟩
    | takeEquippedEquipment player selected =>
      cases selected with
      | none => exact ⟨rfl, rfl, id⟩
      | some id =>
        unfold execPrim takeEquippedEquipment
        try dsimp only
        split
        · exact ⟨rfl, rfl, fun hr => hr⟩
        · split
          · exact equipExistingEquipment_ttr _ _ _ _ s
          · exact ⟨rfl, rfl, fun hr => hr⟩
    | moveModular allowOpponent destination =>
      cases destination with
      | none => exact ⟨rfl, rfl, id⟩
      | some selected =>
        obtain ⟨player, slot⟩ := selected
        dsimp only [execPrim, moveModularEquipment]
        split
        · exact ⟨rfl, rfl, id⟩
        · split
          · exact ⟨rfl, rfl, id⟩
          · split
            · exact ⟨rfl, rfl, id⟩
            · rename_i moved current events hm
              obtain ⟨turn, tournament, result⟩ := applyRuleMove_ttr hm
              unfold updateSingleObject
              split <;> exact ⟨turn, tournament, fun hr => result ▸ hr⟩
    | face action =>
      cases action with
      | announceOptionalEquippedTrigger index =>
        unfold execPrim equipmentFaceStep
        try dsimp only
        split
        · split
          · exact ⟨rfl, rfl, id⟩
          · split <;> exact ⟨rfl, rfl, id⟩
        · exact ⟨rfl, rfl, id⟩
      | turnSourceFaceUp =>
        unfold execPrim equipmentFaceStep
        try dsimp only
        split
        · split
          · exact ⟨rfl, rfl, id⟩
          · unfold updateSingleObject
            split <;> exact ⟨rfl, rfl, id⟩
        · exact ⟨rfl, rfl, id⟩
      | turnTargetFaceUpWithWardReward target token count =>
        unfold execPrim equipmentFaceStep turnTargetEquipmentFaceUp
        try dsimp only
        split
        · exact ⟨rfl, rfl, id⟩
        · split
          · exact ⟨rfl, rfl, id⟩
          · split
            · unfold updateSingleObject
              split <;> exact ⟨rfl, rfl, id⟩
            · exact ⟨rfl, rfl, id⟩
  | untapHero pref =>
    let player := evalPlayerRef s ctrl pref
    exact untapOne_ttr s player (s.zone (.player player .hero)).head?
  | untapPermanents pref filter maximum optional =>
    unfold execPrim
    try dsimp only
    split <;> exact ⟨rfl, rfl, id⟩
  | untapSelected player filter selected remaining =>
    exact untapOne_ttr s player (if (untapChoices s player filter).contains selected then some selected else none)
  | createCard pref card count destination =>
    unfold execPrim
    try dsimp only
    split
    · let n := clampNonNeg (evalNumExpr s ctrl env count (some src))
      let adjusted := adjustEphemeralCreation s ctrl card n
      obtain ⟨_, _, _, _, _, _, ht, hc, hr⟩ := adjustEphemeralCreation_fields s ctrl card n
      obtain ⟨ht', hc', hr'⟩ := createCards_ttr ctrl (evalPlayerRef s ctrl pref) src card destination
        adjusted.2 adjusted.1
      exact ⟨ht'.trans ht, hc'.trans hc, fun noneResult => (hr'.trans hr).symm.trans noneResult⟩
    · exact ⟨rfl, rfl, id⟩
  | copyFirstDestroyedDiseasesThisTurn => exact ⟨rfl, rfl, id⟩
  | transform effect =>
    cases effect with
    | bindAsEntering _ chosen =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · cases chosen with
        | none => exact ⟨rfl, rfl, id⟩
        | some _ =>
          try dsimp only
          split
          · unfold updateSingleObject
            split <;> exact ⟨rfl, rfl, id⟩
          · exact ⟨rfl, rfl, id⟩
    | traverse _ _ _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · unfold updateSingleObject
          split <;> exact ⟨rfl, rfl, id⟩
    | becomeLivingLegendHero _ chosen => cases chosen <;> exact ⟨rfl, rfl, id⟩
    | animateEquipmentAsAlly counter classType resources =>
      unfold execPrim
      try dsimp only
      split
      · obtain ⟨turn, tournament, result⟩ := updateTransformationObject_ttr s src
          (animateEquipmentObject s.turn counter classType resources)
        exact ⟨turn, tournament, fun h => result ▸ h⟩
      · exact ⟨rfl, rfl, id⟩
    | installInventoryDemiHero backFace =>
      unfold execPrim
      try dsimp only
      cases formed : replaceHeroFromInventory s ctrl src backFace with
      | none =>
        exact ⟨rfl, rfl, id⟩
      | some result =>
        obtain ⟨installed, events⟩ := result
        obtain ⟨ht, htn, hr⟩ := replaceHeroFromInventory_ttr formed
        exact ⟨ht, htn, fun none => hr.symm.trans none⟩
    | copyAttackFace _ _ | copyDefendingFace _ | becomeDemiHero _ | returnToBaseHero | returnActivationBanishedPermanent _ => exact ⟨rfl, rfl, id⟩
    | copyPermanentAsToken filter selected cranked =>
      unfold execPrim copyPermanentTokenStep
      try dsimp only
      cases selected with
      | none => exact ⟨rfl, rfl, id⟩
      | some target =>
        cases chosen : tokenCopyFace? s ctrl filter target with
        | none =>
          simp only [chosen]
          exact ⟨True.intro, True.intro, fun h => h⟩
        | some result =>
          obtain ⟨token, face⟩ := result
          simp only [chosen]
          split
          · exact ⟨rfl, rfl, id⟩
          · split
            · exact ⟨rfl, rfl, id⟩
            · split
              · exact ⟨rfl, rfl, id⟩
              · let count := tokenCreationCount s ctrl token 1 (some ctrl) (some face) - actionCardTokenReduction s src
                exact resolveTokenEntry_ttr s src ctrl ctrl token count (min count (cranked.getD 0))
                  [] none none (copiedFrom := some target)
    | chooseTokens _ _ _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · split <;> exact ⟨rfl, rfl, id⟩
    | collectTokenMaterials _ _ _ _ _ =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨rfl, rfl, id⟩
    | selectedToken filter result id remaining =>
      unfold execPrim
      try dsimp only
      cases chosen : performTokenTransformation s ctrl id filter result with
      | none => exact ⟨rfl, rfl, fun h => h⟩
      | some outcome =>
        obtain ⟨state, top, count, events⟩ := outcome
        obtain ⟨ht, htn, hr⟩ := performTokenTransformation_ttr chosen
        exact ⟨ht, htn, fun noneResult => hr ▸ noneResult⟩
    | targetedToken filter result target _ =>
      unfold execPrim
      try dsimp only
      cases (evalObjRef src target).filter (fun _ => actionCardTokenReduction s src == 0) with
      | none => exact ⟨rfl, rfl, id⟩
      | some material =>
        try dsimp only
        cases chosen : performTokenTransformation s ctrl material filter result with
        | none => exact ⟨rfl, rfl, id⟩
        | some outcome =>
          obtain ⟨state, host, count, events⟩ := outcome
          obtain ⟨ht, htn, hr⟩ := performTokenTransformation_ttr chosen
          exact ⟨ht, htn, fun noneResult => hr ▸ noneResult⟩
    | awaken target =>
      unfold execPrim
      try dsimp only
      cases (evalObjRef src target).filter (canAwakenFigment s ctrl) with
      | none => exact ⟨rfl, rfl, id⟩
      | some id =>
        obtain ⟨turn, tournament, result⟩ := updateTransformationObject_ttr s id awakenFigment
        exact ⟨turn, tournament, fun h => result ▸ h⟩
    | construct requirements =>
      unfold execPrim
      try dsimp only
      cases h : performConstructTransformation s ctrl src requirements with
      | none => exact ⟨rfl, rfl, id⟩
      | some outcome =>
        rcases outcome with ⟨transformed, events⟩
        obtain ⟨ht, hc, hr⟩ := performConstructTransformation_ttr h
        exact ⟨ht, hc, fun result => hr.symm.trans result⟩
    | invocation filter target =>
      unfold execPrim
      try dsimp only
      cases evalObjRef src target with
      | none => exact ⟨rfl, rfl, id⟩
      | some material =>
        try dsimp only
        cases chosen : performInvocationTransformation s ctrl src material filter with
        | none => exact ⟨rfl, rfl, id⟩
        | some outcome =>
          obtain ⟨state, events⟩ := outcome
          obtain ⟨ht, htn, hr⟩ := performInvocationTransformation_ttr chosen
          exact ⟨ht, htn, fun noneResult => hr ▸ noneResult⟩
  | createToken pref token requested counters reward =>
    let recipient := evalPlayerRef s ctrl pref
    let count := sourceTokenCreationCount s src recipient ctrl token requested - actionCardTokenReduction s src
    unfold execPrim createTokenBatch
    try dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · split
      · exact resolveTokenEntry_ttr s src ctrl recipient token count 0 counters reward none
      · exact ⟨rfl, rfl, id⟩
  | createTokenAmount pref token amount goAgain entryCounter =>
    let recipient := evalPlayerRef s ctrl pref
    let amount := clampNonNeg (evalNumExpr s ctrl env amount (some src))
    let requested := (entryCounter.map (fun _ => 1)).getD amount
    let counters := entryCounter.toList.map (·, amount)
    let count := sourceTokenCreationCount s src recipient ctrl token requested - actionCardTokenReduction s src
    unfold execPrim createTokenBatch
    try dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · split
      · exact resolveTokenEntry_ttr s src ctrl recipient token count 0 counters none goAgain
      · exact resolveTokenEntry_ttr s src ctrl recipient token count 0 counters none goAgain
      · exact ⟨rfl, rfl, id⟩
  | privateCardMove mode =>
    cases mode with
    | revealHandAndArsenal player filter =>
      let owner := evalPlayerRef s ctrl player
      let ids := revealHandAndArsenal s owner filter
      let destroyed := destroyManyObjs s ids.2.1
      have h := destroyManyObjs_ttr ids.2.1 s
      have h' := discardManyObjs_ttr owner ids.2.2 destroyed.1
      exact ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun hr => (h'.2.2.trans h.2.2).symm.trans hr⟩
    | _ => exact ⟨rfl, rfl, id⟩
  | cycleHandOnDeckBottom _ _ => exact ⟨rfl, rfl, id⟩
  | equipWeaponTokens token limit =>
    have h := createTokens_ttr ctrl token
      (equippedWeaponTokenCount s ctrl token limit - actionCardTokenReduction s src) s 0 .weapon
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | declareCardCrank _ => exact ⟨rfl, rfl, id⟩
  | acquireBanishedItem _ => exact ⟨rfl, rfl, id⟩
  | lockEquipmentActivations target =>
    unfold execPrim
    try dsimp only
    split <;> try exact ⟨rfl, rfl, id⟩
    split <;> try exact ⟨rfl, rfl, id⟩
    split <;> exact ⟨rfl, rfl, id⟩
  | preventEquipmentDefense selected =>
    cases selected with
    | none => exact ⟨rfl, rfl, id⟩
    | some id =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨rfl, rfl, fun empty => empty⟩
  | flickerAura _ _ selected =>
    cases selected with
    | none => exact ⟨rfl, rfl, id⟩
    | some id =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, fun empty => empty⟩
      · obtain ⟨ht, htn, hr⟩ := banishManyObjs_ttr ctrl false [id] s
        exact ⟨ht, htn, fun none => hr.symm.trans none⟩
  | putCrankPermanent card recipient extra pay =>
    unfold execPrim; dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · cases location : s.locate card with
      | none => cases moveRuleObj s card (.player recipient .permanent) .top false <;> exact ⟨rfl, rfl, id⟩
      | some origin =>
        cases hm : moveRuleObj s card (.player recipient .permanent) .top false with
        | none => exact ⟨rfl, rfl, id⟩
        | some pair =>
          obtain ⟨moved, id⟩ := pair
          let counted := match extra with
            | some kind => updateSingleObject moved id (·.addCounterVal kind 1)
            | none => moved
          have countedFields : counted.turn = moved.turn ∧ counted.tournament = moved.tournament ∧
              counted.result = moved.result := by
            cases extra with
            | none => exact ⟨rfl, rfl, rfl⟩
            | some kind =>
              change (updateSingleObject moved id (·.addCounterVal kind 1)).turn = moved.turn ∧
                (updateSingleObject moved id (·.addCounterVal kind 1)).tournament = moved.tournament ∧
                (updateSingleObject moved id (·.addCounterVal kind 1)).result = moved.result
              unfold updateSingleObject
              cases moved.objects[id.n]? <;> exact ⟨rfl, rfl, rfl⟩
          obtain ⟨mt, mn, mr⟩ := moveObj_ttr_core hm
          obtain ⟨ct, cn, cr⟩ := countedFields
          let observed := counted.recordHoloAuraEntry (.player recipient .permanent) id (!origin.isArena)
          obtain ⟨pt, pn, pr⟩ := settleCardCrank_ttr observed recipient id (pay.getD false)
          exact ⟨pt.trans (ct.trans mt), pn.trans (cn.trans mn), fun none => (pr.trans (cr.trans mr)).symm.trans none⟩
  | chooseArsenalToTurnFaceUp _ _ selected _ _ _ _ | exposeArsenalDefenseReaction selected =>
    cases selected with
    | none => exact ⟨rfl, rfl, id⟩
    | some id =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, fun empty => empty⟩
      · split
        all_goals first
          | exact ⟨rfl, rfl, fun empty => empty⟩
          | unfold updateSingleObject
            cases s.objects[id.n]? <;> exact ⟨rfl, rfl, fun empty => empty⟩
  | finishTokenEntry creator token count cranked counters reward goAgain recipient =>
    exact resolveTokenEntry_ttr s src creator (recipient.getD ctrl) token count (min count cranked) counters reward goAgain
  | treasureIsland _ => exact ⟨rfl, rfl, id⟩
  | resolveDecay =>
    unfold execPrim
    try dsimp only
    cases livingPermanent? s src with
    | none =>
      exact ⟨rfl, rfl, id⟩
    | some living =>
      rcases living with ⟨_, life⟩
      try dsimp only
      unfold updateSingleObject
      cases s.objects[src.n]? <;> exact ⟨rfl, rfl, id⟩
  | permanentControl instruction =>
    unfold execPrim
    try dsimp only
    cases preparePermanentControl s ctrl src env instruction with
    | proceed => exact ⟨rfl, rfl, id⟩
    | changeStack _ _ target =>
      cases found : s.objects[target.n]? <;> simp [updateSingleObject, found]
    | change giving receiving target stealing success failure =>
      try dsimp only
      cases hm : moveObj s target (permanentControlDestination s receiving target instruction) with
      | none => exact ⟨rfl, rfl, id⟩
      | some outcome =>
        obtain ⟨moved, current⟩ := outcome
        try dsimp only
        have fields := moveObj_ttr_core hm
        unfold updateSingleObject
        split <;> exact ⟨fields.1, fields.2.1, fun unchanged => fields.2.2 ▸ unchanged⟩
  | freezeChosenCard _ choices _ => cases choices <;> exact ⟨rfl, rfl, id⟩
  | destroyFrozenAlly ref =>
    have h := destroyManyObjsByEffect_ttr ctrl (frozenAllyTargets s src ref) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | destroy oref =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨rfl, rfl, id⟩
    | some oid =>
      have h := destroyManyObjsByEffect_ttr ctrl [oid] s
      exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banish oref fd =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨rfl, rfl, id⟩
    | some oid =>
      try dsimp only
      cases hb : banishOne s oid fd (some ctrl) with
      | none => exact ⟨rfl, rfl, id⟩
      | some res =>
        obtain ⟨s1, _, _⟩ := res; dsimp only
        unfold banishOne at hb; split at hb
        · rename_i src0 o0 _ _
          dsimp only at hb
          cases hm : moveObj s oid (Zone.player o0.owner .banished) .top fd with
          | none => rw [hm] at hb; cases hb
          | some rm =>
            obtain ⟨sm, idm⟩ := rm
            rw [hm] at hb; simp only [Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl, rfl⟩ := hb
            have h := moveObj_ttr_core hm
            exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
        · cases hb
  | moveCard oref dstRef dpos fd =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨rfl, rfl, id⟩
    | some oid =>
      try dsimp only
      split
      · rename_i srcZ o _ _
        cases zoneOfRef o.owner dstRef with
        | none => exact ⟨rfl, rfl, id⟩
        | some dstZ =>
          try dsimp only
          split
          · rename_i s1 oid' events hm
            have h := applyRuleMove_ttr hm
            exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
          · exact ⟨rfl, rfl, id⟩
      · exact ⟨rfl, rfl, id⟩
  | markHero player =>
    unfold execPrim markPlayer
    try dsimp only
    split <;> exact ⟨rfl, rfl, id⟩
  | transcendSelf =>
    cases h : transcendCard s src with
    | none =>
      unfold execPrim
      try dsimp only
      rw [h]
      exact ⟨rfl, rfl, id⟩
    | some result =>
      obtain ⟨after, id, events⟩ := result
      have ht := transcendCard_ttr h
      unfold execPrim
      try dsimp only
      rw [h]
      exact ⟨ht.1, ht.2.1, fun hr => ht.2.2 ▸ hr⟩
  | putHandOnDeck _ _ =>
    unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
  | putCardIntoSoul card includeHand observed =>
    let source := ((evalObjRef src card).filter fun id => (s.obj? id).any fun object =>
      !object.faceDown && observed.all (· == object.concealments)).toList
    let cards := if includeHand then source ++ s.zone (.player ctrl .hand) else source
    obtain ⟨turn, tournament, result⟩ := moveManyObjs_ttr (.player ctrl .soul) .bottom false cards s
    exact ⟨turn, tournament, fun h => result ▸ h⟩
  | loadEmptyArsenals =>
    obtain ⟨turn, tournament, result⟩ := loadEmptyArsenals_ttr (allPlayers s.playerCount) s
    exact ⟨turn, tournament, fun h => result ▸ h⟩
  | heaveToArsenal _ _ =>
    unfold execPrim
    try dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · cases hm : moveObj s src (.player ctrl .arsenal) .top false with
      | none => exact ⟨rfl, rfl, id⟩
      | some _ =>
        obtain ⟨turn, tournament, result⟩ := moveObj_ttr_core hm
        exact ⟨turn, tournament, fun h => result ▸ h⟩
  | cycleArsenal pref subtype _ _ =>
    unfold execPrim
    try dsimp only
    let player := evalPlayerRef s ctrl pref
    split
    · split <;> exact ⟨rfl, rfl, id⟩
    · rename_i stored _
      cases hc : moveObj s stored (.player player .deck) .bottom false with
      | none => exact ⟨rfl, rfl, id⟩
      | some moved =>
        obtain ⟨cycled, bottom⟩ := moved
        try dsimp only
        have hmc := moveObj_ttr_core hc
        split
        · exact ⟨hmc.1, hmc.2.1, fun hr => hmc.2.2 ▸ hr⟩
        cases cycled.zone (.player player .deck) with
        | nil => exact ⟨hmc.1, hmc.2.1, fun hr => hmc.2.2 ▸ hr⟩
        | cons top _ =>
          try dsimp only
          cases hl : moveObj cycled top (.player player .arsenal) .top false with
          | none => exact ⟨hmc.1, hmc.2.1, fun hr => hmc.2.2 ▸ hr⟩
          | some loadedCard =>
            obtain ⟨loaded, loadedId⟩ := loadedCard
            try dsimp only
            have hml := moveObj_ttr_core hl
            split <;>
              exact ⟨hml.1.trans hmc.1, hml.2.1.trans hmc.2.1, fun hr => hmc.2.2 ▸ hml.2.2 ▸ hr⟩
  | putSelectedCardOnDeckBottom pref selection =>
    cases selection with
    | permanent _ | arsenalForDrawAndToken _ => exact ⟨rfl, rfl, id⟩
    | arsenal _ =>
      unfold execPrim; dsimp only
      cases s.zone (.player (evalPlayerRef s ctrl pref) .arsenal) with
      | nil => exact ⟨rfl, rfl, id⟩
      | cons aid tail =>
        cases tail with
        | cons _ _ => exact ⟨rfl, rfl, id⟩
        | nil =>
          try dsimp only
          cases hm : moveObj s aid (.player (evalPlayerRef s ctrl pref) .deck) .bottom false with
          | none => exact ⟨rfl, rfl, id⟩
          | some _ =>
            have h := moveObj_ttr_core hm
            exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | wager reference _ opponent =>
    unfold execPrim; dsimp only
    cases wagerAttack? s src reference opponent with
    | none => exact ⟨rfl, rfl, id⟩
    | some result =>
      obtain ⟨_, _, _⟩ := result
      exact ⟨rfl, rfl, id⟩
  | awardWager _ _ _ _ _ =>
    unfold execPrim; dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · split <;> exact ⟨rfl, rfl, id⟩
  | sharpenControlled _ => exact ⟨rfl, rfl, id⟩
  | distributeWeaponCounters _ _ => exact ⟨rfl, rfl, id⟩
  | clearWeaponCounters _ delayed _ =>
    cases delayed <;> exact ⟨rfl, rfl, id⟩
  | sharpen target =>
    unfold execPrim; dsimp only
    cases sharpenTarget s src target with
    | none => exact ⟨rfl, rfl, id⟩
    | some id =>
      dsimp only [registerDelayedEffect]; unfold updateSingleObject
      cases s.objects[id.n]? <;> exact ⟨rfl, rfl, fun unchanged => unchanged⟩
  | addCounter oref _ _ =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨rfl, rfl, id⟩
    | some oid =>
      dsimp only; unfold updateSingleObject
      cases s.objects[oid.n]? <;> exact ⟨rfl, rfl, id⟩
  | instructCounters kind operation =>
    have preserved (donor recipient : ObjId) (count : Nat) :
        let next := (moveObjectCounters s donor recipient kind count).1
        next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
      unfold moveObjectCounters
      have first := updateTransformationObject_ttr s donor (·.removeCounterVal kind count)
      have second := updateTransformationObject_ttr (updateSingleObject s donor (·.removeCounterVal kind count))
        recipient (·.addCounterVal kind count)
      exact ⟨second.1.trans first.1, second.2.1.trans first.2.1, fun h => (second.2.2.trans first.2.2).symm.trans h⟩
    cases operation with
    | fromSource target accepted =>
      cases target with
      | none => exact ⟨rfl, rfl, id⟩
      | some recipient =>
        unfold execPrim
        try dsimp only
        split
        · exact ⟨rfl, rfl, id⟩
        · cases accepted
          · exact ⟨rfl, rfl, id⟩
          · exact preserved src recipient 1
    | gather _ | addToDeclared _ => exact ⟨rfl, rfl, id⟩
    | gatherFrom filter donor count =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · exact preserved donor src _
  | removeCounter oref _ _ | removeAllCounters oref _ =>
    unfold execPrim; dsimp only
    cases evalObjRef src oref with
    | none => exact ⟨rfl, rfl, id⟩
    | some oid =>
      dsimp only; unfold updateSingleObject
      cases s.objects[oid.n]? <;> exact ⟨rfl, rfl, id⟩
  | discardRandom pref n =>
    unfold execPrim; dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · have h := discardManyObjs_ttr (evalPlayerRef s ctrl pref)
        ((s.zone (.player (evalPlayerRef s ctrl pref) .hand)).take
          (clampNonNeg (evalNumExpr s ctrl env n (some src)))) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | discardInspectedCard owner card _ _ =>
    have h := discardManyObjs_ttr owner (((s.zone (.player owner .hand)).filter (· == card)).take 1) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | revealAndDiscardHand pref filter _ =>
    let player := evalPlayerRef s ctrl pref
    have h := discardManyObjs_ttr player
      ((cardsForReveal s (s.zone (.player player .hand))).filter fun id =>
        (s.revealedObjectFace? id).any (cardFaceMatches filter)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | discardHandPrefix cnt _ =>
    have h := discardManyObjs_ttr ctrl ((s.zone (.player ctrl .hand)).take cnt) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banishDiscardedThenRevealForDraw discarded _ =>
    have h := banishManyObjs_ttr ctrl false ((s.zone (.player ctrl .graveyard)).filter (· == discarded)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | revealTopAttackForPlay limit =>
    have h := banishManyObjs_ttr ctrl false
      (topAttackBelowCost s ctrl (evalNumExpr s ctrl env limit (some src))) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | discardHand pref _ =>
    let player := evalPlayerRef s ctrl pref
    have h := discardManyObjs_ttr player (s.zone (.player player .hand)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | deckTopToGraveyard pref count _ =>
    let player := evalPlayerRef s ctrl pref
    have h := moveManyObjs_ttr (.player player .graveyard) .top false ((s.zone (.player player .deck)).take count) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | discardChoice pref f n =>
    unfold execPrim; dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    ·
      have h := discardManyObjs_ttr (evalPlayerRef s ctrl pref)
        (((s.zone (.player (evalPlayerRef s ctrl pref) .hand)).filter fun id =>
            match s.objectFace? id with | some face => cardFaceMatches f face | none => false).take
          (clampNonNeg (evalNumExpr s ctrl env n (some src)))) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banishedCardEffect instruction =>
    cases instruction with
    | banishDeckCardFaceDownForPlay _ => exact ⟨rfl, rfl, id⟩
    | returnTappedWithCounter counter card pay =>
      obtain ⟨t, c, r⟩ := returnBanishedTapped_ttr s src counter card pay
      exact ⟨t, c, fun unchanged => r ▸ unchanged⟩
    | pitchOrBanishHand _ _ stage =>
      cases stage with
      | offer | select _ => exact ⟨rfl, rfl, id⟩
      | banish =>
        let h := banishManyObjs_ttr ctrl false (s.zone (.player ctrl .hand)) s
        exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
      | pitch remaining =>
        cases remaining with
        | nil => exact ⟨rfl, rfl, id⟩
        | cons id rest =>
          unfold execPrim
          try dsimp only
          cases hp : pitchOne s ctrl id with
          | none => exact ⟨rfl, rfl, fun h => h⟩
          | some pitched =>
            obtain ⟨after, moved, events⟩ := pitched
            obtain ⟨ht, htn, hr⟩ := pitchOne_ttr hp
            exact ⟨ht, htn, fun h => hr.symm.trans h⟩
    | resetItems stage =>
      cases stage with
      | select _ | returnCards _ => exact ⟨rfl, rfl, id⟩
      | banish selected =>
        let h := banishManyObjs_ttr ctrl false selected s
        exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
    | randomDefenderFromEachLink => exact ⟨rfl, rfl, id⟩
    | randomDefenderFromLink link selected =>
      have h := banishManyObjs_ttr ctrl false
        (selected.toList.filter (currentDefendingCards s (some link)).contains) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
    | untilAuraLeaves target maximumCost =>
      have h := banishManyObjs_ttr ctrl false
        ((evalObjRef src target).toList.filter fun id =>
          (s.locate src).any Zone.isArena && (temporaryBanishAuraChoices s ctrl maximumCost).contains id) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
    | revealAttackForPowerLoss _ =>
      have preserved := banishManyObjs_ttr ctrl false
        (banishedPlayFromDeckCards s ctrl .attackAction .revealThroughMatch) s
      exact ⟨preserved.1, preserved.2.1, fun hr => preserved.2.2.symm.trans hr⟩
    | searchDeckForSameName _ _ | chooseExactAttackBonus _ _ | moveIntimidatedToGraveyard _ | destroyIntimidated _ | repeatFromEachGraveyard _ _ | bottomWithSource _ | banishPitchedCard _ =>
      exact ⟨rfl, rfl, id⟩
    | grant _ _ _ | allowZonePlay _ _ | allowCostCardsNextActionPhase _ | declarePlayPermission _ => exact ⟨rfl, rfl, id⟩
    | matchDeckTopInHand pref =>
      have h := banishManyObjs_ttr ctrl false ((s.zone (.player (evalPlayerRef s ctrl pref) .deck)).take 1) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
    | borrowFromOpponent _ _ =>
      unfold execPrim
      try dsimp only
      split <;> try split <;> exact ⟨rfl, rfl, id⟩
    | concealAll pref =>
      obtain ⟨ht, htn, hr⟩ := concealCards_ttr (s.zone (.player (evalPlayerRef s ctrl pref) .banished)) s
      exact ⟨ht, htn, fun h => hr.symm.trans h⟩
    | concealAllAndExchangeLife pref =>
      obtain ⟨ht, htn, hr⟩ := concealCards_ttr (s.faceUpBanishedContents (evalPlayerRef s ctrl pref)) s
      exact ⟨ht, htn, fun h => hr.symm.trans h⟩
    | untilPowerOrDefeat minimum =>
      let paid := (banishUntilPower ctrl minimum (s.lifeOf ctrl).toNat s).1
      have settled := banishUntilPower_ttr ctrl minimum (s.lifeOf ctrl).toNat s
      have defeat := checkHeroDefeat_ttr_core paid
      exact ⟨defeat.1.trans settled.1, defeat.2.1.trans settled.2.1,
        fun hn => settled.2.2 ▸ defeat.2.2 hn⟩
  | concealCloakedEquipment _ => exact ⟨rfl, rfl, id⟩
  | concealPublicCards instruction =>
    cases instruction with
    | choose _ _ | payUpTo _ _ => exact ⟨rfl, rfl, id⟩
    | finish choice selected =>
      obtain ⟨ht, htn, hr⟩ := concealCards_ttr (selectedPublicConceal s ctrl choice selected) s
      exact ⟨ht, htn, fun h => hr.symm.trans h⟩
  | recoverBanished _ _ _ => exact ⟨rfl, rfl, id⟩
  | recoverSelectedBanished player oid reward =>
    unfold execPrim
    try dsimp only
    split
    · split
      · exact ⟨rfl, rfl, id⟩
      · rename_i moved newId events hm
        have fields := applyRuleMove_ttr hm
        exact ⟨fields.1, fields.2.1, fun result => fields.2.2 ▸ result⟩
    · exact ⟨rfl, rfl, id⟩
  | concealSourceInGraveyard =>
    obtain ⟨ht, htn, hr⟩ := concealCards_ttr (wateryGraveObject s ctrl src) s
    exact ⟨ht, htn, fun h => hr.symm.trans h⟩
  | tapCards instruction =>
    cases instruction with
    | heroSkipNextEndPhaseUntap player =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · rename_i hero _
        have h := changeTapStates_ttr s [hero] true
        exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
    | selected target tapped =>
      obtain ⟨ht, htn, hr⟩ := changeTapStates_ttr s (evalObjRef src target).toList tapped
      exact ⟨ht, htn, fun noneResult => hr.symm.trans noneResult⟩
    | untapThenDestroyAtEnd target =>
      obtain ⟨ht, htn, hr⟩ := changeTapStates_ttr s (evalObjRef src target).toList false
      exact ⟨ht, htn, fun noneResult => hr.symm.trans noneResult⟩
    | supportEnteringAlly _ _ => exact ⟨rfl, rfl, id⟩
    | controlledPermanents player filter tapped =>
      obtain ⟨turn, tournament, result⟩ := changeTapStates_ttr s
        (permanentDestructionChoices s (evalPlayerRef s ctrl player) filter) tapped
      exact ⟨turn, tournament, fun noneResult => result.symm.trans noneResult⟩
    | heroesAndAllies player =>
      obtain ⟨ht, htn, hr⟩ := changeTapStates_ttr s
        (heroesAndAlliesForTap s (player.map (evalPlayerRef s ctrl))) true
      exact ⟨ht, htn, fun noneResult => hr.symm.trans noneResult⟩
    | heroOrPermanent _ _ selected =>
      cases selected with
      | none =>
        unfold execPrim
        try dsimp only
        split <;> exact ⟨rfl, rfl, id⟩
      | some card =>
        unfold execPrim
        try dsimp only
        split
        · unfold tapObject updateSingleObject
          cases s.objects[card.n]? <;> exact ⟨rfl, rfl, id⟩
        · exact ⟨rfl, rfl, id⟩
  | destroyControlledRunechants _ =>
    have h := destroyManyObjsByEffect_ttr ctrl (controlledRunechants s ctrl) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | putTopIntoArsenal =>
    have h := moveManyObjs_ttr (.player ctrl .arsenal) .top true
      ((s.zone (.player ctrl .deck)).take (if s.hasArsenalSpace ctrl then 1 else 0)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | destroyAllArsenals =>
    have h := destroyManyObjsByEffect_ttr ctrl ((allPlayers s.playerCount).flatMap fun p => s.zone (.player p .arsenal)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | destroyRandomArenaItem => exact ⟨rfl, rfl, id⟩
  | destroyItemsForDamage pref selected confirmed =>
    unfold execPrim
    try dsimp only
    split
    · obtain ⟨turn, tournament, result⟩ := destroyManyObjsByEffect_ttr ctrl _ s
      exact ⟨turn, tournament, fun empty => result.symm.trans empty⟩
    · exact ⟨rfl, rfl, id⟩
  | destroyCards pref selection =>
    have preserved (choice : CardDestruction) :
        let next := (destroyManyObjsByEffect s ctrl (cardDestructionChoices s (evalPlayerRef s ctrl pref) choice)).1
        next.turn = s.turn ∧ next.tournament = s.tournament ∧ (next.result = none → s.result = none) := by
      have h := destroyManyObjsByEffect_ttr ctrl (cardDestructionChoices s (evalPlayerRef s ctrl pref) choice) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
    cases selection with
    | frozenArsenalOrPermanent | weakenEquipment _ _ _ | eachHeroChooses _ | eachHeroDestroys _ _
    | chooseHeroes _ _ _ | collectPermanents _ _ _ _ _ _ | repeatAuraDestruction _ _
    | chooseCostBoundedAuraAndTokens _ _ | ownedAuraForHit _ | replaceFromHand _ _ | onePermanent _ | defendingCard =>
      exact ⟨rfl, rfl, id⟩
    | destroyAuraOfHeroClass class_ selected =>
      cases selected with
      | none => exact ⟨rfl, rfl, id⟩
      | some target =>
        have h := destroyManyObjsByEffect_ttr ctrl ((classAuraDestructionChoices s class_).filter (· == target)) s
        exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
    | banDestroyedAuraNames selected =>
      cases selected with
      | none => exact ⟨rfl, rfl, id⟩
      | some id =>
        let tokens := permanentDestructionChoices s (evalPlayerRef s ctrl pref) { types := [.token], subtypes := [.aura] }
        have h := destroyManyObjsByEffect_ttr ctrl (tokens.filter (· == id)) s
        exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
    | arsenal token => exact preserved (.arsenal token)
    | deckTop count => exact preserved (.deckTop count)
    | permanents filter => exact preserved (.permanents filter)
    | namedAuraTokensForAttack count selected =>
      let choices := namedAuraDestructionChoices s (evalPlayerRef s ctrl pref) selected
      simp only [execPrim]
      split
      · have h := destroyManyObjsByEffect_ttr ctrl (choices.1.take count) s
        exact ⟨h.1, h.2.1, fun result => h.2.2 ▸ result⟩
      · exact ⟨rfl, rfl, id⟩
    | permanentsForAttack filter amount defeat link => exact preserved (.permanentsForAttack filter amount defeat link)
    | allyAtCost target token => exact preserved (.allyAtCost target token)
    | declaredAuraTokens =>
      have h := destroyManyObjsByEffect_ttr ctrl (declaredAuraTokenTargets s src) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banishArsenal pref =>
    have h := banishManyObjs_ttr ctrl false (s.zone (.player (evalPlayerRef s ctrl pref) .arsenal)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | returnArsenalToHand pref =>
    let player := evalPlayerRef s ctrl pref
    have h := moveManyObjs_ttr (.player player .hand) .top false (s.zone (.player player .arsenal)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | payCounterMaintenance rule =>
    cases rule with
    | destroyControlled counter filter selected =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · split
          · exact ⟨rfl, rfl, id⟩
          · obtain ⟨ht, hm, hr⟩ := destroyManyObjsByEffect_ttr ctrl _ s
            exact ⟨ht, hm, fun noneResult => hr.symm.trans noneResult⟩
    | _ => exact ⟨rfl, rfl, id⟩
  | intimidate pref =>
    unfold execPrim; dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · exact intimidateHandFront_ttr s ctrl (evalPlayerRef s ctrl pref)
  | intimidateHandFront target => exact intimidateHandFront_ttr s ctrl target
  | chooseDefendingCardMove movement _ =>
    cases movement with
    | returnToHand _ _ _ | joinFrom _ | banishActive | banishBelowChainLinks _ _
    | banishFromHandThenJoin | joinBanishedCards _ => exact ⟨rfl, rfl, id⟩
    | returnAtLinkResolution _ _ =>
      unfold execPrim
      try dsimp only
      repeat' first | exact ⟨rfl, rfl, id⟩ | split
  | returnChosenDefendingCard did includePriorLinks exactLink =>
    unfold execPrim; dsimp only
    cases (defendingReturnLinks s includePriorLinks exactLink).find? (·.defending.contains did) with
    | none => exact ⟨rfl, rfl, id⟩
    | some link =>
      try dsimp only
      split
      · cases s.obj? did with
        | none => exact ⟨rfl, rfl, id⟩
        | some o =>
          try dsimp only
          cases hm : moveObj s did (.player o.owner .hand) .top false with
          | none => exact ⟨rfl, rfl, id⟩
          | some _ =>
            have h := moveObj_ttr_core hm
            exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
      · exact ⟨rfl, rfl, id⟩
  | searchDeck => exact ⟨rfl, rfl, id⟩
  | putHandArsenal _ _ _ _ | putRequiredHandArsenal _ _ _ _ | loadArrowWithBonus _ =>
    exact ⟨rfl, rfl, id⟩
  | searchDeckToTop _ _ _ _ _ | reload _ | lookTopToBanishedAsInstant _ _ _
  | lookDeckToBanish _ _ _ _ _ | banishSameNameFromDeckTop _ _ =>
    exact ⟨rfl, rfl, id⟩
  | revealTopToHandIf pref filter _ =>
    let player := evalPlayerRef s ctrl pref
    have h := moveManyObjs_ttr (.player player .hand) .top false (matchingRevealedDeckTop s player filter) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | revealTopToArenaIf pref filter =>
    let player := evalPlayerRef s ctrl pref
    unfold execPrim; dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · have h := moveManyObjs_ttr (.player player .permanent) .top false (matchingRevealedDeckTop s player filter) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | banishTopForInstantIf pref filter =>
    let player := evalPlayerRef s ctrl pref
    let ids := (s.zone (.player player .deck)).take 1
    let after := banishManyObjs s ctrl false ids
    let granted := grantInstantBanishPermission after.1 player src filter after.2
    have fields : granted.turn = after.1.turn ∧ granted.tournament = after.1.tournament ∧
        granted.result = after.1.result := by
      unfold granted grantInstantBanishPermission
      try dsimp only
      split <;> exact ⟨rfl, rfl, rfl⟩
    have h := banishManyObjs_ttr ctrl false ids s
    exact ⟨fields.1.trans h.1, fields.2.1.trans h.2.1,
      fun hr => h.2.2.symm.trans (fields.2.2.symm.trans hr)⟩
  | revealTopPairToHand pref first second =>
    let player := evalPlayerRef s ctrl pref
    let ids := matchingRevealedPair s first second (cardsForReveal s ((s.zone (.player player .deck)).take 2))
    have ht := moveManyObjs_ttr (.player player .hand) .top false ids s
    exact ⟨ht.1, ht.2.1, fun hr => ht.2.2 ▸ hr⟩
  | arsenalEffect effect =>
    cases effect with
    | paidFaceUpGoAgain _ => exact ⟨rfl, rfl, id⟩
    | loadSelectedForHero instruction player card _ _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · rename_i moved id hmove
          have h := moveObj_ttr_core hmove
          exact ⟨h.1, h.2.1, fun result => h.2.2 ▸ result⟩
    | scheduleBanishmentLoad _ _ =>
      unfold execPrim
      try dsimp only
      split <;> exact ⟨rfl, rfl, id⟩
    | loadFromBanishment _ _ _ =>
      unfold execPrim
      try dsimp only
      split
      · split
        · exact ⟨rfl, rfl, id⟩
        · rename_i moved id hmove
          have h := moveObj_ttr_core hmove
          exact ⟨h.1, h.2.1, fun result => h.2.2 ▸ result⟩
      · exact ⟨rfl, rfl, id⟩
    | banishWithDeckTop who choice =>
      cases choice with
      | none => exact ⟨rfl, rfl, id⟩
      | some selection =>
        let owner := evalPlayerRef s ctrl who
        let ids := (s.zone (.player owner .deck)).take 1 ++
          (selection.filter (s.zone (.player owner .arsenal)).contains).toList
        have preserved := banishManyObjs_ttr ctrl false ids s
        exact ⟨preserved.1, preserved.2.1, fun result => preserved.2.2 ▸ result⟩
    | banishUntilLinkMisses _ selected =>
      cases selected with
      | none => exact ⟨rfl, rfl, id⟩
      | some card =>
        unfold execPrim
        try dsimp only
        split
        · split
          · exact ⟨rfl, rfl, id⟩
          · split
            · exact ⟨rfl, rfl, id⟩
            · rename_i moved id hmove
              have fields := moveObj_ttr_core hmove
              cases (s.combat.bind CombatChain.activeLink?).filter (fun link => link.attack == some src) <;>
                exact ⟨fields.1, fields.2.1, fun h => fields.2.2 ▸ h⟩
        · exact ⟨rfl, rfl, id⟩
    | returnFaceUpBanishment _ _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · split
          · exact ⟨rfl, rfl, id⟩
          · rename_i moved id hmove
            have fields := moveObj_ttr_core hmove
            exact ⟨fields.1, fields.2.1, fun h => fields.2.2 ▸ h⟩
    | _ => exact ⟨rfl, rfl, id⟩
  | lookAtDeckTop who mode =>
    cases mode with
    | pitchTop filter reward =>
      unfold execPrim executeDeckTopLook
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · rename_i pitched current events hPitch
          have h := pitchOne_ttr hPitch
          exact ⟨h.1, h.2.1, fun result => h.2.2 ▸ result⟩
    | finishPrefixPitch viewed chosen filter reward =>
      unfold execPrim executeDeckTopLook
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · split
        · exact ⟨rfl, rfl, id⟩
        · rename_i pitched current events hPitch
          have h := pitchOne_ttr hPitch
          exact ⟨h.1, h.2.1, fun result => h.2.2 ▸ result⟩
    | buryPrefix viewed reward =>
      let owner := evalPlayerRef s ctrl who
      cases reward
      have h := moveManyObjs_ttr (.player owner .graveyard) .top false
        (viewed.filter (s.zone (.player owner .deck)).contains).reverse s
      exact ⟨h.1, h.2.1, fun result => h.2.2 ▸ result⟩
    | _ => exact ⟨rfl, rfl, id⟩
  | prepareGraveyardPlay instruction =>
    cases instruction with
    | optionallyPlayWithoutBaseResources _ selected => cases selected <;> exact ⟨rfl, rfl, id⟩
    | _ => exact ⟨rfl, rfl, id⟩
  | lookAtHand _ _ | lookAtPrivateEquipmentOrArsenal _ | inspectAndBanishFromHand _ _ _
  | inspectAndDiscardFromHand _ _ _ | inspectAndBottomHandCard _ _ _ | putHandCardIntoSoul _ _ _
  | revealActionPairsForArcane _ _ | revealHand _ | revealOpposingHands | revealHandThenMove _ _ _
  | revealHandSubset _ _ _ _ | finishHandReveal _ _ _
  | lookDeckToTopAndBottom _ _ | banishHandToPlayAsInstant _ _ _ | banishHandThenDraw _ _ _
  | putBanishedCardOnDeckTop _ _
  | putGraveyardCardOnDeck _ _ _ _ _ _ _ | recoverGraveyardCard _ _ _ _ | banishHandAttackForPlay _ _
  | putFromAnyGraveyardOnBottom _ _ _ _
  | chooseHeroToFreeze
  | destroyFrozenArsenal _
  | banishOneArsenal _ _ | destroyOneArsenal _ _ _
  | putDeclaredGraveyardOnDeckTop _
  | putHeldCardsOnDeckBottom _ _ _ | eachHeroMovesHeldCard _ _ | putHandOnTop _ _ | orderDeckTop _ _
  | addCounterToAttackWeapon _ _ | removeWeaponCounter _ _ _ _ _
  | createDistinctTokenCopies _ _ _ | taxOpposingPaymentsThisTurn _ | taxCardPlaysThisTurn _ _ _
  | taxNextDefendingHeroPlay _ _ | preventAllDamageOnce _ _ _ | loseLifeForActionPlays _ _ | tokenForAbilityActivations _ _ =>
    exact ⟨rfl, rfl, id⟩
  | freezeHero _ scope => cases scope <;> exact ⟨rfl, rfl, id⟩
  | freezeObject _ _ unfreeze => cases unfreeze <;> exact ⟨rfl, rfl, id⟩
  | discountCardPlaysOnLink _ _ _ =>
    unfold execPrim
    try dsimp only
    split <;> exact ⟨rfl, rfl, id⟩
  | randomHandMove _ _ destination _ =>
    cases destination with
    | guessNamedCard _ stage => cases stage <;> exact ⟨rfl, rfl, id⟩
    | _ => exact ⟨rfl, rfl, id⟩
  | putChosenDeckCardOnTop _ _ | lookDeckToArsenal _ _ _ | putChosenDeckCardsOnBottom _ _ | reorderDeckPrefix _ _ =>
    unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
  | putHandPermanent _ _ _ _ | putPublicPermanents _ _ _ _ => exact ⟨rfl, rfl, id⟩
  | installBanishedEventCard card =>
    unfold execPrim; dsimp only
    split
    · exact ⟨rfl, rfl, id⟩
    · have h := moveManyObjs_ttr (.player ctrl .permanent) .top false (banishedEventCard s ctrl card) s
      exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | shuffleZone _ _ _ => exact ⟨rfl, rfl, id⟩
  | shufflePublicCards scope filter =>
    cases scope with
    | selectedFrom _ _ _ => exact ⟨rfl, rfl, id⟩
    | allControlledPermanents =>
      let moved := moveManyObjs s (controlledPermanentsMatching s ctrl filter) (.player ctrl .deck) .top true
      have first := moveManyObjs_ttr (.player ctrl .deck) .top true (controlledPermanentsMatching s ctrl filter) s
      have second := removeNonPhysicalObjects_ttr moved.1 ((deckArrivals moved.2).map Prod.fst)
      exact ⟨second.1.trans first.1, second.2.1.trans first.2.1,
        fun hr => (second.2.2.trans first.2.2).symm.trans hr⟩
    | sampleGraveyard remaining selected _ =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · let candidates := graveyardSampleCandidates s ctrl selected
        let matching := (selected.reverse ++ candidates.take remaining).filter fun id =>
          s.locate id == some (.player ctrl .graveyard) && matchesPublicCombatCard s filter id
        have fields := moveManyObjs_ttr (.player ctrl .deck) .top true matching s
        exact ⟨fields.1, fields.2.1, fun hr => fields.2.2.symm.trans hr⟩
  | shuffleZoneIntoDeck pref srcRef f maxCount _ _ =>
    unfold execPrim; dsimp only
    cases zoneOfRef (evalPlayerRef s ctrl pref) srcRef with
    | none => exact ⟨rfl, rfl, id⟩
    | some _ => exact ⟨rfl, rfl, id⟩
  | revealTopToArsenalIf pref _ withAim =>
    unfold execPrim; dsimp only
    cases cardsForReveal s (s.zone (.player (evalPlayerRef s ctrl pref) .deck)) with
    | nil => exact ⟨rfl, rfl, id⟩
    | cons topId _ =>
      try dsimp only
      split
      · cases hm : moveObj s topId (.player (evalPlayerRef s ctrl pref) .arsenal) .top (!withAim) with
        | none => exact ⟨rfl, rfl, id⟩
        | some res =>
          obtain ⟨s1, id'⟩ := res
          try dsimp only
          have h := moveObj_ttr_core hm
          split
          · refine ⟨?_, ?_, ?_⟩ <;> unfold updateSingleObject <;> split
            · exact h.1
            · exact h.1
            · exact h.2.1
            · exact h.2.1
            · exact fun hr => h.2.2 ▸ hr
            · exact fun hr => h.2.2 ▸ hr
          · exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
      · exact ⟨rfl, rfl, id⟩
  | shieldDamageFromChosenSource _ _ _ choice _ _ =>
    cases choice <;> unfold execPrim <;> dsimp only
    · exact ⟨rfl, rfl, id⟩
    · split <;> exact ⟨rfl, rfl, id⟩
  | preventDamageAtMost _ _ => exact ⟨rfl, rfl, id⟩
  | preventNextDamage _ _ _ _ _ _ =>
    unfold execPrim; dsimp only; split <;> exact ⟨rfl, rfl, id⟩
  | preventDamageOnce _ _ _ _ _ chooseHero _ =>
    cases chooseHero <;> unfold execPrim <;> dsimp only
    · split <;> exact ⟨rfl, rfl, id⟩
    · exact ⟨rfl, rfl, id⟩
  | charge pref =>
    unfold execPrim; dsimp only
    cases s.zone (.player (evalPlayerRef s ctrl pref) .hand) with
    | nil => exact ⟨rfl, rfl, id⟩
    | cons cid _ =>
      try dsimp only
      cases hm : moveObj s cid (soulEntryDestination s cid (evalPlayerRef s ctrl pref)) .bottom false with
      | none => exact ⟨rfl, rfl, id⟩
      | some _ =>
        have h := moveObj_ttr_core hm
        exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banishFromSoul pref n =>
    have h := banishManyObjs_ttr (evalPlayerRef s ctrl pref) false
      ((s.zone (.player (evalPlayerRef s ctrl pref) .soul)).take n) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banishSoulAndLoseLife pref =>
    let target := evalPlayerRef s ctrl pref
    have h := banishManyObjs_ttr target false (s.zone (.player target .soul)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banishChosenSoulCard _ _ | banishChosenGraveyardCard _ _ | banishGraveyardActionsForArcane _ _
  | prepareBanishedAttackAgainstTalent _ _ _ => exact ⟨rfl, rfl, id⟩
  | banishAttackAndDefendingCards link =>
    have h := banishManyObjs_ttr ctrl false (attackAndDefendingCards s src link) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banishCardToPlay ref _ _ _ =>
    have h := banishManyObjs_ttr ctrl false (evalObjRef src ref).toList s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banishAllDefendingCards filter link playable =>
    have h := banishManyObjs_ttr ctrl false
      ((currentDefendingCards s link).filter fun id =>
        filter.all fun valid => matchesPublicCombatCard s valid id) s
    cases playable <;> exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | destroyHitLinkDefenders link =>
    obtain ⟨turn, tournament, result⟩ :=
      destroyManyObjsByEffect_ttr ctrl (link.toList.flatMap (fun id => currentDefendingCards s (some id))) s
    exact ⟨turn, tournament, fun empty => result.symm.trans empty⟩
  | banishTopAndLinkDefender hero link selected =>
    cases hero with
    | none => exact ⟨rfl, rfl, id⟩
    | some player =>
      unfold execPrim
      try dsimp only
      split
      · exact ⟨rfl, rfl, id⟩
      · obtain ⟨turn, tournament, result⟩ := banishManyObjs_ttr ctrl false _ s
        exact ⟨turn, tournament, fun empty => result ▸ empty⟩
  | banishTopForAttackPower _ =>
    have h := banishManyObjs_ttr ctrl false ((s.zone (.player ctrl .deck)).take 1) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banishTopWithPlayPermission filter _ source =>
    let ids := banishedPlayFromDeckCards s ctrl filter source
    obtain ⟨turn, tournament, result⟩ := banishManyObjs_ttr ctrl false ids s
    exact ⟨turn, tournament, fun hn => result ▸ hn⟩
  | moveChosenHeldCards cards destination =>
    cases destination with
    | bottomDeck | bottomDeckThenDraw _ =>
      have fields := moveManyObjs_ttr (.player ctrl .deck) .bottom true cards s
      exact ⟨fields.1, fields.2.1, fun hr => fields.2.2.symm.trans hr⟩
    | banish =>
      have fields := banishChosenByOwners_ttr cards s
      exact ⟨fields.1, fields.2.1, fun hr => fields.2.2.symm.trans hr⟩
  | shuffleOwnedCardsOnChain filter =>
    have h := moveManyObjs_ttr (.player ctrl .deck) .top true (ownedCombatCardsMatching s ctrl filter) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | putPitchOnTop =>
    have h := moveManyObjs_ttr (.player ctrl .deck) .top true (s.zone (.player ctrl .pitch)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | chooseSteamCounterRemoval _ | choosePermanentCounterRemoval _ _ _ _ _ _ _ _ | clearCountersWithReward _ _ _ =>
    exact ⟨rfl, rfl, id⟩
  | shuffleHandThenDrawFewer player _ =>
    let target := evalPlayerRef s ctrl player
    have h := moveManyObjs_ttr (.player target .deck) .top true (s.zone (.player target .hand)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | shuffleHandAndArsenalThenDraw =>
    have h := moveManyObjs_ttr (.player ctrl .deck) .top true
      (s.zone (.player ctrl .hand) ++ s.zone (.player ctrl .arsenal)) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2.symm.trans hr⟩
  | banishTopDeck pref n fd =>
    have h := banishManyObjs_ttr ctrl fd
      ((s.zone (.player (evalPlayerRef s ctrl pref) .deck)).take n) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩
  | banishFromGraveyard pref f n =>
    have h := banishManyObjs_ttr (evalPlayerRef s ctrl pref) false
      (((s.faceUpGraveyardContents (evalPlayerRef s ctrl pref)).filter fun id =>
          match s.objectFace? id with | some face => cardFaceMatches f face | none => false).take n) s
    exact ⟨h.1, h.2.1, fun hr => h.2.2 ▸ hr⟩

/-- Whether an effect scope designates the source object itself. -/
def ModScope.isSelf : ModScope → Bool
  | .self_ | .obj .self_ => true
  | _ => false

/-- Modify the source action or the paid attack bound to a trigger (CR 5.3.5, 8.3.5). -/
def modifyPendingAction (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (scope : ModScope) (mod : ContinuousMod) (dur : Duration) :
    Option (ObjId × LayerInfo × List ContinuousEffect) := do
  let target ← match scope with
    | .self_ | .obj .self_ => some src
    | .paidAttack id => some id
    | _ => none
  if s.locate target != some .stack then none else
    let info ← s.layerMeta.get? target.n
    let isProxy := (s.obj? target).any fun o => match o.kind with
      | .attackProxy _ _ => true
      | _ => false
    let face := (s.cardDefOf? target).map (·.front)
    let isAttack := isProxy || face.any (fun f => f.hasType .action && f.hasSubtype .attack)
    let bindsAttack := dur == .thisChainLink || (dur == .thisTurn && !scope.isSelf)
    let unchanged (updated : LayerInfo) := some (target, updated, s.activeEffects)
    match isAttack, bindsAttack, dur, mod with
    | true, true, _, .addPower d =>
      let delta := permittedPowerDelta (cardPowerGainForbidden s target)
        (evalNumExpr s ctrl env d (some src))
      let (changed, adjusted) := applyPowerGainReplacements s target src none delta
      let next := info.addAttackPower adjusted (src == target || attackReactionEffectSource s src)
      some (target, next, changed.activeEffects)
    | true, true, _, .grantKeyword kw =>
      if kw == .goAgain && !layerCanGainGoAgain s target info.controller then unchanged info
      else unchanged { info with attackKeywords := insertUnique kw info.attackKeywords }
    | true, true, _, .cantGainGoAgain =>
      unchanged { info with
        attackGoAgainForbidden := true
        attackKeywords := info.attackKeywords.filter (· != .goAgain) }
    | true, true, _, .grantTrigger trigger condition body targets =>
      let ability := Ability.triggered trigger false none condition { body, targets }
      unchanged { info with attackAbilities := info.attackAbilities ++ [ability] }
    | false, _, .thisTurn, .grantKeyword .goAgain =>
      if face.any (·.hasType .action) then
        unchanged { info with goAgain := layerCanGainGoAgain s target info.controller }
      else none
    | _, _, _, _ => none

/-- Apply a named defender's defense bonus, or a bonus granted by a defending source (CR 5.3.4). -/
def linkDefenseGrant (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (scope : ModScope) (mod : ContinuousMod) (dur : Duration) :
    Option ContinuousEffect := do
  if let .setBaseDefense value := mod then
    if dur == .thisChainLink && scope.isSelf && (s.combat.bind CombatChain.activeLink?).isSome &&
        (s.characteristics src).any (·.defense.isSome) then
      return {
        id := s.nextTimestamp, source := src, controller := ctrl, target := .obj src
        op := .setBaseDefense value, duration := dur, timestamp := ⟨s.nextTimestamp⟩ }
    else none
  else
    let .addDefense delta := mod | none
    let target ← match scope with
      | .obj (.declared id) =>
        let defending := (s.zone .combatChain).contains id &&
          s.combat.any (fun chain => chain.links.any (·.defending.contains id))
        if (dur == .thisChainLink || dur == .thisTurn) && defending then some (.obj id) else none
      | _ =>
        if dur != .thisChainLink then none else
        match scope with
        | .defendingCards | .matchingDefenders _ =>
          let filter := match scope with | .matchingDefenders f => f | _ => .any
          ((s.combat.bind CombatChain.activeLink?).bind (·.attack)).map (.attackDefenders · filter)
        | _ => do
          let face ← s.objectFace? src
          let resolvingReaction := s.locate src == some .stack && face.hasType .defenseReaction
          let defending := (s.combat.bind CombatChain.activeLink?).any (·.defending.contains src)
          if scope.isSelf && (resolvingReaction || defending) then some (.obj src) else none
    some { id := s.nextTimestamp
           source := src
           controller := ctrl
           target
           op := .addDefense (evalNumExpr s ctrl env delta (some src))
           duration := dur
           timestamp := ⟨s.nextTimestamp⟩ }

/-- Match a player restriction and the scope on which it can be scheduled (CR 4.3, 6.2). -/
def actionPhaseRestriction? (scope : ModScope) (mod : ContinuousMod) : Option (PlayerRef × EffectOp) :=
  match scope, mod with
  | .hero player, .cantDrawCards => some (player, .cantDrawCards)
  | .hero player, .cantGainLife => some (player, .cantGainLife)
  | .hero player, .loseAllAbilities => some (player, .loseAllAbilities)
  | .playerActionsAndAttacks player, .cantGainGoAgain => some (player, .cantGainGoAgain)
  | .player player, .cantGainOwnedCardGoAgain => some (player, .cantGainOwnedCardGoAgain)
  | .playerActionsAndAttacks player, .cantGainAttackActionPower => some (player, .cantGainAttackActionPower)
  | .playerActionsAndAttacks player, .prohibitAttackActionBasePowerLE limit =>
    some (player, .prohibitAttackActionBasePowerLE limit)
  | .playerActionsAndAttacks player, .limitActions count => some (player, .limitActions count)
  | .playerActionsAndAttacks player, .limitEachActionCardKind count => some (player, .limitEachActionCardKind count)
  | _, _ => none

/-- The attack itself or its controller is subject to a restriction on this keyword. -/
def linkAttackKeywordDenied (s : GameState) (link : ChainLink) (kw : KeywordInst) : Bool :=
  link.attack.any (fun id => attackAbilitiesLost s id || (s.attackObjectKeywordDenials id).contains kw) ||
  (s.activeEffects.any (fun effect => effect.op == .denyAttackKeyword kw && !effect.waitsForNextTurn)) &&
    s.attackKeywordDenied ((link.attack.bind s.characteristics).map (·.controller) |>.getD link.attacker) kw

/-- Check whether currently controlled cards grant Go Again to a first Watery Grave play. -/
def grantFirstWateryGraveGoAgain (s : GameState) (p : PlayerId) : Bool :=
  ((activationArenaZones s).flatMap s.zone).any fun id =>
    (s.obj? id).any (!·.faceDown) &&
      (s.characteristics id).any (fun chars => chars.controller == p && !chars.abilitiesLost) &&
      (s.objectFace? id).any (fun face => face.abilities.contains (.static_ none .self_ .firstWateryGravePlayGoAgain))

/-- Check restrictions that remove Go Again, including printed Go Again (CR 6.2, 8.3.5). -/
def attackCannotHaveGoAgain (s : GameState) (link : ChainLink) : Bool :=
  link.goAgainForbidden || s.hasActionPhaseEffect link.attacker .cantGainGoAgain ||
    linkAttackKeywordDenied s link .goAgain

/-- Check restrictions on an attack gaining Go Again from an effect (CR 6.2, 8.3.5). -/
def attackCannotGainGoAgain (s : GameState) (link : ChainLink) : Bool :=
  attackCannotHaveGoAgain s link ||
    (s.afflictionModifiers link.attacker).contains .denyAttackGainedGoAgain

/-- Record an exact attack's keyword restriction while that attack remains on the stack or chain. -/
def attackObjectKeywordDenial (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (scope : ModScope) (modifier : ContinuousMod) (duration : Duration) : Option ContinuousEffect := do
  let .paidAttack id := scope | none
  let .denyAttackKeyword keyword := modifier | none
  if duration != .thisCombatChain ||
      !(s.zone .stack).contains id && !s.combat.any (fun chain => chain.links.any (·.attack == some id)) then
    none
  else some {
    id := s.nextTimestamp, source := src, controller := ctrl
    target := .playTrackedCard id, op := .denyAttackKeyword keyword
    duration, timestamp := ⟨s.nextTimestamp⟩ }

/-- Grant a one-use timing permission for the attack's current link (CR 7.0.3, 8.1.1d). -/
def linkInstantPermission (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (scope : ModScope) (modifier : ContinuousMod) (duration : Duration) : Option ContinuousEffect := do
  let .player player := scope | none
  let .nextCardAsInstant filter bonus drawOnUse := modifier | none
  if duration != .thisChainLink then none else
  let link ← s.combat.bind CombatChain.activeLink?
  if link.attack != some src then none else
  some {
    id := s.nextTimestamp, source := src, controller := ctrl
    target := .player (evalPlayerRef s ctrl player), op := .nextCardAsInstant filter bonus (some link.linkId) drawOnUse
    duration, timestamp := ⟨s.nextTimestamp⟩ }

/-- Register a turn-scoped shield with a named card payment offered when damage is lethal. -/
def heldLethalPreventionGrant (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (scope : ModScope) (mod : ContinuousMod) (dur : Duration) : Option ReplacementEffect := do
  let .preventNextLethalWithHeldCard name := mod | none
  let .player player := scope | none
  if dur != .thisTurn then none else
    some {
      id := s.nextTimestamp, source := src, controller := evalPlayerRef s ctrl player
      stage := .prevention, action := .lethalDamageHeldCardShield name, optional := true }

/-- Apply combat buffs to a pending attack or a combat-chain link, and register
turn- and chain-scoped continuous effects in `s.activeEffects` (CR 6.2-6.3, 7.4). -/
def applyChainLinkMod (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (scope : ModScope) (mod : ContinuousMod) (dur : Duration) : GameState :=
  if let some (target, info, effects) := modifyPendingAction s ctrl src env scope mod dur then
    { s with activeEffects := effects, layerMeta := s.layerMeta.insert target.n info }
  else if let some effect := (linkDefenseGrant s ctrl src env scope mod dur).or
      ((attackObjectKeywordDenial s ctrl src scope mod dur).or (linkInstantPermission s ctrl src scope mod dur)) then
    { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
  else if let some shield := heldLethalPreventionGrant s ctrl src scope mod dur then
    { s with activeReplacements := s.activeReplacements ++ [shield], nextTimestamp := s.nextTimestamp + 1 }
  else match dur, s.combat with
  | .thisChainLink, some cc =>
    let power : Option (GameState × Int) := match mod with
      | .addPower amount => do
        let link ← match scope with
          | .paidAttack id => cc.links.find? (fun link : ChainLink => link.attack == some id)
          | _ => cc.activeLink?
        let target ← link.attack
        let matchesTarget := match scope with
          | .obj (.slot index) => index == 0 && declaredAttackStillMatches s src link
          | _ => true
        if !matchesTarget then none else
          let restricted := link.attack == some src || attackReactionEffectSource s src
          if restricted && attackOwnOrReactionPowerForbidden s link then none else
            let delta := permittedPowerDelta (attackPowerGainForbidden s link)
              (evalNumExpr s ctrl env amount (some src))
            some (applyPowerGainReplacements s target src (some link.linkId) delta)
      | _ => none
    let cc := (power.bind fun result => result.1.combat).getD cc
    let modify := fun (link : ChainLink) =>
      let targetSlotOk := match scope with
        | .obj (.slot i) => i == 0 && declaredAttackStillMatches s src link
        | .paidAttack id => link.attack == some id
        | .sourceWeaponAttacks => link.attackSource == some src
        | _ => true
      let targetsAttack := match scope with
        | .self_ | .obj .self_ => link.attack == some src
        | .obj .currentAttack => link.attack.isSome
        | .sourceWeaponAttacks => link.attackSource == some src
        | .obj (.slot _) | .paidAttack _ => targetSlotOk
        | _ => false
      if !targetSlotOk then link else match mod with
      | .addPower d =>
        let delta := (power.map Prod.snd).getD
          (permittedPowerDelta (attackPowerGainForbidden s link) (evalNumExpr s ctrl env d (some src)))
        let restricted := link.attack == some src || attackReactionEffectSource s src
        { link with
          powerBonus := link.powerBonus + delta
          powerGains := link.powerGains + delta.toNat
          ownOrReactionPowerGains := link.ownOrReactionPowerGains + (if restricted then delta.toNat else 0) }
      | .addDefense d => { link with defenseBonus := link.defenseBonus + evalNumExpr s ctrl env d (some src) }
      | .reduceNextAttackPowerGain amount =>
        { link with pendingPowerGainReductions := link.pendingPowerGainReductions ++ [amount] }
      | .grantKeyword kw =>
        if scope.isSelf && !targetsAttack then link
        else if kw == .goAgain then
          if attackCannotGainGoAgain s link || link.attackLki.keywords.contains kw then link
          else { link with grantedKeywords := insertUnique kw link.grantedKeywords }
        else if linkAttackKeywordDenied s link kw then link
        else { link with grantedKeywords := kw :: link.grantedKeywords }
      | .cantGainGoAgain =>
        if targetsAttack then
          { link with goAgainForbidden := true, grantedKeywords := link.grantedKeywords.filter (· != .goAgain) }
        else link
      | .onlyActionDefenders attackCards =>
        if targetsAttack then
          { link with grantedAbilities := link.grantedAbilities ++
              [.static_ none .self_ (.onlyActionDefenders attackCards)] }
        else link
      | modifier@(.modifyMatchingDefendersDefense _ _)
      | modifier@.forbidDefendersDefenseGain =>
        if targetsAttack then
          { link with grantedAbilities := link.grantedAbilities ++ [.static_ none .self_ modifier] }
        else link
      | .conditionalPower .activeDefenderInfected amount =>
        if targetsAttack then
          { link with
            grantedPowerAbilities := link.grantedPowerAbilities ++
              [(.static_ (some .activeDefenderInfected) .self_ (.addPower (.const amount)),
                link.attack == some src || attackReactionEffectSource s src)]
            grantedPowerAbilityOrigins := link.grantedPowerAbilityOrigins ++
              [(src, ⟨s.nextTimestamp⟩, 2 * (s.nextTimestamp + link.grantedPowerAbilities.length))] }
        else link
      | .doubleDamageToHero =>
        if targetsAttack then { link with damageMultiplier := link.damageMultiplier * 2 } else link
      | .forbidDamagePrevention =>
        if targetsAttack then { link with preventionForbidden := true } else link
      | .suppressHitTriggers =>
        { link with hitTriggersSuppressed := true }
      | .grantTrigger trigger cond body targets =>
        if targetsAttack then
          { link with grantedAbilities := link.grantedAbilities ++
              [.triggered trigger false none cond { body := body, targets }] }
        else link
      | _ => link
    let cc' := match scope, mod with
      | .paidAttack id, .grantKeyword _ | .paidAttack id, .addPower _ | .paidAttack id, .cantGainGoAgain
      | .paidAttack id, .grantTrigger _ _ _ _ =>
        { cc with links := cc.links.map fun link => if link.attack == some id then modify link else link }
      | _, _ => cc.updateActiveLink modify
    let effects := (power.map fun (board, _) => board.activeEffects).getD s.activeEffects
    { s with combat := some cc', activeEffects := effects }
  | .whileSourceInArena, _ =>
    match scope, mod with
    | .obj (.declared target), .cantUntap =>
      let effect : ContinuousEffect := {
        id := s.nextTimestamp, source := src, controller := ctrl, target := .obj target,
        op := .cantUntap, duration := dur, timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | _, _ => s
  | .thisActionPhase, _ =>
    match scope, mod with
    | .hero player, .loseAllAbilities =>
      if s.phase != .actionPhase then s else
      let target := evalPlayerRef s ctrl player
      let effect : ContinuousEffect :=
        { id := s.nextTimestamp, source := src, controller := ctrl
          target := .objects (s.zone (.player target .hero)), op := .loseAllAbilities
          duration := .thisActionPhase, timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | _, _ => s
  | .nextActionPhase, _ =>
    match actionPhaseRestriction? scope mod with
    | some (player, op) =>
      let effect : ContinuousEffect :=
        { id := s.nextTimestamp, source := src, controller := ctrl
          target := .player (evalPlayerRef s ctrl player), op := op
          duration := .nextActionPhase, timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | none => s
  | .nextEndPhase, _ =>
    match scope, mod with
    | .hero player, .addIntellect delta =>
      let affected := evalPlayerRef s ctrl player
      let effect : ContinuousEffect :=
        { id := s.nextTimestamp, source := src, controller := ctrl
          target := .nextHeroEndPhase affected (s.zone (.player affected .hero)), op := .addIntellect delta
          duration := dur, timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | _, _ => s
  | .untilStartOfNextTurn, _ =>
    match scope, mod with
    | .allOpposingMatchingCards filter, .addPower amount =>
      let effect : ContinuousEffect :=
        { id := s.nextTimestamp, source := src, controller := ctrl
          target := .matchingOpposingCards ctrl filter, op := .addPower (evalNumExpr s ctrl env amount (some src))
          duration := .untilStartOfNextTurn, timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | .player player, .loseOwnedNames =>
      let effect : ContinuousEffect := {
        id := s.nextTimestamp, source := src, controller := ctrl
        target := .player (evalPlayerRef s ctrl player), op := .loseOwnedNames
        duration := .untilStartOfNextTurn, timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | .player player, .cantPitchColor color =>
      let effect : ContinuousEffect := {
        id := s.nextTimestamp, source := src, controller := ctrl
        target := .player (evalPlayerRef s ctrl player), op := .cantPitchColor color
        duration := .untilStartOfNextTurn, timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | .attacksByPlayerTargetingHero attacker target, .addPower amount =>
      let effect : ContinuousEffect := {
        id := s.nextTimestamp, source := src, controller := ctrl
        target := .attacksByPlayerTargetingHero (evalPlayerRef s ctrl attacker) (evalPlayerRef s ctrl target)
        op := .addPower (evalNumExpr s ctrl env amount (some src))
        duration := .untilStartOfNextTurn, timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | .attacksTargetingHero player, .addPower amount =>
      let effect : ContinuousEffect := {
        id := s.nextTimestamp, source := src, controller := ctrl
        target := .attacksTargetingHero (evalPlayerRef s ctrl player)
        op := .addPower (evalNumExpr s ctrl env amount (some src))
        duration := .untilStartOfNextTurn, timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | _, _ => s
  | .permanent, _ =>
    match scope, mod with
    | .hero player, .loseAllAbilities =>
      let hero := evalPlayerRef s ctrl player
      let effect : ContinuousEffect := {
        id := s.nextTimestamp, source := src, controller := ctrl
        target := .objects (s.zone (.player hero .hero)), op := .loseAllAbilities
        duration := .permanent, timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | _, _ => s
  | .untilEndOfNextTurn, _ =>
    let timed : Option (PlayerId × EffectTarget × EffectOp × Bool) := match scope, mod with
      | .player player, .annexFaceUpArsenal =>
        some (ctrl, .player (evalPlayerRef s ctrl player), .annexFaceUpArsenal, false)
      | .player player, .loseOwnedBaseProperty property =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .player affected, .loseOwnedBaseProperty property, property == .printedAbilities)
      | .hero player, .loseAllAbilities =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .objects (s.zone (.player affected .hero)), .loseAllAbilities, false)
      | .hero player, .cantPlayFromBanished =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .player affected, .cantPlayFromBanished, false)
      | .player player, .cantPitchOrPlayBaseCost cost =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .player affected, .cantPitchOrPlayBaseCost cost, false)
      | .player player, .allowActionCategory category =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .player affected, .allowActionCategory category, true)
      | .player player, .prohibitAttacksBasePowerLE limit =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .player affected, .prohibitAttacksBasePowerLE limit, true)
      | .player player, .disableEquipmentActivations =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .player affected, .disableEquipmentActivations, false)
      | .player player, .denyAttackKeyword keyword =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .player affected, .denyAttackKeyword keyword, true)
      | .player player, .cantCreateTokenSubtype subtype =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .player affected, .cantCreateTokenSubtype subtype, true)
      | .allMatching player filter, .halveBasePowerRoundedUp =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .matchingControlledCard affected filter, .halveBasePowerRoundedUp, false)
      | .allMatching player filter, .halveBaseDefenseRoundedUp =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .matchingControlledCard affected filter, .halveBaseDefenseRoundedUp, false)
      | .firstAttackActionNextTurn player, .halveBasePowerRoundedUp =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .nextAttackBy affected, .halveBasePowerRoundedUp, true)
      | .firstAttackNextTurn player, .addPower delta =>
        let affected := evalPlayerRef s ctrl player
        some (affected, .nextAttackBy affected, .addPower (evalNumExpr s ctrl env delta (some src)), true)
      | .firstAttackNextTurn player, .modifyCost delta =>
        if 0 < delta then
          let affected := evalPlayerRef s ctrl player
          some (affected, .nextAttackBy affected, .addCostRes delta.toNat, true)
        else none
      | .firstActionNextTurn player, .modifyCost delta =>
        if 0 < delta then
          let affected := evalPlayerRef s ctrl player
          some (affected, .nextActionBy affected, .addCostRes delta.toNat, true)
        else none
      | _, _ => none
    match timed with
    | some (affected, target, op, waits) =>
      let effect : ContinuousEffect :=
        { id := s.nextTimestamp, source := src, controller := ctrl
          target := target, op := op
          attackReactionSource := attackReactionEffectSource s src
          duration := dur, endAfterTurnOf := some (affected, s.turn), waitsForNextTurn := waits
          timestamp := ⟨s.nextTimestamp⟩ }
      { s with activeEffects := s.activeEffects ++ [effect], nextTimestamp := s.nextTimestamp + 1 }
    | none => s
  | .thisTurn, _ | .thisCombatChain, _ =>
    let weaponTarget := declaredWeapon s src
    let op? : Option EffectOp :=
      match mod with
      | .addPower d => some (.addPower (evalNumExpr s ctrl env d (some src)))
      | .modifyCombatParticipantPower filter delta opponentsOnly =>
        some (.combatParticipantPower filter delta opponentsOnly)
      | .cantGainOwnOrReactionPower => some .cantGainOwnOrReactionPower
      | .cantGainPower => some .cantGainAttackActionPower
      | .loseAllAbilities =>
        match scope with
        | .paidAttack _ => some .loseAllAbilities
        | _ => none
      | .forbidOpponentWeaponAttacks => some .forbidOpponentWeaponAttacks
      | .forbidAttackingEffectController => some .forbidAttackingEffectController
      | .mustBeAttackTarget => some (.grantAttackAbility (.static_ none .self_ .mustBeAttackTarget))
      | .replaceNextOpposingGoldDraw => some .replaceNextOpposingGoldDraw
      | .weaponDamageMayShatter =>
        if scope == .targetedWeaponAttacks then some .weaponDamageMayShatter else none
      | .forbidDamagePrevention =>
        if scope == .targetedWeaponAttacks then
          some (.grantAttackAbility (.static_ none .self_ .forbidDamagePrevention))
        else none
      | .addPowerWithKeyword keyword amount =>
        match scope with
        | .nextAttacks _ _ => some (.grantAttackAbility (.static_ none .self_ (.addPowerWithKeyword keyword amount)))
        | .liveAttacks _ _ => some (.addPowerWithKeyword keyword amount)
        | _ => none
      | .addPowerIfWagered amount =>
        some (.grantAttackAbility (.static_ none .self_ (.addPowerIfWagered amount)))
      | .addPowerPerControlledToken name =>
        match scope with
        | .nextAttack _ => some (.grantAttackAbility (.static_ none .self_ (.addPowerPerControlledToken name)))
        | _ => none
      | .addDefense d | .addDefenseOnNextDefend d => some (.addDefense (evalNumExpr s ctrl env d (some src)))
      | .setBaseDefense value => some (.setBaseDefense value)
      | .setBasePower value => some (.setBasePower value)
      | .halveBaseDefenseRoundedUp => some .halveBaseDefenseRoundedUp
      | .addNames names => some (.addNames names)
      | .addIntellect d => some (.addIntellect d)
      | .setBaseIntellect value => some (.setBaseIntellect (evalNumExpr s ctrl env value (some src)))
      | .additionalWeaponAttack => some .allowWeaponAttack
      | .allowSecondWeaponAttack => some .allowSecondWeaponAttack
      | .waiveWeaponAttackBaseResources ordinal subtype => some (.waiveWeaponAttackBaseResources ordinal subtype)
      | .extraBowInstantActivation => some .extraBowInstantActivation
      | .extraBowActivations count => some (.extraBowActivations count)
      | .cantCreateDiseaseTokens => some .cantCreateDiseaseTokens
      | .cantReceiveOpposingTokens => some .cantReceiveOpposingTokens
      | .forbidDefenseReactionCardPlays =>
        match scope with
        | .allMatchingCards _ => some .forbidDefenseReactionCardPlays
        | _ => none
      | .cantPlayGraveyardNamedDefenseReaction =>
        match scope with
        | .player _ => some .cantPlayGraveyardNamedDefenseReaction
        | _ => none
      | .onlyPlayFromArsenal =>
        match scope with
        | .player _ => some .onlyPlayFromArsenal
        | _ => none
      | .onlyPlayWithSupertype supertype =>
        match scope with
        | .player _ => some (.onlyPlayWithSupertype supertype)
        | _ => none
      | .modifyCost d =>
        if 0 ≤ d then some (.addCostRes d.toNat) else some (.subCostRes (-d).toNat)
      | .reduceCostBy amount =>
        some (.subCostRes (clampNonNeg (evalNumExpr s ctrl env amount (some src))))
      | .playOneMatchingFromBanished _ => some .allowOneBanishedPlay
      | .nextActivationMayTargetAnyBanished card => some (.nextActivationMayTargetAnyBanished card)
      | .modifyPlayCostPerRunechant amount => some (.addCostPerRunechant amount)
      | .discountPlayAttackingInfectedHero filter amount => some (.discountPlayAttackingInfectedHero filter amount)
      | .discountNextAttackTargetingHeroName name amount => some (.discountNextAttackTargetingHeroName name amount)
      | .discountNextCardPlayOrActivation supertype amount => some (.discountNextCardPlayOrActivation supertype amount)
      | .discountNextActivation amount => some (.discountNextActivation amount)
      | .discountNextActivationSubtype kind amount => some (.discountNextActivationSubtype kind amount)
      | .addToNextEphemeralCreation amount => some (.addToNextEphemeralCreation amount)
      | .extraNextSharpen subtype => some (.extraNextSharpen subtype)
      | .improveAttackPowerGain amount once => some (.improveAttackPowerGain amount once)
      | .addTokenCreation token amount => some (.addTokenCreation token amount)
      | .addTokenCreationMatching filter amount => some (.addTokenCreationMatching filter amount)
      | .extraDieIgnoreLowest => some .extraDieIgnoreLowest
      | .addToNextArcaneCard amount filter consumeWithoutArcane =>
        match clampNonNeg (evalNumExpr s ctrl env amount (some src)) with
        | 0 => none
        | bonus + 1 => some (.addToNextArcaneCard (bonus + 1) filter consumeWithoutArcane)
      | .addToFirstDamageOfNextCard filter amount => some (.addToFirstDamageOfNextCard filter amount)
      | .nextArcaneCardDestroysFrozenArsenal => some .nextArcaneCardDestroysFrozenArsenal
      | .grantInstantDiscardShield amount => some (.grantInstantDiscardShield amount)
      | .denyArcaneDamageIncreases => some .denyArcaneDamageIncreases
      | .nextCardAsInstant filter bonus drawOnUse => some (.nextCardAsInstant filter bonus none drawOnUse)
      | .nextCardAsInstantWithEntryCounter filter counter => some (.nextCardAsInstantWithEntryCounter filter counter)
      | .playMatchingCardsAsInstant filter => some (.playMatchingCardsAsInstant filter)
      | .suppressAttackHitsOnHero => some .suppressAttackHitsOnHero
      | .suppressOpponentsAttackHitTriggers => some .suppressOpponentsAttackHitTriggers
      | .nextRunechantDamageUnpreventable => some .nextRunechantDamageUnpreventable
      | .denyArcanePreventionFromController => some .denyArcanePreventionFromController
      | .denyPhysicalPreventionThisCombatChain => some .denyPhysicalPreventionThisCombatChain
      | .replaceNextGoldAbilityDraw => some .replaceNextGoldAbilityDraw
      | .putOnDeckBottomInsteadOfTop => some .putOnDeckBottomInsteadOfTop
      | .doubleGoFishTriggers => some .doubleGoFishTriggers
      | .replaceNextClashReveals => some .replaceNextClashReveals
      | .addDamageFromMatching amount kind attacksOnly => some (.addDamageFromMatching amount kind attacksOnly)
      | .addArcaneDamageFromMatching amount =>
        match clampNonNeg (evalNumExpr s ctrl env amount (some src)) with
        | 0 => none
        | bonus + 1 => some (.addDamageFromMatching (bonus + 1) (some .arcane) false)
      | .nextNonAttackActionGoAgain => some .nextNonAttackActionGoAgain
      | .nextActionGoAgain => some .nextActionGoAgain
      | .cardTypePlayGoAgain kind => some (.cardTypePlayGoAgain kind)
      | .replaceNextLostWagerForDiscard => some .replaceNextLostWagerForDiscard
      | .reduceTokensFromActionEffects => some .reduceTokensFromActionEffects
      | .nextWagerPower amount anyAttack keyword =>
        match scope with
        | .player _ => some (.nextWagerPower amount anyAttack keyword)
        | _ => none
      | .nextClashRevealBonus amount reward => some (.nextClashRevealBonus amount reward)
      | .drawOnEachClashWin card => some (.drawOnEachClashWin card)
      | .extraTurnOnLethalDamage card => some (.extraTurnOnLethalDamage card)
      | .wagerOnHeroAttacks card prize createGold => some (.wagerOnHeroAttacks card prize createGold)
      | .attackAnyOpposingHero =>
        match scope with | .nextAttack _ => some .attackAnyOpposingHero | _ => none
      | .wagerTokenBonus amount =>
        match scope with
        | .player _ => some (.wagerTokenBonus amount)
        | _ => none
      | .nextMatchingActionGoAgain supertypes => some (.nextMatchingActionGoAgain supertypes)
      | .cantUntapUnless supertype => some (.cantUntapUnless supertype)
      | .addPowerAgainstHeroTalent talent amount => some (.addPowerAgainstHeroTalent talent amount)
      | .addPowerAgainstMarkedHero amount => some (.addPowerAgainstMarkedHero amount)
      | .nextPlayedCardSupertype supertype => some (.nextPlayedCardSupertype supertype)
      | .playedCardEntryCounter kind => some (.playedCardEntryCounter kind)
      | .grantTappedAllyAttack filter cost goAgain => some (.grantTappedAllyAttack filter cost goAgain)
      | .addSupertype supertype =>
        match scope with
        | .nextAttack _ => some (.addSupertype supertype)
        | .chainAttacks => if dur == .thisCombatChain then some (.addSupertype supertype) else none
        | _ => none
      | .nextPlayedCardBasePower power =>
        match scope with
        | .nextCardPlayed _ => some (.setBasePower power)
        | _ => none
      | .mayAttackAdditionalHero =>
        match scope with
        | .nextCardPlayed _ => some .mayAttackAdditionalHero
        | _ => none
      | .nextPlayedCardPowerFromBase =>
        match scope with
        | .nextCardPlayed _ => some .nextPlayedCardPowerFromBase
        | _ => none
      | .allowAttackActionDefendFromArsenal => some .allowAttackActionDefendFromArsenal
      | .grantKeyword kw => some (.grantKeyword kw)
      | .suppressPhantasm => some .suppressPhantasm
      | .putOnDeckBottomInsteadOfGraveyard => some .bottomDeckOnGraveyard
      | .nonBlockDefenseLimit maximum =>
        match scope with
        | .nextCardPlayed _ | .nextAttack _ =>
          some (.grantAttackAbility (.static_ none .self_ (.nonBlockDefenseLimit maximum)))
        | _ => none
      | .forbidDefenseReactionsFrom origin =>
        match scope with
        | .nextAttack _ => some (.grantAttackAbility (.static_ none .self_ (.forbidDefenseReactionsFrom origin)))
        | .self_ =>
          if (s.locate src).any (fun | .player _ .arsenal => true | _ => false) then
            some (.grantAttackAbility (.static_ none .self_ (.forbidDefenseReactionsFrom origin)))
          else none
        | _ => none
      | .grantTrigger trigger cond body targets =>
        let firstDamage := trigger == .onFirstDamageToHero || trigger == .onFirstDamageToDefendingHero
        let body := match body with
          | .prim (.createTokenAmount player token .xValue threshold counter) =>
            let declared := NumExpr.const (evalNumExpr s ctrl env .xValue (some src))
            .prim (.createTokenAmount player token declared threshold counter)
          | other => other
        let ability := Ability.triggered trigger firstDamage none cond { body, targets }
        match scope with
        | .self_ | .obj .self_ =>
          if dur == .thisCombatChain && trigger == .onChainClose then
            some (.grantAttackAbility ability)
          else none
        | .hero _ | .nextAttack _ | .nextCardPlayed _ | .paidAttack _ | .allAttacks _ | .allMatching _ _
        | .arenaObjectsOfType _ _ _ | .obj (.declared _) =>
          some (.grantAttackAbility ability)
        | .obj (.slot 0) =>
          weaponTarget.map (fun _ => .grantAttackAbility ability)
        | _ => none
      | .conditionalPower .fusedForPlay amount =>
        some (.grantAttackAbility (.static_ (some .fusedForPlay) .self_ (.addPower (.const amount))))
      | .conditionalPower condition@(.defendedByMatching _) amount
      | .conditionalPower condition@(.attackMatchesAtStart _) amount =>
        some (.grantAttackAbility (.static_ (some condition) .self_ (.addPower (.const amount))))
      | .conditionalKeyword condition@(.defendedByMatching _) keyword
      | .conditionalKeyword condition@(.attackMatchesAtStart _) keyword =>
        some (.grantAttackAbility (.static_ (some condition) .self_ (.grantKeyword keyword)))
      | .conditionalKeyword .auraActivityThisTurn .goAgain =>
        some (.grantAttackAbility (.static_ (some .auraActivityThisTurn) .self_ (.grantKeyword .goAgain)))
      | .conditionalKeyword .fusedForPlay keyword =>
        some (.grantAttackAbility (.static_ (some .fusedForPlay) .self_ (.grantKeyword keyword)))
      | .conditionalDefenderDefense condition filter delta => match scope with
        | .nextAttack _ =>
          some (.grantAttackAbility (.static_ (some condition) .self_ (.modifyMatchingDefendersDefense filter delta)))
        | _ => none
      | .conditionalPower (.defendedByFewerNonEquip limit) bonus =>
        match scope with
        | .nextAttack _ => some (.addPowerIfFewerDefenders limit bonus)
        | _ => none
      | _ => none
    match op? with
    | some op =>
      let target : EffectTarget := match scope, op with
        | .player player, .allowOneBanishedPlay =>
          match mod with
          | .playOneMatchingFromBanished filter => .cardPlaysBy (evalPlayerRef s ctrl player) filter true
          | _ => .objects []
        | .nextCardPlayed filter, .addCostPerRunechant _ => .cardPlaysBy ctrl filter true
        | .nextAttackTargetingHeroClass class_, .addPower _ => .nextAttackTargetingHeroClass class_
        | .nextAttackByActiveAttacker, .addPower _ =>
          ((s.combat.bind CombatChain.activeLink?).map fun link => EffectTarget.nextAttackBy link.attacker)
            |>.getD (.objects [])
        | .nextCardPlayed filter, .addPower _
        | .nextCardPlayed filter, .addCostRes _
        | .nextCardPlayed filter, .subCostRes _
        | .nextCardPlayed filter, .suppressPhantasm
        | .nextCardPlayed filter, .grantKeyword _
        | .nextCardPlayed filter, .grantAttackAbility _
        | .nextCardPlayed filter, .nextPlayedCardSupertype _
        | .nextCardPlayed filter, .playedCardEntryCounter _
        | .nextCardPlayed filter, .nextPlayedCardPowerFromBase
        | .nextCardPlayed filter, .mayAttackAdditionalHero
        | .nextCardPlayed filter, .setBasePower _ => .nextAttackCard filter
        | .nextAttackCardFromArsenal filter, .addPower _
        | .nextAttackCardFromArsenal filter, .grantKeyword _ => .nextAttackCard filter true
        | .nextAttackWithCost kind, .addPower _
        | .nextAttackWithCost kind, .grantKeyword _ => .nextAttackWithCost kind
        | .nextAttack filter, .addPower _
        | .nextAttack filter, .attackAnyOpposingHero
        | .nextAttack filter, .grantKeyword _
        | .nextAttack filter, .grantAttackAbility _
        | .nextAttack filter, .addSupertype _
        | .nextAttack filter, .addCostRes _
        | .nextAttack filter, .subCostRes _
        | .nextAttack filter, .addPowerIfFewerDefenders _ _
        | .nextAttacks filter _, .addPower _
        | .nextAttacks filter _, .grantAttackAbility _ => .nextAttack filter
        | .nextCardCosts filter _, .addCostRes _
        | .nextCardCosts filter _, .subCostRes _ => .cardPlaysBy ctrl filter true
        | .nextDefend filter, .addDefense _ => .nextDefend filter
        | .nextDefendGroup who filter, .addDefense _ =>
          .nextDefendGroup (evalPlayerRef s ctrl who) filter
        | .nextMatchingDefender who filter, .addDefense _ =>
          .nextMatchingDefender (evalPlayerRef s ctrl who) filter
        | .matchingDefenders filter, .addDefense _ => .matchingDefenders filter
        | .allAttacks filter, .addPower _
        | .allAttacks filter, .grantAttackAbility _
        | .allAttacks filter, .addCostRes _
        | .allAttacks filter, .subCostRes _ => .allAttacks filter
        | .chainAttacks, .addPower _ | .chainAttacks, .addSupertype _ => .chainAttacks
        | .opposingAttacks, .addPower _ => .opposingAttacks ctrl
        | .attacksTargetingHero player, .addPower _ => .attacksTargetingHero (evalPlayerRef s ctrl player)
        | .attackingCards filter controllerOnly, .addPower _ =>
          .attackingCards (if controllerOnly then some ctrl else none) filter
        | .attackOrdinal ordinal, .addPower _ => .attackSubtypeOrdinal ordinal []
        | .attackSubtypeOrdinal ordinal subtypes, .addPower _
        | .attackSubtypeOrdinal ordinal subtypes, .grantKeyword _ => .attackSubtypeOrdinal ordinal subtypes
        | .liveAttacks filter only, .addPower _
        | .liveAttacks filter only, .addPowerWithKeyword _ _
        | .liveAttacks filter only, .grantKeyword _ => .liveAttacks filter only
        | .allFaceUpArsenalAttacks filter, .grantKeyword _ => .allFaceUpArsenalAttacks filter
        | .self_, .addPower _ | .obj .self_, .addPower _ =>
          if s.locate src == some .stack || (s.locate src == some (.player ctrl .arsenal) &&
              (s.obj? src).any (fun card => !card.faceDown)) then .playTrackedCard src else .obj src
        | .controlledDefenders player filter, .addDefense _ =>
          .controlledDefenders (evalPlayerRef s ctrl player) filter
        | .obj (.declared target), .setBasePower _ =>
          if s.locate target == some .stack then .playTrackedCard target else .obj target
        | .self_, .setBaseDefense _ | .obj .self_, .setBaseDefense _
        | .self_, .addNames _ | .obj .self_, .addNames _ => .obj src
        | .self_, .grantKeyword _ | .obj .self_, .grantKeyword _
        | .self_, .addDefense _ | .obj .self_, .addDefense _
        | .self_, .grantAttackAbility _ | .obj .self_, .grantAttackAbility _ =>
          if (s.locate src).any (fun | .player _ .arsenal => true | _ => false) then .playTrackedCard src else .obj src
        | .obj .currentAttack, .allowWeaponAttack =>
          (((s.combat.bind CombatChain.activeLink?).bind (·.attackSource)).map EffectTarget.obj).getD (.objects [])
        | .paidAttack id, .allowWeaponAttack =>
          match (s.obj? id).map Object.kind with
          | some (.attackProxy source _) =>
            if (s.characteristics source).any (fun live => live.types.contains .weapon || live.subtypes.contains .ally)
            then .obj source else .objects []
          | _ => .objects []
        | .obj (.declared id), .allowSecondWeaponAttack => .obj id
        | .paidAttack id, .allowSecondWeaponAttack =>
          match (s.obj? id).map Object.kind with
          | some (ObjectKind.attackProxy weapon _) => .obj weapon
          | _ => .objects []
        | .player player, .cantGainAttackActionPower => .playerAttacks (evalPlayerRef s ctrl player)
        | .player player, .addCostRes _
        | .player player, .nextActivationMayTargetAnyBanished _
        | .player player, .grantTappedAllyAttack _ _ _
        | .player player, .discountPlayAttackingInfectedHero _ _
        | .player player, .discountNextAttackTargetingHeroName _ _
        | .player player, .onlyPlayFromArsenal | .player player, .onlyPlayWithSupertype _
        | .player player, .waiveWeaponAttackBaseResources _ _
        | .player player, .forbidOpponentWeaponAttacks
        | .player player, .cantPlayGraveyardNamedDefenseReaction => .player (evalPlayerRef s ctrl player)
        | .obj ref, .denyArcaneDamageIncreases =>
          (evalObjRef src ref).map EffectTarget.playTrackedCard |>.getD (.objects [])
        | .allHeroes, .addTokenCreationMatching _ _ => .allHeroes
        | .player player, .addToNextEphemeralCreation _ | .player player, .extraNextSharpen _
        | .player player, .improveAttackPowerGain _ _
        | .player player, .nextArcaneCardDestroysFrozenArsenal
        | .player player, .addToFirstDamageOfNextCard _ _
        | .player player, .grantInstantDiscardShield _
        | .player player, .suppressOpponentsAttackHitTriggers
        | .player player, .doubleGoFishTriggers
        | .player player, .addTokenCreationMatching _ _
        | .player player, .addTokenCreation _ _ | .player player, .addToNextArcaneCard _ _ _
        | .player player, .nextCardAsInstant _ _ _ _ | .player player, .nextCardAsInstantWithEntryCounter _ _
        | .player player, .playMatchingCardsAsInstant _
        | .player player, .nextNonAttackActionGoAgain | .player player, .suppressAttackHitsOnHero
        | .player player, .replaceNextOpposingGoldDraw
        | .player player, .nextRunechantDamageUnpreventable | .player player, .denyArcanePreventionFromController
        | .player player, .denyPhysicalPreventionThisCombatChain | .player player, .replaceNextGoldAbilityDraw
        | .player player, .putOnDeckBottomInsteadOfTop
        | .player player, .replaceNextClashReveals
        | .player player, .combatParticipantPower _ _ _
        | .player player, .nextActionGoAgain | .player player, .cardTypePlayGoAgain _
        | .player player, .replaceNextLostWagerForDiscard
        | .player player, .reduceTokensFromActionEffects
        | .player player, .nextWagerPower _ _ _
        | .player player, .nextClashRevealBonus _ _
        | .player player, .drawOnEachClashWin _ | .player player, .extraTurnOnLethalDamage _
        | .player player, .wagerTokenBonus _ | .player player, .wagerOnHeroAttacks _ _ _
        | .player player, .nextMatchingActionGoAgain _ | .player player, .addPowerAgainstHeroTalent _ _
        | .player player, .addPowerAgainstMarkedHero _
        | .player player, .nextPlayedCardSupertype _
        | .player player, .discountNextCardPlayOrActivation _ _
        | .player player, .discountNextActivation _
        | .player player, .discountNextActivationSubtype _ _ =>
          .player (evalPlayerRef s ctrl player)
        | .player player, .extraBowInstantActivation => .player (evalPlayerRef s ctrl player)
        | .obj (.slot 0), .extraBowActivations _ =>
          (weaponTarget.map EffectTarget.obj).getD (.objects [])
        | .obj (.declared id), .extraBowActivations _ | .obj (.declared id), .allowWeaponAttack => .obj id
        | .player player, .allowAttackActionDefendFromArsenal | .player player, .extraDieIgnoreLowest
        | .player player, .cantCreateDiseaseTokens | .player player, .cantReceiveOpposingTokens =>
          .player (evalPlayerRef s ctrl player)
        | .hero player, .grantAttackAbility _
        | .hero player, .addIntellect _ | .hero player, .setBaseIntellect _
        | .hero player, .cantUntapUnless _ =>
          .objects (s.zone (.player (evalPlayerRef s ctrl player) .hero))
        | .allMatching player filter, .addPower _ | .allMatching player filter, .addDefense _ =>
          .matchingControlledCard (evalPlayerRef s ctrl player) filter
        | .allMatching player filter, .grantKeyword _ =>
          let controller := evalPlayerRef s ctrl player
          if filter.types.contains .weapon then .matchingControlledCard controller filter
          else .matchingCard controller filter
        | .allMatching player filter, _ => .matchingCard (evalPlayerRef s ctrl player) filter
        | .allMatchingCards filter, _ => .matchingAllCards filter
        | .allOpposingMatchingCards filter, _ => .matchingOpposingCards ctrl filter
        | .allOwnedMatchingCards owner filter, _ => .matchingOwnedCard (evalPlayerRef s ctrl owner) filter
        | .paidAttack id, _ => .obj id
        | .obj (.declared id), .addPower _ =>
          if s.locate id == some .stack ||
              (s.locate id == some (.player ctrl .arsenal) && (s.obj? id).any (!·.faceDown)) then
            .playTrackedCard id
          else .obj id
        | .obj (.declared id), .addDefense _ =>
          if (match mod with | .addDefenseOnNextDefend _ => true | _ => false) then .nextDefendObject id
          else if s.locate id == some .stack then .playTrackedCard id else .obj id
        | .obj (.declared id), .grantKeyword _ | .obj (.declared id), .bottomDeckOnGraveyard =>
          if s.locate id == some .stack then .playTrackedCard id else .obj id
        | .obj (.declared id), .nextCardAsInstant _ _ _ _ => .playTrackedCard id
        | .obj (.declared id), .grantAttackAbility _ | .obj (.declared id), .halveBaseDefenseRoundedUp
        | .obj (.declared id), .forbidAttackingEffectController => .obj id
        | .obj (.slot 0), _ => (weaponTarget.map EffectTarget.obj).getD (.objects [])
        | .sourceWeaponAttacks, _ => .weaponAttacks src
        | .targetedWeaponAttacks, _ => (weaponTarget.map EffectTarget.weaponAttacks).getD (.objects [])
        | .attacksWithWeapon weapon, _ =>
          ((evalObjRef src weapon).map EffectTarget.weaponAttacks).getD (.objects [])
        | .nextTargetedWeaponAttack, .subCostRes _ | .nextTargetedWeaponAttack, .addCostRes _
        | .nextTargetedWeaponAttack, .grantKeyword _ =>
          (weaponTarget.map EffectTarget.nextWeaponAttack).getD (.objects [])
        | .nextSourceWeaponAttack, .grantKeyword _ => .nextWeaponAttack src
        | .nextAttackFromPermanent source, .grantKeyword _ =>
          (evalObjRef src source).map EffectTarget.nextPermanentAttack |>.getD (.objects [])
        | .nextAttackWithWeapon weapon, .addPower _ =>
          (evalObjRef src weapon).map EffectTarget.nextWeaponAttack |>.getD (.objects [])
        | .triggerAttackSource, _ => .objects []
        | .arenaObjectsOfType player kind subtype, _ =>
          let affected := evalPlayerRef s ctrl player
          let arena := (allZones s.playerCount).filter Zone.isArena
          .objects ((arena.flatMap s.zone).filter fun id =>
            (s.obj? id).any (fun obj => !obj.faceDown) &&
            (s.characteristics id).any (fun c =>
              c.controller == affected && c.types.contains kind && subtype.all c.subtypes.contains))
        | _, _ => .matching (ctrl := some ctrl)
      let eff : ContinuousEffect :=
        { id := s.nextTimestamp
          source := src
          attackReactionSource := attackReactionEffectSource s src
          controller := ctrl
          target := target
          op := op
          duration := dur
          usesRemaining := match scope with
            | .nextAttacks _ count | .nextCardCosts _ count => count
            | _ => 1
          timestamp := ⟨s.nextTimestamp⟩ }
      { s with
        activeEffects := s.activeEffects ++ [eff]
        nextTimestamp := s.nextTimestamp + 1 }
    | none => s
  | _, _ => s

/-- `applyChainLinkMod` preserves the board structure and `playRollback`. -/
theorem applyChainLinkMod_fields (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (env : List (VarId × Int)) (scope : ModScope) (mod : ContinuousMod) (dur : Duration) :
    (applyChainLinkMod s ctrl src env scope mod dur).config = s.config ∧
    (applyChainLinkMod s ctrl src env scope mod dur).objects = s.objects ∧
    (applyChainLinkMod s ctrl src env scope mod dur).zones = s.zones ∧
    (applyChainLinkMod s ctrl src env scope mod dur).nextId = s.nextId ∧
    (applyChainLinkMod s ctrl src env scope mod dur).playRollback = s.playRollback := by
  unfold applyChainLinkMod
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases dur <;> cases s.combat <;>
        first
        | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | (dsimp only; split <;> first
          | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          | split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- Request a starting controller when changing the order changes the gain or its consumed reductions. -/
def chooseAttackPowerReplacement (s : GameState) (ctrl : PlayerId) (source : ObjId) (fromArsenal : Bool)
    (env : List (VarId × Int)) (scope : ModScope) (modifier : ContinuousMod) (duration : Duration) : Option Frame := do
  let .addPower amount := modifier | none
  if duration != .thisChainLink || (modifyPendingAction s ctrl source env scope modifier duration).isSome then none else
  let link ← s.combat.bind CombatChain.activeLink?
  if link.pendingPowerGainReductions.isEmpty || attackPowerGainForbidden s link then none else
  let attack ← link.attack
  let matchesTarget := match scope with
    | .obj (.slot index) => index == 0 && declaredAttackStillMatches s source link
    | .paidAttack id => id == attack
    | _ => true
  let own := attack == source || attackReactionEffectSource s source
  if !matchesTarget || (own && attackOwnOrReactionPowerForbidden s link) then none else
  let raw := evalNumExpr s ctrl env amount (some source)
  let outcome (reduceFirst : Bool) : List Nat × Int × List Nat :=
    let (effects, amount, waiting) := attackPowerReplacementResult s attack link raw reduceFirst
    (effects.map (·.id), amount, waiting)
  if raw ≤ 0 || outcome false == outcome true then none else
  let option (reduceFirst : Bool) := Effect.prim (.heroGroup
    (.settleAttackPowerReplacement attack link.linkId raw own reduceFirst))
  some (.chooseModal ctrl source fromArsenal env [option false, option true] s.active)

/-- Preserve the same board fields when a power gain first requires an ordering decision. -/
def grantEffectBoard (s : GameState) (ctrl : PlayerId) (source : ObjId) (fromArsenal : Bool)
    (env : List (VarId × Int)) (scope : ModScope) (modifier : ContinuousMod) (duration : Duration) : GameState :=
  if (chooseAttackPowerReplacement s ctrl source fromArsenal env scope modifier duration).isSome then s
  else applyChainLinkMod s ctrl source env scope modifier duration

/-- An ordering prompt changes neither physical objects nor rollback ownership. -/
theorem grantEffectBoard_fields (s : GameState) (ctrl : PlayerId) (source : ObjId) (fromArsenal : Bool)
    (env : List (VarId × Int)) (scope : ModScope) (modifier : ContinuousMod) (duration : Duration) :
    let board := grantEffectBoard s ctrl source fromArsenal env scope modifier duration
    board.config = s.config ∧ board.objects = s.objects ∧ board.zones = s.zones ∧
      board.nextId = s.nextId ∧ board.playRollback = s.playRollback := by
  unfold grantEffectBoard
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact applyChainLinkMod_fields s ctrl source env scope modifier duration

/-- Settle the destruction of all declared permanents, allowing modified play costs when requested
(CR 5.1.9a, 5.2.2b). -/
def destroySelectedCostPermanents (s : GameState) (p : PlayerId) (filter : CardFilter)
    (count : Nat) (selected : List ObjId) (allowReplaced : Bool := false) : Option (GameState × List Event) :=
  let candidates := permanentDestructionChoices s p filter
  if selected.length != count || selected.eraseDups != selected || !selected.all candidates.contains then none
  else
    let (destroyed, events) := destroyManyObjs s selected
    if allowReplaced || selected.all (fun id => events.contains (.destroyed id)) then
      some (destroyed, events)
    else none

private theorem destroySelectedCostPermanents_result {s s' : GameState} {p : PlayerId}
    {filter : CardFilter} {count : Nat} {selected : List ObjId} {events : List Event}
    {allowReplaced : Bool}
    (h : destroySelectedCostPermanents s p filter count selected allowReplaced = some (s', events)) :
    destroyManyObjs s selected = (s', events) := by
  unfold destroySelectedCostPermanents at h
  by_cases invalid : (selected.length != count || selected.eraseDups != selected ||
      !selected.all (permanentDestructionChoices s p filter).contains) = true
  · simp [invalid] at h
  · generalize hresult : destroyManyObjs s selected = outcome at h
    obtain ⟨destroyed, spent⟩ := outcome
    simp [invalid] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rfl

/-- Settling a declared destruction cost preserves the board and play snapshot fields. -/
theorem destroySelectedCostPermanents_inv {s s' : GameState} {p : PlayerId}
    {filter : CardFilter} {count : Nat} {selected : List ObjId} {events : List Event}
    {allowReplaced : Bool}
    (hwf : s.WF) (hok : s.OwnerOk)
    (h : destroySelectedCostPermanents s p filter count selected allowReplaced = some (s', events)) :
    s'.WF ∧ s'.OwnerOk ∧ s'.physIds.Perm s.physIds ∧ s'.config = s.config ∧ s'.playRollback = s.playRollback := by
  simpa only [destroySelectedCostPermanents_result h] using destroyManyObjs_inv selected hwf hok

/-- Settling a declared destruction cost preserves turn and result fields. -/
theorem destroySelectedCostPermanents_turn_result {s s' : GameState} {p : PlayerId}
    {filter : CardFilter} {count : Nat} {selected : List ObjId} {events : List Event}
    {allowReplaced : Bool}
    (h : destroySelectedCostPermanents s p filter count selected allowReplaced = some (s', events)) :
    s'.turn = s.turn ∧ s'.tournament = s.tournament ∧ s'.result = s.result := by
  simpa only [destroySelectedCostPermanents_result h] using destroyManyObjs_ttr selected s

/-- Choose distinct controlled permanents for a fixed destruction cost. -/
def permanentCostSelections : Nat → List ObjId → List (List ObjId)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | count + 1, id :: rest =>
    (permanentCostSelections count rest).map (id :: ·) ++ permanentCostSelections (count + 1) rest
termination_by _ candidates => candidates.length

/-- A face-up graveyard card that can still be pitched and satisfies the effect's requirements. -/
def graveyardPitchCandidates (s : GameState) (p : PlayerId) (filter : CardFilter) : List ObjId :=
  (s.faceUpGraveyardContents p).filter fun id =>
    canPitchCard s p id .graveyard && (s.objectFace? id).any (cardFaceMatches filter)

/-- Defer one pitch from a resolving effect when its resource replacements compete. -/
def effectPitchReplacement (s : GameState) (player : PlayerId) (id : ObjId)
    (plan : PitchEffectResume) : Option Frame :=
  let choices := orderedPitchResourceSources s player id
  if canPitchCard s player id plan.origin && 1 < choices.length then
    some (.choosePitchResourceReplacement player id choices (.effect plan))
  else none

/-- Prepare the pitch and its follow-up without revealing or moving a hidden card early. -/
def primitivePitchReplacement (s : GameState) (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool)
    (env : List (VarId × Int)) (primitive : Prim) : Option (Frame × List Event) := do
  let plan (origin : ZoneKind) : PitchEffectResume := ⟨origin, ctrl, src, fromArsenal, env, .nop, .nop, none⟩
  match primitive with
  | .revealDeckTop (.pitchMatching filter) =>
    let (id, card) ← revealedDeckTop s ctrl
    if !(s.revealedObjectFace? id).any (cardFaceMatches filter) then none
    else return (← effectPitchReplacement s ctrl id (plan .deck), [.revealed ctrl id card.id])
  | .revealDeckTop (.pitchAndKeepSource color) =>
    let (id, _) ← revealedDeckTop s ctrl
    let fallback := Effect.prim (.destroy .self_)
    let follow := if ((s.characteristics id).bind (·.color)) == some color then
        Effect.prim (.moveCard .self_ .deck .bottom true)
      else fallback
    let resume := { plan .deck with onSuccess := follow, onFailure := fallback }
    return (← effectPitchReplacement s ctrl id resume, [])
  | .lookAtDeckTop player (.pitchTop filter reward) =>
    let owner := evalPlayerRef s ctrl player
    let id ← (s.zone (.player owner .deck)).head?
    let follow := match reward with
      | .crowd kind => Effect.prim (.crowdRespond (.player (.seated owner)) kind)
      | .token token => .prim (.createToken (.seated owner) token 1)
    return (← effectPitchReplacement s owner id { plan .deck with reward := some (filter, follow) }, [])
  | .lookAtDeckTop player (.finishPrefixPitch viewed selected filter reward) =>
    let owner := evalPlayerRef s ctrl player
    let id ← selected.filter fun id =>
      viewed.contains id && (s.objectFace? id).any (cardFaceMatches filter)
    let follow := Effect.prim (.lookAtDeckTop (.seated owner) (.buryPrefix viewed reward))
    let resume := { plan .deck with onSuccess := follow, onFailure := follow }
    return (← effectPitchReplacement s owner id resume, [])
  | .banishedCardEffect (.pitchOrBanishHand filter count (.pitch (id :: remaining))) =>
    let follow := Effect.prim (.banishedCardEffect (.pitchOrBanishHand filter count (.pitch remaining)))
    let resume := { plan .hand with onSuccess := follow, onFailure := follow }
    return (← effectPitchReplacement s ctrl id resume, [])
  | _ => none

/-- Offer or perform an optional pitch from the graveyard (CR 8.5.44). -/
def pitchGraveyardEffectStep (s : GameState) (p : PlayerId) (source : ObjId) (filter : CardFilter)
    (selected : Option ObjId) : GameState × List Event × List Frame :=
  let candidates := graveyardPitchCandidates s p filter
  match selected with
  | none =>
    let choice : DeckSearchChoice := {
      destination := .player p .pitch, reveal := false, mayFail := true, shuffleAfter := false,
      searchesDeck := false, graveyardPitch := some (source, filter) }
    (s, [], if candidates.isEmpty then [] else [.chooseShuffleCards p 1 candidates [] false (some choice)])
  | some id =>
    if candidates.contains id then
      match pitchOne s p id .graveyard with
      | some (pitched, _, events) => (pitched, events, [])
      | none => (s, [], [])
    else (s, [], [])

private theorem pitchGraveyardEffectStep_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (p : PlayerId) (src : ObjId) (filter : CardFilter) (selected : Option ObjId) :
    let next := (pitchGraveyardEffectStep s p src filter selected).1
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧
      next.config = s.config ∧ next.playRollback = s.playRollback := by
  cases selected with
  | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  | some id =>
    unfold pitchGraveyardEffectStep
    dsimp only
    split
    · cases hp : pitchOne s p id .graveyard with
      | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
      | some result =>
        obtain ⟨state, current, events⟩ := result
        exact ⟨pitchOne_wf hwf hp, pitchOne_ownerOk hwf hok hp, pitchOne_physIds hwf hp,
          pitchOne_config_rollback hp⟩
    · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩

/-- The optional graveyard pitch does not advance the turn or change the match result. -/
theorem pitchGraveyardEffectStep_ttr (s : GameState) (p : PlayerId) (src : ObjId) (filter : CardFilter)
    (selected : Option ObjId) :
    let next := (pitchGraveyardEffectStep s p src filter selected).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  cases selected with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some id =>
    unfold pitchGraveyardEffectStep
    dsimp only
    split
    · cases hp : pitchOne s p id .graveyard with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some result =>
        obtain ⟨state, current, events⟩ := result
        exact pitchOne_ttr hp
    · exact ⟨rfl, rfl, rfl⟩

/-- Pitch the sampled hand card if it can be pitched and retain the face seen in the pitch. -/
def pitchSampledHandCard (s : GameState) (player : PlayerId) : GameState × List Event × Option CardFace :=
  let candidate := ((s.zone (.player player .hand)).head?).filter (canPitchCard s player ·)
  match candidate with
  | none => (s, [], none)
  | some id =>
    match pitchOne s player id with
    | none => (s, [], none)
    | some (pitched, _, events) => (pitched, events, pitched.pitchedCardFacesThisTurn.head?.map Prod.snd)

private theorem pitchSampledHandCard_inv {s : GameState} (hwf : s.WF) (hok : s.OwnerOk)
    (p : PlayerId) :
    let next := (pitchSampledHandCard s p).1
    next.WF ∧ next.OwnerOk ∧ next.physIds.Perm s.physIds ∧
      next.config = s.config ∧ next.playRollback = s.playRollback := by
  unfold pitchSampledHandCard
  dsimp only
  split
  · exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
  · rename_i id _
    cases hp : pitchOne s p id with
    | none => exact ⟨hwf, hok, List.Perm.refl _, rfl, rfl⟩
    | some result =>
      obtain ⟨state, current, events⟩ := result
      exact ⟨pitchOne_wf hwf hp, pitchOne_ownerOk hwf hok hp, pitchOne_physIds hwf hp,
        pitchOne_config_rollback hp⟩

/-- Pitching a randomly selected hand card preserves the turn, tournament, and result. -/
theorem pitchSampledHandCard_ttr (s : GameState) (p : PlayerId) :
    let next := (pitchSampledHandCard s p).1
    next.turn = s.turn ∧ next.tournament = s.tournament ∧ next.result = s.result := by
  unfold pitchSampledHandCard
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i id _
    cases hp : pitchOne s p id with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some result =>
      obtain ⟨state, current, events⟩ := result
      exact pitchOne_ttr hp

/-- Identify the top card a deck-destruction instruction is permitted to destroy. -/
def destructionDeckTop (s : GameState) (player : PlayerId) (filter : CardFilter)
    (onlyIfMatching : Bool) : List ObjId :=
  let top := (s.zone (.player player .deck)).take 1
  if onlyIfMatching then top.filter (fun id => (s.objectFace? id).any (cardFaceMatches filter)) else top

/-- Execute a single step of `Frame.run ctrl src fromArsenal env todo :: rest` (CR 1.7, 6.0).
Always succeeds (total), never returning `none`. -/
def interpRunStep (s : GameState) (ctrl : PlayerId) (src : ObjId) (fromArsenal : Bool)
    (env : List (VarId × Int)) (todo : List Effect) (rest : List Frame) :
    GameState × List Event :=
  match todo with
  | [] => ({ s with pending := rest }, [])
  | .nop :: more | .defendWithSourceEquipment _ :: more =>
    ({ s with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .prim p :: more =>
    let (s1, es, choices) := match primitivePitchReplacement s ctrl src fromArsenal env p with
      | some (choice, events) => (s, events, [choice])
      | none => execPrim s ctrl src env p
    let extra := choices.flatMap fun frame =>
      match frame with
      | .chooseShuffleCards player _ _ _ _ (some choice) =>
        if s.drawRevealSearchProhibited && choice.searchesDeck then
          if choice.shuffleAfter then [.chanceShuffle (.player (choice.shuffleDeckOwner.getD player) .deck)] else []
        else [frame]
      | _ => [frame]
    let rest := match p with
      | .substituteAttack _ _ =>
        let activeAttack (state : GameState) :=
          (state.combat.bind CombatChain.activeLink?).bind (·.attack)
        match activeAttack s, activeAttack s1 with
        | some old, some current => rest.map fun
          | .combatStep step attack => .combatStep step (if attack == old then current else attack)
          | frame => frame
        | _, _ => rest
      | _ => rest
    ({ s1 with pending := extra ++ [.run ctrl src fromArsenal env more] ++ rest }, es)
  | .seq es :: more =>
    ({ s with pending := .run ctrl src fromArsenal env (es.toList ++ more) :: rest }, [])
  | .ifThen cond t e :: more =>
    let chosen := if evalCondition s ctrl src fromArsenal cond then t else e
    ({ s with pending := .run ctrl src fromArsenal env (chosen :: more) :: rest }, [])
  | .may body ifDone :: more =>
    ({ s with
        pending := .chooseMay ctrl src fromArsenal env body ifDone ::
          .run ctrl src fromArsenal env more :: rest }, [])
  | .randomOne modes :: more =>
    let choice := if modes.toList.isEmpty then [] else [.chanceEffect ctrl src fromArsenal env modes.toList]
    ({ s with pending := choice ++ (.run ctrl src fromArsenal env more :: rest) }, [])
  | .chooseOne modes chooser :: more =>
    let ms := modes.toList
    let player := evalPlayerRef s ctrl chooser
    let decisionMaker := if player == ctrl then none else some player
    if ms.isEmpty then
      ({ s with pending := .run ctrl src fromArsenal env more :: rest }, [])
    else
      ({ s with
          pending := .chooseModal ctrl src fromArsenal env ms decisionMaker ::
            .run ctrl src fromArsenal env more :: rest }, [])
  | .rollDie6 bindVar branches cont :: more =>
    let extra := s.activeEffects.countP fun effect =>
      effect.target == .player ctrl && effect.op == .extraDieIgnoreLowest && !effect.waitsForNextTurn
    ({ s with
        pending := .chanceDie6 ⟨ctrl, src, fromArsenal, env, bindVar, branches, cont, extra⟩ extra [] ::
          .run ctrl src fromArsenal env more :: rest }, [])
  | .bindRevealTopCount pref n f bindVar cont :: more =>
    let target := evalPlayerRef s ctrl pref
    let topN := cardsForReveal s ((s.zone (.player target .deck)).take n)
    let revealed := topN.filterMap fun id =>
      (s.cardDefOf? id).map fun card => Event.revealed target id card.id
    let matched := topN.countP fun id =>
      (s.revealedObjectFace? id).any (cardFaceMatches f)
    ({ s with
        pending := .run ctrl src fromArsenal ((bindVar, Int.ofNat matched) :: env) [cont] ::
          .run ctrl src fromArsenal env more :: rest }, revealed)
  | .pitchGraveyardCard filter selected :: more =>
    let choice := (selected.filter (graveyardPitchCandidates s ctrl filter).contains).bind fun id =>
      effectPitchReplacement s ctrl id ⟨.graveyard, ctrl, src, fromArsenal, env, .nop, .nop, none⟩
    let next := Frame.run ctrl src fromArsenal env more :: rest
    match choice with
    | some choice => ({ s with pending := choice :: next }, [])
    | none =>
      let (state, events, extra) := pitchGraveyardEffectStep s ctrl src filter selected
      ({ state with pending := extra ++ next }, events)
  | .bindRevealTopPitch pref bindVar cont fallbackPitch :: more =>
    let target := evalPlayerRef s ctrl pref
    let revealed := revealedDeckTop s target
    let pitch := (revealed.map fun (_, card) => card.front.pitch.getD 0).or fallbackPitch
    let next := pitch.toList.map fun value =>
      Frame.run ctrl src fromArsenal ((bindVar, Int.ofNat value) :: env) [cont]
    let events := revealed.toList.map fun (id, card) => Event.revealed target id card.id
    ({ s with pending := next ++ (.run ctrl src fromArsenal env more :: rest) }, events)
  | .bindBanishTopCount pref n filter bindVar cont onlyIfMatched :: more =>
    let player := evalPlayerRef s ctrl pref
    let top := (s.zone (.player player .deck)).take n
    let (banished, events) := banishManyObjs s ctrl false top
    let matched := events.countP fun
      | .banished _ id false _ =>
        (banished.objectFace? id).any fun face =>
          let power := ((banished.characteristics id).bind (·.power)).or face.power
          cardFaceMatches filter { face with power }
      | _ => false
    let body := if onlyIfMatched && matched == 0 then .nop else cont
    ({ banished with
        pending := .run ctrl src fromArsenal ((bindVar, Int.ofNat matched) :: env) [body] ::
          .run ctrl src fromArsenal env more :: rest }, events)
  | .bindNumber bindVar value cont :: more =>
    let number := evalNumExpr s ctrl env value (some src)
    ({ s with
        pending := .run ctrl src fromArsenal ((bindVar, number) :: env) [cont] ::
          .run ctrl src fromArsenal env more :: rest }, [])
  | .destroyAttackSourceOnCombatClose attack :: more =>
    let physical := ((evalObjRef src attack).bind s.obj?).bind fun object =>
      match object.kind with
      | .attackProxy source _ => some source
      | _ => none
    let body := .prim (.destroy (.declared (physical.getD src)))
    let registered := registerDelayedEffect s ctrl src .combatClose body (if physical.isSome then 1 else 0)
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onCombatClose body :: more =>
    let registered := registerDelayedEffect s ctrl src .combatClose body
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .chooseArenaOpponent onEndPhase onTargeted selected :: more =>
    let opponents := heroEffectOrder s ctrl false
    let watches : List DelayedTrigger := (selected.filter opponents.contains).toList.map fun player => {
      id := s.nextTimestamp, controller := ctrl, source := src, sourceLki := some (captureLki s src ctrl)
      watch := .arenaOpponent player onTargeted
      effect := (onEndPhase.bindHeroTarget player).getD onEndPhase }
    let choices := if selected.isSome then [] else opponents.map fun player =>
      Effect.chooseArenaOpponent onEndPhase onTargeted (some player)
    let next := match choices with
      | [] => []
      | [only] => [.run ctrl src fromArsenal env [only]]
      | _ => [Frame.chooseModal ctrl src fromArsenal env choices]
    ({ s with
        delayedTriggers := s.delayedTriggers ++ watches
        nextTimestamp := s.nextTimestamp + watches.length
        pending := next ++ (.run ctrl src fromArsenal env more :: rest) }, [])
  | .onGoAgainThisTurn body target :: more =>
    let registered := registerDelayedEffect s ctrl src (.goAgainThisTurn s.turn target) body
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onAttackHitThisTurn watch body :: more =>
    let weapon := match watch.weapon with
      | .playTarget =>
        let target := (s.layerMeta.get? src.n).bind (·.weaponTarget)
        (target.map DelayedHitWeapon.exact).getD .playTarget
      | weapon => weapon
    let count := match weapon with
      | .any | .exact _ => 1
      | .playTarget | .targetSlot _ => 0
    let registered := registerDelayedEffect s ctrl src (.attackHitThisTurn s.turn { watch with weapon }) body count
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onAttackActionHitsThisChain body :: more =>
    let count := if s.combat.isSome then 1 else 0
    let registered := registerDelayedEffect s ctrl src .attackActionHitsThisChain body count
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onHeroDamageThisTurn watch body :: more =>
    let registered := registerDelayedEffect s ctrl src (.heroDamageThisTurn watch s.turn) body
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onPlayerEndPhase player body :: more =>
    let registered := registerDelayedEffect s ctrl src (.playerEndPhase (evalPlayerRef s ctrl player)) body
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onWeaponAttackThisTurn body filter once :: more =>
    let registered := registerDelayedEffect s ctrl src (.weaponAttackThisTurn s.turn filter once) body
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onAttackMarkedHeroThisTurn once body :: more =>
    let registered := registerDelayedEffect s ctrl src (.attackMarkedHeroThisTurn s.turn once) body
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onBoostThisTurn body :: more =>
    let s1 := registerDelayedEffect s ctrl src (.boostThisTurn s.turn) body
    ({ s1 with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .installNextBoostBanishThisTurn filter :: more =>
    let registered := registerDelayedEffect s ctrl src (.nextBoostBanishThisTurn s.turn filter) .nop
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onNextBanishedCardThisTurn filter body :: more =>
    let s1 := registerDelayedEffect s ctrl src (.nextBanishedCardThisTurn s.turn filter) body
    ({ s1 with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onContractCompletedThisTurn once body :: more =>
    let registered := registerDelayedEffect s ctrl src (.contractCompletedThisTurn s.turn once) body
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onNextActionCardThisTurn minCost body :: more =>
    let s1 := registerDelayedEffect s ctrl src (.nextActionCardThisTurn s.turn minCost) body
    ({ s1 with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onNextInstantCardThisLink body auraTarget :: more =>
    let link := (s.combat.bind CombatChain.activeLink?).filter fun link => link.attack == some src
    let id := (link.map (·.linkId)).getD ⟨0⟩
    let s1 := registerDelayedEffect s ctrl src (.nextInstantCardThisLink s.turn id auraTarget)
      body (if link.isSome then 1 else 0)
    ({ s1 with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .ampOnAuraDepartureThisTurn filter amount :: more =>
    let registered := registerDelayedEffect s ctrl src (.arenaAuraDepartureThisTurn s.turn filter)
      (.prim (.amp .controller amount))
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onNextHeroArcaneDamageCreate token :: more =>
    let registered := registerDelayedEffect s ctrl src (.nextHeroArcaneDamageThisTurn s.turn token) .nop
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onNextArcaneDamageCreate token :: more =>
    let registered := registerDelayedEffect s ctrl src (.nextArcaneDamageThisTurn s.turn)
      (.prim (.createToken .controller token 1))
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .onNextTalentFusionThisTurn talent body :: more =>
    let registered := registerDelayedEffect s ctrl src (.nextTalentFusionThisTurn s.turn talent) body
    ({ registered with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .discardTopOfHand pref filter ifMatches otherwise :: more =>
    let player := evalPlayerRef s ctrl pref
    let hand := s.zone (.player player .hand)
    let (discarded, events) := discardManyObjs s player (hand.take 1)
    let matched := events.any (fun | .discarded _ _ => true | _ => false) &&
      hand.head?.any fun id =>
        match s.objectFace? id, s.characteristics id with
        | some face, some live => cardFaceMatches filter { face with
            name := live.name, splitNames := live.names, types := live.types, subtypes := live.subtypes,
            supertypes := live.supertypes, keywords := live.keywords,
            power := live.power, cost := live.cost, color := live.color, extraColors := live.extraColors, defense := live.baseDefense }
        | _, _ => false
    let next := if matched then ifMatches else otherwise
    ({ discarded with pending := .run ctrl src fromArsenal env (next :: more) :: rest }, markRandomDiscards events)
  | .pitchTopOfHand pref filter reward :: more =>
    let player := evalPlayerRef s ctrl pref
    let choice := ((s.zone (.player player .hand)).head?).bind fun id =>
      effectPitchReplacement s player id ⟨.hand, ctrl, src, fromArsenal, env, .nop, .nop, some (filter, reward)⟩
    match choice with
    | some choice => ({ s with pending := choice :: .run ctrl src fromArsenal env more :: rest }, [])
    | none =>
      let (pitched, events, face) := pitchSampledHandCard s player
      let next := if face.any (cardFaceMatches filter) then reward :: more else more
      ({ pitched with pending := .run ctrl src fromArsenal env next :: rest }, events)
  | .discardChosen pref eligible classify ifMatches otherwise bindPitch :: more =>
    let player := evalPlayerRef s ctrl pref
    let choices := (s.zone (.player player .hand)).filter fun id =>
      (s.objectFace? id).any (cardFaceMatches eligible)
    let extra := if choices.isEmpty then [] else
      [.chooseDiscard player 1 choices [] (some ⟨ctrl, src, fromArsenal, env, classify, ifMatches, otherwise, bindPitch⟩)]
    ({ s with pending := extra ++ [.run ctrl src fromArsenal env more] ++ rest }, [])
  | .decompose reward :: more =>
    let graveyard := (s.zone (.player ctrl .graveyard)).filter fun id =>
      (s.obj? id).any (fun object => object.kind.isCard && !object.faceDown)
    let earth := graveyard.filter fun id =>
      (s.characteristics id).any (·.supertypes.contains (.talent .earth))
    let actions := graveyard.filter fun id => (s.characteristics id).any (·.types.contains .action)
    let plan : DecomposeSelection := { earth, actions, source := src, fromArsenal, env, reward }
    let candidates := plan.continuations [] graveyard
    let choice : DeckSearchChoice :=
      { destination := .player ctrl .banished, reveal := false, mayFail := true,
        shuffleAfter := false, searchesDeck := false, decomposing := some plan }
    let follow := if candidates.isEmpty then [] else [.chooseShuffleCards ctrl 3 candidates [] false (some choice)]
    ({ s with pending := follow ++ [.run ctrl src fromArsenal env more] ++ rest }, [])
  | .banishChosen pref zone optional classify ifMatches otherwise eligible excluded :: more =>
    let player := evalPlayerRef s ctrl pref
    let publicZone := zone == .soul || zone == .graveyard
    let chooser := if publicZone then ctrl else player
    let excluded := excluded.bind (evalObjRef src)
    let candidates := if zone == .hand || zone == .arsenal || publicZone then
        ((zoneOfRef player zone).map s.zone).getD [] |>.filter fun id =>
          excluded != some id && (!publicZone || (s.obj? id).any (!·.faceDown)) &&
            (eligible == .any || (s.objectFace? id).any (cardFaceMatches eligible))
      else []
    let follow := if candidates.isEmpty then [] else
      let choice : DeckSearchChoice :=
        { destination := .player player .banished, reveal := false, mayFail := optional,
          shuffleAfter := false, searchesDeck := false,
          banishContinuation := some ⟨ctrl, src, fromArsenal, env, classify, ifMatches, otherwise, none⟩ }
      [.chooseShuffleCards chooser 1 candidates [] false (some choice)]
    ({ s with pending := follow ++ [.run ctrl src fromArsenal env more] ++ rest }, [])
  | .chooseGraveyardSplit filter first :: more =>
    let graveyard := (s.zone (.player ctrl .graveyard)).filter (matchesPublicCombatCard s filter ·)
    let names (id : ObjId) :=
      ((s.characteristics id).map DerivedChars.allNames |>.getD []).map CardFace.nameWords
    let continuation := Frame.run ctrl src fromArsenal env more
    let offer (choices : List Effect) := match choices with
      | [] => []
      | [only] => [.run ctrl src fromArsenal env [only]]
      | _ => [.chooseModal ctrl src fromArsenal env choices]
    let banish (id : ObjId) := Effect.prim (.banish (.declared id) false)
    let choice := match first.filter graveyard.contains with
      | none => offer (graveyard.map fun id => .chooseGraveyardSplit filter (some id))
      | some first =>
        let firstNames := names first
        let other := graveyard.filter fun id =>
          let otherNames := names id
          id != first && !(firstNames.all otherNames.contains && otherNames.all firstNames.contains)
        if other.isEmpty then offer [banish first] else
          offer (other.map fun second =>
            let move (banished top : ObjId) := Effect.seqL [
              banish banished, .prim (.moveCard (.declared top) .deck .top false)]
            let enemies := (heroEffectOrder s ctrl false).map fun rival =>
              Effect.chooseOneL [move first second, move second first] (.seated rival)
            match enemies with
            | [only] => only
            | _ => Effect.chooseOneL enemies)
    ({ s with pending := choice ++ (continuation :: rest) }, [])
  | .damageOpposingHeroes kind amount :: more =>
    let frames := opposingDamageBatchFrames s ctrl src kind amount
    ({ s with pending := frames ++ [.run ctrl src fromArsenal env more] ++ rest }, [])
  | .opponentsDestroyPermanent filter :: more =>
    let effects := (heroEffectOrder s ctrl false).map fun player =>
      Effect.destroyPermanentChoice (.seated player) filter false .nop .nop
    ({ s with pending := .run ctrl src fromArsenal env (effects ++ more) :: rest }, [])
  | .destroyPermanentChoice player filter optional ifDestroyed otherwise controller :: more =>
    let chooser := evalPlayerRef s ctrl player
    let owner := (controller.map (evalPlayerRef s ctrl)).getD chooser
    let finish := (permanentDestructionChoices s owner filter).map fun selected =>
      Effect.finishDestroyPermanentChoice owner filter selected ifDestroyed otherwise chooser
    let next := .run ctrl src fromArsenal env more
    let choosing := match if optional then otherwise :: finish else finish with
      | [] => [.run ctrl src fromArsenal env [otherwise]]
      | [single] => [.run ctrl src fromArsenal env [single]]
      | modes => [.chooseModal ctrl src fromArsenal env modes (some chooser)]
    ({ s with pending := choosing ++ (next :: rest) }, [])
  | .mayDestroyPermanentsToPay player filter count reward :: more =>
    let chooser := evalPlayerRef s ctrl player
    let candidates := permanentDestructionChoices s chooser filter
    let offered := (permanentCostSelections count candidates).map fun selected =>
      Effect.payDestroyedPermanents chooser filter count selected reward
    let continuation := Frame.run ctrl src fromArsenal env more
    let select := if offered.isEmpty then [] else [.chooseModal ctrl src fromArsenal env (.nop :: offered) (some chooser)]
    ({ s with pending := select ++ (continuation :: rest) }, [])
  | .mayTapPermanent filter reward :: more =>
    let hero := if filter.types.contains .hero then
        (s.heroTargetObject? ctrl).filter (fun id => (s.objectFace? id).any (cardFaceMatches filter))
      else none
    let eligible := hero.toList ++ permanentDestructionChoices s ctrl filter
    let candidates := eligible.filter fun id => (s.obj? id).any (!·.tapped)
    let options := candidates.map fun id => Effect.seqL [
      .prim (.tapHeroOrPermanent (.seated ctrl) filter (some id)), reward ]
    let continuation := Frame.run ctrl src fromArsenal env more
    let select := if options.isEmpty then [] else
      [Frame.chooseModal ctrl src fromArsenal env (.nop :: options)]
    ({ s with pending := select ++ (continuation :: rest) }, [])
  | .payDestroyedPermanents player filter count selected reward :: more =>
    match destroySelectedCostPermanents s player filter count selected with
    | none => ({ s with pending := .run ctrl src fromArsenal env more :: rest }, [])
    | some (paid, events) =>
      ({ paid with pending := .run ctrl src fromArsenal env (reward :: more) :: rest }, events)
  | .finishDestroyPermanentChoice player filter selected ifDestroyed otherwise _ :: more =>
    let (paid, events) := destroyManyObjsByEffect s ctrl (chosenDestruction s player filter selected)
    let follow := if events.contains (.destroyed selected) then ifDestroyed else otherwise
    ({ paid with pending := .run ctrl src fromArsenal env (follow :: more) :: rest }, events)
  | .destroyThen object reward :: more =>
    let targets := (evalObjRef src object).toList
    let (paid, events) := destroyManyObjsByEffect s ctrl targets
    let follow := if targets.any (fun id => events.contains (.destroyed id)) then reward :: more else more
    ({ paid with pending := .run ctrl src fromArsenal env follow :: rest }, events)
  | .destroyDeckTop player filter reward onlyIfMatching :: more =>
    let target := evalPlayerRef s ctrl player
    let cards := destructionDeckTop s target filter onlyIfMatching
    let (destroyed, events) := destroyManyObjsByEffect s ctrl cards
    let matched := if onlyIfMatching then !cards.isEmpty else cards.any fun id =>
      events.contains (.destroyed id) && (s.objectFace? id).any (cardFaceMatches filter)
    let follow := if matched then reward :: more else more
    ({ destroyed with pending := .run ctrl src fromArsenal env follow :: rest }, events)
  | .grant scope mod dur :: more =>
    let decision := chooseAttackPowerReplacement s ctrl src fromArsenal env scope mod dur
    let s1 := grantEffectBoard s ctrl src fromArsenal env scope mod dur
    ({ s1 with pending := decision.toList ++ (.run ctrl src fromArsenal env more :: rest) }, [])
  | .custom _ _ :: more =>
    ({ s with pending := .run ctrl src fromArsenal env more :: rest }, [])
  | .unlessPayResources pref amount otherwise :: more =>
    let payment : EffectResourcePayment :=
      { payer := evalPlayerRef s ctrl pref, controller := ctrl, source := src,
        fromArsenal, env, amount, otherwise }
    ({ s with pending := .chooseEffectPayment payment :: .run ctrl src fromArsenal env more :: rest }, [])
  | .mayPayResources pref amount whenPaid :: more =>
    let payment : EffectResourcePayment :=
      { payer := evalPlayerRef s ctrl pref, controller := ctrl, source := src,
        fromArsenal, env, amount, otherwise := .nop, whenPaid }
    ({ s with pending := .chooseEffectPayment payment :: .run ctrl src fromArsenal env more :: rest }, [])
  | .heave amount surge :: more =>
    let next := .run ctrl src fromArsenal env more :: rest
    let ready := (s.zone (.player ctrl .hand)).contains src && s.hasArsenalSpace ctrl
    let payment : EffectResourcePayment :=
      { payer := ctrl, controller := ctrl, source := src, fromArsenal, env, amount, otherwise := .nop
        whenPaid := .prim (.heaveToArsenal surge amount), reservedHandCard := some src }
    ({ s with pending := (if ready then .chooseEffectPayment payment :: next else next) }, [])

/-- **L4** (`WF` preservation for `interpRunStep`): stepping any `Effect` preserves `WF`. -/
theorem interpRunStep_wf {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (ctrl : PlayerId)
    (src : ObjId) (fromArsenal : Bool) (env : List (VarId × Int)) (todo : List Effect)
    (rest : List Frame) :
    (interpRunStep s ctrl src fromArsenal env todo rest).1.WF := by
  cases todo with
  | nil => exact GameState.WF.congr hwf rfl rfl rfl rfl
  | cons eff more =>
    cases eff with
    | nop | seq _ | randomOne _ | ifThen _ _ _ | may _ _ | rollDie6 _ _ _ | bindRevealTopCount _ _ _ _ _
    | bindRevealTopPitch _ _ _ _ | bindNumber _ _ _
    | onCombatClose _ | destroyAttackSourceOnCombatClose _ | onGoAgainThisTurn _ _ | chooseArenaOpponent _ _ _ | onAttackActionHitsThisChain _ | onHeroDamageThisTurn _ _ | onNextTalentFusionThisTurn _ _ | onNextHeroArcaneDamageCreate _ | onNextArcaneDamageCreate _ | ampOnAuraDepartureThisTurn _ _ | onPlayerEndPhase _ _
    | onBoostThisTurn _ | installNextBoostBanishThisTurn _ | onWeaponAttackThisTurn _ _ _ | onAttackMarkedHeroThisTurn _ _ | onAttackHitThisTurn _ _ | onNextActionCardThisTurn _ _ | onNextInstantCardThisLink _ _ | onNextBanishedCardThisTurn _ _ | onContractCompletedThisTurn _ _
    | discardChosen _ _ _ _ _ _ | decompose _ | banishChosen _ _ _ _ _ _ _ _ | destroyPermanentChoice _ _ _ _ _ _ | opponentsDestroyPermanent _ | damageOpposingHeroes _ _ | chooseGraveyardSplit _ _ | mayDestroyPermanentsToPay _ _ _ _ | mayTapPermanent _ _ | custom _ _
    | unlessPayResources _ _ _ | mayPayResources _ _ _ | heave _ _ | defendWithSourceEquipment _ =>
      exact GameState.WF.congr hwf rfl rfl rfl rfl
    | pitchGraveyardCard filter selected =>
      unfold interpRunStep
      dsimp only
      split
      · exact GameState.WF.congr hwf rfl rfl rfl rfl
      · exact GameState.WF.congr (pitchGraveyardEffectStep_inv hwf hok ctrl src filter selected).1 rfl rfl rfl rfl
    | bindBanishTopCount pref n _ _ _ _ =>
      let target := evalPlayerRef s ctrl pref
      have h := banishManyObjs_inv ctrl false ((s.zone (.player target .deck)).take n) hwf hok
      exact GameState.WF.congr h.1 rfl rfl rfl rfl
    | pitchTopOfHand pref _ _ =>
      unfold interpRunStep
      dsimp only
      split
      · exact GameState.WF.congr hwf rfl rfl rfl rfl
      · exact GameState.WF.congr (pitchSampledHandCard_inv hwf hok (evalPlayerRef s ctrl pref)).1 rfl rfl rfl rfl
    | discardTopOfHand pref _ _ _ =>
      exact GameState.WF.congr (discardManyObjs_inv (evalPlayerRef s ctrl pref) _ hwf hok).1 rfl rfl rfl rfl
    | payDestroyedPermanents player filter count selected _ =>
      simp only [interpRunStep]
      cases hpaid : destroySelectedCostPermanents s player filter count selected with
      | none => exact GameState.WF.congr hwf rfl rfl rfl rfl
      | some _ => exact GameState.WF.congr (destroySelectedCostPermanents_inv hwf hok hpaid).1 rfl rfl rfl rfl
    | finishDestroyPermanentChoice player filter selected _ _ _ =>
      have h := destroyManyObjsByEffect_inv ctrl (chosenDestruction s player filter selected) hwf hok
      exact GameState.WF.congr h.1 rfl rfl rfl rfl
    | destroyThen object _ =>
      have h := destroyManyObjsByEffect_inv ctrl (evalObjRef src object).toList hwf hok
      exact GameState.WF.congr h.1 rfl rfl rfl rfl
    | destroyDeckTop player filter _ onlyIfMatching =>
      let top := destructionDeckTop s (evalPlayerRef s ctrl player) filter onlyIfMatching
      have h := destroyManyObjsByEffect_inv ctrl top hwf hok
      exact GameState.WF.congr h.1 rfl rfl rfl rfl
    | grant scope mod dur =>
      have hf := grantEffectBoard_fields s ctrl src fromArsenal env scope mod dur
      exact GameState.WF.congr hwf hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1
    | chooseOne modes _ =>
      unfold interpRunStep; dsimp only
      split <;> exact GameState.WF.congr hwf rfl rfl rfl rfl
    | prim p =>
      cases planned : primitivePitchReplacement s ctrl src fromArsenal env p with
      | none =>
        simp only [interpRunStep, planned]
        exact GameState.WF.congr (execPrim_wf hwf hok ctrl src env p) rfl rfl rfl rfl
      | some value =>
        obtain ⟨choice, events⟩ := value
        simp only [interpRunStep, planned]
        exact GameState.WF.congr hwf rfl rfl rfl rfl

/-- **L4** (`OwnerOk` preservation for `interpRunStep`): stepping any `Effect` preserves `OwnerOk`. -/
theorem interpRunStep_ownerOk {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (ctrl : PlayerId)
    (src : ObjId) (fromArsenal : Bool) (env : List (VarId × Int)) (todo : List Effect)
    (rest : List Frame) :
    (interpRunStep s ctrl src fromArsenal env todo rest).1.OwnerOk := by
  cases todo with
  | nil => exact GameState.OwnerOk.congr hok rfl rfl
  | cons eff more =>
    cases eff with
    | nop | seq _ | randomOne _ | ifThen _ _ _ | may _ _ | rollDie6 _ _ _ | bindRevealTopCount _ _ _ _ _
    | bindRevealTopPitch _ _ _ _ | bindNumber _ _ _
    | onCombatClose _ | destroyAttackSourceOnCombatClose _ | onGoAgainThisTurn _ _ | chooseArenaOpponent _ _ _ | onAttackActionHitsThisChain _ | onHeroDamageThisTurn _ _ | onNextTalentFusionThisTurn _ _ | onNextHeroArcaneDamageCreate _ | onNextArcaneDamageCreate _ | ampOnAuraDepartureThisTurn _ _ | onPlayerEndPhase _ _
    | onBoostThisTurn _ | installNextBoostBanishThisTurn _ | onWeaponAttackThisTurn _ _ _ | onAttackMarkedHeroThisTurn _ _ | onAttackHitThisTurn _ _ | onNextActionCardThisTurn _ _ | onNextInstantCardThisLink _ _ | onNextBanishedCardThisTurn _ _ | onContractCompletedThisTurn _ _
    | discardChosen _ _ _ _ _ _ | decompose _ | banishChosen _ _ _ _ _ _ _ _ | destroyPermanentChoice _ _ _ _ _ _ | opponentsDestroyPermanent _ | damageOpposingHeroes _ _ | chooseGraveyardSplit _ _ | mayDestroyPermanentsToPay _ _ _ _ | mayTapPermanent _ _ | custom _ _
    | unlessPayResources _ _ _ | mayPayResources _ _ _ | heave _ _ | defendWithSourceEquipment _ =>
      exact GameState.OwnerOk.congr hok rfl rfl
    | pitchGraveyardCard filter selected =>
      unfold interpRunStep
      dsimp only
      split
      · exact GameState.OwnerOk.congr hok rfl rfl
      · exact GameState.OwnerOk.congr (pitchGraveyardEffectStep_inv hwf hok ctrl src filter selected).2.1 rfl rfl
    | bindBanishTopCount pref n _ _ _ _ =>
      let target := evalPlayerRef s ctrl pref
      have h := banishManyObjs_inv ctrl false ((s.zone (.player target .deck)).take n) hwf hok
      exact GameState.OwnerOk.congr h.2.1 rfl rfl
    | pitchTopOfHand pref _ _ =>
      unfold interpRunStep
      dsimp only
      split
      · exact GameState.OwnerOk.congr hok rfl rfl
      · exact GameState.OwnerOk.congr (pitchSampledHandCard_inv hwf hok (evalPlayerRef s ctrl pref)).2.1 rfl rfl
    | discardTopOfHand pref _ _ _ =>
      exact GameState.OwnerOk.congr (discardManyObjs_inv (evalPlayerRef s ctrl pref) _ hwf hok).2.1 rfl rfl
    | payDestroyedPermanents player filter count selected _ =>
      simp only [interpRunStep]
      cases hpaid : destroySelectedCostPermanents s player filter count selected with
      | none => exact GameState.OwnerOk.congr hok rfl rfl
      | some _ => exact GameState.OwnerOk.congr (destroySelectedCostPermanents_inv hwf hok hpaid).2.1 rfl rfl
    | finishDestroyPermanentChoice player filter selected _ _ _ =>
      have h := destroyManyObjsByEffect_inv ctrl (chosenDestruction s player filter selected) hwf hok
      exact GameState.OwnerOk.congr h.2.1 rfl rfl
    | destroyThen object _ =>
      have h := destroyManyObjsByEffect_inv ctrl (evalObjRef src object).toList hwf hok
      exact GameState.OwnerOk.congr h.2.1 rfl rfl
    | destroyDeckTop player filter _ onlyIfMatching =>
      let top := destructionDeckTop s (evalPlayerRef s ctrl player) filter onlyIfMatching
      have h := destroyManyObjsByEffect_inv ctrl top hwf hok
      exact GameState.OwnerOk.congr h.2.1 rfl rfl
    | grant scope mod dur =>
      have hf := grantEffectBoard_fields s ctrl src fromArsenal env scope mod dur
      exact GameState.OwnerOk.congr hok hf.2.1 hf.2.2.1
    | chooseOne modes _ =>
      unfold interpRunStep; dsimp only
      split <;> exact GameState.OwnerOk.congr hok rfl rfl
    | prim p =>
      cases planned : primitivePitchReplacement s ctrl src fromArsenal env p with
      | none =>
        simp only [interpRunStep, planned]
        exact GameState.OwnerOk.congr (execPrim_ownerOk hwf hok ctrl src env p) rfl rfl
      | some value =>
        obtain ⟨choice, events⟩ := value
        simp only [interpRunStep, planned]
        exact GameState.OwnerOk.congr hok rfl rfl

/-- **L4** (I1 `physIds` preservation for `interpRunStep`): stepping any `Effect` preserves physical
cards. -/
theorem interpRunStep_physIds {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (ctrl : PlayerId)
    (src : ObjId) (fromArsenal : Bool) (env : List (VarId × Int)) (todo : List Effect)
    (rest : List Frame) :
    (interpRunStep s ctrl src fromArsenal env todo rest).1.physIds.Perm s.physIds := by
  cases todo with
  | nil => exact List.Perm.refl _
  | cons eff more =>
    cases eff with
    | nop | seq _ | randomOne _ | ifThen _ _ _ | may _ _ | rollDie6 _ _ _ | bindRevealTopCount _ _ _ _ _
    | bindRevealTopPitch _ _ _ _ | bindNumber _ _ _
    | onCombatClose _ | destroyAttackSourceOnCombatClose _ | onGoAgainThisTurn _ _ | chooseArenaOpponent _ _ _ | onAttackActionHitsThisChain _ | onHeroDamageThisTurn _ _ | onNextTalentFusionThisTurn _ _ | onNextHeroArcaneDamageCreate _ | onNextArcaneDamageCreate _ | ampOnAuraDepartureThisTurn _ _ | onPlayerEndPhase _ _
    | onBoostThisTurn _ | installNextBoostBanishThisTurn _ | onWeaponAttackThisTurn _ _ _ | onAttackMarkedHeroThisTurn _ _ | onAttackHitThisTurn _ _ | onNextActionCardThisTurn _ _ | onNextInstantCardThisLink _ _ | onNextBanishedCardThisTurn _ _ | onContractCompletedThisTurn _ _
    | discardChosen _ _ _ _ _ _ | decompose _ | banishChosen _ _ _ _ _ _ _ _ | destroyPermanentChoice _ _ _ _ _ _ | opponentsDestroyPermanent _ | damageOpposingHeroes _ _ | chooseGraveyardSplit _ _ | mayDestroyPermanentsToPay _ _ _ _ | mayTapPermanent _ _ | custom _ _
    | unlessPayResources _ _ _ | mayPayResources _ _ _ | heave _ _ | defendWithSourceEquipment _ =>
      exact List.Perm.refl _
    | pitchGraveyardCard filter selected =>
      unfold interpRunStep
      dsimp only
      split
      · exact List.Perm.refl _
      · exact (pitchGraveyardEffectStep_inv hwf hok ctrl src filter selected).2.2.1
    | bindBanishTopCount pref n _ _ _ _ =>
      let target := evalPlayerRef s ctrl pref
      have h := banishManyObjs_inv ctrl false ((s.zone (.player target .deck)).take n) hwf hok
      exact h.2.2.1
    | pitchTopOfHand pref _ _ =>
      unfold interpRunStep
      dsimp only
      split
      · exact List.Perm.refl _
      · exact (pitchSampledHandCard_inv hwf hok (evalPlayerRef s ctrl pref)).2.2.1
    | discardTopOfHand pref _ _ _ =>
      exact (discardManyObjs_inv (evalPlayerRef s ctrl pref) _ hwf hok).2.2.1
    | payDestroyedPermanents player filter count selected _ =>
      simp only [interpRunStep]
      cases hpaid : destroySelectedCostPermanents s player filter count selected with
      | none => exact List.Perm.refl _
      | some _ => exact (destroySelectedCostPermanents_inv hwf hok hpaid).2.2.1
    | finishDestroyPermanentChoice player filter selected _ _ _ =>
      exact (destroyManyObjsByEffect_inv ctrl (chosenDestruction s player filter selected) hwf hok).2.2.1
    | destroyThen object _ =>
      exact (destroyManyObjsByEffect_inv ctrl (evalObjRef src object).toList hwf hok).2.2.1
    | destroyDeckTop player filter _ onlyIfMatching =>
      let top := destructionDeckTop s (evalPlayerRef s ctrl player) filter onlyIfMatching
      exact (destroyManyObjsByEffect_inv ctrl top hwf hok).2.2.1
    | grant scope mod dur =>
      have hf := grantEffectBoard_fields s ctrl src fromArsenal env scope mod dur
      have hp : (interpRunStep s ctrl src fromArsenal env (.grant scope mod dur :: more) rest).1.physIds =
          s.physIds := by
        unfold interpRunStep GameState.physIds GameState.zoneIds GameState.playerCount GameState.zone GameState.obj?
        simp only [hf.1, hf.2.1, hf.2.2.1]
      rw [hp]
    | chooseOne modes _ =>
      unfold interpRunStep; dsimp only
      split <;> exact List.Perm.refl _
    | prim p =>
      cases planned : primitivePitchReplacement s ctrl src fromArsenal env p with
      | none =>
        simp only [interpRunStep, planned]
        exact execPrim_physIds hwf hok ctrl src env p
      | some value =>
        obtain ⟨choice, events⟩ := value
        simp only [interpRunStep, planned]
        exact List.Perm.refl _

/-- `interpRunStep` preserves `config` and `playRollback`. -/
theorem interpRunStep_meta {s : GameState} (hwf : s.WF) (hok : s.OwnerOk) (ctrl : PlayerId)
    (src : ObjId) (fromArsenal : Bool) (env : List (VarId × Int)) (todo : List Effect)
    (rest : List Frame) :
    (interpRunStep s ctrl src fromArsenal env todo rest).1.config = s.config ∧
    (interpRunStep s ctrl src fromArsenal env todo rest).1.playRollback = s.playRollback := by
  cases todo with
  | nil => exact ⟨rfl, rfl⟩
  | cons eff more =>
    cases eff with
    | nop | seq _ | randomOne _ | ifThen _ _ _ | may _ _ | rollDie6 _ _ _ | bindRevealTopCount _ _ _ _ _
    | bindRevealTopPitch _ _ _ _ | bindNumber _ _ _
    | onCombatClose _ | destroyAttackSourceOnCombatClose _ | onGoAgainThisTurn _ _ | chooseArenaOpponent _ _ _ | onAttackActionHitsThisChain _ | onHeroDamageThisTurn _ _ | onNextTalentFusionThisTurn _ _ | onNextHeroArcaneDamageCreate _ | onNextArcaneDamageCreate _ | ampOnAuraDepartureThisTurn _ _ | onPlayerEndPhase _ _
    | onBoostThisTurn _ | installNextBoostBanishThisTurn _ | onWeaponAttackThisTurn _ _ _ | onAttackMarkedHeroThisTurn _ _ | onAttackHitThisTurn _ _ | onNextActionCardThisTurn _ _ | onNextInstantCardThisLink _ _ | onNextBanishedCardThisTurn _ _ | onContractCompletedThisTurn _ _
    | discardChosen _ _ _ _ _ _ | decompose _ | banishChosen _ _ _ _ _ _ _ _ | destroyPermanentChoice _ _ _ _ _ _ | opponentsDestroyPermanent _ | damageOpposingHeroes _ _ | chooseGraveyardSplit _ _ | mayDestroyPermanentsToPay _ _ _ _ | mayTapPermanent _ _ | custom _ _
    | unlessPayResources _ _ _ | mayPayResources _ _ _ | heave _ _ | defendWithSourceEquipment _ =>
      exact ⟨rfl, rfl⟩
    | pitchGraveyardCard filter selected =>
      unfold interpRunStep
      dsimp only
      split
      · exact ⟨rfl, rfl⟩
      · exact (pitchGraveyardEffectStep_inv hwf hok ctrl src filter selected).2.2.2
    | bindBanishTopCount pref n _ _ _ _ =>
      let target := evalPlayerRef s ctrl pref
      have h := banishManyObjs_inv ctrl false ((s.zone (.player target .deck)).take n) hwf hok
      exact h.2.2.2
    | pitchTopOfHand pref _ _ =>
      unfold interpRunStep
      dsimp only
      split
      · exact ⟨rfl, rfl⟩
      · exact (pitchSampledHandCard_inv hwf hok (evalPlayerRef s ctrl pref)).2.2.2
    | discardTopOfHand pref _ _ _ =>
      exact (discardManyObjs_inv (evalPlayerRef s ctrl pref) _ hwf hok).2.2.2
    | payDestroyedPermanents player filter count selected _ =>
      simp only [interpRunStep]
      cases hpaid : destroySelectedCostPermanents s player filter count selected with
      | none => exact ⟨rfl, rfl⟩
      | some _ => exact (destroySelectedCostPermanents_inv hwf hok hpaid).2.2.2
    | finishDestroyPermanentChoice player filter selected _ _ _ =>
      exact (destroyManyObjsByEffect_inv ctrl (chosenDestruction s player filter selected) hwf hok).2.2.2
    | destroyThen object _ =>
      exact (destroyManyObjsByEffect_inv ctrl (evalObjRef src object).toList hwf hok).2.2.2
    | destroyDeckTop player filter _ onlyIfMatching =>
      let top := destructionDeckTop s (evalPlayerRef s ctrl player) filter onlyIfMatching
      exact (destroyManyObjsByEffect_inv ctrl top hwf hok).2.2.2
    | grant scope mod dur =>
      have hf := grantEffectBoard_fields s ctrl src fromArsenal env scope mod dur
      exact ⟨hf.1, hf.2.2.2.2⟩
    | chooseOne modes _ =>
      unfold interpRunStep; dsimp only
      split <;> exact ⟨rfl, rfl⟩
    | prim p =>
      cases planned : primitivePitchReplacement s ctrl src fromArsenal env p with
      | none =>
        simp only [interpRunStep, planned]
        exact execPrim_meta hwf hok ctrl src env p
      | some value =>
        obtain ⟨choice, events⟩ := value
        simp only [interpRunStep, planned]
        exact ⟨rfl, rfl⟩

/-- **I18** (mandatory prompt for optional choices): `Effect.may` always pushes a `chooseMay`
decision frame for the player rather than deciding silently. -/
theorem interpRunStep_may_prompts (s : GameState) (ctrl : PlayerId) (src : ObjId)
    (fromArsenal : Bool) (env : List (VarId × Int)) (body ifDone : Effect) (more : List Effect)
    (rest : List Frame) :
    (interpRunStep s ctrl src fromArsenal env (.may body ifDone :: more) rest).1.pending =
      .chooseMay ctrl src fromArsenal env body ifDone ::
      .run ctrl src fromArsenal env more :: rest := rfl

end Fab

end
