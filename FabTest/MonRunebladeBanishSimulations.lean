module

import FabTest.CruSimulationFixtures
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import FabCards.MON

/-! # Monarch Runeblade attacks from banishment -/

namespace FabTest.MonRunebladeBanishSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((base.setLife payer 20).setLife opponent 20).setPool payer { resources := 4, actionPoints := 1 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def allowBanished (state : GameState) (id : ObjId) : GameState :=
  let permission : ContinuousEffect :=
    { id := state.nextTimestamp, source := id, controller := payer, target := .obj id
      op := .allowBanishedPlay none, duration := .thisTurn, timestamp := ⟨state.nextTimestamp⟩ }
  { state with activeEffects := permission :: state.activeEffects, nextTimestamp := state.nextTimestamp + 1 }

private def playedFromBanishment (events : List Event) (original : ObjId) : Bool :=
  events.any fun
    | .moved old _ (.player owner .banished) .stack => owner == payer && old == original
    | _ => false

private def finishAttack (state : GameState) : Option (GameState × GameState) := do
  let defending ← runActions state (passBoth ++ passBoth)
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let resolved ← runActions hit passBoth
  return (defending, resolved)

private inductive Rider where
  | conditionalPermission
  | scaleWithActions
  | arcanePower
  | arcaneGoAgain
  deriving BEq

private inductive DamageHistory where
  | noDamage
  | opponent
  | controller
  | prevented
  deriving BEq

private def resolvePriorArcane (state : GameState) (source : ObjId) (history : DamageHistory) : GameState :=
  let arcane (target : PlayerRef) :=
    (execPrim state payer source [] (.dealDamage .arcane target (.const 1))).1
  match history with
  | .noDamage => state
  | .opponent => arcane (.seated opponent)
  | .controller => arcane .controller
  | .prevented =>
    let shield := (execPrim state opponent source [] (.preventDamageOnce .controller (.const 1))).1
    (execPrim shield payer source [] (.dealDamage .arcane (.seated opponent) (.const 1))).1

private def attackCard (name : String) (power : Int) (cost : Nat) (effect : Option EffectDef := none) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power
               cost := some { actionPoints := 1, resources := cost }, defense := some 3
               keywords := [.bloodDebt], playEffect := effect } }

private def addRider (state : GameState) (layer : ObjId) (rider : Rider)
    (fromBanished : Bool) : GameState :=
  let previousActions := state.nonAttackActionsThisTurn.count payer
  let arcane := 0 < state.arcaneDamageDealtTo payer opponent
  let amount : Nat := match rider with
    | .conditionalPermission => if fromBanished then 1 else 0
    | .scaleWithActions => if fromBanished then previousActions else 0
    | .arcanePower => if arcane then 2 else 0
    | .arcaneGoAgain => 0
  let withPower :=
    applyChainLinkMod state payer layer [] (.obj .currentAttack) (.addPower (.const amount)) .thisChainLink
  if rider == .arcaneGoAgain && arcane then
    applyChainLinkMod withPower payer layer [] (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
  else withPower

-- MON168–MON176 and MON180–MON182 operate on origin, non-attack action count,
-- or damage actually dealt. Observe the original play event before modifying its link.
private def attackScenario (power : Int) (cost : Nat) (rider : Rider) (fromBanished : Bool)
    (actions : Nat) (history : DamageHistory) : Option Bool := do
  let attack := attackCard "Test Runeblade attack" power cost
  let starter : CardDef :=
    { id := ⟨"simulation-shadow-nonattack-starter"⟩
      front := { name := "Test non-attack starter", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1 } } }
  let home := if fromBanished then ZoneKind.banished else .hand
  let (ready, id) ← placeCard (table [attack, starter]) payer home attack
  let stale := { ready with nonAttackActionsThisTurn := [opponent] }
  let prepared ← (List.range actions).foldlM (fun state _ => do
    let (holding, setup) ← placeInHand state payer starter
    runActions holding (play setup :: passBoth)) stale
  let energized := resolvePriorArcane prepared id history
  let eligible := rider != .conditionalPermission ||
    evalCondition energized payer id false .nonAttackActionPlayedThisTurn
  let armed := if fromBanished && eligible then allowBanished energized id else energized
  let hidden := updateSingleObject armed id (fun o => { o with faceDown := true })
  if !eligible && fromBanished then
    return !(legalActions armed).contains (play id) && (runActions armed [play id]).isNone
  else
    let (paid, events) ← (step 64 armed (play id)).toOption
    let attacking ← runActions paid passBoth
    let observed := playedFromBanishment events id
    let link ← attacking.combat.bind CombatChain.activeLink?
    let source ← link.attack
    let modified := addRider attacking source rider observed
    let defending ← runActions modified passBoth
    let link ← defending.combat.bind CombatChain.activeLink?
    let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
    let resolved ← runActions hit passBoth
    let bonus : Nat := match rider with
      | .conditionalPermission => if fromBanished then 1 else 0
      | .scaleWithActions => if fromBanished then actions else 0
      | .arcanePower => if history == .opponent then 2 else 0
      | .arcaneGoAgain => 0
    let again := rider == .arcaneGoAgain && history == .opponent
    return observed == fromBanished &&
      (!fromBanished || !(legalActions hidden).contains (play id)) &&
      prepared.nonAttackActionsThisTurn.count payer == actions &&
      (energized.arcaneDamageDealtTo payer opponent == 1) == (history == .opponent) &&
      linkAttackPower defending link == power.toNat + bonus &&
      linkHasKeyword defending link .goAgain == again &&
      linkHasKeyword defending link .bloodDebt &&
      hit.lifeOf opponent == energized.lifeOf opponent - power - bonus &&
      (defending.poolOf payer).resources == 4 - cost &&
      (resolved.poolOf payer).actionPoints == (if again then 1 else 0)

#guard [3, 2, 1].all fun power =>
  attackScenario power 0 .conditionalPermission true 0 .noDamage == some true &&
  attackScenario power 0 .conditionalPermission true 1 .noDamage == some true &&
  attackScenario power 0 .conditionalPermission false 0 .noDamage == some true

#guard [4, 3, 2].all fun power =>
  [.noDamage, .opponent, .controller, .prevented].all fun history =>
    attackScenario power 2 .arcanePower true 0 history == some true &&
    attackScenario power 2 .arcanePower false 0 history == some true

#guard [3, 2, 1].all fun power =>
  [0, 1, 2].all fun actions => [true, false].all fun fromBanished =>
    attackScenario power 1 .scaleWithActions fromBanished actions .noDamage == some true

#guard [4, 3, 2].all fun power =>
  [.noDamage, .opponent, .controller, .prevented].all fun history =>
    attackScenario power 2 .arcaneGoAgain true 0 history == some true &&
    attackScenario power 2 .arcaneGoAgain false 0 history == some true

-- MON177–MON179 declare an arcane target only when played from banishment.
-- Bind this origin-specific text in the fixture, then use native targeting and damage.
private def targetingScenario (power : Int) (fromBanished : Bool) (target : PlayerId) (prevent : Bool) :
    Option Bool := do
  let arcane : EffectDef :=
    { body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)), targets := [{ kind := .hero }] }
  let attack := attackCard "Test targeted banished attack" power 2 (if fromBanished then some arcane else none)
  let home := if fromBanished then ZoneKind.banished else .hand
  let (withAttack, id) ← placeCard (table [attack]) payer home attack
  let ready := if fromBanished then allowBanished withAttack id else withAttack
  let shielded := if prevent then
      (execPrim ready target id [] (.preventDamageOnce .controller (.const 1))).1 else ready
  let (announced, events) ← (step 64 shielded (play id)).toOption
  let choice (hero : PlayerId) : Action := ⟨.player payer, .pickHeroTarget hero⟩
  let paid ← if fromBanished then runActions announced [choice target] else some announced
  let (defending, resolved) ← finishAttack paid
  let link ← defending.combat.bind CombatChain.activeLink?
  let dealt : Nat := if fromBanished && !prevent then 1 else 0
  let physical := if prevent && !fromBanished && target == opponent then power - 1 else power
  return playedFromBanishment events id == fromBanished &&
    (legalActions announced).contains (choice payer) == fromBanished &&
    (legalActions announced).contains (choice opponent) == fromBanished &&
    defending.arcaneDamageDealtTo payer target == dealt &&
    defending.lifeOf payer == 20 - (if target == payer then dealt else 0) &&
    defending.lifeOf opponent == 20 - (if target == opponent then dealt else 0) &&
    linkAttackPower defending link == power.toNat &&
    resolved.lifeOf opponent == defending.lifeOf opponent - physical

#guard [4, 3, 2].all fun power =>
  targetingScenario power true payer false == some true &&
  targetingScenario power true opponent false == some true &&
  targetingScenario power true opponent true == some true &&
  targetingScenario power false opponent false == some true


private def resolveAttackTrigger (state : GameState) (withTrigger : Bool) : Option GameState := do
  if withTrigger then
    let [trigger] ← some state.pendingTriggers | none
    runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++
      passBoth)
  else if state.pendingTriggers.isEmpty then some state
  else none

-- MON165–MON167 and MON183–MON185 skip attacks above the base-cost threshold
-- and use the delayed modifier only once. The arcane trigger receives the
-- hero chosen for this scenario's attack.
private def nextAttackScenario (limit : Nat) (arcane : Bool) (target : PlayerId) : Option Bool := do
  let filter := { CardFilter.attackAction with maxCost := some limit }
  let effect := if arcane then
      Effect.grant (.nextAttack filter)
        (.grantTrigger .onAttack none (.prim (.dealDamage .arcane (.seated target) (.const 1)))) .thisTurn
    else .seqL [.grant (.nextCardPlayed filter) (.addPower (.const 1)) .thisTurn,
      .grant (.nextCardPlayed filter) (.grantKeyword .goAgain) .thisTurn]
  let spell : CardDef :=
    { id := ⟨"simulation-cost-filtered-banished-action"⟩
      front := { name := "Test banished next attack action", types := [.action]
                 keywords := [.bloodDebt, .goAgain], defense := some 2
                 cost := some { actionPoints := 1, resources := if arcane then 0 else 3 }
                 playEffect := some { body := effect } } }
  let tooExpensive := attackCard "Test attack above threshold" 2 (limit + 1)
  let eligible := attackCard "Test attack within threshold" 2 limit
  let initial := (table [spell, tooExpensive, eligible]).setPool payer { resources := 12, actionPoints := 4 }
  let (withSpell, spellId) ← placeCard initial payer .banished spell
  let (withSkip, skip) ← placeInHand withSpell payer tooExpensive
  let (withFirst, first) ← placeInHand withSkip payer eligible
  let (holding, later) ← placeInHand withFirst payer eligible
  let ready := allowBanished holding spellId
  let prepared ← runActions ready (play spellId :: passBoth)
  let playAttack (state : GameState) (card : ObjId) (trigger : Bool) :
      Option (GameState × Nat × Bool × Nat) := do
    let entering ← runActions state (play card :: passBoth)
    let attackStep ← resolveAttackTrigger entering trigger
    let defending ← runActions attackStep passBoth
    let link ← defending.combat.bind CombatChain.activeLink?
    let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
    let resolved ← runActions hit passBoth
    return (resolved, linkAttackPower defending link, linkHasKeyword defending link .goAgain,
      defending.arcaneDamageDealtTo payer target)
  let (skipped, skipPower, skipAgain, skipArcane) ← playAttack prepared skip false
  let (rewarded, rewardPower, rewardAgain, rewardArcane) ← playAttack skipped first arcane
  let (finished, laterPower, laterAgain, laterArcane) ← playAttack rewarded later false
  return (legalActions ready).contains (play spellId) &&
    (prepared.poolOf payer).actionPoints == 4 &&
    skipPower == 2 && !skipAgain && skipArcane == 0 &&
    rewardPower == (if arcane then 2 else 3) && rewardAgain == !arcane &&
    rewardArcane == (if arcane then 1 else 0) &&
    laterPower == 2 && !laterAgain && laterArcane == rewardArcane &&
    finished.lifeOf opponent == (if !arcane || target == opponent then 13 else 14) &&
    finished.lifeOf payer == (if arcane && target == payer then 19 else 20) &&
    (finished.poolOf payer).actionPoints == (if arcane then 1 else 2)

#guard [2, 1, 0].all fun limit => nextAttackScenario limit false opponent == some true
#guard [2, 1, 0].all fun limit =>
  nextAttackScenario limit true opponent == some true && nextAttackScenario limit true payer == some true


-- MON159–MON161 offer a non-attack Blood Debt card from the controller's
-- graveyard. Its move to the deck is independent of the attack's origin.
private def recycleScenario (power : Int) (fromBanished accept : Bool) : Option Bool := do
  let eligible : CardDef :=
    { id := ⟨"simulation-shadow-recycle-debt"⟩
      front := { name := "Test recyclable action", types := [.action], keywords := [.bloodDebt] } }
  let attackDebt := attackCard "Test nonrecyclable attack" 3 0
  let starter : CardDef :=
    { id := ⟨"simulation-shadow-recycle-starter"⟩
      front := { name := "Test non-attack primer", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1 } } }
  let attack := attackCard "Test Shadow recycling attack" power 1
  let home := if fromBanished then ZoneKind.banished else .hand
  let (withAttack, id) ← placeCard (table [eligible, attackDebt, starter, attack]) payer home attack
  let (withEligible, candidate) ← placeCard withAttack payer .graveyard eligible
  let (withOther, opposing) ← placeCard withEligible opponent .graveyard eligible
  let (withAttackDebt, attacked) ← placeCard withOther payer .graveyard attackDebt
  let (withOrdinary, ordinary) ← placeCard withAttackDebt payer .graveyard starter
  let (withTop, top) ← placeCard withOrdinary payer .deck starter
  let (ready, primer) ← placeInHand withTop payer starter
  let prepared ← runActions ready (play primer :: passBoth)
  let condition := evalCondition prepared payer id false .nonAttackActionPlayedThisTurn
  let armed := if fromBanished && condition then allowBanished prepared id else prepared
  let paid ← runActions armed [play id]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let filter := { CardFilter.any with
    types := [.action], excludeSubtypes := [.attack], keywords := [.bloodDebt] }
  let graveyard := attacking.zone (.player payer .graveyard)
  let matching := graveyard.filter fun card => (attacking.objectFace? card).any (cardFaceMatches filter)
  let [chosen] ← some matching | none
  let move := Effect.prim (.moveCard (.declared chosen) .deck .bottom true)
  let prompt ← ((advance 64
    { attacking with pending := .run payer source false [] [.may move .nop] :: attacking.pending } []).toOption).map Prod.fst
  let answered ← runActions prompt [⟨.player payer, .pickMay accept⟩]
  let defending ← runActions answered passBoth
  let result ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let deck := answered.zone (.player payer .deck)
  return (legalActions ready).contains (play id) == !fromBanished && condition &&
    chosen == candidate && !matching.contains opposing && !matching.contains attacked &&
    !matching.contains ordinary && deck.head? == some top &&
    deck.length == (if accept then 2 else 1) &&
    (!accept || (deck.getLast?.bind answered.cardDefOf?).any (·.id == eligible.id)) &&
    (answered.locate candidate == some (.player payer .graveyard)) == !accept &&
    (answered.locate opposing) == some (.player opponent .graveyard) &&
    linkHasKeyword defending link .bloodDebt && result.lifeOf opponent == 20 - power

#guard [4, 3, 2].all fun power =>
  [true, false].all fun fromBanished => [true, false].all fun accept =>
    recycleScenario power fromBanished accept == some true

-- MON162–MON164 reveal the top card after Opt. Runeblade damage and the
-- optional Shadow banish are independent and use that same revealed object.
private def optScenario (depth : Nat) (tags : List Supertype) (accept : Bool)
    (multiplayer : Bool := false) : Option Bool := do
  let runeblade := Supertype.class_ .runeblade
  let shadow := Supertype.talent .shadow
  let shown := attackCard "Test card revealed after Opt" 3 0
  let top := { shown with front := { shown.front with supertypes := tags } }
  let filler := attackCard "Test card before Opt" 1 0
  let scout : CardDef :=
    { id := ⟨"simulation-opt-then-reveal-action"⟩
      front := { name := "Test Opt action", types := [.action], defense := some 2
                 keywords := [.goAgain], cost := some { actionPoints := 1, resources := 1 }
                 playEffect := some { body := .prim (.opt .controller depth) } } }
  let duel := table [scout, top, filler]
  let others := if multiplayer then [opponent, ⟨2⟩, ⟨3⟩] else [opponent]
  let base := if multiplayer then
    { duel with config := { format := .upf, mode := .upf 4, ruleSet := .coreOnly }
                turnOrder := payer :: others } else duel
  let initial := others.foldl (fun state player => state.setLife player 20) base
  let (holding, id) ← placeInHand initial payer scout
  let (reserved, _) ← placeCard holding payer .deck filler
  let (withMore, _) ← placeCard reserved payer .deck filler
  let (withTop, revealedId) ← placeCard withMore payer .deck top
  let (ready, _) ← placeCard withTop payer .deck filler
  let passes := (payer :: others).map fun player => (⟨.player player, .pass⟩ : Action)
  let opening ← runActions ready (play id :: passes)
  let bottom : Action := ⟨.player payer, .optPick false none⟩
  let leaveOnTop : Action := ⟨.player payer, .optPick true none⟩
  let seen := if depth == 3 then [bottom, leaveOnTop, bottom]
    else if depth == 2 then [bottom, leaveOnTop] else [bottom]
  let opted ← runActions opening seen
  let damageBody := Effect.seqL (others.map fun hero =>
    .prim (.dealDamage .arcane (.seated hero) (.varVal ⟨0⟩)))
  let reveal := Effect.bindRevealTopCount .controller 1 { supertypes := [runeblade] } ⟨0⟩ damageBody
  let mayBanish := Effect.may (.prim (.banish (.declared revealedId) false)) .nop
  let shadowEffect := if (opted.characteristics revealedId).any (·.supertypes.contains shadow) then [mayBanish] else []
  let pending := Frame.run payer id false [] (reveal :: shadowEffect) :: opted.pending
  let (scouted, events) ← (advance 64 { opted with pending } []).toOption
  let after ← if tags.contains shadow then runActions scouted [⟨.player payer, .pickMay accept⟩] else some scouted
  let banished := tags.contains shadow && accept
  return (ready.zone (.player payer .deck)).head? != some revealedId &&
    (opted.zone (.player payer .deck)).head? == some revealedId &&
    (scouted.zone (.player payer .deck)).head? == some revealedId &&
    events.count (.revealed payer revealedId top.id) == 1 &&
    (after.poolOf payer).actionPoints == 1 && (after.poolOf payer).resources == 3 &&
    after.lifeOf payer == 20 && (others.all fun hero =>
      (after.lifeOf hero == (if tags.contains runeblade then 19 else 20)) &&
      (after.arcaneDamageDealtTo payer hero == (if tags.contains runeblade then 1 else 0))) &&
    (after.zone (.player payer .banished)).length == (if banished then 1 else 0) &&
    ((after.zone (.player payer .deck)).head? == some revealedId) == !banished

#guard [3, 2, 1].all fun depth =>
  [[], [.class_ .runeblade], [.talent .shadow], [.class_ .runeblade, .talent .shadow]].all fun tags =>
    [true, false].all fun accept => optScenario depth tags accept == some true

#guard optScenario 3 [.class_ .runeblade, .talent .shadow] true true == some true

private def invertScenario (fromBanished mixed multiplayer : Bool) (count : Nat) : Option Bool := do
  let spell := FabCards.MON.MON_158_B
  let attack : CardDef := {
    id := ⟨"simulation-invert-attack"⟩
    front := { name := "Test attack for Invert Existence", types := [.action], subtypes := [.attack] } }
  let other : CardDef := {
    id := ⟨"simulation-invert-second-card"⟩
    front := {
      name := "Test second card for Invert Existence", types := [.action]
      subtypes := if mixed then [] else [.attack] } }
  let third : PlayerId := ⟨2⟩
  let base := table [spell, attack, other]
  let base := if multiplayer then { base.setLife third 20 with
    config := { format := .upf, mode := .upf 3 }
    turnOrder := [payer, opponent, third] } else base
  let (holding, source) ← placeCard base payer (if fromBanished then .banished else .hand) spell
  let (first, attackId) ← placeCard holding opponent .graveyard attack
  let (second, otherId) ← placeCard first opponent .graveyard other
  let (withOwn, ownId) ← placeCard second payer .graveyard attack
  let (ready, outsider) ← if multiplayer then placeCard withOwn third .graveyard other
    else some (withOwn, ownId)
  let passes := passBoth ++ (if multiplayer then [⟨.player third, .pass⟩] else [])
  let resolving ← runActions ready (play source :: passes)
  let choosing ← if multiplayer then runActions resolving [⟨.player payer, .pickMode 0⟩] else some resolving
  let select (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let picked ← runActions choosing (([attackId, otherId].take count).map (select ∘ some))
  let settled ← runActions picked [select none]
  return !(legalActions choosing).contains (select (some ownId)) &&
    !(legalActions picked).contains (select (some outsider)) &&
    (count == 0 || !(legalActions picked).contains (select (some attackId))) &&
    (settled.zone (.player opponent .banished)).length == count &&
    settled.locate outsider == some (.player (if multiplayer then third else payer) .graveyard) &&
    settled.lifeOf opponent == (if mixed && count == 2 then 18 else 20) &&
    (settled.poolOf payer).resources == 3

#guard [true, false].all fun fromBanished => [true, false].all fun mixed =>
  [true, false].all fun multiplayer => [0, 1, 2].all fun count =>
    invertScenario fromBanished mixed multiplayer count == some true

end FabTest.MonRunebladeBanishSimulations
