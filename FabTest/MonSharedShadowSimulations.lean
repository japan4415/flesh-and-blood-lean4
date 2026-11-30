module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures
import Fab.Rules.Deck
meta import Fab.Rules.Deck

/-! # Monarch cards shared by both Shadow classes -/

namespace FabTest.MonSharedShadowSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((base.setLife payer 20).setLife opponent 20).setPool payer { resources := 4, actionPoints := 1 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def permit (state : GameState) (id : ObjId) : GameState :=
  let permission : ContinuousEffect :=
    { id := state.nextTimestamp, source := id, controller := payer, target := .obj id
      op := .allowBanishedPlay none, duration := .thisTurn, timestamp := ⟨state.nextTimestamp⟩ }
  { state with activeEffects := permission :: state.activeEffects, nextTimestamp := state.nextTimestamp + 1 }

private def runEffect (state : GameState) (player : PlayerId) (source : ObjId)
    (effects : List Effect) : Option GameState :=
  ((advance 64 { state with pending := .run player source false [] effects :: state.pending } []).toOption).map Prod.fst

private def atEnd (state : GameState) (player : PlayerId) : Option GameState :=
  (microStep { state with pending := [.endPhaseStart player] }).map Prod.fst

private def offering (name : String) (tags : List Supertype) (debt : Bool) : CardDef :=
  { id := ⟨name⟩
    front := { name, supertypes := tags, types := [.action], power := some 6,
               cost := some { actionPoints := 1 }, defense := some 3
               keywords := .goAgain :: (if debt then [.bloodDebt] else []) } }

-- MON187 triggers on the controller's own turn at or below 13 life.
private def huskStartScenario (life : Int) (ownTurn : Bool) : Option Bool := do
  let husk : CardDef :=
    { id := ⟨"simulation-threshold-banish-armor"⟩
      front := { name := "Test low-life armor", types := [.equipment], subtypes := [.chest],
                 defense := some 6, keywords := [.bloodDebt]
                 abilities := if life ≤ 13 then [.triggered .onStartOfTurn false none none
                   { body := .prim (.banish .self_ false) }] else [] } }
  let (ready, source) ← placeCard ((table [husk]).setLife payer life) payer .chest husk
  let active := if ownTurn then payer else opponent
  let start := { ready with active := some active, phase := .startPhase, pending := [.startPhaseWork active] }
  let (opening, _) ← (advance 64 start []).toOption
  let qualifies := ownTurn && life ≤ 13
  let resolved ← if qualifies then do
    let [trigger] ← some opening.pendingTriggers | none
    runActions opening [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
    else some opening
  let ended ← atEnd resolved payer
  return opening.pendingTriggers.length == (if qualifies then 1 else 0) &&
    (resolved.zone (.player payer .chest)).isEmpty == qualifies &&
    (resolved.locate source).isNone == qualifies &&
    (resolved.zone (.player payer .banished)).length == (if qualifies then 1 else 0) &&
    ended.lifeOf payer == life - (if qualifies then 1 else 0)

#guard [14, 13, 12].all fun life => [true, false].all fun active =>
  huskStartScenario life active == some true

-- MON187 also banishes when the defended combat chain closes, even at high life.
private def huskDefenseScenario (useEquipment : Bool) : Option Bool := do
  let husk : CardDef :=
    { id := ⟨"simulation-defended-banish-armor"⟩
      front := { name := "Test defended armor", types := [.equipment], subtypes := [.chest],
                 defense := some 6, keywords := [.bloodDebt] } }
  let attack : CardDef :=
    { id := ⟨"simulation-attack-into-husk"⟩
      front := { name := "Test seven-power attack", types := [.action], subtypes := [.attack]
                 power := some 7, cost := some { actionPoints := 1 } } }
  let (withHusk, source) ← placeCard (table [husk, attack]) payer .chest husk
  let ready := { withHusk with active := some opponent, pending := [.priority opponent 0] }
  let (held, id) ← placeInHand (ready.setPool opponent { actionPoints := 1 }) opponent attack
  let rivalPass := passBoth.reverse
  let defending ← runActions held (⟨.player opponent, .playCard id⟩ :: (rivalPass ++ rivalPass))
  let declared ← if useEquipment then runActions defending [⟨.player payer, .defendCard source⟩] else some defending
  let hit ← runActions declared (⟨.player payer, .defendDone⟩ :: (rivalPass ++ rivalPass))
  let resolving ← runActions hit rivalPass
  let link ← resolving.combat.bind CombatChain.activeLink?
  let cleaned ← if link.defending.contains source then
      runEffect resolving payer source [.prim (.banish .self_ false), .prim .closeCombatChain]
    else runEffect resolving payer source [.prim .closeCombatChain]
  let ended ← atEnd cleaned payer
  return link.defending.contains source == useEquipment &&
    resolving.lifeOf payer == (if useEquipment then 19 else 13) &&
    (resolving.zone (.player payer .banished)).isEmpty &&
    cleaned.combat.isNone && (cleaned.zone (.player payer .chest)).isEmpty == useEquipment &&
    ended.lifeOf payer == (if useEquipment then 18 else 13)

#guard huskDefenseScenario true == some true
#guard huskDefenseScenario false == some true

-- MON188 uses a paid instant for the banish and draw. Its Spellvoid
-- replacement is a separate use of the equipped object.
private def foldScenario (shadow : Bool) : Option Bool := do
  let hood : CardDef :=
    { id := ⟨"simulation-shadow-fold-hood"⟩
      front := { name := "Test Shadow hood", types := [.equipment], subtypes := [.head],
                 defense := some 0, keywords := [.spellvoid 2]
                 abilities := [.activated .instant false { resources := 1 } [{ cost := .destroySelf }] none false
                   { body := .nop }] } }
  let payment := offering "Test selected banishment card" (if shadow then [.talent .shadow] else []) false
  let draw := offering "Test draw replacement" [] false
  let (withHood, source) ← placeCard (table [hood, payment, draw]) payer .head hood
  let (holding, id) ← placeInHand withHood payer payment
  let (ready, _) ← placeCard holding payer .deck draw
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let paid ← runActions ready [activate]
  let [layer] ← some (paid.zone .stack) | none
  let info ← paid.layerMeta.get? layer.n
  let chosenShadow := (paid.characteristics id).any (·.supertypes.contains (.talent .shadow))
  let banish := Effect.prim (.banish (.declared id) false)
  let effects := if chosenShadow then [banish, .prim (.draw .controller (.const 1))] else [banish]
  let staged := { info with triggerEffect := some (Effect.seqL effects) }
  let armed := { paid with layerMeta := paid.layerMeta.insert layer.n staged }
  let resolved ← runActions armed passBoth
  let prevent : ReplacementEffect :=
    { id := 1, source, controller := payer, stage := .prevention, action := .spellvoidPrevent 2,
      optional := true }
  let preventDamage (kind : DamageKind) (choose : Bool) :=
    let state := applyReplacementPipeline (if choose then [1] else []) [prevent] { event := .damage payer kind 3 }
    (settleDamage ready payer kind state).1
  let used := preventDamage .arcane true
  let declined := preventDamage .arcane false
  let physical := preventDamage .physical true
  return (paid.zone (.player payer .head)).isEmpty && (paid.poolOf payer).resources == 3 &&
    !(legalActions resolved).contains activate && chosenShadow == shadow &&
    (resolved.zone (.player payer .banished)).length == 1 &&
    (resolved.zone (.player payer .hand)).length == (if shadow then 1 else 0) &&
    (resolved.zone (.player payer .deck)).length == (if shadow then 0 else 1) &&
    used.lifeOf payer == 19 && (used.locate source).isNone &&
    declined.lifeOf payer == 17 && (declined.locate source).isSome &&
    physical.lifeOf payer == 17 && (physical.locate source).isSome

#guard foldScenario true == some true
#guard foldScenario false == some true


-- MON189 requires six currently banished Blood Debt cards. MON190 instead
-- requires six successfully paid Blood Debt cards this turn and permits own
-- face-up banishment as an origin once that prerequisite is met.
private def summonScenario (usesPlayHistory : Bool) (count : Nat) (fromBanished : Bool) : Option Bool := do
  let specialization := if usesPlayHistory then "Chane" else "Levia"
  let otherName := if usesPlayHistory then "Levia" else "Chane"
  let hero (name : String) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.hero], supertypes := [.talent .shadow], intellect := some 4, life := some 20 } }
  let ally : CardDef :=
    { id := ⟨"simulation-specialization-ally"⟩
      front := { name := "Test specialization ally", types := [.token], subtypes := [.ally, .demon]
                 life := some 6, power := some 6 } }
  let spell : CardDef :=
    { id := ⟨"simulation-shadow-specialized-summon"⟩
      front := { name := "Test specialized instant", types := [.instant], supertypes := [.talent .shadow],
                 cost := some {}, keywords := [.legendary, .specialization specialization]
                 playEffect := some { body := .prim (.createToken .controller ally.id 1) } } }
  let debt := offering "Test Blood Debt prerequisite" [] true
  let ordinary := offering "Test non-Blood Debt precursor" [] false
  let initial := table [hero specialization, hero otherName, spell, debt, ordinary, ally]
  let (withHero, _) ← placeCard initial payer .hero (hero specialization)
  let (withOpponent, _) ← placeCard withHero opponent .hero (hero otherName)
  let (withSpell, id) ← placeCard withOpponent payer
    (if fromBanished then .banished else .hand) spell
  let (withDecoy, hidden) ← placeCard withSpell payer .banished debt
  let masked := updateSingleObject withDecoy hidden (fun o => { o with faceDown := true })
  let (withOtherDebt, _) ← placeCard masked opponent .banished debt
  let (ready, _) ← placeCard withOtherDebt payer .banished ordinary
  let (prepared, recorded) ← if usesPlayHistory then
      (ordinary :: List.replicate count debt).foldlM (fun (board, history) card => do
        let (holding, candidate) ← placeInHand board payer card
        let (paid, events) ← (step 64 holding (play candidate)).toOption
        let paidDebt := events.any fun
          | .moved old new (.player player .hand) .stack =>
            player == payer && old == candidate &&
              (paid.characteristics new).any (·.keywords.contains .bloodDebt)
          | _ => false
        let resolved ← runActions paid passBoth
        return (resolved, history + if paidDebt then 1 else 0)) (ready, 0)
    else do
      let loaded ← (List.range count).foldlM (fun board _ =>
        (placeCard board payer .banished debt).map Prod.fst) ready
      some (loaded, 0)
  let threshold := if usesPlayHistory then 6 ≤ recorded else 6 ≤ bloodDebtCount prepared payer
  let armed := if usesPlayHistory && threshold && fromBanished then permit prepared id else prepared
  let resolution := if threshold && (legalActions armed).contains (play id) then
      runActions armed (play id :: passBoth) else none
  let expected := 6 ≤ count && (!fromBanished || usesPlayHistory)
  let expectedMath := if usesPlayHistory then recorded == count && bloodDebtCount prepared payer == 0
    else bloodDebtCount prepared payer == count && recorded == 0
  let deckAllowed := decide (CardAllowedForHero initial.cards (hero specialization) spell.id) &&
    !decide (CardAllowedForHero initial.cards (hero otherName) spell.id) &&
    decide (LegendaryLimitOk initial.cards [spell.id]) &&
    !decide (LegendaryLimitOk initial.cards [spell.id, spell.id])
  return expectedMath && deckAllowed && resolution.isSome == expected &&
    (!expected || resolution.any fun state =>
      (state.zone (.player payer .permanent)).length == 1 &&
      (state.zone (.player payer .permanent)).all (fun token =>
        (state.cardDefOf? token).any (·.id == ally.id)) &&
      (state.poolOf payer).resources == 4 && (state.poolOf payer).actionPoints == 1)

#guard [true, false].all fun useHistory =>
  [5, 6, 7].all fun count => [true, false].all fun fromBanished =>
    summonScenario useHistory count fromBanished == some true


-- MON192 pays for an action that works only from the face-up banished zone.
private def guardianAction (state : GameState) (id : ObjId) : Option GameState := do
  if state.active != some payer || state.phase != .actionPhase ||
      state.combat.isSome || !(state.zone .stack).isEmpty || !state.canTakeAction payer ||
      !(state.pending.head?.any fun
        | .priority player _ => player == payer
        | _ => false) ||
      state.locate id != some (.player payer .banished) ||
      !(state.obj? id).any (fun card => !card.faceDown) then none
  else
    let paid ← spendAssetCost state payer { actionPoints := 1, resources := 2 }
    runEffect paid payer id [.prim (.moveCard .self_ .hand .top true)]

private def guardianScenario : Option Bool := do
  let defense : CardDef :=
    { id := ⟨"simulation-banished-defense-reaction"⟩
      front := { name := "Test returning defense reaction", types := [.defenseReaction],
                 cost := some { resources := 2 }, defense := some 6, keywords := [.bloodDebt] } }
  let (holding, handCopy) ← placeInHand (table [defense]) payer defense
  let (ready, id) ← placeCard holding payer .banished defense
  let hidden := updateSingleObject ready id (fun card => { card with faceDown := true })
  let funded ← guardianAction ready id
  let before ← atEnd ready payer
  let after ← atEnd funded payer
  return (guardianAction hidden id).isNone &&
    (guardianAction ready handCopy).isNone &&
    (guardianAction { ready with active := some opponent } id).isNone &&
    (guardianAction { ready with pending := [.priority opponent 0] } id).isNone &&
    (guardianAction (ready.setPool payer { actionPoints := 1, resources := 1 }) id).isNone &&
    (funded.poolOf payer).actionPoints == 0 && (funded.poolOf payer).resources == 2 &&
    (funded.zone (.player payer .banished)).isEmpty &&
    (funded.zone (.player payer .hand)).length == 2 && before.lifeOf payer == 19 && after.lifeOf payer == 20

#guard guardianScenario == some true

-- MON193 applies all three changes to one next attack action. The on-hit
-- choice can leave the top card where it was.
private def puppetScenario (hit accept : Bool) : Option Bool := do
  let banishment := Effect.may (.prim (.banishTopDeck .controller 1 false)) .nop
  let setup := Effect.seqL
    [.grant (.nextCardPlayed .attackAction) (.addPower (.const 1)) .thisTurn,
     .grant (.nextCardPlayed .attackAction) (.grantKeyword .goAgain) .thisTurn,
     .grant (.nextAttack .attackAction) (.grantTrigger .onHit none banishment) .thisTurn]
  let boost : CardDef :=
    { id := ⟨"simulation-next-attack-hit-choice"⟩
      front := { name := "Test one-attack boost", types := [.action], cost := some { actionPoints := 1 },
                 defense := some 2, keywords := [.goAgain], playEffect := some { body := setup } } }
  let attack : CardDef :=
    { id := ⟨"simulation-boosted-attack-strike"⟩
      front := { name := "Test boosted attack", types := [.action], subtypes := [.attack],
                 power := some 2, cost := some { actionPoints := 1 } } }
  let extra := offering "Test intervening non-attack" [] false
  let (withSpell, spell) ← placeInHand (table [boost, attack, extra]) payer boost
  let (withFirst, first) ← placeInHand withSpell payer attack
  let (withSecond, second) ← placeInHand withFirst payer attack
  let (withUtility, utility) ← placeInHand withSecond payer extra
  let (withDeck, marker) ← placeCard withUtility payer .deck extra
  let (ready, wall) ← placeInHand withDeck opponent extra
  let prepared ← runActions ready (play spell :: passBoth)
  let unspent ← runActions prepared (play utility :: passBoth)
  let defending ← runActions unspent (play first :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let choosing ← if hit then some defending else runActions defending [⟨.player opponent, .defendCard wall⟩]
  let dealt ← runActions choosing (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let settled ← if hit then do
      let [trigger] ← some dealt.pendingTriggers | none
      runActions dealt
        ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++
         passBoth ++ [⟨.player payer, .pickMay accept⟩])
    else some dealt
  let resolved ← runActions settled passBoth
  let later ← runActions resolved (play second :: (passBoth ++ passBoth))
  let laterLink ← later.combat.bind CombatChain.activeLink?
  return prepared.activeEffects.length == 3 && unspent.activeEffects.length == 3 &&
    defending.activeEffects.isEmpty && linkAttackPower defending link == 3 &&
    linkHasKeyword defending link .goAgain &&
    dealt.lifeOf opponent == (if hit then 17 else 20) &&
    dealt.pendingTriggers.length == (if hit then 1 else 0) &&
    ((resolved.zone (.player payer .deck)).head? == some marker) == !(hit && accept) &&
    (resolved.zone (.player payer .banished)).length == (if hit && accept then 1 else 0) &&
    linkAttackPower later laterLink == 2 && !linkHasKeyword later laterLink .goAgain &&
    laterLink.grantedAbilities.isEmpty

#guard [true, false].all fun hit => [true, false].all fun accept =>
  puppetScenario hit accept == some true

-- MON194 draws from the deck after a normal action played from either origin.
private def tomeScenario (fromBanished hasDeck : Bool) : Option Bool := do
  let drawCard : CardDef :=
    { id := ⟨"simulation-shadow-draw-tome"⟩
      front := { name := "Test banished draw action", types := [.action],
                 cost := some { actionPoints := 1 }, keywords := [.bloodDebt]
                 playEffect := some { body := .prim (.draw .controller (.const 1)) } } }
  let drawn := offering "Test drawn card" [] false
  let (withAction, id) ← placeCard (table [drawCard, drawn]) payer
    (if fromBanished then .banished else .hand) drawCard
  let ready ← if hasDeck then (placeCard withAction payer .deck drawn).map Prod.fst else some withAction
  let allowed := if fromBanished then permit ready id else ready
  let before ← atEnd ready payer
  let resolved ← runActions allowed (play id :: passBoth)
  let after ← atEnd resolved payer
  return (legalActions ready).contains (play id) == !fromBanished &&
    (resolved.zone (.player payer .hand)).length == (if hasDeck then 1 else 0) &&
    (resolved.zone (.player payer .deck)).isEmpty && (resolved.zone (.player payer .banished)).isEmpty &&
    (resolved.poolOf payer).actionPoints == 0 && (resolved.poolOf payer).resources == 4 &&
    before.lifeOf payer == (if fromBanished then 19 else 20) && after.lifeOf payer == 20

#guard [true, false].all fun fromBanished => [true, false].all fun hasDeck =>
  tomeScenario fromBanished hasDeck == some true


private inductive HandPayment where
  | decline | ordinary | shadow
  deriving BEq

-- MON195–MON197 offer a hand banish. Dominate depends on the card used to
-- pay for this play, and still allows equipment to defend after a hand card.
private def aftermathScenario (power : Int) (payment : HandPayment) : Option Bool := do
  let attack : CardDef :=
    { id := ⟨"simulation-dominate-hand-banish"⟩
      front := { name := "Test attack after a hand banish", types := [.action], subtypes := [.attack],
                 power := some power, defense := some 2, cost := some { actionPoints := 1, resources := 3 } } }
  let shadow := offering "Test shadow hand payment" [.talent .shadow] false
  let ordinary := offering "Test ordinary hand payment" [] false
  let armor : CardDef :=
    { id := ⟨"simulation-hand-banish-blocking-equipment"⟩
      front := { name := "Test equipment defense", types := [.equipment], subtypes := [.chest],
                 defense := some 1 } }
  let wall := { ordinary with front := { ordinary.front with defense := some 1 } }
  let (withAttack, source) ← placeInHand (table [attack, shadow, wall, armor]) payer attack
  let (withShadow, dark) ← placeInHand withAttack payer shadow
  let (withOrdinary, plain) ← placeInHand withShadow payer wall
  let (againstFirst, first) ← placeInHand withOrdinary opponent wall
  let (againstSecond, second) ← placeInHand againstFirst opponent wall
  let (ready, equipment) ← placeCard againstSecond opponent .chest armor
  let (announced, _) ← applyFrame ready (play source)
  let [layer] ← some (announced.zone .stack) | none
  let chosen := match payment with
    | .decline => none
    | .ordinary => some plain
    | .shadow => some dark
  let effects := chosen.toList.map fun id => Effect.prim (.banish (.declared id) false)
  let frames := Frame.run payer layer false [] effects :: announced.pending
  let (paid, events) ← (advance 64 { announced with pending := frames } []).toOption
  let dominates := events.any fun
    | .moved id _ (.player player .hand) (.player owner .banished) =>
      player == payer && owner == payer &&
        (announced.characteristics id).any (·.supertypes.contains (.talent .shadow))
    | _ => false
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let armed := if dominates then
      applyChainLinkMod attacking payer id [] (.obj .currentAttack) (.grantKeyword .dominate) .thisChainLink
    else attacking
  let defended ← runActions armed (passBoth ++ [⟨.player opponent, .defendCard first⟩])
  let another : Action := ⟨.player opponent, .defendCard second⟩
  let bothKinds ← runActions defended [⟨.player opponent, .defendCard equipment⟩]
  let injured ← runActions bothKinds (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  return dominates == (payment == .shadow) &&
    (paid.zone (.player payer .banished)).length == (if chosen.isSome then 1 else 0) &&
    (paid.poolOf payer).resources == 1 &&
    (legalActions defended).contains another == !dominates &&
    (runActions defended [another]).isSome == !dominates &&
    injured.lifeOf opponent == 20 - (power - 2)

#guard [6, 5, 4].all fun power => [.decline, .ordinary, .shadow].all fun payment =>
  aftermathScenario power payment == some true

-- MON200–MON202 grant power to exactly one subsequent attack action.
private def howlScenario (bonus : Int) (fromBanished : Bool) : Option Bool := do
  let effect := Effect.grant (.nextCardPlayed .attackAction) (.addPower (.const bonus)) .thisTurn
  let boost : CardDef :=
    { id := ⟨"simulation-next-attack-power-banish"⟩
      front := { name := "Test banished attack boost", types := [.action], keywords := [.bloodDebt, .goAgain],
                 defense := some 2, cost := some { actionPoints := 1, resources := 2 },
                 playEffect := some { body := effect } } }
  let ordinary := offering "Test boost-skipping action" [] false
  let attack := { ordinary with id := ⟨"simulation-banish-boost-strike"⟩, front :=
    { ordinary.front with name := "Test attack action", subtypes := [.attack], power := some 2, keywords := [] } }
  let initial := (table [boost, ordinary, attack]).setPool payer { actionPoints := 2, resources := 4 }
  let (withBoost, spell) ← placeCard initial payer (if fromBanished then .banished else .hand) boost
  let (withUtility, utility) ← placeInHand withBoost payer ordinary
  let (withFirst, first) ← placeInHand withUtility payer attack
  let (ready, second) ← placeInHand withFirst payer attack
  let armed := if fromBanished then permit ready spell else ready
  let prepared ← runActions armed (play spell :: passBoth)
  let unspent ← runActions prepared (play utility :: passBoth)
  let defending ← runActions unspent (play first :: (passBoth ++ passBoth))
  let firstLink ← defending.combat.bind CombatChain.activeLink?
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let completed ← runActions hit passBoth
  let later ← runActions completed (play second :: (passBoth ++ passBoth))
  let laterLink ← later.combat.bind CombatChain.activeLink?
  let waiting (state : GameState) := state.activeEffects.countP fun effect =>
    effect.target == .nextAttackCard .attackAction
  return (legalActions ready).contains (play spell) == !fromBanished &&
    (prepared.zone (.player payer .banished)).isEmpty && (prepared.poolOf payer).resources == 2 &&
    (prepared.poolOf payer).actionPoints == 2 && waiting prepared == 1 &&
    waiting unspent == 1 && waiting defending == 0 &&
    linkAttackPower defending firstLink == (2 + bonus).toNat && hit.lifeOf opponent == 18 - bonus &&
    linkAttackPower later laterLink == 2

#guard [3, 2, 1].all fun bonus => [true, false].all fun fromBanished =>
  howlScenario bonus fromBanished == some true


private def specializedAttack (name specialization : String) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some 6, defense := some 3,
               cost := some { actionPoints := 1, resources := 6 }, supertypes := [.talent .shadow],
               keywords := [.legendary, .specialization specialization] } }

private def banishes (cards : List ObjId) : List Effect :=
  cards.map fun id => .prim (.banish (.declared id) false)

private def countDebtBanishes (before : GameState) (events : List Event) : Nat :=
  events.countP fun
    | .moved old _ (.player owner _) (.player dest .banished) =>
      owner == payer && dest == payer &&
        (before.characteristics old).any (·.keywords.contains .bloodDebt)
    | _ => false

-- MON198 requires exactly six chosen cards in the payer's graveyard. The
-- bonus comes from those six and life loss follows a successful hit.
private def harvestScenario (debtCount soulCount : Nat) (canPay hit : Bool) : Option Bool := do
  let attack := specializedAttack "Test graveyard-funded specialization" "Levia"
  let debt := offering "Test harvest debt" [] true
  let ordinary := offering "Test harvest ordinary" [] false
  let wallFace := { ordinary.front with defense := some 13 }
  let wall := { ordinary with id := ⟨"simulation-harvest-wall"⟩, front := wallFace }
  let base := (table [attack, debt, ordinary, wall]).setPool payer { actionPoints := 1, resources := 7 }
  let (holding, id) ← placeInHand base payer attack
  let (withOldDebt, _) ← placeCard holding payer .banished debt
  let (withRivalCard, outside) ← placeCard withOldDebt opponent .graveyard debt
  let (withWall, block) ← placeInHand withRivalCard opponent wall
  let (withSoul, souls) ← (List.range soulCount).foldlM (fun (board, ids) _ => do
    let (placed, card) ← placeCard board opponent .soul ordinary
    return (placed, card :: ids)) (withWall, [])
  let (ready, selection) ← (List.range (if canPay then 6 else 5)).foldlM (fun (board, ids) idx => do
    let (placed, card) ← placeCard board payer .graveyard (if idx < debtCount then debt else ordinary)
    return (placed, card :: ids)) (withSoul, [])
  let valid (ids : List ObjId) : Bool :=
    ids.length == 6 && ids == ids.eraseDups && ids.all (ready.zone (.player payer .graveyard)).contains
  if !valid selection then return !canPay else
    let (announced, _) ← applyFrame ready (play id)
    let [layer] ← some (announced.zone .stack) | none
    let frames := Frame.run payer layer false [] (banishes selection) :: announced.pending
    let (paid, events) ← (advance 64 { announced with pending := frames } []).toOption
    let bonus := countDebtBanishes announced events
    let attacking ← runActions paid passBoth
    let link ← attacking.combat.bind CombatChain.activeLink?
    let source ← link.attack
    let boosted :=
      applyChainLinkMod attacking payer source [] (.obj .currentAttack) (.addPower (.const bonus)) .thisChainLink
    let defending ← runActions boosted passBoth
    let guarded ← if hit then some defending else runActions defending [⟨.player opponent, .defendCard block⟩]
    let damaged ← runActions guarded (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
    let resolvedLink ← damaged.combat.bind CombatChain.activeLink?
    let reward : List Effect := [.prim (.banishFromSoul (.seated opponent) souls.length),
      .prim (.loseLife (.seated opponent) (.const souls.length))]
    let settled ← if resolvedLink.hit then runEffect damaged payer source reward else some damaged
    let remaining := if hit then 0 else soulCount
    let invalidDuplicate := selection.head?.any fun first => !(valid (first :: selection.dropLast))
    return bonus == debtCount && !(valid (outside :: selection.drop 1)) && invalidDuplicate &&
      (paid.zone (.player payer .graveyard)).isEmpty &&
      (paid.zone (.player payer .banished)).length == 7 &&
      (paid.poolOf payer).resources == 1 && resolvedLink.hit == hit &&
      (settled.zone (.player opponent .soul)).length == remaining &&
      (settled.zone (.player opponent .banished)).length == soulCount - remaining &&
      settled.lifeOf opponent == (if hit then 14 - debtCount - soulCount else 20)

#guard harvestScenario 4 2 false true == some true
#guard [0, 3, 6].all fun debt => [0, 2].all fun soul => [true, false].all fun hit =>
  harvestScenario debt soul true hit == some true

-- MON199 accepts an alternative payment from hand. Only the chosen cards
-- with Blood Debt produce resources. Go Again reads the defending hero's soul.
private def reapingScenario (alternative opposingSoul ownSoul : Bool) : Option Bool := do
  let attack := specializedAttack "Test alternate-payment specialization" "Chane"
  let debt := offering "Test hand-reaping debt" [] true
  let ordinary := offering "Test hand-reaping ordinary" [] false
  let initial := (table [attack, debt, ordinary]).setPool payer
    { actionPoints := 1, resources := if alternative then 0 else 6 }
  let (withAttack, id) ← placeInHand initial payer attack
  let (withDebt, first) ← placeInHand withAttack payer debt
  let (withOrdinary, second) ← placeInHand withDebt payer ordinary
  let (withOther, _) ← placeInHand withOrdinary payer debt
  let withOwnSoul ← if ownSoul then (placeCard withOther payer .soul debt).map Prod.fst else some withOther
  let ready ← if opposingSoul then (placeCard withOwnSoul opponent .soul ordinary).map Prod.fst else some withOwnSoul
  let (announced, _) ← applyFrame ready (play id)
  let .playPayCost player layer arsenal mode cost :: rest := announced.pending | none
  let selected := if alternative then [first, second] else []
  let hand := announced.zone (.player payer .hand)
  if selected != selected.eraseDups || !(selected.all hand.contains) then none else
    let frames := if alternative then
        Frame.run payer layer false [] (banishes selected) ::
          .playPayCost player layer arsenal mode { cost with resources := 0 } :: rest
      else announced.pending
    let (paid, events) ← (advance 64 { announced with pending := frames } []).toOption
    let reward := countDebtBanishes announced events
    let funded ← runEffect paid payer layer [.prim (.gainResource .controller (.const reward))]
    let attacking ← runActions funded passBoth
    let link ← attacking.combat.bind CombatChain.activeLink?
    let source ← link.attack
    let canContinue := (attacking.zone (.player link.defender .soul)).length > 0
    let boosted := if canContinue then
        applyChainLinkMod attacking payer source [] (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
      else attacking
    let defending ← runActions boosted passBoth
    let damaged ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
    let resolved ← runActions damaged passBoth
    return (funded.zone (.player payer .banished)).length == selected.length &&
      reward == (if alternative then 1 else 0) && (funded.poolOf payer).resources == reward &&
      canContinue == opposingSoul && damaged.lifeOf opponent == 14 &&
      (resolved.poolOf payer).actionPoints == (if opposingSoul then 1 else 0)

#guard [true, false].all fun alternative => [true, false].all fun them => [true, false].all fun us =>
  reapingScenario alternative them us == some true

end FabTest.MonSharedShadowSimulations
