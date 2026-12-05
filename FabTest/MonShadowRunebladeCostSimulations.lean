module

import FabTest.CruSimulationFixtures
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import FabCards.MON

/-! # Monarch Shadow Runeblade payments and reveal effects -/

namespace FabTest.MonShadowRunebladeCostSimulations

open Fab FabTest.CruSimulationFixtures FabCards.MON

private def table (cards : List CardDef) (resources : Nat := 5) : GameState :=
  let state : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 20).setPool payer { resources, actionPoints := 3 }

private def actionCard (name : String) (tags : List Supertype := [])
    (attack : Bool := false) (debt : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], supertypes := tags, pitch := some 3
      keywords := if debt then [.bloodDebt] else []
      subtypes := if attack then [.attack] else []
      power := if attack then some 2 else none
      cost := some { actionPoints := 1 }, defense := some 3 } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def respond (accept : Bool) : Action := ⟨.player payer, .pickMay accept⟩

private def chooseCost (id : ObjId) : Action := ⟨.player payer, .pickHandCostCard id⟩

private def pitch (id : ObjId) : Action := ⟨.player payer, .pitchCard id⟩

private def playing (s : GameState) (card : CardDef) (zone : ZoneKind) : Bool :=
  (s.zone (.player payer zone)).any fun id => (s.cardDefOf? id).any (·.id == card.id)

private def chaneScenario (hero : CardDef) (attack : Bool) : Option Bool := do
  let ordinary := actionCard "Test nonmatching Chane action"
  let tags := if attack then [.talent .shadow] else [.class_ .runeblade]
  let matching := actionCard "Test Chane matching action" tags attack
  let (withHero, heroId) ← placeCard (table [hero, MON_186, ordinary, matching]) payer .hero hero
  let (withDeck, top) ← placeCard withHero payer .deck ordinary
  let (withOrdinary, ordinaryId) ← placeInHand withDeck payer ordinary
  let (withMatch, first) ← placeInHand withOrdinary payer matching
  let (ready, second) ← placeInHand withMatch payer matching
  let activate : Action := ⟨.player payer, .activateAbility heroId 0⟩
  let (paid, events) ← (step 64 ready activate).toOption
  let resolved ← runActions paid passBoth
  let noMatch ← runActions resolved (play ordinaryId :: passBoth)
  let finish (s : GameState) (id : ObjId) : Option GameState := do
    if attack then
      let defended ← runActions s (play id :: (passBoth ++ passBoth))
      let hit ← runActions defended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
      runActions hit passBoth
    else runActions s (play id :: passBoth)
  let once ← finish noMatch first
  let twice ← finish once second
  let actionStart (p : PlayerId) :=
    ((advance 64 { twice with active := some p, pending := [.actionPhaseStart p] } []).toOption).map Prod.fst
  let rival ← actionStart opponent
  let triggers ← actionStart payer
  let banished ← resolveSingleTrigger triggers
  let granted := ContinuousEffect.appliesMatchingActionGoAgain
  return events.contains (.tokenCreated payer payer MON_186.id) &&
    playing paid MON_186 .permanent && !paid.activeEffects.any (fun effect => granted effect payer tags) &&
    !(legalActions resolved).contains activate && (resolved.poolOf payer).actionPoints == 3 &&
    (noMatch.poolOf payer).actionPoints == 2 && (once.poolOf payer).actionPoints == 2 &&
    (twice.poolOf payer).actionPoints == 1 && rival.pendingTriggers.isEmpty &&
    rival.zone (.player payer .deck) == [top] &&
    (banished.zone (.player payer .deck)).isEmpty && playing banished ordinary .banished &&
    playing banished MON_186 .permanent

#guard [MON_153, MON_154].all fun hero =>
  [true, false].all fun attack => chaneScenario hero attack == some true

-- Paid weapon attacks and activated action abilities share the one grant.
private def chaneActivationScenario (weapon matching : Bool) : Option Bool := do
  let tags := if matching then [.class_ .runeblade] else []
  let gear : CardDef :=
    { id := ⟨"chane-action-equipment"⟩
      front := { name := "Test Chane equipment", types := [.equipment], subtypes := [.chest], supertypes := tags
                 abilities := [.activated .action false {} [{ cost := .destroySelf }] none false { body := .nop }] } }
  let blade := { MON_155 with front := { MON_155.front with supertypes := tags } }
  let setup := table [MON_153, MON_186, gear, blade]
  let (withHero, hero) ← placeCard setup payer .hero MON_153
  let (ready, source) ← placeCard withHero payer (if weapon then .weapon else .chest) (if weapon then blade else gear)
  let armed ← runActions ready (⟨.player payer, .activateAbility hero 0⟩ :: passBoth)
  let action : ActionKind := if weapon then .attackWeapon source else .activateAbility source 0
  let paid ← runActions armed [⟨.player payer, action⟩]
  let keepsGrant := paid.activeEffects.any (fun effect =>
    effect.appliesMatchingActionGoAgain payer [.class_ .runeblade])
  let granted ← if weapon then do
      let attacking ← runActions paid (passBoth ++ passBoth)
      let link ← attacking.combat.bind CombatChain.activeLink?
      pure (linkHasKeyword attacking link .goAgain)
    else do
      let resolved ← runActions paid passBoth
      pure ((resolved.poolOf payer).actionPoints == 3 && playing resolved gear .graveyard)
  return (paid.poolOf payer).actionPoints == 2 && keepsGrant == !matching && granted == matching

#guard [true, false].all fun weapon => [true, false].all fun matching =>
  chaneActivationScenario weapon matching == some true

-- Seeds triggers off the paid attack, with its own target chosen when that trigger is stacked.
private def seedsScenario (seed : CardDef) (limit : Nat) (banished above twice : Bool) : Option Bool := do
  let base := actionCard "Test Seeds attack" [] true
  let cost := limit + if above then 1 else 0
  let attack := { base with front := { base.front with cost := some { actionPoints := 1, resources := cost } } }
  let (holding, first) ← placeCard (table [seed, attack]) payer (if banished then .banished else .hand) seed
  let (withSecond, second) ← placeInHand holding payer seed
  let (ready, attackId) ← placeInHand withSecond payer attack
  let once ← runActions ready (play first :: passBoth)
  let armed ← if twice then runActions once (play second :: passBoth) else some once
  let paid ← runActions armed [play attackId]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let source ← link.attack
  if above then
    return attacking.pendingTriggers.isEmpty &&
      attacking.activeEffects.countP (fun effect =>
        match effect.op with | .grantAttackAbility _ => true | _ => false) == (if twice then 2 else 1)
  let firstTrigger :: others := attacking.pendingTriggers | none
  let choosing ← runActions attacking [⟨.player payer, .pickTriggerStart payer⟩]
  let target (trigger : PendingTrigger) (hero : PlayerId) : Action :=
    ⟨.player payer, .pickTrigger trigger.id (some hero)⟩
  let afterFirst ← runActions choosing [target firstTrigger opponent]
  let stacked ← if twice then do
      let [other] := others | none
      runActions afterFirst [target other payer]
    else some afterFirst
  let settled ← runActions stacked (if twice then passBoth ++ passBoth else passBoth)
  return (once.poolOf payer).actionPoints == 3 &&
    paid.pendingTriggers.isEmpty && firstTrigger.source == source &&
    others.length == (if twice then 1 else 0) && others.all (·.source == source) &&
    (legalActions choosing).contains (target firstTrigger payer) &&
    (legalActions choosing).contains (target firstTrigger opponent) &&
    stacked.lifeOf opponent == 20 && settled.lifeOf opponent == 19 &&
    settled.lifeOf payer == (if twice then 19 else 20) &&
    settled.arcaneDamageFrom source == (if twice then 2 else 1)

#guard [(MON_183_R, 2), (MON_184_Y, 1), (MON_185_B, 0)].all fun (seed, limit) =>
  [true, false].all fun banished => [true, false].all fun above => [true, false].all fun twice =>
    seedsScenario seed limit banished above twice == some true

private def optionalBanishScenario (attack : CardDef) (accept shadow : Bool) : Option Bool := do
  let ursur := attack.id == MON_156_B.id
  let tags := if shadow then [.talent .shadow] else []
  let offering := actionCard "Test optional banishment card" tags false ursur
  let other := actionCard "Test nonmatching pitch card"
  let (withAttack, source) ← placeCard (table [attack, offering, other] 0) payer
    (if ursur then .banished else .hand) attack
  let (withOffering, offered) ← placeInHand withAttack payer offering
  let (ready, funding) ← placeInHand withOffering payer other
  let prompt ← runActions ready [play source]
  let accepted ← runActions prompt [respond accept]
  let assets ← if ursur then some accepted else runActions accepted [pitch funding]
  let paid ← if accept then runActions assets [chooseCost offered] else some assets
  let defending ← runActions paid (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  return playing paid offering .banished == accept &&
    playing paid other .pitch == !ursur &&
    linkHasKeyword defending link .goAgain == (ursur && accept) &&
    linkHasKeyword defending link .dominate == (!ursur && accept && shadow) &&
    (!ursur || !accept || !(legalActions assets).contains (chooseCost funding))

#guard [MON_156_B, MON_195_R, MON_196_Y, MON_197_B].all fun attack =>
  [true, false].all fun accept => [true, false].all fun shadow =>
    optionalBanishScenario attack accept shadow == some true

private def reservationScenario : Option Bool := do
  let offer := actionCard "Test only qualifying pitch source" [.talent .shadow]
  let spare := actionCard "Test second hand card" [.talent .shadow]
  let (withAttack, source) ← placeInHand (table [MON_195_R, offer, spare] 0) payer MON_195_R
  let (one, offering) ← placeInHand withAttack payer offer
  let ordinary ← runActions one [play source]
  let (two, funding) ← placeInHand one payer spare
  let accepted ← runActions two [play source, respond true]
  let reserved ← runActions accepted [pitch funding]
  let paid ← runActions reserved [chooseCost offering]
  return !(legalActions ordinary).contains (respond true) &&
    (legalActions ordinary).contains (pitch offering) &&
    (legalActions accepted).contains (pitch offering) &&
    (legalActions reserved).contains (chooseCost offering) && playing paid offer .banished

#guard reservationScenario == some true

private def gatewayScenario (spell : CardDef) (count : Nat) (shadow blade accept : Bool) : Option Bool := do
  let tags := (if shadow then [.talent .shadow] else []) ++ (if blade then [.class_ .runeblade] else [])
  let top := actionCard "Test revealed Gateway card" tags
  let filler := actionCard "Test unmatching Gateway card"
  let (holding, id) ← placeInHand (table [spell, top, filler]) payer spell
  let behind ← (List.replicate (count - 1) filler).foldlM
    (fun state card => (placeCard state payer .deck card).map Prod.fst) holding
  let (ready, topId) ← placeCard behind payer .deck top
  let opt ← runActions ready (play id :: passBoth)
  let keep : Action := ⟨.player payer, .optPick true none⟩
  let viewing ← runActions opt (List.replicate (count - 1) keep)
  let (revealed, events) ← (step 64 viewing keep).toOption
  let settled ← if shadow then runActions revealed [respond accept] else some revealed
  return events.contains (.opted payer count 0) && events.contains (.revealed payer topId top.id) &&
    settled.lifeOf opponent == (if blade then 19 else 20) &&
    playing settled top .banished == (shadow && accept) &&
    playing settled top .deck == !(shadow && accept) &&
    (settled.poolOf payer).actionPoints == 3

#guard [(MON_162_R, 3), (MON_163_Y, 2), (MON_164_B, 1)].all fun (spell, count) =>
  [true, false].all fun shadow => [true, false].all fun blade => [true, false].all fun accept =>
    gatewayScenario spell count shadow blade accept == some true

private def ebonScenario (shadow : Bool) : Option Bool := do
  let offering := actionCard "Test Ebon Fold payment" (if shadow then [.talent .shadow] else [])
  let drawn := actionCard "Test Ebon Fold draw"
  let (equipped, equipment) ← placeCard (table [MON_188, offering, drawn]) payer .head MON_188
  let (holding, id) ← placeInHand equipped payer offering
  let (ready, _) ← placeCard holding payer .deck drawn
  let started ← runActions ready [⟨.player payer, .activateAbility equipment 0⟩]
  let choice ← runActions started passBoth
  let selected : Action := ⟨.player payer, .pickShuffleCard (some id)⟩
  let confirm : Action := ⟨.player payer, .pickShuffleCard none⟩
  let settled ← runActions choice [selected, confirm]
  return playing started MON_188 .graveyard && !(legalActions choice).contains confirm &&
    (started.poolOf payer).resources == 4 &&
    playing settled offering .banished && playing settled drawn .hand == shadow

#guard [true, false].all fun shadow => ebonScenario shadow == some true

end FabTest.MonShadowRunebladeCostSimulations
