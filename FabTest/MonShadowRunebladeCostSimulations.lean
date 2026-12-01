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
  return events.contains (.tokenCreated payer payer MON_186.id) &&
    playing paid MON_186 .permanent && !paid.activeEffects.any (·.op == .grantKeyword .goAgain) &&
    !(legalActions resolved).contains activate && (resolved.poolOf payer).actionPoints == 3 &&
    (noMatch.poolOf payer).actionPoints == 2 && (once.poolOf payer).actionPoints == 2 &&
    (twice.poolOf payer).actionPoints == 1 && rival.pendingTriggers.isEmpty &&
    rival.zone (.player payer .deck) == [top] &&
    (banished.zone (.player payer .deck)).isEmpty && playing banished ordinary .banished &&
    playing banished MON_186 .permanent

#guard [MON_153, MON_154].all fun hero =>
  [true, false].all fun attack => chaneScenario hero attack == some true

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
