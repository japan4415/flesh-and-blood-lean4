module

import FabTest.EleFusionFixtures
import FabCards.ThroughEle
meta import FabTest.EleFusionFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria attacks shared across classes -/

namespace FabTest.EleSharedFusionAttackSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }

private def material (talent : Talent) : CardDef :=
  { id := ⟨"simulation-shared-fusion-material"⟩
    front := { name := "Test selected talent", types := [.action], supertypes := [.talent talent] } }

private def attack (name : String) (power : Int) (cost : Nat) (effect : Option Effect := none) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power,
               defense := some 2, cost := some { actionPoints := 1, resources := cost },
               playEffect := effect.map fun body => { body } } }

-- ELE094–ELE102 share a reveal cost and test the distinct benefits using
-- the defense window, damage and the attack's Go Again continuation.
private def entwine (talent : Talent) (power : Int) (fused : Bool) : Option Bool := do
  let cost := if talent == .earth then 2 else if talent == .ice then 1 else 0
  let mod := if talent == .earth then ContinuousMod.addPower (.const 2) else
    .grantKeyword (if talent == .ice then .dominate else .goAgain)
  let bonus := Effect.ifThen .additionalCostPaid (.grant .self_ mod .thisChainLink) .nop
  let card := attack "Test generic Elemental Fusion attack" power cost (some bonus)
  let proof := material talent
  let wall : CardDef :=
    { id := ⟨"simulation-shared-fusion-block"⟩
      front := { name := "Test blocker", types := [.action], defense := some 1 } }
  let (holding, id) ← placeInHand (board [card, proof, wall]) payer card
  let (withProof, source) ← placeInHand holding payer proof
  let (withBlock, first) ← placeInHand withProof opponent wall
  let (ready, next) ← placeInHand withBlock opponent wall
  let (paid, events) ← playWithFusion ready payer id [.talent talent] true (if fused then [source] else [])
  let defending ← runActions paid (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let blocked ← runActions defending [⟨.player opponent, .defendCard first⟩]
  let dominates := fused && talent == .ice
  let blocksAgain : Action := ⟨.player opponent, .defendCard next⟩
  let fullyDefended ← if dominates then some blocked else runActions blocked [blocksAgain]
  let finished ← runActions fullyDefended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let actual := power + (if fused && talent == .earth then 2 else 0)
  return paid.locate source == some (.player payer .hand) &&
    events.contains (.revealed payer source proof.id) == fused &&
    link.additionalCostPaid == fused && (paid.poolOf payer).resources == 2 - cost &&
    linkAttackPower defending link == actual.toNat &&
    linkHasKeyword defending link .dominate == dominates &&
    linkHasKeyword defending link .goAgain == (fused && talent == .lightning) &&
    (legalActions blocked).contains blocksAgain == !dominates &&
    finished.lifeOf opponent == 30 - actual + (if dominates then 1 else 2) &&
    (finished.poolOf payer).actionPoints == (if fused && talent == .lightning then 1 else 0)

#guard [6, 5, 4].all fun power => [true, false].all fun fused => entwine .earth power fused == some true
#guard [5, 4, 3].all fun power => [true, false].all fun fused => entwine .ice power fused == some true
#guard [4, 3, 2].all fun power => [true, false].all fun fused => entwine .lightning power fused == some true

-- ELE103–ELE105 skip an unfused attack, apply to the first actual Fusion,
-- and leave a second fused attack at its baseline.
private def invigorate (bonus : Int) (beforeEnd : Bool) : Option Bool := do
  let setup : CardDef :=
    { id := ⟨"simulation-next-fused-attack-setup"⟩
      front := { name := "Test next fused attack setup", types := [.action], keywords := [.goAgain],
                 cost := some { actionPoints := 1 }, defense := some 2 } }
  let strike := attack "Test attack with optional Fusion" 2 0
  let earth := material .earth
  let (holding, spell) ← placeInHand (board [setup, strike, earth]) payer setup
  let (withReveal, proof) ← placeInHand holding payer earth
  let (withFirst, first) ← placeInHand withReveal payer strike
  let (withSecond, second) ← placeInHand withFirst payer strike
  let (ready, third) ← placeInHand withSecond payer strike
  let prepared ← runActions (ready.setPool payer { actionPoints := 3 }) (⟨.player payer, .playCard spell⟩ :: passBoth)
  let effect : ContinuousEffect :=
    { id := prepared.nextTimestamp, source := spell, controller := payer, target := .objects [],
      op := .addPower bonus, duration := .thisTurn, timestamp := ⟨prepared.nextTimestamp⟩ }
  let marked := { prepared with activeEffects := [effect], nextTimestamp := prepared.nextTimestamp + 1 }
  let observe (state : GameState) (id : ObjId) (fused : Bool) : Option (GameState × Nat) := do
    let (paid, _) ← playWithFusion state payer id [.talent .earth] true (if fused then [proof] else [])
    let layer ← (paid.zone .stack).head?
    let info ← paid.layerMeta.get? layer.n
    let claim := info.additionalCostPaid && paid.activeEffects.any (·.id == effect.id)
    let applied := if claim then
      { paid with layerMeta := paid.layerMeta.insert layer.n { info with attackPowerBonus := info.attackPowerBonus + bonus }
                  activeEffects := paid.activeEffects.filter (·.id != effect.id) }
      else paid
    let defending ← runActions applied (passBoth ++ passBoth)
    let link ← defending.combat.bind CombatChain.activeLink?
    let finish ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
    return (finish, linkAttackPower defending link)
  let (unchanged, firstPower) ← observe marked first false
  let afterEnd := if beforeEnd then unchanged else
    { unchanged.finishTurnEffects with turn := unchanged.turn + 1 }
  let (claimed, secondPower) ← observe afterEnd second true
  let (finished, thirdPower) ← observe claimed third true
  return firstPower == 2 && unchanged.activeEffects == [effect] &&
    secondPower == (if beforeEnd then (2 + bonus).toNat else 2) && thirdPower == 2 &&
    claimed.activeEffects.isEmpty && finished.lifeOf opponent == 24 - (if beforeEnd then bonus else 0)

#guard [4, 3, 2].all fun bonus => [true, false].all fun sameTurn => invigorate bonus sameTurn == some true

-- ELE106–ELE108 use the paid Fusion event as permission for any copy
-- resolved at instant speed this turn. The action remains normally playable.
private def rejuvenate (cardId : String) (gain : Int) (fused : Bool) : Option Bool := do
  let heal ← FabCards.throughEleDB.find? ⟨cardId⟩
  let strike := withSingleFusionCost (attack "Test earlier Fusion attack" 2 0) .earth
  let earth := material .earth
  let (holding, source) ← placeInHand (board [strike, earth, heal]) payer strike
  let (withEarth, proof) ← placeInHand holding payer earth
  let (withFirst, first) ← placeInHand withEarth payer heal
  let (ready, second) ← placeInHand withFirst payer heal
  let instant (card : ObjId) : Action := ⟨.player payer, .playCard card true⟩
  let ordinary := Action.mk (.player payer) (.playCard first)
  let fromAction ← runActions ready (ordinary :: passBoth)
  let (paid, es) ← playSingleFusion ready payer source proof fused
  let fusedEvent := es.contains (.revealed payer proof earth.id)
  let window ← runActions paid passBoth
  let one ← if fused then runActions window (instant first :: passBoth) else some window
  let twice ← if fused then runActions one (instant second :: passBoth) else some one
  let (cleaned, _) ← (advance 64 { window with pending := [.endTurnCleanup payer] } []).toOption
  let beyond := { cleaned with
    pending := [.priority payer 0], phase := .actionPhase, active := some payer, turn := window.turn + 1 }
  return fusedEvent == fused && (legalActions ready).contains ordinary &&
    !(legalActions ready).contains (instant first) && fromAction.lifeOf payer == 30 + gain &&
    (legalActions window).contains (instant first) == fused &&
    (legalActions one).contains (instant second) == fused &&
    !(legalActions beyond).contains (instant first) &&
    (twice.poolOf payer).resources == (if fused then 0 else 2) &&
    (twice.poolOf payer).actionPoints == 0 && twice.lifeOf payer == 30 + (if fused then 2 * gain else 0)

#guard [("ELE_106_R", 3), ("ELE_107_Y", 2), ("ELE_108_B", 1)].all fun (id, gain) =>
  [true, false].all fun fused => rejuvenate id gain fused == some true

-- One dual-talent reveal records both completed talents for the paying player.
private def dualFusionHistory : Option Bool := do
  let spell ← FabCards.throughEleDB.find? ⟨"ELE_092_R"⟩
  let witness ← FabCards.throughEleDB.find? ⟨"ELE_112_R"⟩
  let (withSpell, source) ← placeInHand (board [spell, witness]) payer spell
  let (ready, proof) ← placeInHand withSpell payer witness
  let choosing ← runActions ready [⟨.player payer, .playCard source⟩, ⟨.player payer, .pickMay true⟩]
  let selected ← runActions choosing [⟨.player payer, .pickShuffleCard (some proof)⟩]
  let (paid, events) ← (step 64 selected ⟨.player payer, .pickShuffleCard none⟩).toOption
  let resolved ← runActions paid passBoth
  return !choosing.hasFusedThisTurn payer && !selected.hasFusedThisTurn payer &&
    events.contains (.revealed payer proof witness.id) && resolved.hasFusedThisTurn payer (some .ice) &&
    resolved.hasFusedThisTurn payer (some .lightning) && !resolved.hasFusedThisTurn payer (some .earth) &&
    !resolved.hasFusedThisTurn opponent && resolved.locate proof == some (.player payer .hand)

#guard dualFusionHistory == some true

end FabTest.EleSharedFusionAttackSimulations
