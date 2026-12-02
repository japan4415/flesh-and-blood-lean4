module

import FabCards.EVR
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.SourceBoundShieldSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR FabCards.UPR

private def source (name : String) (kind : CardType) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [kind], subtypes := [.aura] } }

private def board (cards : List CardDef) (otherLife : Int := 40) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some opponent,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent otherLife).setPool payer { resources := 8 }

private def select (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩

private def steadfast (card : CardDef) (shield : Nat) : Option Bool := do
  let sword := source "Test Steadfast attacker" .weapon
  let other := source "Test other damage source" .action
  let (field, armed) ← placeCard (board [card, sword, other]) opponent .weapon sword
  let (field, decoy) ← placeCard field opponent .permanent other
  let (hidden, secret) ← placeInHand field opponent other
  let (ready, cast) ← placeInHand hidden payer card
  let choosing ← runActions ready (⟨.player payer, .playCard cast⟩ :: passBoth)
  let shielded ← runActions choosing [select (some armed), select none]
  let (proxyState, attack) ← addObject shielded .combatChain
    { kind := .attackProxy armed none, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let afterOther := (applyDamageWithPrevention proxyState payer .arcane 2 (some (opponent, decoy))).1
  let unpreventable := (applyDamageWithPrevention afterOther payer .physical 1
    (some (opponent, attack)) (preventable := false)).1
  let arcane := (applyDamageWithPrevention unpreventable payer .arcane 2 (some (opponent, armed))).1
  let (nextAttack, newProxy) ← addObject arcane .combatChain
    { kind := .attackProxy armed none, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let physical := (applyDamageWithPrevention nextAttack payer .physical (shield - 1)
    (some (opponent, newProxy))).1
  let (expired, _) ← microStep { shielded with pending := [.endTurnCleanup opponent] }
  return !(legalActions choosing).contains (select (some secret)) &&
    !(legalActions choosing).contains (select none) &&
    afterOther.lifeOf payer == 38 && unpreventable.lifeOf payer == 37 &&
    arcane.lifeOf payer == 37 && physical.lifeOf payer == 36 &&
    physical.activeReplacements.isEmpty && expired.activeReplacements.isEmpty

#guard [(EVR_033_R, 6), (EVR_034_Y, 5), (EVR_035_B, 4)].all fun (card, amount) =>
  steadfast card amount == some true

private def oasis (card : CardDef) (amount : Nat) (low takeLife : Bool) : Option Bool := do
  let aura := source "Test public stack source for Oasis" .action
  let (field, damageSource) ← addObject (board [card, aura] (if low then 32 else 40)) .stack
    { kind := .card ⟨0⟩ aura.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (ready, cast) ← placeInHand field payer card
  let played ← runActions ready [⟨.player payer, .playCard cast⟩, ⟨.player payer, .pickHeroTarget opponent⟩]
  let choosing ← runActions played passBoth
  let shielded ← runActions choosing [select (some damageSource), select none]
  let resolved ← if low then runActions shielded [⟨.player opponent, .pickMode (if takeLife then 0 else 1)⟩]
    else some shielded
  let (auraState, auraId) ← moveObj resolved damageSource (.player payer .permanent)
  let recipient := (applyDamageWithPrevention auraState opponent .arcane (amount + 1)
    (some (payer, auraId))).1
  let caster := (applyDamageWithPrevention auraState payer .arcane 1 (some (payer, auraId))).1
  return !((legalActions shielded).contains ⟨.player payer, .pickMode 0⟩) &&
    recipient.lifeOf opponent == (if low then (if takeLife then 32 else 31) else 39) &&
    caster.lifeOf payer == 39 && recipient.activeReplacements.isEmpty

#guard [(UPR_221_R, 4), (UPR_222_Y, 3), (UPR_223_B, 2)].all fun (card, amount) =>
  [true, false].all fun low => [true, false].all fun take => oasis card amount low take == some true

end FabTest.SourceBoundShieldSimulations
