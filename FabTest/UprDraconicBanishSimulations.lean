module

import FabCards.UPR
import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprDraconicBanishSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.UPR

private def fixture (name : String) (cost : Nat) (attack : Bool := true)
    (tags : List Supertype := []) : CardDef :=
  { id := ⟨name⟩
    front :=
      { name, types := [.action], subtypes := if attack then [.attack] else [],
        supertypes := tags, cost := some { resources := cost, actionPoints := 1 },
        power := if attack then some 3 else none, defense := some 2 } }

private def cheap := fixture "Test zero-cost attack" 0
private def costly := fixture "Test one-cost attack" 1
private def nonAttack := fixture "Test zero-cost action" 0 false
private def draconic := fixture "Test Draconic attack" 0 true [.talent .draconic]
private def ninja := fixture "Test Ninja attack" 0 true [.class_ .ninja]

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 4, actionPoints := 1 }

private def openAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth ++ passBoth)

private def hitFrom (s : GameState) (id : ObjId) : Option GameState := do
  let opened ← openAttack s id
  runActions opened (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)

private def settle (s : GameState) : Option (GameState × List Event) := do
  let [trigger] := s.pendingTriggers | none
  let half ← runActions s [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩,
    ⟨.player payer, .pass⟩]
  (step 64 half ⟨.player opponent, .pass⟩).toOption

private def flamewave (card top : CardDef) (mustBanish : Bool) : Option Bool := do
  let (s, spell) ← placeInHand (board [card, top]) payer card
  let (s, topId) ← placeCard s payer .deck top
  let hit ← hitFrom s spell
  let (done, events) ← settle hit
  let banished := done.zone (.player payer .banished)
  let deck := done.zone (.player payer .deck)
  return events.contains (.revealed payer topId top.id) &&
    banished.length == (if mustBanish then 1 else 0) &&
    banished.all (fun id => canPlayFromBanished done payer id && !canPlayFromBanished done payer id true) &&
    deck.contains topId == !mustBanish

#guard [UPR_051_R, UPR_052_Y, UPR_053_B].all fun card =>
  flamewave card cheap true == some true && flamewave card costly false == some true &&
    flamewave card nonAttack false == some true

private def handBanish (card : CardDef) (bonus : BanishedAttackBonus) (accept : Bool) : Option Bool := do
  let frostbite := FabCards.ELE.ELE_111
  let (s, spell) ← placeInHand (board [card, cheap, costly, nonAttack, frostbite]) payer card
  let (s, chosen) ← placeInHand s payer cheap
  let (s, tooCostly) ← placeInHand s payer costly
  let (s, action) ← placeInHand s payer nonAttack
  let hit ← hitFrom s spell
  let (choosing, _) ← settle hit
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let moves := if accept then [pick (some chosen), pick none] else [pick none]
  let after ← runActions choosing moves
  let legal := legalActions choosing
  let eligible := legal.contains (pick (some chosen)) && legal.contains (pick none) &&
    !legal.contains (pick (some tooCostly)) && !legal.contains (pick (some action))
  if !accept then
    return eligible && (after.zone (.player payer .banished)).isEmpty
  else
    let [id] := after.zone (.player payer .banished) | none
    let (aged, _) ← microStep { after with pending := [.endTurnFinish] }
    let stillInBanishment := (aged.zone (.player payer .banished)).contains id
    let ready ← runActions after passBoth
    let (paid, attack) ← match bonus with
      | .resourceDiscount _ =>
        let taxed := (createTokens ready payer frostbite.id 1).setPool payer { actionPoints := 1 }
        let attack : Action := ⟨.player payer, .playCard id⟩
        let done ← runActions taxed [attack]
        some (done, (done.zone .stack).head?)
      | _ => do
        let entered ← openAttack ready id
        some (entered, (entered.combat.bind CombatChain.activeLink?).bind (·.attack))
    let live ← attack.bind paid.characteristics
    let applies := match bonus with
      | .power amount => live.power == some (3 + amount)
      | .keyword key => live.keywords.contains key
      | .resourceDiscount amount => banishedPlayDiscount after payer id == amount &&
          (paid.poolOf payer).resources == 0 && (paid.poolOf payer).actionPoints == 0
    return eligible && stillInBanishment && !canPlayFromBanished aged payer id &&
      canPlayFromBanished after payer id && !canPlayFromBanished after payer id true && applies

#guard [UPR_054_R, UPR_055_Y, UPR_056_B].all fun card =>
  [false, true].all fun accept => handBanish card (.power 1) accept == some true
#guard [UPR_075_R, UPR_076_Y, UPR_077_B].all fun card =>
  [false, true].all fun accept => handBanish card (.resourceDiscount 1) accept == some true
#guard [UPR_081_R, UPR_082_Y, UPR_083_B].all fun card =>
  [false, true].all fun accept => handBanish card (.keyword .goAgain) accept == some true

private def ashes (card : CardDef) (amount : Nat) (qualifying : CardDef) (recover : Bool) : Option Bool := do
  let phoenix := UPR_101_R
  let (s, cast) ← placeInHand (board [card, qualifying, cheap, phoenix]) payer card
  let (s, attacker) ← placeInHand s payer qualifying
  let (s, flame) ← placeCard s payer .graveyard phoenix
  let (s, other) ← placeCard s payer .graveyard cheap
  let choosing ← runActions s (⟨.player payer, .playCard cast⟩ :: passBoth)
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let chosen ← if recover then runActions choosing [pick (some flame), pick none] else runActions choosing [pick none]
  let done ← openAttack chosen attacker
  let attack ← done.combat.bind CombatChain.activeLink?
  let hasPhoenix := (chosen.zone (.player payer .hand)).any fun id =>
    (chosen.cardDefOf? id).any (·.id == phoenix.id)
  return !(legalActions choosing).contains (pick (some other)) && hasPhoenix == recover &&
    linkAttackPower done attack == 3 + amount

#guard [(UPR_057_R, 3), (UPR_058_Y, 2), (UPR_059_B, 1)].all fun (card, amount) =>
  [draconic, ninja, cheap].all fun attack =>
    [false, true].all fun recover =>
      ashes card (if attack.id == cheap.id then 0 else amount) attack recover == some true

end FabTest.UprDraconicBanishSimulations
