module

import FabCards.ROS
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaSurgeRewardSimulations

open Fab FabTest.CruSimulationFixtures FabCards.ROS

private inductive Reward where
  | recover
  | draw
  | resources
  | bottom
deriving DecidableEq

private def rewardCards : List (Reward × List CardDef) :=
  [(.recover, [ROS_189_R, ROS_190_Y, ROS_191_B]),
   (.draw, [ROS_195_R, ROS_196_Y, ROS_197_B]),
   (.resources, [ROS_198_R, ROS_199_Y, ROS_200_B]),
   (.bottom, [ROS_201_R, ROS_202_Y, ROS_203_B])]

private def sample (name : String) (subtypes : List Subtype := []) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], subtypes } }

private def sigil := sample "Sigil of test recovery" [.aura]
private def ordinary := sample "Test ordinary aura" [.aura]
private def fakeSigil := sample "Sigil test action"
private def firstDraw := sample "Surge first draw"
private def secondDraw := sample "Surge second draw"
private def shield := FabCards.MON.MON_104

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, sigil, ordinary, fakeSigil, firstDraw, secondDraw, shield]⟩,
    active := some payer, phase := .actionPhase, turn := 5, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def ids (s : GameState) (zone : ZoneKind) : List CardId :=
  (s.zone (.player payer zone)).filterMap fun id => (s.cardDefOf? id).map (·.id)

private def surge (card : CardDef) (kind : Reward) (base : Nat) (amp ward accept : Bool) : Option Bool := do
  let (s, legalSigil) ← placeCard (board card) payer .graveyard sigil
  let (s, wrongAura) ← placeCard s payer .graveyard ordinary
  let (s, wrongType) ← placeCard s payer .graveyard fakeSigil
  let (s, _) ← placeCard s payer .deck secondDraw
  let (s, _) ← placeCard s payer .deck firstDraw
  let (s, casting) ← placeInHand s payer card
  let ready := if ward then createTokens s opponent shield.id 1 else s
  let (prepared, _) ← if !amp then some (ready, []) else
    let grant := Effect.grant (.player .controller) (.addToNextArcaneCard (.const 1)) .thisTurn
    let pending := [Frame.run payer ⟨999⟩ false [] [grant], .priority payer 0]
    (advance 64 { ready with pending } []).toOption
  let begun ← runActions prepared [⟨.player payer, .playCard casting⟩, ⟨.player payer, .pickHeroTarget opponent⟩]
  let resolving ← runActions begun passBoth
  let surged := amp && !ward
  let selected : Action := ⟨.player payer, .pickShuffleCard (some legalSigil)⟩
  let confirm : Action := ⟨.player payer, .pickShuffleCard none⟩
  let recovered ← if kind != .recover || !surged then some resolving else
    runActions resolving (if accept then [selected, confirm] else [confirm])
  let expectedDamage := base + (if amp then 1 else 0) - (if ward then 1 else 0)
  let rewardResources := if kind == .resources && surged then 2 else 0
  let drawn := if kind == .draw && surged then [firstDraw.id, secondDraw.id] else []
  let shouldRecover := kind == .recover && surged && accept
  let returned := kind == .bottom && surged
  return recovered.lifeOf opponent == 30 - Int.ofNat expectedDamage &&
    (recovered.poolOf payer).resources == 12 - (card.front.cost.map (·.resources)).getD 0 + rewardResources &&
    ((ids recovered .hand).contains sigil.id) == shouldRecover &&
    drawn.all (ids recovered .hand).contains &&
    (ids recovered .hand).length == drawn.length + (if shouldRecover then 1 else 0) &&
    (ids recovered .deck).getLast? == (if returned then some card.id else if drawn.isEmpty then some secondDraw.id else none) &&
    (ids recovered .graveyard).contains card.id == !returned &&
    (legalActions resolving).contains selected == (kind == .recover && surged) &&
    !(legalActions resolving).contains ⟨.player payer, .pickShuffleCard (some wrongAura)⟩ &&
    !(legalActions resolving).contains ⟨.player payer, .pickShuffleCard (some wrongType)⟩

#guard rewardCards.all fun (reward, variants) =>
  (variants.zip [3, 2, 1]).all fun (card, amount) =>
    [false, true].all fun amp => [false, true].all fun ward =>
      surge card reward amount amp ward true == some true

#guard ([ROS_189_R, ROS_190_Y, ROS_191_B].zip [3, 2, 1]).all fun (card, amount) =>
  surge card .recover amount true false false == some true

end FabTest.RosettaSurgeRewardSimulations
