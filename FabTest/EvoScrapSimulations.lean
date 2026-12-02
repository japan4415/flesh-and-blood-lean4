module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoScrapSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def material (name : String) (gear : Bool) (crank : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front :=
      { name, types := if gear then [.equipment] else [.action]
        subtypes := if gear then [.head] else [.item]
        keywords := if crank then [.crank] else [] } }

private def helmet := material "Scrap test equipment" true
private def item := material "Scrap test item" false
private def engine := material "Scrap test Crank item" false true
private def decoy : CardDef :=
  { item with
    id := ⟨"Scrap test non-item"⟩
    front := { item.front with name := "Scrap test non-item", subtypes := [], cost := some { actionPoints := 1 } } }
private def evo : CardDef :=
  { decoy with
    id := ⟨"Scrap test Evo action"⟩
    front := { decoy.front with name := "Scrap test Evo action", subtypes := [.evo] } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, helmet, item, engine, decoy, evo, FabCards.WTR.WTR_225]⟩
      turn := 4, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0] }
  ((s.setLife payer 35).setLife opponent 35).setPool payer { actionPoints := 2, resources := 8 }

private def select (card : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard card⟩

private def payScrap (s : GameState) (used : List ObjId) : Option (GameState × Nat) := do
  let chosen ← runActions s (used.map (select ∘ some))
  let (paid, events) ← (step 64 chosen (select none)).toOption
  return (paid, events.countP fun | .scrapped who _ => who == payer | _ => false)

private def trader (count : Nat) : Option Bool := do
  let (s, source) ← placeInHand (board EVO_101_R) payer EVO_101_R
  let (s, gear) ← placeCard s payer .graveyard helmet
  let (s, metal) ← placeCard s payer .graveyard item
  let (s, surplus) ← placeCard s payer .graveyard helmet
  let (s, ineligible) ← placeCard s payer .graveyard decoy
  let (s, opposing) ← placeCard s opponent .graveyard item
  let (s, secret) ← placeCard s payer .graveyard item
  let prepared := updateSingleObject s secret fun object => { object with faceDown := true }
  let choice ← runActions prepared [⟨.player payer, .playCard source⟩]
  let (paid, markers) ← payScrap choice ([gear, metal].take count)
  let live ← (paid.zone .stack).head?
  let resolved ← runActions paid passBoth
  let legal := legalActions choice
  return (resolved.poolOf payer).resources == 8 + 2 * count && paid.cardsScrappedForPlay live == count &&
    markers == count && (resolved.zone (.player payer .banished)).length == count &&
    !(legal.contains (select (some ineligible))) && !(legal.contains (select (some opposing))) &&
    !(legal.contains (select (some secret))) && (resolved.locate ineligible).isSome &&
    (resolved.locate opposing).isSome && (resolved.locate secret).isSome && (resolved.locate surplus).isSome

#guard [0, 1, 2].all fun count => trader count == some true

private def noMaterials : Option Bool := do
  let (s, source) ← placeInHand (board EVO_101_R) payer EVO_101_R
  let paid ← runActions s [⟨.player payer, .playCard source⟩]
  let live ← (paid.zone .stack).head?
  let resolved ← runActions paid passBoth
  return paid.cardsScrappedForPlay live == 0 && (resolved.poolOf payer).resources == 8

#guard noMaterials == some true

private inductive Reward where
  | overpower | quicken | power | instantEvo | steam | resource
  deriving BEq

private def attackScrap (card : CardDef) (reward : Reward) (pay : Bool) : Option Bool := do
  let (s, source) ← placeInHand (board card) payer card
  let (s, gear) ← placeCard s payer .graveyard helmet
  let (s, cranked) ← placeCard s payer .permanent engine
  let (s, ordinaryItem) ← placeCard s payer .permanent item
  let (s, futureEvo) ← placeInHand s payer evo
  let (s, ordinaryAction) ← placeInHand s payer decoy
  let prompt ← runActions s [⟨.player payer, .playCard source⟩]
  let (paid, markers) ← payScrap prompt (if pay then [gear] else [])
  let attacked ← runActions paid passBoth
  let rewardState ← if pay then resolveSingleTrigger attacked else some attacked
  let resolved ← if pay && reward == .steam then
    runActions rewardState [⟨.player payer, .pickMode 0⟩] else some rewardState
  let link ← resolved.combat.bind CombatChain.activeLink?
  let printed := (card.front.power.getD 0).toNat
  let cost := (card.front.cost.map (·.resources)).getD 0
  let final := { resolved with active := some opponent }
  let extra := fun kind => pay && reward == kind
  return markers == (if pay then 1 else 0) && (resolved.locate gear).isNone == pay &&
    attacked.pendingTriggers.length == (if pay then 1 else 0) &&
    linkAttackPower resolved link == printed + (if extra .power then 1 else 0) &&
    linkHasKeyword resolved link .overpower == extra .overpower &&
    controlledPermanentCount resolved payer FabCards.WTR.WTR_225.id == (if extra .quicken then 1 else 0) &&
    (resolved.poolOf payer).resources == 8 - cost + (if extra .resource then 1 else 0) &&
    ((resolved.obj? cranked).map (·.counterCount .steam)).getD 0 == (if extra .steam then 1 else 0) &&
    ((resolved.obj? ordinaryItem).map (·.counterCount .steam)).getD 0 == 0 &&
    canPlayCard final payer futureEvo true == extra .instantEvo && !canPlayCard final payer ordinaryAction true

#guard [([EVO_102_R, EVO_103_Y, EVO_104_B], Reward.overpower),
    ([EVO_108_R, EVO_109_Y, EVO_110_B], .quicken), ([EVO_126_R, EVO_127_Y, EVO_128_B], .power),
    ([EVO_129_R, EVO_130_Y, EVO_131_B], .instantEvo), ([EVO_132_R, EVO_133_Y, EVO_134_B], .steam),
    ([EVO_135_R, EVO_136_Y, EVO_137_B], .resource)].all fun (cards, reward) =>
      cards.all fun card => [false, true].all fun pay => attackScrap card reward pay == some true

end FabTest.EvoScrapSimulations
