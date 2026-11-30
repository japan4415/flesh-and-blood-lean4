module

import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.SingleTalentFusionSimulations

open Fab FabTest.CruSimulationFixtures

private def ordinary := FabCards.WTR.WTR_203_R

private def blue (talent : Option Talent) : CardDef :=
  { id := ⟨if talent.isSome then "fusion-matching-blue" else "fusion-unrelated-blue"⟩
    front := { name := "Synthetic Blue", types := [.action], pitch := some 3,
               color := some .blue, supertypes := talent.toList.map Supertype.talent } }

private def bow : CardDef :=
  { id := ⟨"fusion-fixture-bow"⟩,
    front := { name := "Synthetic Bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨bow :: ordinary :: cards⟩, turn := 4, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 12, actionPoints := 1 }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩
private def offer (p : PlayerId) (pay : Bool) : Action := ⟨.player p, .pickMay pay⟩
private def reveal (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .pickHandCostCard id⟩

private def attackFusion (card : CardDef) (talent : Talent) (pay : Bool) :
    Option (Bool × Bool × Nat) := do
  let matchCard := blue (some talent)
  let wrong := blue none
  let (s, _) ← placeCard (board [card, matchCard, wrong]) payer .weapon bow
  let (s, revealId) ← placeInHand s payer matchCard
  let (s, wrongId) ← placeInHand s payer wrong
  let sourceZone : ZoneKind := if card.front.hasSubtype .arrow then .arsenal else .hand
  let (s, source) ← placeCard s payer sourceZone card
  let declared ← runActions s [play payer source, offer payer pay]
  let paid ← if pay then do
    if (legalActions declared).contains (reveal payer wrongId) then none else
      let (paid, events) ← (step 64 declared (reveal payer revealId)).toOption
      if events == [.revealed payer revealId matchCard.id] then some paid else none
    else some declared
  if !(paid.zone (.player payer .hand)).contains revealId then none else
  let active ← runActions paid passBoth
  let link ← active.combat.bind CombatChain.activeLink?
  return (linkHasKeyword active link .dominate, linkHasKeyword active link .goAgain,
    linkAttackPower active link)

#guard [FabCards.ELE.ELE_016_R, FabCards.ELE.ELE_017_Y, FabCards.ELE.ELE_018_B,
        FabCards.ELE.ELE_056_R, FabCards.ELE.ELE_057_Y, FabCards.ELE.ELE_058_B,
        FabCards.ELE.ELE_097_R, FabCards.ELE.ELE_098_Y, FabCards.ELE.ELE_099_B].all fun card =>
  (attackFusion card .ice true).any (·.1) &&
  (attackFusion card .ice false).any (fun result => !result.1)

#guard [FabCards.ELE.ELE_053_R, FabCards.ELE.ELE_054_Y, FabCards.ELE.ELE_055_B,
        FabCards.ELE.ELE_100_R, FabCards.ELE.ELE_101_Y, FabCards.ELE.ELE_102_B].all fun card =>
  (attackFusion card .lightning true).any (·.2.1) &&
  (attackFusion card .lightning false).any (fun result => !result.2.1)

#guard [FabCards.ELE.ELE_094_R, FabCards.ELE.ELE_095_Y, FabCards.ELE.ELE_096_B].all fun card =>
  let printed := (card.front.power.getD 0).toNat
  (attackFusion card .earth true).any (fun result => result.2.2 == printed + 2) &&
  (attackFusion card .earth false).any (fun result => result.2.2 == printed)

private def preserveReveal : Option Bool := do
  let card := FabCards.ELE.ELE_097_R
  let matchCard := blue (some .ice)
  let wrong := blue none
  let (s, revealId) ← placeInHand (board [card, matchCard, wrong]) payer matchCard
  let (s, wrongId) ← placeInHand s payer wrong
  let (s, source) ← placeInHand (s.setPool payer { actionPoints := 1 }) payer card
  let pitching ← runActions s [play payer source, offer payer true]
  let usable := Action.mk (.player payer) (.pitchCard wrongId)
  let reserved := Action.mk (.player payer) (.pitchCard revealId)
  let selected ← runActions pitching [usable, reveal payer revealId]
  let stack ← (selected.zone .stack).head?
  return (legalActions pitching).contains usable && !(legalActions pitching).contains reserved &&
    !(step 64 pitching reserved).isOk && selected.additionalCostPaidForCard stack &&
    (selected.zone (.player payer .hand)).contains revealId

#guard preserveReveal == some true

private def fusedDefense (card : CardDef) (pay : Bool) : Option Nat := do
  let talent := blue (some .earth)
  let s := (board [card, talent]).setPool opponent { resources := 10 }
  let (s, attack) ← placeInHand s payer ordinary
  let (s, reactor) ← placeInHand s opponent card
  let (s, revealer) ← placeInHand s opponent talent
  let defense ← runActions s (play payer attack :: (passBoth ++ passBoth))
  let reaction ← runActions defense
    (⟨.player opponent, .defendDone⟩ :: (passBoth ++
      [⟨.player payer, .pass⟩, play opponent reactor, offer opponent pay]))
  let reaction ← if pay then runActions reaction [reveal opponent revealer] else some reaction
  let settled ← runActions reaction [⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
  let link ← settled.combat.bind CombatChain.activeLink?
  return linkTotalDefense settled link

#guard [FabCards.ELE.ELE_010_R, FabCards.ELE.ELE_011_Y, FabCards.ELE.ELE_012_B].all fun card =>
  let printed := (card.front.defense.getD 0).toNat
  fusedDefense card true == some (printed + 2) && fusedDefense card false == some printed

end FabTest.SingleTalentFusionSimulations
