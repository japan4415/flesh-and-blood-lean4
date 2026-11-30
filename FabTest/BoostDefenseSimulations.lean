module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.BoostDefenseSimulations

open Fab FabTest.CruSimulationFixtures

private def equipment : CardDef :=
  { id := ⟨"boost-test-equipment"⟩
    front := { name := "Boost test armor", types := [.equipment], subtypes := [.head], defense := some 2 } }

private def item : CardDef :=
  { id := ⟨"boost-test-item"⟩, front :=
    { name := "Boost test item", types := [.action], subtypes := [.item],
      supertypes := [.class_ .mechanologist], cost := some { actionPoints := 1 } } }

private def regular := FabCards.WTR.WTR_203_R

private def board (card : CardDef) (earlierBoosts : Nat := 0) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, equipment, item, regular]⟩, active := some payer, turn := 4,
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0],
      boostsThisTurn := List.replicate earlierBoosts payer }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 1 }

private def ready (s : GameState) (card : CardDef) (boost : Option Bool) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  let declared ← runActions s [⟨.player payer, .playCard id⟩]
  match boost with
  | some pay => runActions declared [⟨.player payer, .pickMay pay⟩]
  | none => some declared

private def armorRestriction (card : CardDef) (earlierBoosts : Nat) (boost : Option Bool)
    (restricted : Bool) (bonus : Nat) : Option Bool := do
  let (s, armor) ← placeCard (board card earlierBoosts) opponent .head equipment
  let (s, blocker) ← placeInHand s opponent regular
  let (s, _) ← placeCard s payer .deck item
  let announced ← ready s card boost
  let window ← runActions announced (passBoth ++ passBoth)
  let link ← window.combat.bind CombatChain.activeLink?
  let defendWithArmor : Action := ⟨.player opponent, .defendCard armor⟩
  let defendWithCard : Action := ⟨.player opponent, .defendCard blocker⟩
  return (legalActions window).contains defendWithArmor == !restricted &&
    (step 64 window defendWithArmor).isOk == !restricted &&
    (legalActions window).contains defendWithCard && linkForbidsEquipment window link == restricted &&
    linkAttackPower window link == (card.front.power.getD 0).toNat + bonus

#guard [FabCards.EVO.EVO_204_R, FabCards.EVO.EVO_205_Y, FabCards.EVO.EVO_206_B,
        FabCards.EVO.EVO_207_R, FabCards.EVO.EVO_208_Y, FabCards.EVO.EVO_209_B].all fun card =>
  armorRestriction card 0 (some false) true 0 == some true &&
  armorRestriction card 0 (some true) true 0 == some true

#guard armorRestriction FabCards.EVO.EVO_154_R 0 none false 0 == some true
#guard armorRestriction FabCards.EVO.EVO_154_R 1 none false 0 == some true
#guard armorRestriction FabCards.EVO.EVO_154_R 2 none true 2 == some true

private def gearPower (card top : CardDef) (boost : Bool) (bonus : Nat) : Option Bool := do
  let (s, topId) ← placeCard (board card) payer .deck top
  let announced ← ready s card (some boost)
  let resolved ← runActions announced passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return linkAttackPower resolved link == (card.front.power.getD 0).toNat + bonus &&
    link.boostBanishedForPlay.map (·.name) == (if boost then some top.front.name else none) &&
    (resolved.zone (.player payer .deck)).contains topId == !boost &&
    linkHasKeyword resolved link .goAgain ==
      (boost && top.front.supertypes.contains (.class_ .mechanologist))

#guard [FabCards.EVO.EVO_192_R, FabCards.EVO.EVO_193_Y, FabCards.EVO.EVO_194_B,
        FabCards.EVO.EVO_195_R, FabCards.EVO.EVO_196_Y, FabCards.EVO.EVO_197_B].all fun card =>
  gearPower card item true 1 == some true && gearPower card equipment true 1 == some true &&
  gearPower card regular true 0 == some true && gearPower card item false 0 == some true

end FabTest.BoostDefenseSimulations
