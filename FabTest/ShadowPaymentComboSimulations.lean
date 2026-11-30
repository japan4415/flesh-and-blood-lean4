module

import FabCards.IAR
import FabCards.IRA
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.IRA
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShadowPaymentComboSimulations

open Fab FabTest.CruSimulationFixtures

private def ordinaryAttack := FabCards.WTR.WTR_203_R
private def shadowAttack : CardDef :=
  { ordinaryAttack with
    id := ⟨"darkest-hour-attack-fixture"⟩
    front := { ordinaryAttack.front with supertypes := [.talent .shadow] } }

private def edge := FabCards.IRA.IRA_002

private def otherSword : CardDef :=
  { edge with id := ⟨"combo-sword-fixture"⟩, front := { edge.front with name := "Other sword" } }

private def vengeance := FabCards.IAR.IAR_245_R

private def board (extra : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel,
      cards := ⟨[extra, vengeance, ordinaryAttack, shadowAttack, edge, otherSword]⟩,
      active := some payer, turn := 6, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 21).setLife opponent 25).setPool payer { resources := 4, actionPoints := 2 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def letsAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (play id :: (passBoth ++ passBoth))

private def hits (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def darkestHour (card : CardDef) (amount : Nat) (alternative : Bool) : Option Bool := do
  let initial := board card
  let s := if alternative then initial.setPool payer { actionPoints := 2 } else initial
  let (s, beforeTop) ← placeCard s payer .deck shadowAttack
  let (s, ordinary) ← placeInHand s payer ordinaryAttack
  let (s, shadow) ← placeInHand s payer shadowAttack
  let (s, spare) ← placeInHand s payer ordinaryAttack
  let (s, id) ← placeInHand s payer card
  let select : Action := ⟨.player payer, .pickMay alternative⟩
  let paid ← runActions s (play id :: select ::
    if alternative then [⟨.player payer, .pickHandCostCard spare⟩] else [])
  let ready ← runActions paid passBoth
  let first ← letsAttack ready ordinary
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let dealt ← hits first
  let afterFirst ← runActions dealt passBoth
  let second ← letsAttack afterFirst shadow
  let secondLink ← second.combat.bind CombatChain.activeLink?
  return (ready.poolOf payer).actionPoints == 2 &&
    (ready.poolOf payer).resources == (if alternative then 0 else 2) &&
    (ready.zone (.player payer .deck)).length == (if alternative then 2 else 1) &&
    (ready.zone (.player payer .deck)).getLast? == some beforeTop &&
    (ready.locate spare).isNone == alternative &&
    linkAttackPower first firstLink == 4 && linkAttackPower second secondLink == 4 + amount

#guard [(FabCards.IAR.IAR_209_R, 4), (FabCards.IAR.IAR_210_Y, 3), (FabCards.IAR.IAR_211_B, 2)].all
  fun (card, amount) => [true, false].all fun alternative => darkestHour card amount alternative == some true

private def attackCombo (matching : Bool) : Option Bool := do
  let weapon := if matching then edge else otherSword
  let (s, id) ← placeCard (board weapon) payer .weapon weapon
  let (s, comboCard) ← placeInHand s payer vengeance
  let (s, nextAttack) ← placeInHand s payer ordinaryAttack
  let defender ← runActions s (⟨.player payer, .attackWeapon id⟩ :: (passBoth ++ passBoth))
  let first ← hits defender
  let ready ← runActions first passBoth
  let attacking ← letsAttack ready comboCard
  let link ← attacking.combat.bind CombatChain.activeLink?
  let result ← hits attacking
  if !matching then return !linkHasKeyword attacking link .goAgain && result.pendingTriggers.isEmpty
  let [trigger] := result.pendingTriggers | none
  let rewarded ← runActions result ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let next ← runActions rewarded passBoth
  let following ← letsAttack next nextAttack
  let actual ← following.combat.bind CombatChain.activeLink?
  return linkHasKeyword attacking link .goAgain && linkAttackPower following actual == 6

#guard [true, false].all fun matching => attackCombo matching == some true

end FabTest.ShadowPaymentComboSimulations
