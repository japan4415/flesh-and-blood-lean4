module

import FabCards.SEA
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.CogActivationCosts

open Fab FabCards FabTest.CruSimulationFixtures

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def gold := DYN.DYN_243
private def cog := SEA.SEA_042

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, gold, cog]⟩, turn := 5, phase := .actionPhase,
    active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { actionPoints := 2, resources := 9 }

private def placeToken (s : GameState) (player : PlayerId) (card : CardDef) (tapped : Bool) :
    Option (GameState × ObjId) :=
  addObject s (.player player .permanent)
    { kind := .token card.id, owner := player, controller := player, timestamp := ⟨0⟩, tapped } .top

private def flight (card : CardDef) (tapCost boostPower : Bool) : Option Bool := do
  let (s, payment) ← placeToken (board card) payer cog (!tapCost)
  let (s, wrongState) ← placeToken s payer cog tapCost
  let (s, spare) ← placeToken s payer cog (!tapCost)
  let (s, enemy) ← placeToken s opponent cog (!tapCost)
  let (s, other) ← placeToken s payer gold (!tapCost)
  let (s, hand) ← placeInHand s payer card
  let initial ← runActions s (act (.playCard hand) :: passBoth)
  let link ← initial.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let available := availableActivations initial payer
  let targetChoice := fun choice => (id, 0, some choice, none)
  let paid ← runActions initial [act (.activateAbility id 0 (some payment))]
  let choosing ← runActions paid passBoth
  let finished ← runActions choosing [act (.pickMode (if boostPower then 0 else 1))]
  let result ← finished.combat.bind CombatChain.activeLink?
  return available.contains (targetChoice payment) && !available.contains (targetChoice wrongState) &&
    !available.contains (targetChoice enemy) && !available.contains (targetChoice other) &&
    (paid.obj? payment).any (·.tapped == tapCost) && (paid.obj? spare).any (·.tapped == !tapCost) &&
    !(availableActivations finished payer).contains (targetChoice spare) &&
    linkAttackPower finished result == linkAttackPower initial link + (if boostPower then 1 else 0) &&
    linkHasKeyword finished result .goAgain == !boostPower

#guard [SEA.SEA_024_R, SEA.SEA_025_Y, SEA.SEA_026_B, SEA.SEA_027_R, SEA.SEA_028_Y, SEA.SEA_029_B].all
  fun card => [true, false].all fun power => flight card true power == some true

#guard [true, false].all fun power => flight SUP.SUP_254_R false power == some true

private def rustBelt : Option Bool := do
  let card := SEA.SEA_009
  let (s, belt) ← placeCard (board card) payer .chest card
  let (s, cog) ← placeToken s payer cog false
  let paid ← runActions s [act (.activateAbility belt 0 (some cog))]
  let settled ← runActions paid passBoth
  return (paid.obj? cog).any (·.tapped) && paid.locate belt == none &&
    (paid.poolOf payer).resources == 9 && (settled.poolOf payer).resources == 10 &&
    (settled.zone (.player payer .graveyard)).any (fun id => (settled.cardDefOf? id).any (·.id == card.id))

#guard rustBelt == some true

end FabTest.CogActivationCosts
