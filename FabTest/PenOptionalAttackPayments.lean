module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenOptionalAttackPayments

open Fab FabCards FabTest.CruSimulationFixtures

private def item : CardDef :=
  { id := ⟨"Optional payment item"⟩, front := {
      name := "Optional payment item", types := [.action], subtypes := [.item], cost := some { actionPoints := 1 } } }

private def handCard : CardDef :=
  { id := ⟨"Optional payment discard"⟩, front := { name := "Optional payment discard", types := [.action] } }

private def weapon : CardDef :=
  { id := ⟨"Six power fixture"⟩, front := {
      name := "Six power fixture", types := [.weapon], subtypes := [.oneHanded], power := some 5 } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, item, handCard, weapon]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def lighten (card : CardDef) (mode : Nat) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let (s, discard) ← placeInHand s payer handCard
  let (s, destructible) ← placeCard s payer .permanent item
  let (s, opposingItem) ← placeCard s opponent .permanent item
  let attacking ← runActions s (act (.playCard id) :: passBoth)
  let offered ← resolveSingleTrigger attacking
  let paid ← runActions offered ([act (.pickMode mode)] ++ if mode == 1 then [act (.pickDiscardCard discard)] else [])
  let link ← paid.combat.bind CombatChain.activeLink?
  return card.wfBool && linkHasKeyword paid link .goAgain == (mode != 0) &&
    (paid.locate discard).isNone == (mode == 1) && (paid.locate destructible).isNone == (mode == 2) &&
    paid.locate opposingItem == some (.player opponent .permanent)

#guard [PEN.PEN_171_R, PEN.PEN_172_Y, PEN.PEN_173_B].all fun card =>
  [0, 1, 2].all fun mode => lighten card mode == some true

private def nothingToPay : Option Bool := do
  let card := PEN.PEN_171_R
  let (s, id) ← placeInHand (board card) payer card
  let (s, opposingItem) ← placeCard s opponent .permanent item
  let attacking ← runActions s (act (.playCard id) :: passBoth)
  let paid ← resolveSingleTrigger attacking
  let link ← paid.combat.bind CombatChain.activeLink?
  return !linkHasKeyword paid link .goAgain && paid.locate opposingItem == some (.player opponent .permanent) &&
    match paid.pending.head? with
    | some (.chooseMay ..) | some (.chooseModal ..) => false
    | _ => true

#guard nothingToPay == some true

private def plating (own bonus : Bool) : Option Bool := do
  let card := PEN.PEN_003
  let (s, gear) ← placeCard (board card) payer .chest card
  let (s, id) ← placeCard s (if own then payer else opponent) .weapon weapon
  let s := if bonus then updateSingleObject s id (·.addCounterVal .plusOnePower 1) else s
  let action := act (.activateAbility gear 0)
  let allowed := own && bonus
  let result ← if allowed then runActions s (action :: passBoth) else some s
  return card.wfBool && (legalActions s).contains action == allowed &&
    (result.locate gear).isNone == allowed && (result.poolOf payer).resources == (if allowed then 7 else 6)

#guard [true, false].all fun own => [true, false].all fun bonus => plating own bonus == some true

end FabTest.PenOptionalAttackPayments
