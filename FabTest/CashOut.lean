module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.CashOut

open Fab FabCards FabTest.CruSimulationFixtures

private def cash := EVR.EVR_158_B
private def silver := EVR.EVR_195
private def fixture (name : String) (types : List CardType) (kinds : List Subtype) : CardDef :=
  { id := ⟨name⟩, front := { name, types, subtypes := kinds } }
private def item := fixture "Cash Out Item" [.action] [.item]
private def helm := fixture "Cash Out Helm" [.equipment] [.head]
private def sword := fixture "Cash Out Sword" [.weapon] [.sword]
private def aura := fixture "Cash Out Aura" [.action] [.aura]

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[cash, silver, item, helm, sword, aura]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)
private def silvers (s : GameState) : Nat :=
  (s.zone (.player payer .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == silver.id)

private def paidSelection : Option Bool := do
  let (s, card) ← placeInHand board payer cash
  let (s, heldItem) ← placeCard s payer .permanent item
  let (s, armor) ← placeCard s payer .head helm
  let (s, opposing) ← placeCard s opponent .weapon sword
  let (s, ownAura) ← placeCard s payer .permanent aura
  let (s, tokenItem) ← addObject s (.player payer .permanent)
    { kind := .token item.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (s, tokenWeapon) ← addObject s (.player payer .permanent)
    { kind := .token sword.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let choosing ← runActions s [act (.playCard card)]
  let .chooseShuffleCards _ 3 candidates [] _ _ :: _ := choosing.pending | none
  let paid ← runActions choosing [pick (some heldItem), pick (some armor), pick (some tokenWeapon), pick none]
  let resolved ← runActions paid passBoth
  let declined ← runActions choosing (pick none :: passBoth)
  return cash.wfBool && candidates.contains heldItem && candidates.contains armor && candidates.contains tokenWeapon &&
    !candidates.contains opposing && !candidates.contains ownAura && !candidates.contains tokenItem &&
    (paid.obj? heldItem).isNone && (paid.obj? armor).isNone && (paid.obj? tokenWeapon).isNone &&
    (declined.obj? heldItem).isSome && (declined.obj? armor).isSome && silvers declined == 0 &&
    (resolved.obj? tokenItem).isSome && silvers resolved == 3 && (resolved.poolOf payer).actionPoints == 1

private def noCandidates : Option Bool := do
  let (s, card) ← placeInHand board payer cash
  let resolved ← runActions s (act (.playCard card) :: passBoth)
  return silvers resolved == 0 && (resolved.poolOf payer).actionPoints == 1

#guard paidSelection == some true
#guard noCandidates == some true

end FabTest.CashOut
