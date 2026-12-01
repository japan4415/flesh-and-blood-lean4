module

import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.ReturningEquipmentSimulations

open Fab FabTest.CruSimulationFixtures

private def silver := FabCards.EVR.EVR_195
private def doctor := FabCards.MPA.MPA_002

private def fixtureArmor (card : CardDef) : CardDef :=
  { card with
    id := ⟨"returning-equipment-occupied-slot"⟩
    front := { card.front with name := "Fixture occupying an armor slot", abilities := [] } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, doctor, silver, fixtureArmor card]⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .startPhase,
      pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  (s.setLife payer 25).setLife opponent 25

private def takeSet (s : GameState) (accept : Bool) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  let staged ← runActions s [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]
  match staged.pending.head? with
  | some (.chooseModal _ _ _ _ _ _) =>
    runActions staged [⟨.player payer, .pickMode (if accept then 1 else 0)⟩]
  | _ => some staged

private def fromGraveyard (card : CardDef) (silverCount : Nat) (occupied accept : Bool) :
    Option Bool := do
  let slot ← card.equipSlot?
  let zone := equipSlotZone payer slot
  let .player _ kind := zone | none
  let (s, old) ← placeCard (board card) payer .graveyard card
  let s ← if occupied then (placeCard s payer kind (fixtureArmor card)).map Prod.fst else some s
  let s := createTokens (createTokens s payer silver.id silverCount) opponent silver.id 2
  let (offered, _) ← (advance 64 s []).toOption
  let paid ← takeSet offered accept
  let paidSilver := silverCount >= 2 && accept
  let equipped := paidSilver && !occupied
  return (paid.zone zone).any (fun id => (paid.cardDefOf? id).any (·.id == card.id)) == equipped &&
    (paid.zone (.player payer .graveyard)).contains old == !equipped &&
    controlledPermanentCount paid payer silver.id == silverCount - (if paidSilver then 2 else 0) &&
    controlledPermanentCount paid opponent silver.id == 2

#guard [FabCards.MPA.AMO_006, FabCards.MPA.MPA_009, FabCards.MPA.MPA_010].all fun card =>
  fromGraveyard card 1 false true == some true && fromGraveyard card 3 false false == some true &&
  fromGraveyard card 3 false true == some true && fromGraveyard card 2 true true == some true

private def salvos : Option Bool := do
  let card := FabCards.MPA.AMO_006
  let slot ← card.equipSlot?
  let zone := equipSlotZone payer slot
  let (s, hero) ← placeCard (board card) payer .hero doctor
  let (s, _) ← placeCard s payer .graveyard card
  let s := updateSingleObject s hero (fun object => { object with tapped := true })
  let (waiting, _) ← (advance 64 (createTokens s payer silver.id 2) []).toOption
  let returned ← takeSet waiting true
  let [equipment] := returned.zone zone | none
  let finished ← runActions returned (⟨.player payer, .activateAbility equipment 1⟩ :: passBoth)
  return !(finished.obj? hero).any (·.tapped) && (finished.zone zone).isEmpty &&
    (finished.zone (.player payer .graveyard)).any (fun id => (finished.cardDefOf? id).any (·.id == card.id))

#guard salvos == some true

end FabTest.ReturningEquipmentSimulations
