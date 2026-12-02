module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.PhysicalCrankSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def hero : CardDef :=
  { id := ⟨"Physical Crank test hero"⟩
    front := { name := "Physical Crank test hero", types := [.hero], life := some 30 } }

private def sampleAttack (name : String) (color : ColorStrip) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, supertypes := [.class_ .mechanologist], types := [.action], subtypes := [.attack],
      color := some color, cost := some { actionPoints := 1 }, power := some 3 } }

private def topCard := sampleAttack "Physical Crank spare card" .blue

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero :: topCard :: cards⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 8 }).setPool
    opponent { actionPoints := 0, resources := 8 }

private def ownedPermanent (s : GameState) (p : PlayerId) (card : CardDef) : Option ObjId :=
  (s.zone (.player p .permanent)).find? fun id => (s.cardDefOf? id).any (·.id == card.id)

private def steamOf (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .steam)).getD 0

private def entrance (source : CardDef) (printedSteam : Nat) (pay : Bool) : Option Bool := do
  let (s, cast) ← placeInHand (board [source]) payer source
  let announced ← runActions s (⟨.player payer, .playCard cast⟩ :: passBoth)
  let (entered, events) ← (step 64 announced ⟨.player payer, .pickMay pay⟩).toOption
  let id ← ownedPermanent entered payer source
  return (ownedPermanent announced payer source).isNone &&
    steamOf entered id == printedSteam - (if pay then 1 else 0) &&
    events.contains (.cranked payer id) == pay &&
    (entered.poolOf payer).actionPoints == (if pay then 2 else 1)

#guard [(EVO_070_B,1), (EVO_072_Y,1), (EVO_081_R,1), (EVO_082_Y,1), (EVO_083_B,1),
    (EVO_087_R,3), (EVO_088_Y,2), (EVO_089_B,1)].all fun (card, count) =>
      [false, true].all fun pay => entrance card count pay == some true

private def processor (pay : Bool) : Option Bool := do
  let (s, machine) ← placeCard (board [EVO_072_Y, EVO_089_B]) payer .permanent EVO_072_Y
  let (s, item) ← placeInHand s payer EVO_089_B
  let prompted ← runActions s (⟨.player payer, .activateAbility machine 1⟩ :: passBoth)
  let choice ← runActions prompted [
    ⟨.player payer, .pickShuffleCard (some item)⟩, ⟨.player payer, .pickShuffleCard none⟩]
  let select : Action := ⟨.player payer, .pickMode (if pay then 1 else 0)⟩
  let (installed, events) ← (step 64 choice select).toOption
  let id ← ownedPermanent installed payer EVO_089_B
  return choice.locate item == some (.player payer .hand) &&
    (ownedPermanent choice payer EVO_089_B).isNone && steamOf installed id == (if pay then 0 else 1) &&
    events.contains (.cranked payer id) == pay && (installed.poolOf payer).actionPoints == (if pay then 3 else 2)

#guard [false, true].all fun pay => processor pay == some true

private def revealedOffTurn : Option Bool := do
  let (s, id) ← placeCard (board [EVO_089_B]) opponent .deck EVO_089_B
  let reveal := Effect.prim (.revealTopToArenaIf (.seated opponent) { subtypes := [.item] })
  let (choice, observed) ← (advance 64 { s with pending := [.run payer ⟨999⟩ false [] [reveal]] } []).toOption
  let (installed, events) ← (step 64 choice ⟨.player opponent, .pickMode 1⟩).toOption
  let shield ← ownedPermanent installed opponent EVO_089_B
  return choice.locate id == some (.player opponent .deck) &&
    observed.contains (.revealed opponent id EVO_089_B.id) &&
    steamOf installed shield == 0 && events.contains (.cranked opponent shield) &&
    (installed.poolOf opponent).actionPoints == 0

#guard revealedOffTurn == some true

private def upkeep (counter : Bool) (decline : Bool) : Option Bool := do
  let source := EVO_070_B
  let (s, item) ← placeCard (board [source]) payer .permanent source
  let ready := if counter then updateSingleObject s item (·.addCounterVal .steam 1) else s
  let (start, _) ← (advance 64 { ready with pending := [.startPhaseWork payer, .priority payer 0] } []).toOption
  let [trigger] := start.pendingTriggers | none
  let resolving ← runActions start [
    ⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let settled ← if counter then
    runActions resolving [⟨.player payer, .pickMode (if decline then 1 else 0)⟩] else some resolving
  return (settled.locate item).isSome == (counter && !decline) && steamOf settled item == 0

#guard [false, true].all fun counter =>
  [false, true].all fun decline => upkeep counter decline == some true

private def grinding : Option Bool := do
  let (s, item) ← placeCard (board [EVO_070_B]) payer .permanent EVO_070_B
  let (s, rival) ← placeCard s opponent .hero hero
  let (s, card) ← placeCard s opponent .deck topCard
  let result ← runActions s (⟨.player payer, .activateAbility item 1 (some rival)⟩ :: passBoth)
  return result.locate item == some (.player payer .permanent) && (result.locate card).isNone &&
    result.zone (.player opponent .deck) == [] && (result.zone (.player opponent .graveyard)).length == 1 &&
    (result.poolOf payer).actionPoints == 1

#guard grinding == some true

private def backup (source : CardDef) (color other : ColorStrip) : Option Bool := do
  let matched := sampleAttack "Physical Crank eligible recovery" color
  let mismatch := sampleAttack "Physical Crank wrong color" other
  let (s, item) ← placeCard (board [source, matched, mismatch]) payer .permanent source
  let (s, target) ← placeCard s payer .graveyard matched
  let (s, ineligible) ← placeCard s payer .graveyard mismatch
  let staged ← runActions s [⟨.player payer, .activateAbility item 1⟩]
  let choosing ← runActions staged passBoth
  let select : Action := ⟨.player payer, .pickShuffleCard (some target)⟩
  let settled ← runActions choosing [select, ⟨.player payer, .pickShuffleCard none⟩]
  return (staged.locate item).isNone && (staged.poolOf payer).resources == 6 &&
    (legalActions choosing).contains select &&
    !(legalActions choosing).contains ⟨.player payer, .pickShuffleCard (some ineligible)⟩ &&
    (settled.zone (.player payer .hand)).any (fun id => (settled.cardDefOf? id).any (·.id == matched.id))

#guard [(EVO_081_R,.red,.yellow), (EVO_082_Y,.yellow,.blue), (EVO_083_B,.blue,.red)].all
  fun (source, color, other) => backup source color other == some true

private def shield (source : CardDef) (count : Nat) : Option Bool := do
  let (s, id) ← placeCard (board [source]) payer .permanent source
  let charged := updateSingleObject s id (·.addCounterVal .steam count)
  let paid ← runActions charged [⟨.player payer, .activateAbility id 1⟩]
  let resolved ← runActions paid passBoth
  let attack := Frame.run opponent ⟨999⟩ false [] [.prim (.dealDamage .generic (.seated payer) (.const 2))]
  let (damaged, _) ← (advance 64 { resolved with pending := [attack] } []).toOption
  return steamOf paid id == count - 1 && (paid.locate id).isSome &&
    (resolved.locate id).isNone == (count == 1) && damaged.lifeOf payer == 29

#guard [EVO_087_R, EVO_088_Y, EVO_089_B].all fun card =>
  shield card 1 == some true && shield card 2 == some true

end FabTest.PhysicalCrankSimulations
