module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.InvocationTransforms

open Fab FabTest.CruSimulationFixtures

private def vynserakai := FabCards.UPR.UPR_016_R
private def ouvia := FabCards.UPR.UPR_014_R
private def ash := FabCards.UPR.UPR_043
private def ashwing := FabCards.UPR.UPR_042
private def sandikai := FabCards.UPR.UPR_003

private def physicalAsh : CardDef :=
  { id := ⟨"fixture-invocation-physical-ash"⟩
    front := { name := "Fixture Ash", types := [.action], subtypes := [.ash] } }

private def initial : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[vynserakai, ouvia, ash, ashwing, sandikai, physicalAsh]⟩
    turn := 4, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def permanent? (s : GameState) (card : CardDef) : Option ObjId :=
  (s.zone (.player payer .permanent)).find? (fun id => (s.cardDefOf? id).any (·.id == card.id))

private def createAsh (s : GameState) : Option (GameState × ObjId) := do
  let created := createTokens s payer ash.id 1
  let id ← (created.zone (.player payer .permanent)).head?
  return (created, id)

private def removal (s : GameState) (id : ObjId) : Option GameState :=
  ((advance 64 { s with pending := .run payer id false [] [.prim (.destroy (.declared id))] :: s.pending } []).toOption).map Prod.fst

private def play (s : GameState) (card : ObjId) (material : ObjId) : Option GameState :=
  runActions s [act (.playCard card), act (.pickObjectTarget material)]

private def strikeWithDragon : Option Bool := do
  let (s, _) ← placeCard initial payer .weapon sandikai
  let (held, card) ← placeInHand s payer vynserakai
  let (ready, material) ← createAsh held
  let paid ← play ready card material
  let summoned ← runActions paid passBoth
  let dragon ← permanent? summoned vynserakai
  let opened ← runActions summoned (act (.activateAbility dragon 1) :: passBoth ++ passBoth)
  let hit ← runActions opened (other .defendDone :: passBoth ++ passBoth)
  let burned ← resolveSingleTrigger hit
  let between ← runActions burned (passBoth ++ passBoth)
  let finished ← removal between dragon
  let grave := finished.zone (.player payer .graveyard)
  let invocation ← grave.find? (fun id => (finished.cardDefOf? id).any (·.id == vynserakai.id))
  return vynserakai.front.wfBool &&
    !canPlayCard held payer card && summoned.locate material == none &&
    (summoned.objectFace? dragon).any (·.name == "Vynserakai") &&
    (summoned.characteristics dragon).any (·.keywords.contains .phantasm) &&
    (summoned.poolOf payer).actionPoints == (ready.poolOf payer).actionPoints &&
    hit.lifeOf opponent == 34 && burned.lifeOf opponent == 31 &&
    (finished.objectFace? invocation).any (·.name == "Invoke Vynserakai")

#guard strikeWithDragon == some true

private def attachPhysical : Option Bool := do
  let (ready, material) ← placeCard initial payer .permanent physicalAsh
  let (held, card) ← placeInHand ready payer vynserakai
  let paid ← play held card material
  let summoned ← runActions paid passBoth
  let dragon ← permanent? summoned vynserakai
  let [subcard] := summoned.zone (.player payer .subcards) | none
  let done ← removal summoned dragon
  return summoned.locate material == none &&
    (summoned.obj? subcard).any (·.subCardOf == some dragon) &&
    (summoned.cardDefOf? subcard).any (·.id == physicalAsh.id) &&
    (done.zone (.player payer .subcards)).isEmpty &&
    (done.zone (.player payer .graveyard)).length == 2

#guard attachPhysical == some true

private def missingMaterial : Option Bool := do
  let (ready, material) ← createAsh initial
  let (held, card) ← placeInHand ready payer vynserakai
  let paid ← play held card material
  let reduced ← removal paid material
  let summoned ← runActions reduced passBoth
  let dragon ← permanent? summoned vynserakai
  return (summoned.objectFace? dragon).any (·.name == "Vynserakai") &&
    !(summoned.characteristics dragon).any (·.keywords.contains .phantasm)

#guard missingMaterial == some true

private def hatch : Option Bool := do
  let (s, first) ← createAsh initial
  let (ready, second) ← createAsh s
  let (held, source) ← placeInHand ready payer ouvia
  let paid ← play held source first
  let entered ← runActions paid passBoth
  let dragon ← permanent? entered ouvia
  let selecting ← resolveSingleTrigger entered
  let hatched ← runActions selecting [act (.pickMode 1)]
  let firstWing ← permanent? hatched ashwing
  let (s, third) ← placeCard hatched payer .permanent physicalAsh
  let (queued, _) ← (advance 64 { s with
    turn := s.turn + 1, phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] } []).toOption
  let [trigger] := queued.pendingTriggers | none
  let choosing ← runActions queued [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let ready ← runActions choosing [act (.pickMode 1)]
  let [underWing] := ready.zone (.player payer .subcards) | none
  return ouvia.front.wfBool && (entered.objectFace? dragon).any (·.name == "Ouvia") &&
    hatched.locate second == none && (hatched.characteristics firstWing).any (·.keywords.contains .phantasm) &&
    ready.locate third == none && (ready.obj? underWing).any (fun object =>
      object.subCardOf.any (fun id => (ready.cardDefOf? id).any (·.id == ashwing.id)))

#guard hatch == some true

end FabTest.InvocationTransforms
