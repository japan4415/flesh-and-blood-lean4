module

import FabCards.DYN
import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.EnigmaNewMoon

open Fab FabCards FabTest.CruSimulationFixtures

private def wardBoots : CardDef := {
  id := ⟨"New Moon Ward Fixture"⟩, front := {
    name := "Ward Fixture", types := [.equipment], subtypes := [.legs], keywords := [.ward 1] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MST.MST_238, DYN.DYN_234, wardBoots, MON.MON_104]⟩
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { chi := 6 }

private def keptFaceDown : Option Bool := do
  let (s, _) ← placeCard board payer .hero MST.MST_238
  let (s, ownCrown) ← placeCard s payer .head DYN.DYN_234
  let (s, opposingCrown) ← placeCard s opponent .head DYN.DYN_234
  let concealed := updateSingleObject (updateSingleObject s ownCrown Object.conceal) opposingCrown Object.conceal
  let revealed := revealAllLoadouts concealed
  return MST.MST_238.wfBool && (revealed.obj? ownCrown).any (·.faceDown) &&
    (revealed.obj? opposingCrown).any (!·.faceDown) &&
    (equippedObjectTriggers revealed payer ownCrown).isEmpty &&
    !(equippedObjectTriggers revealed opponent opposingCrown).isEmpty

private def flip (ward : Bool) (twice : Bool) : Option Bool := do
  let (s, hero) ← placeCard board payer .hero MST.MST_238
  let fixture := if ward then wardBoots else DYN.DYN_234
  let slot := if ward then ZoneKind.legs else .head
  let (s, gear) ← placeCard s payer slot fixture
  let (s, notEquipped) ← placeInHand s payer fixture
  let (s, opposing) ← placeCard s opponent slot fixture
  let s := [gear, notEquipped, opposing].foldl (fun state id => updateSingleObject state id Object.conceal) s
  let use (target : ObjId) : Action := ⟨.player payer, .activateAbility hero 1 (some target)⟩
  let paid ← runActions s [use gear]
  let ready ← if twice then runActions paid [use gear] else some paid
  let finished ← runActions ready (if twice then passBoth ++ passBoth else passBoth)
  return (legalActions s).contains (use gear) &&
    !(legalActions s).contains (use notEquipped) && !(legalActions s).contains (use opposing) &&
    (paid.obj? gear).any (·.faceDown) && (finished.obj? gear).any (!·.faceDown) &&
    (finished.poolOf payer).chi == (if twice then 0 else 3) &&
    (finished.zone (.player payer .permanent)).length == (if ward then 3 else 0) &&
    !(legalActions finished).contains (use gear)

private def equippedDuringPlay : Option Bool := do
  let (s, _) ← placeCard board payer .hero MST.MST_238
  let (s, crown) ← placeCard s payer .head DYN.DYN_234
  let (moved, _, _) := equipExistingEquipment s crown payer opponent .head
  let installed ← (moved.zone (.player opponent .head)).head?
  return (moved.obj? installed).any (fun object => object.faceDown && object.owner == payer) &&
    (equippedObjectTriggers moved opponent installed).isEmpty

private def flipsOffHand : Option Bool := do
  let gear : CardDef := { wardBoots with front := { wardBoots.front with subtypes := [.offHand] } }
  let initial := { board with cards := ⟨[MST.MST_238, gear, MON.MON_104]⟩ }
  let (s, hero) ← placeCard initial payer .hero MST.MST_238
  let (s, equipment) ← placeCard s payer .weapon gear
  let faceDown := updateSingleObject s equipment Object.conceal
  let finished ← runActions faceDown (⟨.player payer, .activateAbility hero 1 (some equipment)⟩ :: passBoth)
  return (finished.obj? equipment).any (!·.faceDown) &&
    (finished.zone (.player payer .permanent)).length == 3

#guard keptFaceDown == some true
#guard flipsOffHand == some true
#guard equippedDuringPlay == some true
#guard flip false false == some true
#guard flip true false == some true
#guard flip true true == some true

end FabTest.EnigmaNewMoon
