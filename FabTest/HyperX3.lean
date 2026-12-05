module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.HyperX3

open Fab FabCards FabTest.CruSimulationFixtures

private def gear := EVO.EVO_011
private def driver := ARC.ARC_036_R
private def material : CardFilter := { nameIn := ["Hyper Driver"] }

private def attack : CardDef := {
  id := ⟨"Hyper-X3 test attack"⟩,
  front := {
    name := "Test Boost Attack", types := [.action], subtypes := [.attack],
    supertypes := [.class_ .mechanologist], cost := some { actionPoints := 1 },
    power := some 3, keywords := [.boost] } }

private def backup : CardDef := {
  id := ⟨"Hyper-X3 backup card"⟩,
  front := { name := "Backup", types := [.action] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def preloaded (host : ObjId) : Nat → GameState → Option GameState
  | 0, s => some s
  | n + 1, s => do
    let (s, id) ← placeCard s payer .banished driver
    let (attached, _) ← attachTransformationMaterial s id host
    preloaded host n attached

private def scenario (alreadyAttached : Nat) (isDriver : Bool := true) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[gear, driver, attack, backup]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, host) ← placeCard s payer .head gear
  let s ← preloaded host alreadyAttached s
  let (s, _) ← placeCard s payer .deck backup
  let (s, _) ← placeCard s payer .deck (if isDriver then driver else backup)
  let (s, card) ← placeInHand s payer attack
  let boosted ← runActions s [act (.playCard card), act (.pickMay true)]
  if !isDriver then
    return boosted.pendingTriggers.isEmpty && matchingSubcardCount boosted host material == alreadyAttached
  else
    let attached ← resolveSingleTrigger boosted
    let finished ← resolveSingleTrigger attached
    return gear.wfBool && matchingSubcardCount attached host material == alreadyAttached + 1 &&
      boosted.pendingTriggers.length == 1 && attached.pendingTriggers.length == 1 &&
      (finished.zone (.player payer .banished)).isEmpty &&
      (finished.zone (.player payer .hand)).length == (if 2 ≤ alreadyAttached then 1 else 0) &&
      finished.triggeredThisTurn.any (fun used => used.1 == host)

#guard scenario 0 == some true
#guard scenario 2 == some true
#guard scenario 2 false == some true

end FabTest.HyperX3
