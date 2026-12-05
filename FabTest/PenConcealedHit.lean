module

import FabCards.PEN
import Fab.Invariant.Info
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import Fab.Invariant.Info
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenConcealedHit

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩

private def attackCard (goAgain : Bool) : CardDef :=
  { id := ⟨"Concealed hit attack"⟩
    front := {
      name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 2
      keywords := if goAgain then [.goAgain] else [] } }

private def concealedBoard (trap : CardDef) (goAgain reaction boosted : Bool) :
    Option (GameState × ObjId) := do
  let attack := attackCard goAgain
  let s : GameState := {
    config := { format := .upf, mode := .upf 3 }
    cards := ⟨[attack, trap, OUT.OUT_234, OUT.OUT_235, OUT.OUT_236]⟩, active := some payer, turn := 5
    phase := .actionPhase, turnOrder := [payer, opponent, third] }
  let s := ((s.setLife payer 25).setLife opponent 25).setLife third 25
  let (s, hidden) ← placeCard s opponent .chest trap
  let s := updateSingleObject s hidden Object.conceal
  let (s, card) ← addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ attack.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let link : ChainLink := {
    linkId := ⟨s.nextTimestamp⟩, attacker := payer, defender := opponent
    attack := some card, attackLki := captureLki s card payer
    powerBonus := if boosted then 1 else 0
    attackReactionUsed := reaction }
  return ({ s with
    combat := some { step := .damage, links := [link] }
    pending := [.combatStep .damage card] }, hidden)

private def checkTrap (trap : CardDef) (token : CardId) (goAgain reaction boosted : Bool) : Option Bool := do
  let (s, hidden) ← concealedBoard trap goAgain reaction boosted
  let (offered, _) ← (advance 64 s []).toOption
  let .chooseMay actor source .. :: _ := offered.pending | none
  let privateOffer := !(view payer offered).pending.any fun
    | .chooseMay .. => true
    | _ => false
  let (declined, privateEvents) ← (step 64 offered ⟨.player opponent, .pickMay false⟩).toOption
  let (accepted, publicEvents) ← (step 64 offered ⟨.player opponent, .pickMay true⟩).toOption
  let [trigger] := accepted.pendingTriggers | none
  let resolved ← runActions accepted [
    ⟨.player payer, .pickTriggerStart opponent⟩,
    ⟨.player opponent, .pickTrigger trigger.id⟩,
    ⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩, ⟨.player third, .pass⟩ ]
  let hasToken (player : PlayerId) := (resolved.zone (.player player .permanent)).any fun id =>
    (resolved.cardDefOf? id).any (·.id == token)
  return trap.wfBool && actor == opponent && source == hidden && privateOffer &&
    (declined.obj? hidden).any (·.faceDown) && declined.pendingTriggers.isEmpty &&
    privateEvents.isEmpty && publicEvents.contains (.madePublic opponent hidden trap.id) &&
    (accepted.obj? hidden).any (·.faceDown) && !(resolved.zone (.player opponent .chest)).contains hidden &&
    hasToken third && hasToken payer && !hasToken opponent

private def noOffer (trap : CardDef) : Option Bool := do
  let (s, _) ← concealedBoard trap false false false
  let (result, _) ← (advance 64 s []).toOption
  return !(result.pending.any (fun | .chooseMay .. => true | _ => false))

#guard checkTrap PEN.PEN_079 OUT.OUT_235.id true false false == some true
#guard checkTrap PEN.PEN_080 OUT.OUT_234.id false true false == some true
#guard checkTrap PEN.PEN_081 OUT.OUT_236.id false false true == some true
#guard [PEN.PEN_079, PEN.PEN_080, PEN.PEN_081].all (fun trap => noOffer trap == some true)

end FabTest.PenConcealedHit
