module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.IronsongPride

open Fab FabCards FabTest.CruSimulationFixtures

private def weapon (name : String) (kind : Subtype) : CardDef := {
  id := ⟨name⟩
  front := {
    name, types := [.weapon], subtypes := [kind, .oneHanded], power := some 3
    abilities := [WTR.weaponAttackAbility 0] } }

private def sword := weapon "Ironsong Sword fixture" .sword
private def dagger := weapon "Ironsong Dagger fixture" .dagger

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[DYN.DYN_072_R, sword, dagger]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def count (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .plusOnePower)).getD 0

private def scenario (hitSword : Bool) : Option Bool := do
  let (s, chosen) ← placeCard board payer .weapon sword
  let (s, second) ← placeCard s payer .weapon sword
  let (s, wrongKind) ← placeCard s payer .weapon dagger
  let (s, enemy) ← placeCard s opponent .weapon sword
  let s := [second, wrongKind, enemy].foldl (fun state id =>
    updateSingleObject state id (·.addCounterVal .plusOnePower 1)) s
  let (s, cast) ← placeInHand s payer DYN.DYN_072_R
  let aimed ← runActions s [act (.playCard cast)]
  let options := legalActions aimed
  let installed ← runActions aimed (act (.pickObjectTarget chosen) :: passBoth)
  let source ← (installed.zone (.player payer .permanent)).head?
  let swinging := if hitSword then chosen else wrongKind
  let attack ← runActions installed (act (.attackWeapon swinging) :: passBoth ++ passBoth)
  let hit ← runActions attack (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let finished := (closeCombatChainStep hit).1
  let swordId ← (finished.zone (.player payer .weapon)).find? fun id => count finished id == 1 &&
    (finished.cardDefOf? id).any (·.id == sword.id)
  let finished := if hitSword then (destroyObjToGraveyard finished swordId).1 else finished
  let (atEnd, _) ← (advance 64 { finished with pending := [.endPhaseStart payer] } []).toOption
  let result ← if hitSword then some atEnd else do
    let [expiry] := atEnd.pendingTriggers | none
    let destroyed ← runActions atEnd [act (.pickTriggerStart payer), act (.pickTrigger expiry.id)]
    let [departure] := destroyed.pendingTriggers | none
    runActions destroyed [act (.pickTriggerStart payer), act (.pickTrigger departure.id)]
  return DYN.DYN_072_R.wfBool && options.contains (act (.pickObjectTarget chosen)) &&
    !options.contains (act (.pickObjectTarget wrongKind)) && !options.contains (act (.pickObjectTarget enemy)) &&
    count installed chosen == 1 && count installed second == 1 &&
    hit.weaponHitSubtypesThisTurn.contains .sword == hitSword &&
    (result.locate source).isSome == hitSword && count result enemy == 1 &&
    ((result.zone (.player payer .weapon)).filter (fun id => (result.cardDefOf? id).any (·.id == dagger.id))).any
      (fun id => count result id == 1) &&
    (if hitSword then true else (result.zone (.player payer .weapon)).all fun id =>
      (result.cardDefOf? id).any (·.id != sword.id) || count result id == 0)

#guard scenario true == some true
#guard scenario false == some true

end FabTest.IronsongPride
