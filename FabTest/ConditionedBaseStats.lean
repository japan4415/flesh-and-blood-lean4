module

import FabCards.DTD
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.ConditionedBaseStats

open Fab FabCards FabTest.CruSimulationFixtures

private def strong : CardDef := {
  id := ⟨"Six-power banish fixture"⟩
  front := {
    name := "Six-power banish fixture", types := [.action], subtypes := [.attack]
    power := some 6 } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, strong]⟩, active := some payer
    phase := .actionPhase, turn := 4, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 21).setPool payer { actionPoints := 2, resources := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def diabolic : Option Bool := do
  let card := DTD.DTD_107_B
  let (s, cast) ← placeInHand (board card) payer card
  let (s, concealed) ← placeCard s payer .arsenal card
  let s := updateSingleObject s concealed (fun object => { object with faceDown := true })
  let (s, theirStrong) ← placeInHand s opponent strong
  let (s, ourStrong) ← placeInHand s payer strong
  let paid ← runActions s [act (.playCard cast)]
  let [layer] := paid.zone .stack | none
  let active ← runActions paid passBoth
  let link ← active.combat.bind CombatChain.activeLink?
  let attackId ← link.attack
  let banish (state : GameState) (id : ObjId) : Option GameState :=
    let pending := Frame.run payer attackId false [] [
      .prim (.moveCard (.declared id) .banished .top false)]
    ((advance 64 { state with pending := pending :: state.pending } []).toOption).map Prod.fst
  let theirBanish ← banish active theirStrong
  let ourBanish ← banish theirBanish ourStrong
  let values (state : GameState) (id : ObjId) :=
    (state.characteristics id).map fun chars => (chars.basePower, chars.baseDefense)
  return card.wfBool && values paid layer == some (some 0, some 0) &&
    linkAttackPower theirBanish link == 0 && linkAttackPower ourBanish link == 6 &&
    values ourBanish concealed == some (some 6, some 6) &&
    values { ourBanish with banishedSixPowerThisTurn := [] } concealed == some (some 0, some 0)

#guard diabolic == some true

private def bigBully (booBefore : Bool) : Option Bool := do
  let card := SUP.SUP_067_R
  let (s, cast) ← placeInHand (board card) payer card
  let initial := if booBefore then { s with crowdResponsesThisTurn := [(payer, .boo)] } else s
  let paid ← runActions initial [act (.playCard cast)]
  let [layer] := paid.zone .stack | none
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let changed := attacking.setLife opponent 19
  let modified := { changed with activeEffects := [
    { id := 0, source := id, target := .obj id, controller := payer,
      op := .setBasePower 7, timestamp := ⟨0⟩ },
    { id := 1, source := id, target := .obj id, controller := payer,
      op := .addPower 1, timestamp := ⟨1⟩ }] }
  let after ← resolveSingleTrigger modified
  return card.wfBool && (paid.characteristics layer).bind (·.basePower) == some 4 &&
    linkAttackPower attacking link == (if booBefore then 8 else 4) &&
    linkAttackPower modified link == (if booBefore then 15 else 8) &&
    after.crowdResponsesThisTurn.contains (payer, .boo) &&
    (after.characteristics id).bind (·.basePower) == some 14 && linkAttackPower after link == 15

#guard [false, true].all fun alreadyBooed => bigBully alreadyBooed == some true

end FabTest.ConditionedBaseStats
