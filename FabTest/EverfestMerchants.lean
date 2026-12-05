module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EverfestMerchants

open Fab FabCards.EVR FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩

private def fixture (number : Nat) : CardDef :=
  { id := ⟨"Merchant fixture " ++ toString number⟩, front := { name := "Trade", types := [.action] } }

private def board : GameState :=
  let s : GameState := {
    config := { format := .upf, mode := .upf 3 }
    cards := ⟨[EVR_085, EVR_086, EVR_195, fixture 1, fixture 2, fixture 3]⟩
    active := some payer, phase := .actionPhase, turn := 4, turnOrder := [third, payer, opponent]
    pending := [.priority payer 0] }
  (((s.setLife payer 20).setLife opponent 19).setLife third 18).setPool payer { actionPoints := 1, resources := 2 }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def pick (p : PlayerId) (id : Option ObjId) : Action := act p (.pickShuffleCard id)

private def trades (accept : Bool) : Option Bool := do
  let (s, genis) ← placeCard board payer .hero EVR_085
  let (s, trade) ← placeInHand s opponent (fixture 1)
  let (s, _) ← placeCard s opponent .deck (fixture 2)
  let (s, _) ← placeInHand s third (fixture 1)
  let (s, _) ← placeCard s payer .deck (fixture 3)
  let activate := act payer (.activateAbility genis 0 none none)
  let passes := [payer, opponent, third].map fun p => act p .pass
  let first ← runActions s (activate :: passes)
  let responses := if accept then [pick opponent (some trade), pick opponent none] else [pick opponent none]
  let second ← runActions first responses
  let finished ← runActions second [pick third none]
  let hand := fun (state : GameState) (player : PlayerId) =>
    (state.zone (.player player .hand)).map (fun id => (state.cardDefOf? id).map (·.id))
  let silver := fun (state : GameState) =>
    (state.zone (.player payer .permanent)).countP fun id =>
      (state.obj? id).any (fun obj => obj.owner == payer && obj.controller == payer && obj.kind.cardId? == some EVR_195.id)
  return (legalFrameActions first).contains (pick opponent (some trade)) &&
    (legalFrameActions second).contains (pick third none) &&
    hand second opponent == [some (fixture (if accept then 2 else 1)).id] &&
    silver second == (if accept then 1 else 0) &&
    silver finished == (if accept then 1 else 0) &&
    hand finished payer == (if accept then [] else [some (fixture 3).id]) &&
    (finished.poolOf payer).actionPoints == 1 && (finished.poolOf payer).resources == 0 &&
    !(legalActions finished).contains activate

private def palms (turnPlayer : PlayerId) (lower accept hasDeck : Bool) : Option Bool := do
  let (s, _) ← placeCard board payer .arms EVR_086
  let s := if lower then s else s.setLife opponent 20
  let s ← if hasDeck then (placeCard s turnPlayer .deck (fixture 1)).map Prod.fst else some s
  let turn := { s with
    active := some turnPlayer
    phase := .startPhase
    pending := [.startPhaseWork turnPlayer, .actionPhaseStart turnPlayer] }
  let (starting, _) ← (advance 64 turn []).toOption
  if turnPlayer == payer then
    return starting.pendingTriggers.isEmpty && (starting.zone .stack).isEmpty
  else
    let [trigger] := starting.pendingTriggers | none
    let resolving ← runActions starting [act turnPlayer (.pickTriggerStart payer), act payer (.pickTrigger trigger.id)]
    let rewarded := lower && accept && hasDeck
    let result ← if lower then runActions resolving [act turnPlayer (.pickMode (if accept then 1 else 0))]
      else some resolving
    return (result.zone (.player payer .permanent)).length == (if rewarded then 1 else 0) &&
      (result.zone (.player turnPlayer .hand)).length == (if rewarded then 1 else 0) &&
      (result.zone (.player payer .arms)).length == 1

#guard EVR_085.wfBool
#guard EVR_086.wfBool
#guard trades true == some true
#guard trades false == some true
#guard palms opponent true true true == some true
#guard palms opponent true false true == some true
#guard palms opponent true true false == some true
#guard palms opponent false true true == some true
#guard palms payer true true true == some true

end FabTest.EverfestMerchants
