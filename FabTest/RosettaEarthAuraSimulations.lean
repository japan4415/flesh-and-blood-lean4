module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaEarthAuraSimulations

open Fab FabCards FabCards.ROS FabTest.CruSimulationFixtures

private def earth : CardDef :=
  { id := ⟨"fixture-earth-aura-earth"⟩
    front := { name := "Fixture Earth", types := [.action], supertypes := [.talent .earth], pitch := some 3 } }

private def strike : CardDef :=
  { id := ⟨"fixture-earth-aura-strike"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      power := some 1, cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨earth :: strike :: ARC.runechantToken :: ELE.ELE_109 :: EVR.EVR_195 :: cards⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def announce (s : GameState) (id : ObjId) : Option GameState :=
  runActions s [act (.playCard id)]

private def play (s : GameState) (id : ObjId) : Option GameState :=
  announce s id >>= fun state => runActions state passBoth

private def seedEarth (s : GameState) (player : PlayerId) (count : Nat) : Option GameState :=
  (List.replicate count earth).foldlM
    (fun state card => (placeCard state player .banished card).map Prod.fst) s

private def germinate (hero : CardDef) (threshold x : Nat) (revealFourth : Bool) : Option Bool := do
  let card := ROS_004_B
  let (s, _) ← placeCard (board [card, hero]) payer .hero hero
  let s ← seedEarth s payer (threshold - 1)
  let s ← seedEarth s opponent threshold
  let (s, marginal) ← placeCard s payer .banished earth
  let s := if revealFourth then s else
    updateSingleObject s marginal fun object => { object with faceDown := true }
  let (s, spell) ← placeInHand s payer card
  let starting ← announce s spell
  let declared ← runActions starting [act (.pickVariableResources (some x))]
  let choosing ← runActions declared passBoth
  let rounds := List.range (x + 1)
  let expected := if revealFourth then 2 else 1
  let (done, created) ← rounds.foldlM (fun (state, previous) index => do
    let rune := index % 2 == 0
    let token := if rune then ARC.runechantToken.id else ELE.ELE_109.id
    let (after, events) ← (step 64 state (act (.pickMode (if rune then 0 else 1)))).toOption
    if events.count (.tokenCreated payer payer token) != expected then none
    else some (after, previous + events.count (.tokenCreated payer payer token))) (choosing, 0)
  return created == (x + 1) * expected && done.lifeOf payer == 30 + Int.ofNat (x + 1) &&
    (done.poolOf payer).resources == 12 - 2 * x && (done.poolOf payer).actionPoints == 3 &&
    tokenCreationCount s payer ARC.runechantToken.id 0 == 0 &&
    tokenCreationCount s payer EVR.EVR_195.id 1 == 1 &&
    tokenCreationCount s opponent ARC.runechantToken.id 1 == 1

#guard [(ROS_001, 8), (ROS_002, 4)].all fun (hero, threshold) =>
  [0, 2].all fun x => [false, true].all fun reveal => germinate hero threshold x reveal == some true

private def channel : Option Bool := do
  let card := ROS_033_R
  let (s, casting) ← placeInHand (board [card]) payer card
  let entered ← play s casting
  let [tree] := entered.zone (.player payer .permanent) | none
  let amplified ← resolveSingleTrigger entered
  let beforeNext := { amplified.finishTurnEffects with pending := [.actionPhaseStart payer] }
  let (started, _) ← (advance 64 beforeNext []).toOption
  let amplifiedAgain ← resolveSingleTrigger started
  let (s, pitched) ← placeCard amplifiedAgain payer .pitch earth
  let endStart := beginEndPhase s payer []
  let (choosing, _) ← (advance 64 endStart []).toOption
  let [trigger] := choosing.pendingTriggers | none
  let paying ← runActions choosing [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let selected ← runActions paying [act (.pickShuffleCard (some pitched))]
  let (paid, payment) ← (step 64 selected (act (.pickShuffleCard none))).toOption
  let declined ← runActions paying [act (.pickShuffleCard none)]
  let flow := CounterKind.named "flow"
  let hasAmp (state : GameState) := (ampReplacements state payer).any fun replacement =>
    replacement.action == .ampDamage 3
  return hasAmp amplified && hasAmp amplifiedAgain &&
    (paid.obj? tree).any (fun object => object.counterCount flow == 1) &&
    (paid.zone (.player payer .pitch)).isEmpty && payment.any (fun
      | .moved previous _ (.player _ .pitch) (.player _ .deck) => previous == pitched
      | _ => false) &&
    (declined.locate tree).isNone

#guard channel == some true

private def malefic (card : CardDef) (count : Nat) : Option Bool := do
  let (s, casting) ← placeInHand (board [card]) payer card
  let (s, attack) ← placeInHand s payer strike
  let entered ← play s casting
  let [aura] := entered.zone (.player payer .permanent) | none
  let verse := CounterKind.named "verse"
  let announced ← announce entered attack
  let rewarded ← resolveSingleTrigger announced
  let resolved ← if count == 1 then resolveSingleTrigger rewarded else some rewarded
  let stillReady := if count == 1 then (resolved.locate aura).isNone
    else (resolved.obj? aura).any (fun object => object.counterCount verse == count - 1)
  return (entered.obj? aura).any (fun object => object.counterCount verse == count) &&
    (entered.poolOf payer).actionPoints == 4 && announced.combat.isNone &&
    announced.pendingTriggers.any (·.source == aura) && stillReady &&
    controlledPermanentCount resolved payer ARC.runechantToken.id == 1

#guard [(ROS_130_R, 3), (ROS_131_Y, 2), (ROS_132_B, 1)].all fun (card, count) =>
  malefic card count == some true

end FabTest.RosettaEarthAuraSimulations
