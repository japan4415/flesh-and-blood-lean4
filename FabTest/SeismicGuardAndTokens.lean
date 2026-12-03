module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.SeismicGuardAndTokens

open Fab FabCards FabTest.CruSimulationFixtures
open FabCards.MPG

private def atk (name : String) (cost : Nat) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack]
      cost := some { resources := cost }, power := some 5, defense := some 3 } }

private def cheap := atk "Cheap defense fixture" 2
private def expensive := atk "Expensive defense fixture" 3
private def siege : CardDef :=
  { id := ⟨"Nontarget defense fixture"⟩
    front := { name := "Nontarget defense fixture", types := [.block], defense := some 2 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨[MPG_009, MPG_023_B, MPG_045_B, WTR.WTR_075, expensive, cheap, siege]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  (s.setLife payer 25).setLife opponent 25

private def onChain (s : GameState) (player : PlayerId) (card : CardDef) : Option (GameState × ObjId) :=
  addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ card.id, owner := player, controller := player, timestamp := ⟨0⟩ } .top

private def link (s : GameState) (number : Nat) (defending : List ObjId) : ChainLink :=
  {
    linkId := ⟨number⟩, attacker := opponent, defender := payer
    attackLki := captureLki s ⟨100⟩ opponent, defending }

private def hoarding : Option Bool := do
  let (s, hoard) ← onChain board payer MPG_009
  let (s, earlier) ← onChain s payer expensive
  let (s, later) ← onChain s payer expensive
  let (s, excluded) ← onChain s payer cheap
  let old := link s 1 [earlier, hoard]
  let cur := link s 2 [later, excluded]
  let live := { s with combat := some { step := .defend, links := [cur, old] } }
  let (moved, _) := destroyObject live earlier
  return MPG_009.wfBool && objEffectiveDefense live hoard == some 2 &&
    objEffectiveDefense moved hoard == some 1 && objEffectiveDefense { live with combat := none } hoard == some 0

#guard hoarding == some true

private def shelter : Option Bool := do
  let (s, defended) ← onChain board payer expensive
  let (s, unqualified) ← onChain s payer siege
  let (s, offChain) ← placeInHand s payer cheap
  let cur := link s 1 [defended, unqualified]
  let ready := { s with combat := some { step := .defend, links := [cur] } }
  let (s, source) ← placeCard ready payer .permanent MPG_023_B
  let withSurges := createTokens (createTokens s payer WTR.WTR_075.id 2) opponent WTR.WTR_075.id 3
  let [_, removed, _] := withSurges.zone (.player payer .permanent) | none
  let (less, _) := destroyObject withSurges removed
  let (gone, _) := destroyObject less source
  return MPG_023_B.wfBool && objEffectiveDefense withSurges defended == some 5 &&
    objEffectiveDefense withSurges unqualified == some 2 && objEffectiveDefense withSurges offChain == some 3 &&
    objEffectiveDefense less defended == some 4 && objEffectiveDefense gone defended == some 3

#guard shelter == some true

private def createSurges (s : GameState) (player : PlayerId) (source : ObjId) (count : Nat) : Option GameState :=
  let effect := Effect.prim (.createToken .controller WTR.WTR_075.id count)
  ((advance 48 { s with pending := [.run player source false [] [effect]] } []).toOption).map Prod.fst

private def terrain (baseCount : Nat) : Option Bool := do
  let (s, source) ← placeCard board payer .permanent MPG_045_B
  let (s, _) ← placeCard s payer .deck expensive
  let increased ← createSurges s payer source baseCount
  let other ← createSurges increased opponent ⟨100⟩ 1
  let (begin, _) ← (advance 32 { other with pending := [.actionPhaseStart payer] } []).toOption
  let terrain ← begin.pendingTriggers.find? (·.source == source)
  let surgeTriggers := begin.pendingTriggers.filter (·.source != source)
  let stack (trigger : PendingTrigger) : Action := ⟨.player payer, .pickTrigger trigger.id⟩
  let choose : Action := ⟨.player payer, .pickTriggerStart payer⟩
  let settled ← runActions begin (choose :: surgeTriggers.map stack ++ [stack terrain] ++ passBoth)
  let factored := baseCount + (if baseCount == 0 then 0 else 1)
  let surge : CardFilter := { types := [.token], nameIn := ["Seismic Surge"] }
  let self := settled.visibleControlledPermanentCount payer surge
  let rival := settled.visibleControlledPermanentCount opponent surge
  let post ← createSurges settled payer source 1
  return MPG_045_B.wfBool && (settled.locate source).isNone &&
    self == factored && rival == 1 && post.visibleControlledPermanentCount payer surge == factored + 1 &&
    settled.lifeOf payer == (if factored >= 3 then 26 else 25) &&
    (settled.zone (.player payer .hand)).length == (if factored >= 3 then 1 else 0)

#guard [0, 1, 2, 3].all fun count => terrain count == some true

end FabTest.SeismicGuardAndTokens
