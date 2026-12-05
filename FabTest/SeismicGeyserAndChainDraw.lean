module

import FabCards.MPG
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.SeismicGeyserAndChainDraw

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 2 }

private def endPhase (s : GameState) (p : PlayerId) : Option GameState :=
  (advance 64 { s with active := some p, pending := [.endPhaseStart p] } []).toOption.map Prod.fst

private def energy (s : GameState) (aura : ObjId) : Nat :=
  ((s.obj? aura).map (·.counterCount .energy)).getD 0

private def seismicCount (s : GameState) : Nat :=
  (s.zone (.player payer .permanent)).countP (fun id => (s.cardDefOf? id).any (·.id == FabCards.WTR.WTR_075.id))

private def resolveEndTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]

private def settleGeyser (aura : ObjId) (s : GameState) (cycles : Nat) : Option GameState :=
  match cycles with
  | 0 => some s
  | n + 1 => do
    let phase ← endPhase s payer
    let updated ← resolveEndTrigger phase
    if energy updated aura != n || seismicCount updated != seismicCount s + 1 then none else
    let ready ← if n == 0 then resolveEndTrigger updated else some updated
    settleGeyser aura ready n

private def geyser (card : CardDef) (count : Nat) : Option Bool := do
  let (s, id) ← placeInHand (board [card, FabCards.WTR.WTR_075]) payer card
  let played ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let [aura] := played.zone (.player payer .permanent) | none
  let away ← endPhase played opponent
  let done ← settleGeyser aura away count
  return card.front.wfBool && energy played aura == count && energy away aura == count &&
    (played.poolOf payer).actionPoints == 2 && away.pendingTriggers.isEmpty &&
    (done.locate aura).isNone && seismicCount done == count &&
    (done.zone (.player payer .graveyard)).any (fun id => (done.cardDefOf? id).any (·.id == card.id))

#guard [(FabCards.MPG.MPG_103_R, 3), (FabCards.MPG.MPG_104_Y, 2), (FabCards.MPG.MPG_105_B, 1)].all
  fun (card, energy) => geyser card energy == some true

private def mask (count : Nat) (opposingHits : Bool) : Option Bool := do
  let card := FabCards.TCC.TCC_079
  let drawn := FabCards.WTR.WTR_203_R
  let (s, head) ← placeCard (board [card, drawn]) payer .head card
  let (s, _) ← placeCard s payer .deck drawn
  let hit (index : Nat) (attacker : PlayerId) : ChainLink :=
    { linkId := ⟨index + 1⟩, attacker, defender := if attacker == payer then opponent else payer
      attackLki := captureLki s head attacker, hit := true }
  let own := (List.range count).map (hit · payer)
  let links := own ++ if opposingHits then [hit count opponent] else []
  let chain := { s with combat := some { step := .resolution, links } }
  let activate : Action := ⟨.player payer, .activateAbility head 0⟩
  if count < 3 then return !(legalActions chain).contains activate
  let paid ← runActions chain [activate]
  let settled ← runActions paid passBoth
  return card.front.wfBool && (legalActions chain).contains activate && (paid.locate head).isNone &&
    (settled.zone (.player payer .hand)).any (fun id => (settled.cardDefOf? id).any (·.id == drawn.id))

#guard [0, 1, 2, 3, 4].all fun hits => [false, true].all fun opposing => mask hits opposing == some true

end FabTest.SeismicGeyserAndChainDraw
