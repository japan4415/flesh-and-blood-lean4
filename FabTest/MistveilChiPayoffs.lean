module

import FabCards.HVY
import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilChiPayoffs

open Fab FabCards FabTest.CruSimulationFixtures

private def innerChi : CardDef :=
  { id := ⟨"Fixture Inner Chi"⟩
    front := {
      name := "Inner Chi", types := [.resource], subtypes := [.chi], color := some .blue,
      pitch := some 3, pitchAsset := .chi } }

private def sample : CardDef :=
  { id := ⟨"Fixture attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack], color := some .red,
      power := some 3, defense := some 3, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def ordinaryBlock : CardDef :=
  { id := ⟨"Fixture nonattack defender"⟩
    front := { name := "Fixture nonattack defender", types := [.action], defense := some 3 } }

private def board (cards : List CardDef) (resources chi : Nat) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [innerChi, sample, ordinaryBlock]⟩
    active := some payer, phase := .actionPhase, turn := 5, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources, chi, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def gaze (pitch : Bool) : Option Bool := do
  let card := MST.MST_008_Y
  let starting := board [card, MST.MST_023] 0 (if pitch then 0 else 3)
  let (s, chiId) ← placeInHand starting payer innerChi
  let (s, old) ← placeCard s opponent .banished sample
  let (s, attack) ← placeInHand s payer sample
  let (s, reaction) ← placeInHand s payer card
  let (s, defendingAction) ← placeInHand s opponent sample
  let (s, defendingNonAttack) ← placeInHand s opponent ordinaryBlock
  let attackOnChain ← runActions s (act (.playCard attack) :: (passBoth ++ passBoth))
  let inReaction ← runActions attackOnChain
    ([defend (.defendCard defendingAction), defend (.defendCard defendingNonAttack), defend .defendDone] ++ passBoth)
  let declared ← runActions inReaction [act (.playCard reaction)]
  let paid ← if pitch then runActions declared [act (.pitchCard chiId)] else some declared
  let resolved ← runActions paid passBoth
  let [banished, _] := resolved.zone (.player opponent .banished) | none
  let active ← resolved.combat.bind CombatChain.activeLink?
  let source ← active.attack
  let (closed, _) ← (advance 64 { resolved with pending := [.combatStep .close source] } []).toOption
  return card.front.wfBool && banished != old && !canPlayFromBanished resolved payer old &&
    canPlayFromBanished resolved payer banished == pitch && !canPlayFromBanished closed payer banished &&
    (resolved.zone .combatChain).any (fun id => (resolved.cardDefOf? id).any (·.id == ordinaryBlock.id)) &&
    (resolved.zone (.player payer .hand)).any (fun id => (resolved.cardDefOf? id).any (·.id == MST.MST_023.id))

#guard [true, false].all fun pitch => gaze pitch == some true

private def miragai (pitch : Bool) : Option Bool := do
  let card := MST.MST_031_B
  let (s, chiId) ← placeInHand (board [card] 0 (if pitch then 0 else 3)) payer innerChi
  let (s, played) ← placeInHand s payer card
  let declared ← runActions s [act (.playCard played)]
  let paid ← if pitch then runActions declared [act (.pitchCard chiId)] else some declared
  let finished ← runActions paid passBoth
  let [aura] := finished.zone (.player payer .permanent) | none
  let count := if pitch then 4 else 2
  let reduced := updateSingleObject finished aura (fun obj => obj.removeCounterVal .plusOnePower count)
  return card.front.wfBool && (finished.obj? aura).any (fun obj => obj.plusPowerCounters == count) &&
    (finished.characteristics aura).any (fun chars => chars.keywords.contains (.ward count)) &&
    (reduced.characteristics aura).any (fun chars => chars.keywords.contains (.ward 0))

#guard [true, false].all fun pitch => miragai pitch == some true

private def awakening (pitch : Nat) : Option Bool := do
  let card := MST.MST_076_B
  let s := board [card] (9 - 3 * pitch) 0
  let (s, attackId) ← placeInHand s payer card
  let (s, chiIds) ← (List.range pitch).foldlM (fun (s, ids) _ => do
    let (newState, id) ← placeInHand s payer innerChi
    return (newState, ids ++ [id])) (s, [])
  let expires : ContinuousEffect := {
    id := s.nextTimestamp, source := attackId, controller := payer,
    target := .nextAttackCard { exactBasePower := some 0 }, op := .addPower 2,
    duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
  let primed := { s with activeEffects := [expires] }
  let paid ← runActions primed (act (.playCard attackId) :: chiIds.map (fun id => act (.pitchCard id)))
  let active ← runActions paid passBoth
  let link ← active.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let base := if pitch == 0 then 0 else 5 + 5 * Int.ofNat pitch
  return card.front.wfBool && (s.characteristics attackId).any (·.basePower == some 0) &&
    (active.characteristics id).any (·.basePower == some base) && link.attackLki.power == some base &&
    linkAttackPower active link == base + 2

#guard [0, 1, 2, 3].all fun pitch => awakening pitch == some true

private def estate (initialGold : Nat) (shield : Bool) : Option Bool := do
  let card := MST.MST_225_B
  let s := board [card, DYN.DYN_243, TCC.TCC_105, HVY.HVY_051, HVY.HVY_055] 6 0
  let (s, _) ← placeCard s payer .hero HVY.HVY_055
  let s ← if shield then (placeCard s payer .weapon HVY.HVY_051).map Prod.fst else some s
  let s := createTokens s payer DYN.DYN_243.id initialGold
  let (s, estate) ← placeInHand s payer card
  let finished ← runActions s (act (.playCard estate) :: passBoth)
  let gold := initialGold + 1 + (if shield then 1 else 0)
  return card.front.wfBool && finished.controlledGoldCount payer == gold &&
    controlledPermanentCount finished payer TCC.TCC_105.id == (if gold >= 3 then gold else 0) &&
    (finished.poolOf payer).actionPoints == (s.poolOf payer).actionPoints

#guard [0, 1, 2, 3].all fun gold => [false, true].all fun shield => estate gold shield == some true

end FabTest.MistveilChiPayoffs
