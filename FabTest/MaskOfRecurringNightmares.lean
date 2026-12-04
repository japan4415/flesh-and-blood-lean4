module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MaskOfRecurringNightmares

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩
private def seats : List PlayerId := [payer, opponent, third]
private def passes : List Action := seats.map fun player => ⟨.player player, .pass⟩

private def strike : CardDef := {
  id := ⟨"Nightmares Strike Fixture"⟩, front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack]
    power := some 4, defense := some 3, cost := some { actionPoints := 1 } } }

private def board : GameState :=
  let s : GameState := {
    config := { format := .upf, mode := .upf 3 }, cards := ⟨[strike, MST.MST_004, MST.MST_002]⟩
    active := some payer, phase := .actionPhase, turn := 3, turnOrder := seats
    pending := [.priority payer 0] }
  (seats.foldl (fun state player => state.setLife player 30) s).setPool payer { actionPoints := 1, chi := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def mask : Option Bool := do
  let (s, attacker) ← placeInHand board payer strike
  let (s, gear) ← placeCard s payer .head MST.MST_004
  let (s, adjacentHero) ← placeCard s opponent .hero MST.MST_002
  let (s, attackedHero) ← placeCard s third .hero MST.MST_002
  let (s, spectatorCard) ← placeInHand s opponent strike
  let (s, chosen) ← placeInHand s third strike
  let declared ← runActions s ([act (.playCard attacker), act (.pickHeroTarget third)] ++ passes ++ passes)
  let ready ← runActions declared (⟨.player third, .defendDone⟩ :: passes)
  let good := act (.activateAbility gear 0 (some attackedHero))
  let wrong := act (.activateAbility gear 0 (some adjacentHero))
  let asAlly := { ready with combat := ready.combat.map (fun chain => chain.updateActiveLink fun link =>
    { link with attackLki := { link.attackLki with subtypes := [.ally] } }) }
  let versusAlly := { ready with combat := ready.combat.map (fun chain => chain.updateActiveLink fun link =>
    { link with attackRecipient := some (.ally attackedHero) }) }
  let paid ← runActions ready [good]
  let prompted ← runActions paid passes
  let .chooseShuffleCards chooser 1 candidates [] false _ :: _ := prompted.pending | none
  let pick (id : Option ObjId) : Action := ⟨.player third, .pickShuffleCard id⟩
  let selected ← runActions prompted [pick (some chosen)]
  let finished ← runActions selected [pick none]
  return MST.MST_004.wfBool && (legalActions ready).contains good && !(legalActions ready).contains wrong &&
    !(legalActions asAlly).contains good && !(legalActions versusAlly).contains good &&
    chooser == third && candidates == [chosen] &&
    (finished.poolOf payer).chi == 0 && (finished.zone (.player third .banished)).length == 1 &&
    (finished.zone (.player opponent .hand)).contains spectatorCard &&
    !(legalActions (finished.setPool payer { chi := 3 })).contains good

#guard mask == some true

end FabTest.MaskOfRecurringNightmares
