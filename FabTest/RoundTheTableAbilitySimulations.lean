module

import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.RoundTheTableAbilitySimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def copper := CRU.CRU_197
private def lute := TCC.TCC_050
private def melody := TCC.TCC_049
private def song := TCC.TCC_065_B
private def hammer := TCC.TCC_028
private def chivalry := TCC.Meta.TCC_048_B_meta
private def blocker := WTR.WTR_203_R
private def tokens := [TCC.TCC_105, WTR.WTR_225, TCC.TCC_107]

private def board (players : List PlayerId := [payer, opponent]) : GameState :=
  let config := if players.length == 2 then GameConfig.ccDuel else
    { GameConfig.ccDuel with format := .upf, mode := .upf players.length }
  let s : GameState := {
    config, cards := ⟨[copper, lute, melody, song, hammer, chivalry, blocker] ++ tokens⟩,
    turnOrder := players, active := some payer, turn := 5, phase := .actionPhase,
    pending := [.priority payer 0] }
  (players.foldl (fun state p => state.setLife p 30) s).setPool payer { actionPoints := 3, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def concerts (players : List PlayerId) (perform : Bool) : Option Bool := do
  let (s, _) ← placeCard (board players) payer .hero melody
  let (s, id) ← placeInHand s payer (if perform then song else blocker)
  let paid ← runActions s [act (.playCard id)]
  if !perform then
    return paid.pendingTriggers.isEmpty && controlledPermanentCount paid payer copper.id == 0
  let [trigger] := paid.pendingTriggers | none
  let first ← runActions paid [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let done ← runActions first (players.map fun player => ⟨.player player, .pass⟩)
  return controlledPermanentCount done payer copper.id == players.length - 1 &&
    controlledPermanentCount first payer copper.id == 0 && done.pendingTriggers.isEmpty

#guard concerts [payer, opponent] false == some true
#guard [2, 3, 4].all fun count =>
  concerts ((List.range count).map PlayerId.mk) true == some true

private def chooseGift (mode : Nat) : Option Bool := do
  let token ← tokens[mode]?
  let (s, id) ← placeCard board payer .weapon lute
  let (s, enemy) ← placeCard s opponent .hero melody
  let action := act (.activateAbility id 0 (some enemy))
  let paid ← runActions s [action]
  let waiting ← runActions paid passBoth
  let (done, events) ← (step 64 waiting (other (.pickMode mode))).toOption
  return (legalActions s).contains action && !(legalActions waiting).contains (act (.pickMode mode)) &&
    (paid.poolOf payer).resources == 7 && (paid.poolOf payer).actionPoints == 2 &&
    (done.poolOf payer).actionPoints == 3 && !(legalActions done).contains action &&
    events.contains (.tokenCreated opponent opponent token.id) &&
    events.contains (.tokenCreated payer payer copper.id)

#guard [0, 1, 2].all fun mode => chooseGift mode == some true

private def luteAttack (defended : Bool) : Option Bool := do
  let (s, id) ← placeCard board payer .weapon lute
  let (s, defense) ← placeInHand s opponent blocker
  let attack := act (.attackWeapon id)
  let fighting ← runActions s (attack :: passBoth ++ passBoth)
  let defenseActions := if defended then [other (.defendCard defense)] else []
  let hit ← runActions fighting (defenseActions ++ [other .defendDone] ++ passBoth ++ passBoth)
  let done ← if defended then some hit else resolveSingleTrigger hit
  return (fighting.poolOf payer).resources == 10 && ((done.locate id).isSome == defended) &&
    done.lifeOf opponent == (if defended then 30 else 28)

#guard [false, true].all fun defended => luteAttack defended == some true

private def havenhold (withChivalry : Bool) : Option Bool := do
  let (s, id) ← placeCard board payer .weapon hammer
  let (s, _) ← placeCard s payer (if withChivalry then .pitch else .hand) chivalry
  let paid ← runActions s [act (.attackWeapon id)]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (paid.poolOf payer).resources == 7 && link.attackSource == some id &&
    linkAttackPower attacking link == (if withChivalry then 4 else 3)

#guard [false, true].all fun withChivalry => havenhold withChivalry == some true

end FabTest.RoundTheTableAbilitySimulations
