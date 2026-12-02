module

import FabCards.HNT
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.DaggerMarkRetrievalSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def dagger := WTR.WTR_078
private def strike := WTR.WTR_203_R
private def arakni := HNT.Meta.HNT_001_meta
private def otherHero := HNT.Meta.HNT_098_meta
private def scent := TCC.TCC_080

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[dagger, strike, arakni, otherHero, scent] ++ cards⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def activeLinkPower (s : GameState) : Nat :=
  ((s.combat.bind CombatChain.activeLink?).map (linkAttackPower s)).getD 0

private def activeGoAgain (s : GameState) : Bool :=
  (s.combat.bind CombatChain.activeLink?).any (fun link => linkHasKeyword s link .goAgain)

private def inWeapon (s : GameState) : List ObjId := s.zone (.player payer .weapon)

private def retrieveAction (card : CardDef) (bonus : Nat) (status : Nat) : Option Bool := do
  let start := board [card]
  let (s, buried) ← placeCard start payer .graveyard dagger
  let s := if status == 3 then updateSingleObject s buried (fun obj => { obj with faceDown := true }) else s
  let available ← if status == 2 then do
    let (s, _) ← placeCard s payer .weapon dagger
    let (s, _) ← placeCard s payer .weapon dagger
    some s
    else some s
  let (ready, id) ← placeInHand available payer card
  let resolving ← runActions ready (act (.playCard id) :: passBoth)
  let finished ← if status < 2 then runActions resolving [act (.pickMay (status == 1))] else some resolving
  let promoted := inWeapon finished
  if status != 1 then
    return finished.locate buried == some (.player payer .graveyard) &&
      (finished.poolOf payer).resources == 10 && promoted.length == (if status == 2 then 2 else 0)
  let [weapon] := promoted | none
  let attack ← runActions finished (act (.attackWeapon weapon) :: passBoth)
  return (finished.locate buried).isNone && (finished.poolOf payer).resources == 9 &&
    (finished.poolOf payer).actionPoints == 3 && activeLinkPower attack == 1 + bonus

#guard [(HNT.HNT_179_R, 4), (HNT.HNT_180_Y, 3), (HNT.HNT_181_B, 2)].all fun (card, bonus) =>
  [0, 1, 2, 3].all fun status => retrieveAction card bonus status == some true

private def retrieveAttack (card : CardDef) (accept : Bool) : Option Bool := do
  let (s, buried) ← placeCard (board [card]) payer .graveyard dagger
  let (s, id) ← placeInHand s payer card
  let waiting ← runActions s (act (.playCard id) :: passBoth)
  let choosing ← resolveSingleTrigger waiting
  let done ← runActions choosing [act (.pickMay accept)]
  return (done.locate buried).isNone == accept &&
    (inWeapon done).length == (if accept then 1 else 0) && activeGoAgain done

#guard [HNT.HNT_182_R, HNT.HNT_183_Y, HNT.HNT_184_B].all fun card =>
  [false, true].all fun accept => retrieveAttack card accept == some true

private def darkMark (card : CardDef) (marked : Bool) : Option Bool := do
  let initial := board [card]
  let s := if marked then markPlayer initial opponent else initial
  let (s, id) ← placeInHand s payer card
  let (s, keep) ← placeInHand s opponent strike
  let (s, banish) ← placeInHand s opponent strike
  let fighting ← runActions s (act (.playCard id) :: passBoth ++ passBoth)
  let hit ← runActions fighting (other .defendDone :: passBoth ++ passBoth)
  if !marked then return hit.pendingTriggers.isEmpty && hit.locate banish == some (.player opponent .hand)
  let choosing ← resolveSingleTrigger hit
  let done ← runActions choosing [other (.pickShuffleCard (some banish)), other (.pickShuffleCard none)]
  return (done.locate banish).isNone && done.locate keep == some (.player opponent .hand) &&
    (done.zone (.player opponent .banished)).length == 1 && !isPlayerMarked done opponent &&
    !(legalActions choosing).contains (act (.pickShuffleCard (some banish)))

#guard [HNT.HNT_032_R, HNT.HNT_033_Y, HNT.HNT_034_B].all fun card =>
  [false, true].all fun marked => darkMark card marked == some true

private def markBuff (card : CardDef) (power : Nat) (repeats marked : Bool) : Option Bool := do
  let initial := board [card]
  let initial := if marked then markPlayer initial opponent else initial
  let (s, weapon) ← placeCard initial payer .weapon dagger
  let (s, id) ← placeInHand s payer card
  let prepared ← runActions s (act (.playCard id) :: passBoth)
  let attack ← runActions prepared (act (.attackWeapon weapon) :: passBoth)
  let after ← if repeats && marked then resolveSingleTrigger attack else some attack
  let unmarked := { after with markedPlayers := [] }
  return activeLinkPower after == 1 + power + (if !repeats && marked then 1 else 0) &&
    activeLinkPower unmarked == 1 + power && activeGoAgain after == (repeats && marked) &&
    activeGoAgain unmarked == (repeats && marked) &&
    (if repeats then after.delayedTriggers.length == 1 else after.delayedTriggers.isEmpty)

#guard [(HNT.HNT_134_R, 4), (HNT.HNT_135_Y, 3), (HNT.HNT_136_B, 2)].all fun (card, bonus) =>
  [false, true].all fun marked => markBuff card bonus true marked == some true
#guard [(HNT.HNT_137_R, 3), (HNT.HNT_138_Y, 2), (HNT.HNT_139_B, 1)].all fun (card, bonus) =>
  [false, true].all fun marked => markBuff card bonus false marked == some true

private def bounty (card : CardDef) (bonus : Nat) : Option Bool := do
  let (s, _) ← placeCard (board [card]) opponent .hero otherHero
  let (s, id) ← placeInHand s payer card
  let (s, first) ← placeInHand s payer strike
  let selected ← runActions s [act (.playCard id), act (.pickHeroTarget opponent)]
  let prepared ← runActions selected passBoth
  let start ← runActions prepared (act (.playCard first) :: passBoth)
  let done ← resolveSingleTrigger start
  return isPlayerMarked prepared opponent && !isPlayerMarked prepared payer && prepared.delayedTriggers.length == 1 &&
    done.delayedTriggers.isEmpty && activeLinkPower done == (strike.front.power.getD 0).toNat + bonus

#guard [(HNT.HNT_241_R, 3), (HNT.HNT_242_Y, 2), (HNT.HNT_243_B, 1)].all fun (card, bonus) =>
  bounty card bonus == some true

private def hunt (targetedArakni : Bool) : Option Bool := do
  let card := HNT.HNT_152_R
  let (s, _) ← placeCard (board [card]) opponent .hero (if targetedArakni then arakni else otherHero)
  let (s, id) ← placeInHand s payer card
  let start ← runActions s (act (.playCard id) :: passBoth)
  let done ← if targetedArakni then resolveSingleTrigger start else some start
  return isPlayerMarked done opponent == targetedArakni && activeGoAgain done &&
    activeLinkPower done == (if targetedArakni then 4 else 2)

#guard [false, true].all fun arakni => hunt arakni == some true

private def blood (attacker : PlayerId) : Option Bool := do
  let (s, id) ← placeCard (board []) payer .chest scent
  let s := { s with attacksThisTurn := [attacker], attackNamesThisTurn := ["Crouching Tiger"] }
  let activation := act (.activateAbility id 0)
  if attacker != payer then return !(legalActions s).contains activation
  let spent ← runActions s (activation :: passBoth)
  return (spent.locate id).isNone && (spent.poolOf payer).resources == 11

#guard [payer, opponent].all fun attacker => blood attacker == some true

end FabTest.DaggerMarkRetrievalSimulations
