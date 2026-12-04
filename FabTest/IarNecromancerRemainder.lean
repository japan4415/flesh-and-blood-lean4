module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarNecromancerRemainder

open Fab FabCards.IAR FabTest.CruSimulationFixtures

private def zombie : CardDef := {
  id := ⟨"IAR test Zombie"⟩, front := {
    name := "IAR test Zombie", types := [.action], subtypes := [.zombie, .ally],
    power := some 2, life := some 3, cost := some { actionPoints := 1 } } }

private def anotherAlly : CardDef := {
  zombie with
  id := ⟨"IAR test living Ally"⟩
  front := { zombie.front with
    name := "IAR test living Ally"
    subtypes := [.ally]
    abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .allyAttack }] } }

private def game (cards : List CardDef) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 5,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def installedAlly (s : GameState) (p : PlayerId) (card : CardDef) : Option (GameState × ObjId) := do
  let (placed, id) ← placeCard s p .permanent card
  return (updateSingleObject placed id (fun object => { object with life := card.front.life }), id)

private def castingTome (destroy : Bool) (incarnate : Bool := false) : Option Bool := do
  let tome := IAR_092_R
  let (s, hero) ← placeCard (game [tome, anotherAlly, IAR_054, IAR_090]) payer .hero IAR_054
  let s := updateSingleObject s hero fun object => { object with tapped := true }
  let (s, creature) ← if incarnate then
    addObject s (.player payer .permanent) {
      kind := .createdCard IAR_090.id, owner := payer, controller := payer,
      life := IAR_090.front.life, timestamp := ⟨s.nextTimestamp⟩ } .top
    else installedAlly s payer anotherAlly
  let (s, discardable) ← placeInHand s payer anotherAlly
  let (s, _) ← placeCard s payer .deck anotherAlly
  let (s, spell) ← placeInHand s payer tome
  let choosing ← runActions s [act (.playCard spell)]
  let noFreePlay := !(legalActions choosing).contains (act (.pickShuffleCard none))
  let chosen := if destroy then creature else discardable
  let reserved ← runActions choosing [act (.pickShuffleCard (some chosen))]
  let exactlyOne := !(legalActions reserved).contains (act (.pickShuffleCard (some (if destroy then discardable else creature))))
  let resolved ← runActions reserved (act (.pickShuffleCard none) :: passBoth)
  return tome.wfBool && noFreePlay && exactlyOne && (resolved.locate chosen).isNone &&
    (resolved.obj? hero).any (!·.tapped) && (resolved.poolOf payer).actionPoints == 3 &&
    (resolved.zone (.player payer .hand)).length == (if destroy then 2 else 1)

private def boundMark (mark : CardDef) (friendly : Bool) : Option Bool := do
  let (s, host) ← installedAlly (game [mark, anotherAlly]) (if friendly then payer else opponent) anotherAlly
  let (s, spell) ← placeInHand s payer mark
  let entered ← runActions s (act (.playCard spell) :: passBoth)
  let binding := (entered.zone (.player payer .permanent)).head?
  if friendly then
    let placed ← binding
    let fighting ← runActions entered (act (.activateAbility host 0) :: passBoth)
    let link ← fighting.combat.bind CombatChain.activeLink?
    let (dead, events) := destroyObject entered host
    let queued := queueRuleEventTriggers dead events (before := some entered)
    let settled := processGameStateWithDeaths queued
    let [trigger] := settled.pendingTriggers | none
    return mark.wfBool && (entered.obj? placed).any (·.boundTo == some host) &&
      (entered.characteristics host).bind (·.power) == some 3 &&
      linkAttackPower fighting link == 3 && trigger.source == host &&
      (permanentAttackSourceHitTriggers fighting link).any (fun (reward, _) => reward.source == host) &&
      (settled.locate placed).isNone && (settled.zone (.player payer .graveyard)).length == 2
  else
    return mark.wfBool && binding.isNone && (entered.zone (.player payer .graveyard)).length == 1

private def neverestReward (accept : Bool) : Option Bool := do
  let mark := IAR_066_B
  let (s, host) ← installedAlly (game [mark, anotherAlly, IAR_090]) payer anotherAlly
  let (s, banished) ← placeCard s payer .banished anotherAlly
  let (s, spell) ← placeInHand s payer mark
  let entered ← runActions s (act (.playCard spell) :: passBoth)
  let (dead, events) := destroyObject entered host
  let queued := queueRuleEventTriggers dead events (before := some entered)
  let (ready, _) ← (advance 64 { queued with pending := [.flushTriggers, .priority payer 0] } []).toOption
  let choosing ← resolveSingleTrigger ready
  let accepted ← runActions choosing [act (.pickMode (if accept then 1 else 0))]
  return (accepted.obj? banished).any (·.faceDown) == accept &&
    (accepted.zone (.player payer .banished)).any
      (fun object => (accepted.cardDefOf? object).any (·.id == IAR_090.id)) == accept

private def copiedMark : Option Bool := do
  let mark := IAR_067_B
  let (s, host) ← installedAlly (game [mark, anotherAlly]) payer anotherAlly
  let (s, spell) ← placeInHand s payer mark
  let entered ← runActions s (act (.playCard spell) :: passBoth)
  let copy := Effect.prim (.transform (.copyPermanentAsToken { subtypes := [.aura] }))
  let (settled, _) ← (advance 64 { entered with pending := [
    .run payer host false [] [copy], .gameStateProcess, .priority payer 0] } []).toOption
  let attached := (settled.zone (.player payer .permanent)).filter fun object =>
    (settled.obj? object).any (·.boundTo == some host)
  return attached.length == 2 && (settled.characteristics host).bind (·.power) == some 4

private def voxAttack (origin : ZoneKind) : Option Bool := do
  let staff := IAR_055
  let (s, provider) ← placeCard (game [staff, zombie]) payer .weapon staff
  let (s, original) ← placeCard s payer origin zombie
  let permission : ContinuousEffect := {
    id := s.nextTimestamp, source := provider, controller := payer, target := .obj original,
    timestamp := ⟨s.nextTimestamp⟩, duration := .thisTurn,
    op := if origin == .graveyard then .allowGraveyardPlay else .allowBanishedPlay none }
  let s := if origin == .hand then s else { s with activeEffects := [permission] }
  let entered ← runActions s (act (.playCard original) :: passBoth)
  let [newZombie] := entered.zone (.player payer .permanent) | none
  if origin == .hand then
    let fighting ← runActions entered (act (.activateAbility newZombie 0) :: passBoth)
    let link ← fighting.combat.bind CombatChain.activeLink?
    return staff.wfBool && entered.pendingTriggers.isEmpty && (entered.obj? newZombie).any (!·.tapped) &&
      (fighting.obj? newZombie).any (·.tapped) && link.attackSource == some newZombie &&
      (fighting.poolOf payer).resources == 0 && (fighting.poolOf payer).actionPoints == 1
  else
    let fighting ← resolveSingleTrigger entered
    let link ← fighting.combat.bind CombatChain.activeLink?
    return staff.wfBool && (entered.obj? newZombie).any (·.tapped) &&
      link.attackSource == some newZombie && (fighting.poolOf payer).resources == 1 &&
      (fighting.poolOf payer).actionPoints == 2

private def modeIndices (s : GameState) : List Nat :=
  (legalActions s).filterMap fun
    | ⟨_, .pickMode index⟩ => some index
    | _ => none

private def mixingMaterials (count : Nat) : Option Bool := do
  let attack := IAR_057_Y
  let (s, a) ← installedAlly (game [attack, zombie, IAR_222]) payer zombie
  let (s, b) ← installedAlly s payer zombie
  let (s, c) ← installedAlly s payer zombie
  let (s, fourthArena) ← installedAlly s payer zombie
  let (s, x) ← placeInHand s payer zombie
  let (s, y) ← placeInHand s payer zombie
  let (s, z) ← placeInHand s payer zombie
  let (s, fourthHand) ← placeInHand s payer zombie
  let (s, spell) ← placeInHand s payer attack
  let chosen := [a, x, b, y, c, z].take count
  let selection ← runActions s (act (.playCard spell) :: chosen.map (fun id => act (.pickShuffleCard (some id))))
  let capped := count != 6 ||
    (!(legalActions selection).contains (act (.pickShuffleCard (some fourthArena))) &&
      !(legalActions selection).contains (act (.pickShuffleCard (some fourthHand))))
  let modes ← runActions selection [act (.pickShuffleCard none)]
  let expected := match count with
    | 0 => []
    | 1 => [0, 1, 2]
    | 2 => [3, 4, 5]
    | _ => [6]
  let paid ← if let some index := expected.getLast? then runActions modes [act (.pickMode index)] else some modes
  let attacking ← runActions paid passBoth
  let withGate ← if count ≥ 3 then resolveSingleTrigger attacking else some attacking
  let link ← withGate.combat.bind CombatChain.activeLink?
  let gate := (withGate.zone (.player payer .permanent)).any fun id =>
    (withGate.cardDefOf? id).any (·.id == IAR_222.id)
  return attack.wfBool && capped && modeIndices modes == expected && chosen.all (fun id => (paid.locate id).isNone) &&
    (paid.locate fourthArena).isSome && (paid.locate fourthHand).isSome &&
    linkAttackPower withGate link == (if count ≥ 2 then 5 else 3) &&
    linkHasKeyword withGate link .goAgain == (count > 0) && gate == (count ≥ 3)

#guard castingTome true == some true
#guard castingTome false == some true
#guard castingTome true true == some true
#guard boundMark IAR_066_B true == some true
#guard boundMark IAR_067_B true == some true
#guard boundMark IAR_068_B true == some true
#guard boundMark IAR_067_B false == some true
#guard neverestReward true == some true
#guard neverestReward false == some true
#guard copiedMark == some true
#guard voxAttack .hand == some true
#guard voxAttack .banished == some true
#guard voxAttack .graveyard == some true
#guard mixingMaterials 0 == some true
#guard mixingMaterials 1 == some true
#guard mixingMaterials 2 == some true
#guard mixingMaterials 6 == some true

end FabTest.IarNecromancerRemainder
