module

import FabCards.MPW
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SwordHitFollowups

open Fab FabCards FabTest.CruSimulationFixtures

private def sword : CardDef :=
  { id := ⟨"Sword followups test sword"⟩
    front := {
      name := "Sword followups test sword", types := [.weapon], subtypes := [.sword], power := some 3
      abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .weaponAttack }] } }

private def equipment (name : String) (slot : Subtype) (defense : Option Int) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.equipment], subtypes := [slot], defense } }

private def hero (class_ : ClassType) : CardDef :=
  { id := ⟨"Sword followups test hero"⟩
    front := { name := "Sword followups test hero", types := [.hero], supertypes := [.class_ class_], life := some 40 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨sword :: cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 5, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def start (s : GameState) (weapon : ObjId) : Option GameState :=
  runActions s (act (.attackWeapon weapon) :: passBoth ++ passBoth)

private def hit (s : GameState) : Option GameState :=
  runActions s (defAct .defendDone :: passBoth ++ passBoth)

private def closeAfterHit (s : GameState) : Option GameState := do
  let resolved ← runActions s passBoth
  return (closeCombatChainStep resolved).1

private def rend (takeFirst : Bool) : Option Bool := do
  let card := PEN.PEN_050_B
  let (s, source) ← placeInHand (board [card]) payer card
  let (s, one) ← placeCard s payer .weapon sword
  let (s, two) ← placeCard s payer .weapon sword
  let addPower (s : GameState) (id : ObjId) := updateSingleObject s id (·.addCounterVal .plusOnePower 1)
  let s := addPower (addPower s one) two
  let prepared ← runActions s (act (.playCard source) :: passBoth)
  let first ← start prepared one >>= hit
  let paying ← resolveSingleTrigger first
  let spent ← runActions paying [act (.pickMay takeFirst)]
  let closed ← closeAfterHit spent
  let second ← start closed two >>= hit
  let payingAgain ← resolveSingleTrigger second
  let done ← runActions payingAgain [act (.pickMay true)]
  return card.wfBool && (legalActions paying).contains (act (.pickMay takeFirst)) &&
    (legalActions payingAgain).contains (act (.pickMay true)) &&
    (done.obj? one).any (fun obj => obj.counterCount .plusOnePower == if takeFirst then 0 else 1) &&
    (done.obj? two).any (fun obj => obj.counterCount .plusOnePower == 0) &&
    done.lifeOf opponent == (if takeFirst then 28 else 30) &&
    done.weaponAttackHitsThisTurn.length == 2

#guard [false, true].all fun pay => rend pay == some true

private def bracers (sacrifice : Bool) : Option Bool := do
  let card := MPW.DDD_005
  let (s, gear) ← placeCard (board [card]) payer .arms card
  let (s, one) ← placeCard s payer .weapon sword
  let (s, two) ← placeCard s payer .weapon sword
  let first ← start s one >>= hit
  let optional ← resolveSingleTrigger first
  let after ← runActions optional [act (.pickMay sacrifice)]
  let closed ← closeAfterHit after
  let otherAttack ← start closed two
  let secondLink ← otherAttack.combat.bind CombatChain.activeLink?
  let second ← hit otherAttack
  let second ← if sacrifice then some second else do
    let choice ← resolveSingleTrigger second
    runActions choice [act (.pickMay false)]
  let closed ← closeAfterHit second
  let exactAttack ← start closed one
  let thirdLink ← exactAttack.combat.bind CombatChain.activeLink?
  let boosted (state : GameState) := state.activeEffects.any fun effect =>
    effect.target == .nextWeaponAttack one && effect.op == .addPower 2
  return card.wfBool && after.lifeOf opponent == 37 && ((after.locate gear).isNone == sacrifice) &&
    boosted after == sacrifice && boosted otherAttack == sacrifice && !boosted exactAttack &&
    linkAttackPower otherAttack secondLink == 3 && linkAttackPower exactAttack thirdLink == (if sacrifice then 5 else 3)

#guard [false, true].all fun sacrifice => bracers sacrifice == some true

private def weakpoint (isWarrior : Bool) : Option Bool := do
  let card := MPW.MPW_068_R
  let theirHero := hero (if isWarrior then .warrior else .brute)
  let worn := equipment "Sword followups worn chest" .chest (some 1)
  let bare := equipment "Sword followups zero defense arms" .arms (some 0)
  let missing := equipment "Sword followups unspecified defense head" .head none
  let (s, _) ← placeCard (board [card, theirHero, worn, bare, missing]) opponent .hero theirHero
  let (s, chosen) ← placeCard s opponent .chest worn
  let (s, other) ← placeCard s opponent .arms bare
  let (s, wrong) ← placeCard s opponent .head missing
  let (s, weapon) ← placeCard s payer .weapon sword
  let (s, source) ← placeInHand s payer card
  let s := updateSingleObject s chosen (·.addCounterVal .minusOneDefense 1)
  let prepared ← runActions s (act (.playCard source) :: passBoth)
  let attacking ← start prepared weapon
  let link ← attacking.combat.bind CombatChain.activeLink?
  let declared ← runActions attacking [defAct (.defendCard chosen)]
  let struck ← hit declared
  let finished ← if !isWarrior then some struck else do
    let selecting ← resolveSingleTrigger struck
    let .chooseModal _ _ _ _ modes _ :: _ := selecting.pending | none
    if modes.length != 2 then none else do
      let pick ← modes.findIdx? fun mode =>
        match mode with
        | .finishDestroyPermanentChoice _ _ id _ _ _ => id == chosen
        | _ => false
      runActions selecting [act (.pickMode pick)]
  return card.wfBool && linkAttackPower attacking link == 7 &&
    struck.pendingTriggers.length == (if isWarrior then 1 else 0) &&
    (finished.locate chosen).isNone == isWarrior && finished.locate other == some (.player opponent .arms) &&
    finished.locate wrong == some (.player opponent .head)

#guard [false, true].all fun warrior => weakpoint warrior == some true

end FabTest.SwordHitFollowups
