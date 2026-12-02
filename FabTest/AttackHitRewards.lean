module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackHitRewards

open Fab FabTest.CruSimulationFixtures

private def buckle := FabCards.DYN.DYN_028_B
private def cleave := FabCards.DYN.DYN_071_R

private def weapon (subtype : Subtype) (kind : ClassType) : CardDef :=
  { id := ⟨"reward-fixture-weapon-" ++ reprStr (subtype, kind)⟩
    front := {
      name := "Fixture weapon", supertypes := [.class_ kind], types := [.weapon]
      subtypes := [subtype, .oneHanded], power := some 3
      abilities := [FabCards.WTR.weaponAttackAbility 1] } }

private def axe := weapon .axe .warrior
private def hammer := weapon .hammer .guardian

private def ally : CardDef :=
  { id := ⟨"reward-fixture-ally"⟩
    front := {
      name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 12 } }

private def armor (slot : Subtype) : CardDef :=
  { id := ⟨"reward-fixture-armor-" ++ reprStr slot⟩
    front := {
      name := "Fixture armor", types := [.equipment], subtypes := [slot], defense := some 2 } }

private def table : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[buckle, cleave, axe, hammer, ally, armor .head, armor .chest]⟩
    turn := 3, active := some payer, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 15, actionPoints := 8 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def play (s : GameState) (rule : CardDef) : Option GameState := do
  let (ready, card) ← placeInHand s payer rule
  runActions ready (act (.playCard card) :: passBoth)

private def attack (s : GameState) (source : ObjId) (target : Option AttackTarget) :
    Option GameState :=
  runActions s ([act (.attackWeapon source)] ++ (target.map (act ∘ AttackTarget.selection)).toList ++ passBoth ++ passBoth)

private def cleaveHit (onAlly accept : Bool) : Option Bool := do
  let (armed, blade) ← placeCard table payer .weapon axe
  let (ready, favorite) ← placeCard armed opponent .permanent ally
  let (ready, backup) ← placeCard ready opponent .permanent ally
  let (ready, own) ← placeCard ready payer .permanent ally
  let started ← play ready cleave
  let recipient := if onAlly then AttackTarget.ally favorite else .hero opponent
  let openLink ← attack started blade (some recipient)
  let hit ← runActions openLink (if onAlly then passBoth else other .defendDone :: passBoth ++ passBoth)
  let link ← hit.combat.bind CombatChain.activeLink?
  let choosing ← resolveSingleTrigger hit
  let next ← if accept then
    match choosing.pending.head? with
    | some (.chooseModal _ _ _ _ options _) => do
      let reward := Effect.prim (.dealDamageToLiving .generic (.declared backup) (.const 7))
      let index ← (options.zipIdx.find? (fun (effect, _) => effect == reward)).map Prod.snd
      runActions choosing [act (.pickMode index)]
    | _ => none
    else do
      let .chooseModal _ _ _ _ options _ :: _ := choosing.pending | none
      runActions choosing [act (.pickMode (options.length - 1))]
  let excluded := match choosing.pending.head? with
    | some (.chooseModal _ _ _ _ options _) =>
      !options.contains (.prim (.dealDamageToLiving .generic (.declared own) (.const 7))) &&
        options.contains (.prim (.dealDamageToLiving .generic (.declared favorite) (.const 7))) == !onAlly
    | _ => false
  return link.damageDealt == 7 && hit.pendingTriggers.length == 1 && excluded &&
    next.lifeOf opponent == (if onAlly then 30 else 23) &&
    (livingPermanent? next backup).map Prod.snd == some (if accept then 5 else 12)

#guard cleave.front.wfBool && [false, true].all fun onAlly =>
  [false, true].all fun accept => cleaveHit onAlly accept == some true

private def buckleHit (counter : Bool) : Option Bool := do
  let (armed, mace) ← placeCard table payer .weapon hammer
  let (ready, head) ← placeCard armed opponent .head (armor .head)
  let (ready, chest) ← placeCard ready opponent .chest (armor .chest)
  let ready := if counter then updateSingleObject ready chest (·.addCounterVal .minusOneDefense 1) else ready
  let prepared ← play ready buckle
  let opened ← attack prepared mace none
  let original ← opened.combat.bind CombatChain.activeLink?
  let hit ← runActions opened (other .defendDone :: passBoth ++ passBoth)
  let done ← resolveSingleTrigger hit
  return linkAttackPower opened original == 4 && linkHasKeyword opened original .dominate &&
    hit.lifeOf opponent == 26 && done.locate head == some (.player opponent .head) &&
    (done.locate chest).isNone == counter &&
    (done.zone (.player opponent .graveyard)).length == (if counter then 1 else 0)

#guard buckle.front.wfBool && [false, true].all fun counter => buckleHit counter == some true

end FabTest.AttackHitRewards
