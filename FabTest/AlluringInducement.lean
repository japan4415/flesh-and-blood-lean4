module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.AlluringInducement

open Fab FabCards FabTest.CruSimulationFixtures

private def alluring := DTD.DTD_215_Y
private def eloquence := DTD.DTD_233
private def strike : CardDef := {
  id := ⟨"Inducement Attack"⟩, front := {
    name := "Inducement Attack", types := [.action], subtypes := [.attack], color := some .blue,
    power := some 6, defense := some 4, cost := some { actionPoints := 1, resources := 3 },
    abilities := [.triggered .onHit false none none { body := .prim (.draw .controller (.const 1)) }] } }
private def utility : CardDef := {
  id := ⟨"Inducement Utility"⟩, front := {
    name := "Inducement Utility", types := [.action], defense := some 3, cost := some { actionPoints := 1 } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[alluring, eloquence, strike, utility]⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def defend (a : ActionKind) : Action := ⟨.player opponent, a⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def copiesAttack (accept : Bool) : Option Bool := do
  let (s, card) ← placeInHand board payer alluring
  let (s, handAttack) ← placeInHand s opponent strike
  let (s, nonAttack) ← placeInHand s opponent utility
  let (s, _) ← placeCard s payer .deck utility
  let attacking ← runActions s (act (.playCard card) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let modifier : ContinuousEffect := {
    id := 70, source, controller := payer, target := .obj source,
    op := .addPower 3, duration := .thisChainLink, timestamp := ⟨70⟩ }
  let boosted := { attacking with activeEffects := attacking.activeEffects ++ [modifier] }
  let [trigger] := boosted.pendingTriggers | none
  let ready ← runActions boosted [act (.pickTriggerStart payer), act (.pickTrigger trigger.id), act .pass]
  let (choosing, reveals) ← (step 64 ready (defend .pass)).toOption
  let next ← runActions choosing (if accept then [pick (some handAttack), pick none] else [pick none])
  let live ← next.characteristics source
  let closed := (closeCombatChainStep next).1
  let [grave] := closed.zone (.player payer .graveyard) | none
  return alluring.wfBool && reveals.contains (.revealed opponent handAttack strike.id) &&
    reveals.contains (.revealed opponent nonAttack utility.id) &&
    (runActions choosing [pick (some nonAttack)]).isNone &&
    next.locate handAttack == some (.player opponent .hand) &&
    live.name == (if accept then strike.front.name else alluring.front.name) &&
    live.color == (if accept then some .blue else some .yellow) &&
    linkAttackPower next link == (if accept then 9 else 5) &&
    ((next.objectFace? source).map (·.abilities)) == some (if accept then strike.front.abilities else alluring.front.abilities) &&
    (closed.objectFace? grave).any (·.name == alluring.front.name)

private def unity (withCompanion : Bool) : Option Bool := do
  let (s, attack) ← placeInHand board payer strike
  let (s, card) ← placeInHand s opponent alluring
  let (s, companion) ← placeInHand s opponent utility
  let attacking ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let choices := [defend (.defendCard card)] ++
    (if withCompanion then [defend (.defendCard companion)] else [])
  let defended ← runActions attacking (choices ++ [defend .defendDone])
  let finished ← if withCompanion then do
      let choosing ← resolveSingleTrigger defended
      runActions choosing [defend (.pickMode 1), defend (.pickMode 0)]
    else some defended
  return defended.pendingTriggers.length == (if withCompanion then 1 else 0) &&
    controlledPermanentCount finished payer eloquence.id == (if withCompanion then 1 else 0) &&
    controlledPermanentCount finished opponent eloquence.id == 0

#guard copiesAttack false == some true
#guard copiesAttack true == some true
#guard unity false == some true
#guard unity true == some true

end FabTest.AlluringInducement
