module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.HoloWardSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def fragment := OMN.OMN_007_R
private def plain := WTR.WTR_203_R
private def shield := OMN.OMN_030_R
private def reality := OMN.OMN_005_B
private def holo := OMN.holoCounter

private def instant (name : String) (body : Effect) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.instant], playEffect := some { body } } }

private def destroyNamed (name : String) : CardDef := instant ("Test destroy " ++ name)
  (.destroyPermanentChoice .controller { nameIn := [name] } false .nop .nop)

private def blast := instant "Test cast arcane damage" (.prim (.dealDamage .arcane .controller (.const 5)))
private def flicker := instant "Test flicker an aura" OMN.holoFlicker

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[fragment, plain, shield, reality, blast, flicker] ++ cards⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def withHolo (s : GameState) (id : ObjId) (yes : Bool) : GameState :=
  if yes then updateSingleObject s id (·.addCounterVal holo 1) else s

private def cast (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def pendingTrigger (s : GameState) (hero : Option PlayerId := none)
    (target : Option ObjId := none) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [act (.pickTriggerStart payer), act (.pickTrigger trigger.id hero target)]

private def ward (card : CardDef) (maximum : Nat) (isDust counter : Bool) : Option Bool := do
  let (s, id) ← placeCard (board [card]) payer .permanent card
  let ready := withHolo s id counter
  let amount := if counter then maximum else 1
  let effects := (activeDamageReplacements ready payer .arcane).filter fun effect => effect.source == id
  let damaged ← cast ready blast
  let after ← if isDust then do
      let stacked ← pendingTrigger damaged (some opponent)
      runActions stacked passBoth
    else some damaged
  return effects.length == 1 && (after.locate id).isNone &&
    damaged.lifeOf payer == 25 + Int.ofNat amount &&
    after.lifeOf opponent == (if isDust then 29 else 30)

#guard [(OMN.OMN_030_R, 4), (OMN.OMN_031_Y, 3), (OMN.OMN_032_B, 2)].all fun (card, maximum) =>
  [false, true].all fun counter => ward card maximum false counter == some true

#guard [(OMN.OMN_012_R, 4), (OMN.OMN_013_Y, 3), (OMN.OMN_014_B, 2)].all fun (card, maximum) =>
  [false, true].all fun counter => ward card maximum true counter == some true

private def remainingAura (s : GameState) (card : CardDef) : Option ObjId :=
  (s.zone (.player payer .permanent)).find? (fun id => (s.cardDefOf? id).any (·.id == card.id))

private def revive (s : GameState) (before : ObjId) : Option Bool := do
  let resolved ← resolveSingleTrigger s
  let done ← runActions resolved [act (.pickMode 1)]
  let id ← remainingAura done shield
  return id != before && (done.locate before).isNone && (done.obj? id).any (fun obj => obj.counterCount holo == 1) &&
    (done.zone (.player payer .banished)).isEmpty

private def realityBlink : Option Bool := do
  let destroy := destroyNamed "Flicker Reality"
  let (s, _) ← placeCard (board [destroy]) payer .permanent reality
  let (s, id) ← placeCard s payer .permanent shield
  let left ← cast s destroy
  revive left id

#guard realityBlink == some true

private def attackBlink : Option Bool := do
  let card := OMN.OMN_006_R
  let (s, id) ← placeCard (board [card]) payer .permanent shield
  let (s, attack) ← placeInHand s payer card
  let (s, defend) ← placeInHand s opponent plain
  let guarding ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let blocked ← runActions guarding [other (.defendCard defend), other .defendDone]
  let fragmented ← resolveSingleTrigger blocked
  revive fragmented id

#guard attackBlink == some true

private def queuedShards (card : CardDef) (accept hasFragment : Bool) : Option Bool := do
  let attack := if hasFragment then fragment else plain
  let (s, a) ← placeInHand (board [card]) payer attack
  let paid ← runActions s [act (.playCard a)]
  let target ← (paid.zone .stack).head?
  let ready ← cast paid card
  let [trigger] := ready.pendingTriggers | none
  let choices := trigger.targetChoices ready
  let activeTarget := if accept && hasFragment then some target else none
  let stacked ← pendingTrigger ready none activeTarget
  let resolved ← runActions stacked passBoth
  let attacking ← runActions resolved passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return choices.contains (none, some target) == hasFragment && choices.contains (none, none) &&
    linkAttackPower attacking link == (attack.front.power.getD 0).toNat + (if accept && hasFragment then 1 else 0)

#guard [OMN.OMN_027_R, OMN.OMN_028_Y, OMN.OMN_029_B].all fun card =>
  [false, true].all fun accept => [false, true].all fun fragment => queuedShards card accept fragment == some true

private def flickeredShards (card : CardDef) (bonus : Nat) (destroy : Bool) : Option Bool := do
  let destroyShards := destroyNamed "Auric Shards"
  let (s, old) ← placeCard (board [card, destroyShards]) payer .permanent card
  let (s, a) ← placeInHand s payer fragment
  let starting ← runActions s (act (.playCard a) :: passBoth)
  let target ← (starting.combat.bind CombatChain.activeLink?).bind (·.attack)
  let blink ← cast starting flicker
  let returned ← runActions blink [act (.pickMode 1)]
  let now ← remainingAura returned card
  let stacked ← pendingTrigger returned none (some target)
  let stacked ← if destroy then cast stacked destroyShards else some stacked
  let resolved ← runActions stacked passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return now != old && (returned.obj? now).any (fun obj => obj.counterCount holo == 1) &&
    (resolved.locate now).isNone == destroy &&
    linkAttackPower resolved link == (fragment.front.power.getD 0).toNat + bonus

#guard [(OMN.OMN_027_R, 4), (OMN.OMN_028_Y, 3), (OMN.OMN_029_B, 2)].all fun (card, bonus) =>
  [false, true].all fun destroy => flickeredShards card bonus destroy == some true

end FabTest.HoloWardSimulations
