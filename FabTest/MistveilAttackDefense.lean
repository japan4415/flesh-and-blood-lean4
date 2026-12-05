module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilAttackDefense

open Fab FabCards.MST FabTest.CruSimulationFixtures

private def chi : CardDef :=
  { id := ⟨"Attack defense fixture Chi"⟩, front :=
    { name := "Inner Chi", types := [.resource], subtypes := [.chi], pitch := some 3, pitchAsset := .chi } }

private def attack (boost hasHitEffect : Bool) : CardDef :=
  let boostPower := Ability.triggered .onAttack false none none {
    body := .grant .self_ (.addPower (.const 2)) .thisChainLink }
  let hit := Ability.triggered .onHitHero false none none {
    body := .prim (.draw .controller (.const 1)) }
  { id := ⟨"Mistveil attack defense fixture"⟩, front :=
    { name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 4
      cost := some { actionPoints := 1 }, defense := some 3
      abilities := (if boost then [boostPower] else []) ++ (if hasHitEffect then [hit] else []) } }

private def board (strike : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MST_079_B, MST_190, chi, strike]⟩
    active := some payer, phase := .actionPhase, turn := 4, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def mist (pitch : Bool) : Option Bool := do
  let strike := attack false true
  let s := (board strike).setPool opponent { chi := if pitch then 0 else 3 }
  let (s, strikeId) ← placeInHand s payer strike
  let (s, defense) ← placeInHand s opponent MST_079_B
  let (s, payment) ← placeInHand s opponent chi
  let onStack ← runActions s [act payer (.playCard strikeId), act payer .pass]
  let paid ← runActions onStack
    ([act opponent (.playCard defense)] ++ if pitch then [act opponent (.pitchCard payment)] else [])
  let mistResolved ← runActions paid passBoth.reverse
  let declared ← runActions mistResolved (passBoth ++ passBoth)
  let attackLink ← declared.combat.bind CombatChain.activeLink?
  let damaged ← runActions declared ([act opponent .defendDone] ++ passBoth ++ passBoth)
  let hitLink ← damaged.combat.bind CombatChain.activeLink?
  return linkAttackPower declared attackLink == 3 &&
    combatHitTriggersSuppressedOnHero declared attackLink == pitch &&
    damaged.lifeOf opponent == 17 && hitLink.hit && hitLink.damageDealt == 3 &&
    damaged.pendingTriggers.length == (if pitch then 0 else 1)

private def stonewall (boost : Bool) : Option Bool := do
  let strike := attack boost false
  let (s, strikeId) ← placeInHand (board strike) payer strike
  let (s, gauntlet) ← placeCard s opponent .arms MST_190
  let begun ← runActions s (act payer (.playCard strikeId) :: passBoth)
  let ready ← if boost then resolveSingleTrigger begun else some begun
  let defend ← runActions ready passBoth
  let blocked ← runActions defend [act opponent (.defendCard gauntlet), act opponent .defendDone]
  let resolved ← if boost then resolveSingleTrigger blocked else some blocked
  let link ← resolved.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let (closed, _) ← (advance 64 { resolved with pending := [.combatStep .close id] } []).toOption
  return blocked.pendingTriggers.length == (if boost then 1 else 0) &&
    linkAttackPower resolved link == (if boost then 5 else 4) &&
    (resolved.activeEffects.any (·.target == .opposingAttacks opponent)) == boost &&
    !(closed.activeEffects.any (·.target == .opposingAttacks opponent)) &&
    (closed.faceUpGraveyardContents opponent).any fun id => (closed.cardDefOf? id).any (·.id == MST_190.id)

#guard MST_079_B.wfBool && MST_190.wfBool
#guard mist true == some true
#guard mist false == some true
#guard stonewall true == some true
#guard stonewall false == some true

end FabTest.MistveilAttackDefense
