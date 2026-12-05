module

import FabCards.HNT
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.OwnedDaggerHit

open Fab FabCards FabTest.CruSimulationFixtures

private def weapon (subtype : Subtype) : CardDef :=
  { id := ⟨"poison-fixture-weapon"⟩
    front := { name := "Fixture weapon", types := [.weapon], subtypes := [subtype, .oneHanded]
               power := some 2, abilities := [WTR.weaponAttackAbility 0] } }

private def hero : CardDef :=
  { id := ⟨"poison-fixture-hero"⟩, front := { name := "Fixture hero", types := [.hero], life := some 40 } }

private def board (card : CardDef) (subtype : Subtype) (owner : PlayerId) :
    Option (GameState × ObjId × ObjId) := do
  let blade := weapon subtype
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, blade, hero, OUT.OUT_139]⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 5, actionPoints := 3 }
  let (s, id) ← addObject s (.player payer .weapon)
    { kind := .card ⟨s.nextId⟩ blade.id, owner, controller := payer, timestamp := ⟨0⟩ } .top
  let (s, attack) ← placeInHand s payer card
  return (s, id, attack)

private def attackToDefend (s : GameState) (action : ActionKind) : Option GameState :=
  runActions s (⟨.player payer, action⟩ :: passBoth ++ passBoth)

private def defendToDamage (s : GameState) : Option GameState :=
  runActions s ([⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)

private def melee (card : CardDef) (kind : Subtype) (owner : PlayerId)
    (keepChain : Bool) : Option Bool := do
  let (s, blade, first) ← board card kind owner
  let firstDefense ← attackToDefend s (.playCard first)
  let firstDamage ← defendToDamage firstDefense
  let nextAttack ← runActions firstDamage passBoth
  let ready := if keepChain then nextAttack else (closeCombatChainStep nextAttack).1
  let defense ← attackToDefend ready (.attackWeapon blade)
  let damage ← defendToDamage defense
  let triggers := if kind == .dagger && owner == payer && keepChain then 1 else 0
  let resolved ← if triggers == 1 then resolveSingleTrigger damage else some damage
  return card.wfBool && firstDamage.pendingTriggers.isEmpty && damage.pendingTriggers.length == triggers &&
    damage.lifeOf opponent == 38 - (card.front.power.getD 0) && resolved.lifeOf opponent == damage.lifeOf opponent - triggers

#guard [HNT.HNT_185_R, HNT.HNT_186_Y, HNT.HNT_187_B].all fun card =>
  melee card .dagger payer true == some true && melee card .sword payer true == some true &&
    melee card .dagger opponent true == some true && melee card .dagger payer false == some true

private def flick (card : CardDef) (prevent : Bool) (owner : PlayerId) : Option Bool := do
  let (s, blade, first) ← board card .dagger owner
  let (s, _) ← placeCard s payer .hero hero
  let (s, recipient) ← placeCard s opponent .hero hero
  let (s, knives) ← placeCard s payer .arms OUT.OUT_139
  let defense ← attackToDefend s (.playCard first)
  let reaction ← runActions defense ([⟨.player opponent, .defendDone⟩] ++ passBoth)
  let prepared := if prevent then
      (execPrim reaction opponent recipient [] (.preventDamageOnce .controller (.const 1))).1
    else reaction
  let useKnives : Action := ⟨.player payer, .activateAbility knives 0 (some blade) (some recipient)⟩
  let damage ← runActions prepared (useKnives :: passBoth)
  let triggers := if !prevent && owner == payer then 1 else 0
  let resolved ← if triggers == 1 then resolveSingleTrigger damage else some damage
  return (damage.locate blade).isNone && damage.pendingTriggers.length == triggers &&
    damage.lifeOf opponent == (if prevent then 40 else 39) &&
    resolved.lifeOf opponent == damage.lifeOf opponent - triggers

#guard [HNT.HNT_185_R, HNT.HNT_186_Y, HNT.HNT_187_B].all fun card =>
  flick card false payer == some true && flick card true payer == some true &&
    flick card false opponent == some true

end FabTest.OwnedDaggerHit
