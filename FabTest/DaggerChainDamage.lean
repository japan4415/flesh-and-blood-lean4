module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.DaggerChainDamage

open Fab FabCards FabTest.CruSimulationFixtures

private def dagger : CardDef :=
  { id := ⟨"bleed-out-fixture-dagger"⟩
    front := { name := "Fixture dagger", types := [.weapon], subtypes := [.dagger, .oneHanded]
               power := some 2, abilities := [WTR.weaponAttackAbility 0] } }

private def sword : CardDef :=
  { dagger with id := ⟨"bleed-out-fixture-sword"⟩, front := { dagger.front with subtypes := [.sword, .oneHanded] } }

private def ally : CardDef :=
  { id := ⟨"bleed-out-fixture-ally"⟩
    front := { name := "Fixture Ally", types := [.action], subtypes := [.ally], life := some 5 } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, dagger, sword, ally]⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 5, actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def attackAndPay (card : CardDef) (weapon : CardDef) : Option Bool := do
  let (s, equipped) ← placeCard (board card) payer .weapon weapon
  let (s, attack) ← placeInHand s payer card
  let defending ← runActions s (act (.attackWeapon equipped) :: passBoth ++ passBoth)
  let damage ← runActions defending ([⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let after ← runActions damage passBoth
  let paid ← runActions after [act (.playCard attack)]
  let points := if weapon.id == dagger.id then 2 else 0
  let printed := (cardPlayCost card).resources
  return card.wfBool && daggerDamageDealtOnChain damage payer == points &&
    damage.lifeOf opponent == 38 && (paid.poolOf payer).resources == 5 - (printed - points) &&
    !(paid.zone .stack).isEmpty

#guard [OUT.OUT_145_R, OUT.OUT_146_Y, OUT.OUT_147_B].all fun card =>
  [dagger, sword].all fun weapon => attackAndPay card weapon == some true

private def flickAndPrevent (card : CardDef) (prevent : Bool) : Option Bool := do
  let (s, blade) ← placeCard (board card) payer .weapon dagger
  let (s, opponentBlade) ← placeCard s opponent .weapon dagger
  let (s, creature) ← placeCard s opponent .permanent ally
  let openChain := { s with combat := some { step := .reaction } }
  let protectedState := if prevent then
      (execPrim openChain opponent opponentBlade [] (.preventDamageOnce .controller (.const 1))).1
    else openChain
  let flicked := (execPrim protectedState payer blade [] (.flickDagger .self_ (.seated opponent))).1
  let incoming := (applyDamageWithPrevention flicked payer .physical 3 (some (opponent, opponentBlade))).1
  let toAlly := (execPrim incoming opponent opponentBlade []
    (.dealDamageToLiving .generic (.declared creature) (.const 2))).1
  let points := if prevent then 0 else 1
  let beforeClose := (modifiedCardPlayCost toAlly payer card).resources
  let closed := (closeCombatChainStep toAlly).1
  let printed := (cardPlayCost card).resources
  return card.wfBool && (flicked.locate blade).isNone &&
    daggerDamageDealtOnChain toAlly payer == points && daggerDamageDealtOnChain toAlly opponent == 5 &&
    beforeClose == printed - points && (modifiedCardPlayCost closed payer card).resources == printed &&
    daggerDamageDealtOnChain closed opponent == 0

#guard [OUT.OUT_145_R, OUT.OUT_146_Y, OUT.OUT_147_B].all fun card =>
  [false, true].all fun prevent => flickAndPrevent card prevent == some true

end FabTest.DaggerChainDamage
