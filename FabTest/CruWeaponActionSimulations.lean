module

import FabCards.CRU
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabTest.CruSimulationFixtures

namespace FabTest.CruWeaponActionSimulations

open Fab FabTest.CruSimulationFixtures

private def attackAction := FabCards.WTR.WTR_203_R
private def equipment := FabCards.WTR.WTR_041

private def sword : CardDef :=
  { id := ⟨"cru-weapon-action-sword"⟩
    front := { name := "Test sword", types := [.weapon], subtypes := [.sword, .oneHanded],
               power := some 3, abilities := [FabCards.WTR.weaponAttackAbility 1] } }

private def otherWeapon : CardDef :=
  { sword with
    id := ⟨"cru-weapon-action-club"⟩
    front := { sword.front with subtypes := [.club, .oneHanded] } }

private def setup (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, attackAction, equipment, sword, otherWeapon]⟩,
      active := some payer, turn := 6, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 30).setPool payer { resources := 10, actionPoints := 4 }

private def start (s : GameState) (action : Action) : Option GameState :=
  runActions s (action :: (passBoth ++ passBoth))

private def react (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: passBoth)

private def twinningBlade : Option Bool := do
  let card := FabCards.CRU.CRU_082_Y
  let (s, swordId) ← placeCard (setup card) payer .weapon sword
  let (s, clubId) ← placeCard s payer .weapon otherWeapon
  let (s, source) ← placeInHand s payer card
  let attack : Action := ⟨.player payer, .attackWeapon swordId⟩
  let cast : Action := ⟨.player payer, .playCard source⟩
  let first ← start s attack >>= react
  let declaring ← runActions first [cast]
  let choose (id : ObjId) : Action := ⟨.player payer, .pickWeaponTarget id⟩
  let granted ← runActions declaring (choose swordId :: passBoth)
  let reaching ← runActions granted (passBoth ++ passBoth)
  let second ← start reaching attack >>= react
  let completed ← runActions second (passBoth ++ passBoth)
  let chain ← completed.combat
  return !(step 64 declaring (choose clubId)).isOk &&
    granted.activeEffects.any (·.allowsWeaponAttack payer swordId) &&
    chain.links.length == 2 && chain.links.all (·.attackSource == some swordId) &&
    !(step 64 completed attack).isOk && (completed.poolOf payer).resources == 8

#guard twinningBlade == some true

private def outForBlood (card : CardDef) (power : Nat) (handDefense : Bool) : Option Bool := do
  let (s, swordId) ← placeCard (setup card) payer .weapon sword
  let (s, fromHand) ← placeInHand s opponent attackAction
  let (s, armor) ← placeCard s opponent .chest equipment
  let (s, reaction) ← placeInHand s payer card
  let (s, follow) ← placeInHand s payer attackAction
  let attack : Action := ⟨.player payer, .attackWeapon swordId⟩
  let defense ← start s attack
  let assign : Action := ⟨.player opponent, .defendCard (if handDefense then fromHand else armor)⟩
  let defending ← runActions defense [assign]
  let waiting ← react defending
  let applied ← runActions waiting (⟨.player payer, .playCard reaction⟩ :: passBoth)
  let link ← applied.combat.bind CombatChain.activeLink?
  let between ← runActions applied (passBoth ++ passBoth)
  let next ← start between ⟨.player payer, .playCard follow⟩
  let nextLink ← next.combat.bind CombatChain.activeLink?
  let original := (attackAction.front.power.getD 0).toNat
  return linkAttackPower applied link == 3 + power &&
    nextLink.linkId.n == 2 && linkAttackPower next nextLink == original + (if handDefense then 1 else 0) &&
    !next.activeEffects.any (fun effect => effect.target == .nextAttack .any)

#guard [(FabCards.CRU.CRU_088_R, 3), (FabCards.CRU.CRU_089_Y, 2), (FabCards.CRU.CRU_090_B, 1)].all
  fun (card, power) => [true, false].all fun defended => outForBlood card power defended == some true

end FabTest.CruWeaponActionSimulations
